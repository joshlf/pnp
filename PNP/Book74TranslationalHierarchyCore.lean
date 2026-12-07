/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.Book74TallyAndPaddingCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Book (1974): Translational Lemmas and Exact Exponential-Tally Correspondence

This module builds on the concrete multi-tape Turing-machine framework in
`PNP.Book74TallyAndPaddingCore` to prove the first two flagship theorems of Ronald V. Book,
*"Tally languages and complexity classes"*, *Information and Control* **26**(2):186-193 (1974),
together with the upward translational (padding) lemmas of Ruby and Fischer (1965) and Book (1972):

1. **Concrete Virtual Unary Input Simulator (`virtualUnarySimTM`)**:
   - `virtualUnarySimTM M` simulates any deterministic or nondeterministic `StepMachine M` on the
     virtual unary input `1^(binToNat w)` using `O(|w|) + space(M, 1^(binToNat w))` work-tape
     cells and `O(|w| · time(M, 1^(binToNat w)))` steps, preserving determinism and halting.
   - Paired with `natToBinTM` (`O(m)` time, `O(log m)` space) from `Book74TallyAndPaddingCore`,
     this single simulator proves all six exponential-tally correspondences across both time and
     space classes.
2. **Exact Exponential-Tally Correspondence (Flagship Theorem 2)**:
   - `inE_iff_toTally_inP`: `L ∈ E ↔ toTally L ∈ P`
   - `inNE_iff_toTally_inNP`: `L ∈ NE ↔ toTally L ∈ NP`
   - `inEXP_iff_toTally_inQP`: `L ∈ EXP ↔ toTally L ∈ QP`
   - `inNEXP_iff_toTally_inNQP`: `L ∈ NEXP ↔ toTally L ∈ NQP`
   - `inLinSpace_iff_toTally_inLogSpace`: `L ∈ LINSPACE ↔ toTally L ∈ LOGSPACE`
   - `inNLinSpace_iff_toTally_inNL`: `L ∈ NLINSPACE ↔ toTally L ∈ NL`
3. **General Upward Translational / Padding Lemmas (Flagship Theorem 1)**:
   - Canonical padding encoding `padWord pad w := w ++ [false] ++ 1^(pad |w| - |w| - 1)` with
     exact inverse `stripPad` and `padLang pad L`.
   - Concrete `TimeConstructiblePad` and `SpaceConstructiblePad` specifications realized by
     explicit quadratic padding/unpadding transducers for `quadPad n := (n + 1) ^ 2 + n + 1`.
   - `book74_translational_ntime_subset_dtime`, `book74_translational_dtime_ntime`,
     `book74_translational_nspace_subset_dspace`, `book74_translational_dspace_nspace`.
   - Concrete upward-collapse corollaries:
     * `book74_P_eq_NP_implies_E_eq_NE_and_EXP_eq_NEXP`: `P = NP → E = NE ∧ EXP = NEXP`,
     * `book74_L_eq_NL_implies_LinSpace_and_PSPACE`: `L = NL → LINSPACE = NLINSPACE ∧ PSPACE = NPSPACE`.
-/

namespace PNP.Book74

open scoped BigOperators

/-! ## Section 1: Transducer Composition Helpers & Virtual Unary Input Simulator -/

/-- Helper: `(1 : Fin 2) ≠ 0`. -/
private theorem fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

/-- General composition of a deterministic transducer `M₁` with any decider `M₂` for time classes:
if `M₁` produces `some (f w)` (or rejects `none`) in time `T₁(|w|)` and space `S₁(|w|)`, and `M₂`
decides `L₂` in time `T₂`, then `composeTransducer M₁ M₂` decides the pullback language in time
`T₁(|w|) + 1 + (match f w with | some v => T₂(|v|) | none => 0)`. -/
theorem composeTransducer_decidesInTime {Q₁ Q₂ Γ₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    [DecidableEq Γ₂] {k₁ k₂ : ℕ} (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (M₂ : StepMachine Q₂ Γ₂ k₂)
    (T₁ S₁ T₂ T : ℕ → ℕ) (L₁ L₂ : Language)
    (out : Word → Option Word)
    (hM₁ : ∀ w, TransducerOutput M₁ w (T₁ w.length) (S₁ w.length) (out w))
    (hM₂ : M₂.DecidesInTime T₂ L₂)
    (hLang : ∀ w, L₁ w = match out w with | some v => L₂ v | none => false)
    (hBound : ∀ w, T₁ w.length + 1 +
      (match out w with | some v => T₂ v.length | none => 0) ≤ T w.length) :
    (composeTransducer M₁ M₂).DecidesInTime T L₁ := by
  intro w
  have hM₁w := hM₁ w
  have hbw := hBound w
  cases hout : out w with
  | none =>
    rw [hout] at hM₁w hbw
    have hspec := composeTransducer_spec M₁ M₂ w (T₁ w.length) (S₁ w.length) none hM₁w
    have hH : (composeTransducer M₁ M₂).HaltsIn w (T w.length) (composeTransducer M₁ M₂).init :=
      (composeTransducer M₁ M₂).haltsIn_mono w (by omega) hspec.1
    refine ⟨hH, ?_⟩
    rw [StepMachine.acceptsIn_iff_accepts_of_haltsIn hH, hLang w, hout]
    simp [hspec.2.2]
  | some v =>
    rw [hout] at hM₁w hbw
    simp only at hbw
    have hspec := composeTransducer_spec M₁ M₂ w (T₁ w.length) (S₁ w.length) (some v) hM₁w
    obtain ⟨hH₂, hA₂⟩ := hM₂ v
    have hH : (composeTransducer M₁ M₂).HaltsIn w (T w.length) (composeTransducer M₁ M₂).init :=
      (composeTransducer M₁ M₂).haltsIn_mono w hbw (hspec.1 (T₂ v.length) hH₂)
    refine ⟨hH, ?_⟩
    rw [StepMachine.acceptsIn_iff_accepts_of_haltsIn hH, hspec.2.1,
      ← StepMachine.acceptsIn_iff_accepts_of_haltsIn hH₂, hA₂, hLang w, hout]

/-- General composition of a deterministic transducer `M₁` with any decider `M₂` for space classes:
if `M₁` produces `out w` in space `S₁(|w|)` and `M₂` decides `L₂` in space `S₂`, then
`composeTransducer M₁ M₂` decides the pullback language in space
`2 * S₁(|w|) + 1 + (match out w with | some v => S₂(|v|) | none => 0)`. -/
theorem composeTransducer_decidesInSpace {Q₁ Q₂ Γ₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    [DecidableEq Γ₂] {k₁ k₂ : ℕ} (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (M₂ : StepMachine Q₂ Γ₂ k₂)
    (T₁ S₁ S₂ S : ℕ → ℕ) (L₁ L₂ : Language)
    (out : Word → Option Word)
    (hM₁ : ∀ w, TransducerOutput M₁ w (T₁ w.length) (S₁ w.length) (out w))
    (hM₂ : M₂.DecidesInSpace S₂ L₂)
    (hLang : ∀ w, L₁ w = match out w with | some v => L₂ v | none => false)
    (hBound : ∀ w, 2 * S₁ w.length + 1 +
      (match out w with | some v => S₂ v.length | none => 0) ≤ S w.length) :
    (composeTransducer M₁ M₂).DecidesInSpace S L₁ := by
  intro w
  have hM₁w := hM₁ w
  have hbw := hBound w
  cases hout : out w with
  | none =>
    rw [hout] at hM₁w hbw
    have hspec := composeTransducer_spec M₁ M₂ w (T₁ w.length) (S₁ w.length) none hM₁w
    refine ⟨⟨T₁ w.length + 1, hspec.1⟩, fun n c hr => ?_, ?_⟩
    · have := hspec.2.1 n c hr; omega
    · rw [hLang w, hout]; simp [hspec.2.2]
  | some v =>
    rw [hout] at hM₁w hbw
    simp only at hbw
    have hspec := composeTransducer_spec M₁ M₂ w (T₁ w.length) (S₁ w.length) (some v) hM₁w
    obtain ⟨⟨t₂, hH₂⟩, hS₂, hA₂⟩ := hM₂ v
    refine ⟨⟨T₁ w.length + 1 + t₂, hspec.1 t₂ hH₂⟩, fun n c hr => ?_, ?_⟩
    · have := hspec.2.2 (S₂ v.length) hS₂ n c hr; omega
    · rw [hspec.2.1, hA₂, hLang w, hout]

/-- Auxiliary exponential bound: `a * (n + 1) ^ k ≤ a + (n + 1) ^ (k + a)` for all `a k n`. -/
private theorem const_mul_pow_le_const_add_pow (a k n : ℕ) :
    a * (n + 1) ^ k ≤ a + (n + 1) ^ (k + a) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h2 : 2 ≤ n + 1 := by omega
    have ha : a ≤ (n + 1) ^ a := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [pow_succ]
        have hpos : 1 ≤ (n + 1) ^ a := Nat.one_le_pow a (n + 1) (by omega)
        have hmul : (n + 1) ^ a * 2 ≤ (n + 1) ^ a * (n + 1) := Nat.mul_le_mul_left _ h2
        omega
    calc a * (n + 1) ^ k ≤ (n + 1) ^ a * (n + 1) ^ k := Nat.mul_le_mul_right _ ha
      _ = (n + 1) ^ (a + k) := (pow_add (n + 1) a k).symm
      _ = (n + 1) ^ (k + a) := by rw [Nat.add_comm a k]
      _ ≤ a + (n + 1) ^ (k + a) := Nat.le_add_left _ _

/-- Membership of `u` in `toTally L` expressed via the `natToBinTM` output specification. -/
private theorem toTally_eq_match_natToBin (L : Language) (u : Word) :
    toTally L u = match (if isUnaryWord u then some (natToBin u.length) else none) with
      | some v => L v
      | none => false := by
  cases hu : isUnaryWord u with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h : toTally L u with
    | false => rfl
    | true =>
      have hT := isTally_toTally L u h
      have : isUnaryWord u = true := (isUnaryWord_eq_true_iff u).mpr hT
      rw [this] at hu; cases hu
  | true =>
    simp only [↓reduceIte]
    have hU : u = unary u.length :=
      List.eq_replicate_iff.mpr ⟨rfl, (isUnaryWord_eq_true_iff u).mp hu⟩
    conv_lhs => rw [hU]
    have hbm : u.length = binToNat (natToBin u.length) := (binToNat_natToBin u.length).symm
    conv_lhs => rw [hbm]
    exact Bool.eq_iff_iff.mpr (mem_toTally_iff L (natToBin u.length)).symm


/-- The three possible input symbols observable on a unary tape `1^m`. -/
inductive VInKind : Type
  -- Left endmarker `⊢` (head at `0`).
  | leftEnd
  -- Symbol `1` (`1 ≤ head ≤ m`).
  | one
  -- Right endmarker `⊣` (head at `m + 1`).
  | rightEnd
  deriving DecidableEq

/-- Converts a `VInKind` into the corresponding `InputSym`. -/
def VInKind.toInputSym : VInKind → InputSym
  | .leftEnd => .leftEnd
  | .one => .sym true
  | .rightEnd => .rightEnd

/-- Finite enumeration of `VInKind`. -/
instance : Fintype VInKind :=
  ⟨⟨([.leftEnd, .one, .rightEnd] : List VInKind), by decide⟩,
    fun x => by cases x <;> decide⟩

/-- Macro-step control phases for the virtual unary input simulator `virtualUnarySimTM`. -/
inductive VSimPhase : Type
  -- Ready at `head = 0` on counter tapes `0` and `1` to inspect or halt in simulated state `q`.
  | start
  -- Advancing counter tapes `0` and `1` from `0` to `1` to inspect the virtual head `p`.
  | chkZero
  -- Scanning tapes `0` (`m + 1`) and `1` (`p`) in lockstep to test `p = m + 1`.
  | cmpLoop
  -- Rewinding tapes `0` and `1` in lockstep back to `0` while carrying detected `vKind`.
  | rewCmp (k : VInKind)
  -- Executing one (possibly nondeterministic) transition of `M` on `vKind.toInputSym`.
  | execStep (k : VInKind)
  -- Binary increment (`p → p + 1`) on tape `1` after a `.right` input move.
  | incCarry
  -- Binary decrement (`p → p - 1`) carry-borrow scan on tape `1` after a `.left` input move.
  | decBorrow
  -- Checking whether the flipped bit during decrement was the most-significant bit.
  | decTrim
  -- Erasing the trailing `0` left behind after decrementing a power of two.
  | decErase
  -- Rewinding tape `1` back to `head = 0` before entering `start` for the next `M`-step.
  | rewHead
  deriving DecidableEq

/-- Finite enumeration of `VSimPhase`. -/
instance : Fintype VSimPhase :=
  ⟨⟨([.start, .chkZero, .cmpLoop,
      .rewCmp .leftEnd, .rewCmp .one, .rewCmp .rightEnd,
      .execStep .leftEnd, .execStep .one, .execStep .rightEnd,
      .incCarry, .decBorrow, .decTrim, .decErase, .rewHead] : List VSimPhase), by decide⟩,
    fun x => by cases x with
      | rewCmp k => cases k <;> decide
      | execStep k => cases k <;> decide
      | _ => decide⟩

/-- Control state space of `virtualUnarySimTM M`: initialization (`initMove`, `copyIn`, `rewInit`),
macro-step simulation (`run ph q`), and halting states (`accept`, `reject`). -/
inductive VSimState (Q : Type) : Type
  -- Initial step moving the input head and tape `0` head from `0` to `1`.
  | initMove
  -- Copying input `w` onto tape `0` and appending sentinel `1` (forming `natToBits (m + 1)`).
  | copyIn
  -- Rewinding tape `0` back to `head = 0` before entering `run .start M.start`.
  | rewInit
  -- Running phase `ph` while simulating state `q` of `M`.
  | run (ph : VSimPhase) (q : Q)
  -- Accepting halting state.
  | accept
  -- Rejecting halting state.
  | reject
  deriving DecidableEq

/-- Finite equivalence witnessing `Fintype (VSimState Q)` whenever `Fintype Q`. -/
private def vSimStateEquiv (Q : Type) : VSimState Q ≃ Fin 5 ⊕ (VSimPhase × Q) where
  toFun
    | .initMove => .inl 0
    | .copyIn => .inl 1
    | .rewInit => .inl 2
    | .accept => .inl 3
    | .reject => .inl 4
    | .run ph q => .inr (ph, q)
  invFun
    | .inl ⟨0, _⟩ => .initMove
    | .inl ⟨1, _⟩ => .copyIn
    | .inl ⟨2, _⟩ => .rewInit
    | .inl ⟨3, _⟩ => .accept
    | .inl ⟨4, _⟩ => .reject
    | .inr (ph, q) => .run ph q
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨ph, q⟩
    · rcases i with _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    · rfl

/-- `Fintype` instance for `VSimState Q`. -/
instance {Q : Type} [Fintype Q] : Fintype (VSimState Q) :=
  Fintype.ofEquiv _ (vSimStateEquiv Q).symm

/-- Builds a `Fin (2 + k)` tape-action vector from actions on counter tapes `0`, `1` and an action
vector on the `k` simulated work tapes. -/
private def vsimActs {Γ : Type} {k : ℕ}
    (a0 a1 : CompSym Γ × Dir) (rest : Fin k → CompSym Γ × Dir) :
    Fin (2 + k) → CompSym Γ × Dir :=
  Fin.addCases (fun i : Fin 2 => if i = 0 then a0 else a1) rest

/-- Builds a `Fin (2 + k)` tape vector from counter tapes `0`, `1` and `k` simulated work tapes. -/
private def vsimTapes {Γ : Type} {k : ℕ}
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ)) :
    Fin (2 + k) → WorkTape (CompSym Γ) :=
  Fin.addCases (fun i : Fin 2 => if i = 0 then t0 else t1) rest

/-- Default stay action on a `CompSym Γ` tape. -/
private def stayCompAct {Γ : Type} (s : WorkSym (CompSym Γ)) : CompSym Γ × Dir :=
  (s.valOr none, .stay)

/-- Stay-update shorthand for a `WorkTape (CompSym Γ)`. -/
private def stayCompTape {Γ : Type} (t : WorkTape (CompSym Γ)) : WorkTape (CompSym Γ) :=
  t.update none (WorkSym.valOr none (t.read none)) .stay

/-- **Concrete Virtual Unary Input Simulator `virtualUnarySimTM M`:**
Given any (deterministic or nondeterministic) `StepMachine M`, simulates `M` on the virtual unary
input `1^(binToNat w)` using `k + 2` work tapes: tape `0` holds `natToBits (binToNat w + 1)`,
tape `1` maintains `M`'s virtual input head `p ∈ [0, binToNat w + 1]` in binary, and tapes
`2..k+1` hold exact copies of `M`'s `k` work tapes. Total work space on `w` is at most
`2 * (|w| + 2) + space(M, 1^(binToNat w))`. -/
def virtualUnarySimTM {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) : StepMachine (VSimState Q) (CompSym Γ) (2 + k) where
  start := .initMove
  accept := .accept
  reject := .reject
  blank := none
  accept_ne_reject := by intro h; cases h
  delta st inSym wSyms :=
    let w0 := wSyms (Fin.castAdd k 0); let w1 := wSyms (Fin.castAdd k 1)
    let s0 := stayCompAct w0; let s1 := stayCompAct w1
    let sRest : Fin k → CompSym Γ × Dir := fun j => stayCompAct (wSyms (Fin.natAdd 2 j))
    let b0 := w0.toBit; let b1 := w1.toBit
    match st with
    | .initMove => [(.copyIn, .right, vsimActs (none, .right) s1 sRest)]
    | .copyIn => match inSym with
      | .sym b => [(.copyIn, .right, vsimActs (CompSym.ofBit (BitSym.ofBool b), .right) s1 sRest)]
      | .rightEnd => [(.rewInit, .stay, vsimActs (CompSym.ofBit .bit1, .left) s1 sRest)]
      | .leftEnd => [(.reject, .stay, vsimActs s0 s1 sRest)]
    | .rewInit => match w0 with
      | .leftEnd => [(.run .start M.start, .stay, vsimActs s0 s1 sRest)]
      | .cell c => [(.rewInit, .stay, vsimActs (c, .left) s1 sRest)]
    | .run .start q =>
      if q = M.accept then [(.accept, .stay, vsimActs s0 s1 sRest)]
      else if q = M.reject then [(.reject, .stay, vsimActs s0 s1 sRest)]
      else [(.run .chkZero q, .stay, vsimActs (none, .right) (none, .right) sRest)]
    | .run .chkZero q => match b1 with
      | .cell .blank => [(.run (.rewCmp .leftEnd) q, .stay, vsimActs (s0.1, .left) (s1.1, .left) sRest)]
      | .cell _ => [(.run .cmpLoop q, .stay, vsimActs s0 s1 sRest)]
      | .leftEnd => [(.reject, .stay, vsimActs s0 s1 sRest)]
    | .run .cmpLoop q => match b0, b1 with
      | .cell .blank, .cell .blank => [(.run (.rewCmp .rightEnd) q, .stay, vsimActs (s0.1, .left) (s1.1, .left) sRest)]
      | .cell .bit0, .cell .bit0 => [(.run .cmpLoop q, .stay, vsimActs (s0.1, .right) (s1.1, .right) sRest)]
      | .cell .bit1, .cell .bit1 => [(.run .cmpLoop q, .stay, vsimActs (s0.1, .right) (s1.1, .right) sRest)]
      | _, _ => [(.run (.rewCmp .one) q, .stay, vsimActs (s0.1, .left) (s1.1, .left) sRest)]
    | .run (.rewCmp vKind) q => match w0 with
      | .leftEnd => [(.run (.execStep vKind) q, .stay, vsimActs s0 s1 sRest)]
      | .cell c0 => [(.run (.rewCmp vKind) q, .stay, vsimActs (c0, .left) (s1.1, .left) sRest)]
    | .run (.execStep vKind) q =>
      let mSyms : Fin k → WorkSym Γ := fun j => (wSyms (Fin.natAdd 2 j)).toRight M.blank
      (M.delta q vKind.toInputSym mSyms).map fun (q', dIn, mActs) =>
        let rActs : Fin k → CompSym Γ × Dir := fun j => (CompSym.ofRight M.blank (mActs j).1, (mActs j).2)
        match dIn, vKind with
        | .right, .leftEnd => (.run .incCarry q', .stay, vsimActs s0 (none, .right) rActs)
        | .right, .one => (.run .incCarry q', .stay, vsimActs s0 (none, .right) rActs)
        | .left, .one => (.run .decBorrow q', .stay, vsimActs s0 (none, .right) rActs)
        | .left, .rightEnd => (.run .decBorrow q', .stay, vsimActs s0 (none, .right) rActs)
        | _, _ => (.run .start q', .stay, vsimActs s0 s1 rActs)
    | .run .incCarry q' => match b1 with
      | .cell .bit1 => [(.run .incCarry q', .stay, vsimActs s0 (CompSym.ofBit .bit0, .right) sRest)]
      | .cell .bit0 => [(.run .rewHead q', .stay, vsimActs s0 (CompSym.ofBit .bit1, .left) sRest)]
      | .cell .blank => [(.run .rewHead q', .stay, vsimActs s0 (CompSym.ofBit .bit1, .left) sRest)]
      | .leftEnd => [(.reject, .stay, vsimActs s0 s1 sRest)]
    | .run .decBorrow q' => match b1 with
      | .cell .bit0 => [(.run .decBorrow q', .stay, vsimActs s0 (CompSym.ofBit .bit1, .right) sRest)]
      | .cell .bit1 => [(.run .decTrim q', .stay, vsimActs s0 (CompSym.ofBit .bit0, .right) sRest)]
      | _ => [(.reject, .stay, vsimActs s0 s1 sRest)]
    | .run .decTrim q' => match b1 with
      | .cell .blank => [(.run .decErase q', .stay, vsimActs s0 (s1.1, .left) sRest)]
      | .cell _ => [(.run .rewHead q', .stay, vsimActs s0 (s1.1, .left) sRest)]
      | .leftEnd => [(.reject, .stay, vsimActs s0 s1 sRest)]
    | .run .decErase q' => [(.run .rewHead q', .stay, vsimActs s0 (none, .left) sRest)]
    | .run .rewHead q' => match w1 with
      | .leftEnd => [(.run .start q', .stay, vsimActs s0 s1 sRest)]
      | .cell c1 => [(.run .rewHead q', .stay, vsimActs s0 (c1, .left) sRest)]
    | .accept => []
    | .reject => []

/-- `virtualUnarySimTM M` preserves determinism. -/
theorem virtualUnarySimTM_isDet {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    {M : StepMachine Q Γ k} (hDet : M.IsDet) : (virtualUnarySimTM M).IsDet := by
  intro st inSym wSyms
  cases st with
  | initMove | accept | reject => simp [virtualUnarySimTM]
  | copyIn => cases inSym <;> simp [virtualUnarySimTM]
  | rewInit => cases hw : wSyms (Fin.castAdd k 0) <;> simp [virtualUnarySimTM, hw]
  | run ph q =>
    cases ph with
    | start => simp only [virtualUnarySimTM]; split_ifs <;> simp
    | chkZero | incCarry | decBorrow | decTrim =>
      cases hb : (wSyms (Fin.castAdd k 1)).toBit with
      | leftEnd => simp [virtualUnarySimTM, hb]
      | cell b => cases b <;> simp [virtualUnarySimTM, hb]
    | cmpLoop =>
      cases hb0 : (wSyms (Fin.castAdd k 0)).toBit with
      | leftEnd => simp [virtualUnarySimTM, hb0]
      | cell c0 =>
        cases hb1 : (wSyms (Fin.castAdd k 1)).toBit with
        | leftEnd => cases c0 <;> simp [virtualUnarySimTM, hb0, hb1]
        | cell c1 => cases c0 <;> cases c1 <;> simp [virtualUnarySimTM, hb0, hb1]
    | rewCmp vKind => cases hw : wSyms (Fin.castAdd k 0) <;> simp [virtualUnarySimTM, hw]
    | execStep vKind => simp only [virtualUnarySimTM, List.length_map]; exact hDet q vKind.toInputSym _
    | decErase => simp [virtualUnarySimTM]
    | rewHead => cases hw : wSyms (Fin.castAdd k 1) <;> simp [virtualUnarySimTM, hw]

/-- Tape-content equivalence on `WorkTape Γ` modulo trailing blanks. -/
private def TapeEquiv {Γ : Type} (blank : Γ) (t₁ t₂ : WorkTape Γ) : Prop :=
  t₁.head = t₂.head ∧ ∀ i : ℕ, t₁.cells.getD i blank = t₂.cells.getD i blank

private theorem tapeEquiv_read {Γ : Type} {blank : Γ} {t₁ t₂ : WorkTape Γ}
    (h : TapeEquiv blank t₁ t₂) : t₁.read blank = t₂.read blank := by
  unfold WorkTape.read
  rw [h.1]
  split_ifs
  · rfl
  · exact congrArg WorkSym.cell (h.2 _)

private theorem tapeEquiv_update {Γ : Type} {blank : Γ} {t₁ t₂ : WorkTape Γ}
    (h : TapeEquiv blank t₁ t₂) (g : Γ) (d : Dir) :
    TapeEquiv blank (t₁.update blank g d) (t₂.update blank g d) := by
  unfold WorkTape.update
  rw [h.1]
  split_ifs with h0
  · exact ⟨rfl, h.2⟩
  · refine ⟨rfl, fun i => ?_⟩
    rw [writeCell_getD, writeCell_getD]
    split_ifs
    · rfl
    · exact h.2 i

private theorem stayCompTape_spec {Γ : Type} (t : WorkTape (CompSym Γ)) :
    (stayCompTape t).head = t.head ∧
    (∀ i, (stayCompTape t).cells.getD i none = t.cells.getD i none) ∧
    (stayCompTape t).space ≤ t.space := by
  cases t with
  | mk hd cs =>
    cases hd with
    | zero => simp [stayCompTape, WorkTape.update, WorkTape.space, moveWork]
    | succ hd =>
      refine ⟨by simp [stayCompTape, WorkTape.update, moveWork], fun i => ?_, ?_⟩
      · simp only [stayCompTape, WorkTape.update, WorkTape.read, WorkSym.valOr, moveWork,
          Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [writeCell_getD]
        split_ifs with hi
        · subst hi; rfl
        · rfl
      · simp only [stayCompTape, WorkTape.update, WorkTape.read, WorkSym.valOr, WorkTape.space,
          moveWork, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, writeCell_length]
        omega

private theorem stayCompTape_mapToBit_cells {Γ : Type} {t : WorkTape (CompSym Γ)} {v : Word}
    (hc : CellsHoldWord t.mapToBit.cells v) :
    CellsHoldWord (stayCompTape t).mapToBit.cells v := by
  intro i
  have h := (stayCompTape_spec t).2.1 i
  have hmap : ∀ (cs : List (CompSym Γ)), (cs.map CompSym.toBit).getD i .blank =
      CompSym.toBit (cs.getD i none) := by
    intro cs
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases cs[i]? <;> rfl
  rw [WorkTape.mapToBit, hmap, h, ← hmap]
  exact hc i

private theorem stayCompTape_tapeEquiv_right {Γ : Type} (blank : Γ) (t : WorkTape (CompSym Γ)) :
    TapeEquiv blank ((stayCompTape t).mapToRight blank) (t.mapToRight blank) := by
  refine ⟨(stayCompTape_spec t).1, fun i => ?_⟩
  have h := (stayCompTape_spec t).2.1 i
  have hmap : ∀ (cs : List (CompSym Γ)), (cs.map (CompSym.toRight blank)).getD i blank =
      CompSym.toRight blank (cs.getD i none) := by
    intro cs
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases cs[i]? <;> rfl
  rw [WorkTape.mapToRight, WorkTape.mapToRight, hmap, h, ← hmap]

/-- Space monotonicity of `WorkTape.update` when `t₁.head = t₂.head` and `t₁.space ≤ t₂.space`. -/
private theorem workTape_update_space_le {Γ₁ Γ₂ : Type} (b₁ : Γ₁) (b₂ : Γ₂)
    {t₁ : WorkTape Γ₁} {t₂ : WorkTape Γ₂}
    (hh : t₁.head = t₂.head) (hsp : t₁.space ≤ t₂.space) (g₁ : Γ₁) (g₂ : Γ₂) (d : Dir) :
    (t₁.update b₁ g₁ d).space ≤ (t₂.update b₂ g₂ d).space := by
  cases t₁ with
  | mk hd₁ cs₁ =>
    cases t₂ with
    | mk hd₂ cs₂ =>
      simp only at hh
      subst hh
      cases hd₁ with
      | zero =>
        simp only [WorkTape.update, WorkTape.space, ↓reduceIte] at hsp ⊢
        omega
      | succ hd =>
        simp only [WorkTape.update, WorkTape.space, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, writeCell_length] at hsp ⊢
        omega

/-- Configuration constructor helper for `virtualUnarySimTM`. -/
private def vsimCfg {Q Γ : Type} {k : ℕ} (st : VSimState Q) (inH : ℕ)
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ)) :
    Cfg (VSimState Q) (CompSym Γ) (2 + k) :=
  ⟨st, inH, vsimTapes t0 t1 rest⟩

/-- Single-step helper for deterministic transitions of `virtualUnarySimTM M`. -/
private theorem vsimCfg_next_eq {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (st st' : VSimState Q) (inH : ℕ)
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ))
    (hnh : ¬ (virtualUnarySimTM M).isHalting st) (dIn : Dir)
    (a0 a1 : CompSym Γ × Dir) (aRest : Fin k → CompSym Γ × Dir)
    (hstep : (virtualUnarySimTM M).delta st (inputSymAt w inH)
        (fun i => (vsimTapes t0 t1 rest i).read none) =
      [(st', dIn, vsimActs a0 a1 aRest)]) :
    (virtualUnarySimTM M).nextCfgs w (vsimCfg st inH t0 t1 rest) =
      [vsimCfg st' (moveInput w.length inH dIn)
        (t0.update none a0.1 a0.2) (t1.update none a1.1 a1.2)
        (fun j => (rest j).update none (aRest j).1 (aRest j).2)] := by
  unfold StepMachine.nextCfgs
  have hnh' : ¬ ((vsimCfg st inH t0 t1 rest).state = (virtualUnarySimTM M).accept ∨
      (vsimCfg st inH t0 t1 rest).state = (virtualUnarySimTM M).reject) := hnh
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnh')]
  simp only [vsimCfg, virtualUnarySimTM] at hstep ⊢
  rw [hstep]
  simp only [List.map_cons, List.map_nil, StepMachine.applyTr]
  congr 2
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro i2
    simp only [vsimTapes, vsimActs, Fin.addCases_left]
    by_cases h0 : i2 = 0 <;> simp [h0]
  · intro j
    simp only [vsimTapes, vsimActs, Fin.addCases_right]

/-- Space decomposition for `vsimCfg`. -/
private theorem vsimCfg_spaceUsed {Q Γ : Type} {k : ℕ} (st : VSimState Q) (inH : ℕ)
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ)) :
    (vsimCfg st inH t0 t1 rest).spaceUsed =
      t0.space + t1.space + ∑ j : Fin k, (rest j).space := by
  unfold Cfg.spaceUsed vsimCfg vsimTapes
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.isValue, ↓reduceIte, fin2_one_ne_zero]

/-- Invariant tying a simulated `M`-configuration `cM` to a `virtualUnarySimTM M` configuration
at phase `.run .start cM.state`. -/
private structure VSimInv {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (cM : Cfg Q Γ k)
    (cV : Cfg (VSimState Q) (CompSym Γ) (2 + k)) : Prop where
  st : cV.state = .run .start cM.state
  inLe : cM.inHead ≤ binToNat w + 1
  t0Head : (cV.tapes (Fin.castAdd k 0)).head = 0
  t0Cells : CellsHoldWord (cV.tapes (Fin.castAdd k 0)).mapToBit.cells (natToBits (binToNat w + 1))
  t0Space : (cV.tapes (Fin.castAdd k 0)).space ≤ w.length + 2
  t1Head : (cV.tapes (Fin.castAdd k 1)).head = 0
  t1Cells : CellsHoldWord (cV.tapes (Fin.castAdd k 1)).mapToBit.cells (natToBits cM.inHead)
  t1Space : (cV.tapes (Fin.castAdd k 1)).space ≤ w.length + 2
  restEq : ∀ j : Fin k, TapeEquiv M.blank ((cV.tapes (Fin.natAdd 2 j)).mapToRight M.blank) (cM.tapes j)
  restSp : ∀ j : Fin k, (cV.tapes (Fin.natAdd 2 j)).space ≤ (cM.tapes j).space

/-- Rewinding helper for deterministic single-tape loops inside `virtualUnarySimTM` (keeps all
`rest` tapes invariant via `stayCompTape`). -/
private theorem vsim_stayRest_preserves {Q Γ : Type} {k : ℕ} (M : StepMachine Q Γ k)
    {rest : Fin k → WorkTape (CompSym Γ)} {mTapes : Fin k → WorkTape Γ}
    (hEq : ∀ j, TapeEquiv M.blank ((rest j).mapToRight M.blank) (mTapes j))
    (hSp : ∀ j, (rest j).space ≤ (mTapes j).space) :
    (∀ j, TapeEquiv M.blank ((stayCompTape (rest j)).mapToRight M.blank) (mTapes j)) ∧
    (∀ j, (stayCompTape (rest j)).space ≤ (mTapes j).space) := by
  refine ⟨fun j => ?_, fun j => le_trans (stayCompTape_spec (rest j)).2.2 (hSp j)⟩
  have h1 := stayCompTape_tapeEquiv_right M.blank (rest j)
  exact ⟨h1.1.trans (hEq j).1, fun i => (h1.2 i).trans ((hEq j).2 i)⟩

/-- Deterministic path helper (does NOT require `M` to be deterministic — works along any
deterministic segment where every step has singleton `nextCfgs`!). -/
private structure DetSeg {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (c d : Cfg Q Γ k) (t s : ℕ) : Prop where
  reach : M.Reach w t c d
  det : ∀ n ≤ t, ∀ e, M.Reach w n c e →
    e.spaceUsed ≤ s ∧ (n = t → e = d) ∧ (n < t → ∃ e', M.nextCfgs w e = [e'])

private theorem DetSeg.refl {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (c : Cfg Q Γ k) :
    DetSeg M w c c 0 c.spaceUsed where
  reach := .refl c
  det n hn e hr := by
    have hn0 : n = 0 := by omega
    subst hn0
    cases hr
    exact ⟨le_refl _, fun _ => rfl, fun h => by omega⟩

private theorem DetSeg.weakenSpace {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    {M : StepMachine Q Γ k} {w : Word} {c d : Cfg Q Γ k} {t s₁ s₂ : ℕ}
    (h : DetSeg M w c d t s₁) (hle : s₁ ≤ s₂) : DetSeg M w c d t s₂ where
  reach := h.reach
  det n hn e hr :=
    let ⟨hsp, heq, hnx⟩ := h.det n hn e hr
    ⟨le_trans hsp hle, heq, hnx⟩

private theorem DetSeg.step {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    {M : StepMachine Q Γ k} {w : Word} {c b d : Cfg Q Γ k} {t s : ℕ}
    (hstep : M.nextCfgs w c = [b]) (hrest : DetSeg M w b d t s) :
    DetSeg M w c d (t + 1) (max c.spaceUsed s) where
  reach := .step (by rw [hstep]; exact List.mem_singleton_self _) hrest.reach
  det n hn e hr := by
    cases hr with
    | refl =>
      exact ⟨le_max_left _ _, fun h => by omega, fun _ => ⟨b, hstep⟩⟩
    | @step n' _ b' _ hs hr' =>
      rw [hstep, List.mem_singleton] at hs
      subst hs
      obtain ⟨hsp, heq, hnx⟩ := hrest.det n' (by omega) e hr'
      exact ⟨le_trans hsp (le_max_right _ _), fun h => heq (by omega), fun h => hnx (by omega)⟩

/-- Tail of a non-empty deterministic segment after its unique first step. -/
private theorem DetSeg.tail {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    {M : StepMachine Q Γ k} {w : Word} {c b d : Cfg Q Γ k} {t s : ℕ}
    (h : DetSeg M w c d (t + 1) s) (hb : M.nextCfgs w c = [b]) :
    DetSeg M w b d t s where
  reach := by
    cases h.reach with
    | @step _ _ b₁ _ hs₁ hr₁ => rw [hb, List.mem_singleton] at hs₁; subst b₁; exact hr₁
  det j hj e' hre' :=
    let h1 := h.det (j + 1) (by omega) e' (.step (by rw [hb]; exact List.mem_singleton_self _) hre')
    ⟨h1.1, fun h' => h1.2.1 (by omega), fun h' => h1.2.2 (by omega)⟩

private theorem DetSeg.trans {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    {M : StepMachine Q Γ k} {w : Word} {c b d : Cfg Q Γ k} {t₁ t₂ s₁ s₂ : ℕ}
    (h₁ : DetSeg M w c b t₁ s₁) (h₂ : DetSeg M w b d t₂ s₂) :
    DetSeg M w c d (t₁ + t₂) (max s₁ s₂) where
  reach := M.reach_trans w h₁.reach h₂.reach
  det n hn e hr := by
    by_cases hle : n ≤ t₁
    · obtain ⟨hsp, heq, hnx⟩ := h₁.det n hle e hr
      refine ⟨le_trans hsp (le_max_left _ _), fun hnt => ?_, fun hnt => ?_⟩
      · have ht₂ : t₂ = 0 := by omega
        subst ht₂
        exact (heq (by omega)).trans ((h₂.det 0 (le_refl 0) b (.refl b)).2.1 rfl)
      · by_cases hlt : n < t₁
        · exact hnx hlt
        · rw [heq (by omega)]
          exact (h₂.det 0 (Nat.zero_le _) b (.refl b)).2.2 (by omega)
    · have hsplit : ∀ (m : ℕ) {a x : Cfg Q Γ k},
          DetSeg M w a b m s₁ → ∀ {r : ℕ}, m ≤ r → M.Reach w r a x → M.Reach w (r - m) b x := by
        intro m; induction m with
        | zero =>
          intro a x hseg r _ hrx
          have hab : a = b := (hseg.det 0 (le_refl 0) a (.refl a)).2.1 rfl
          subst hab; simpa using hrx
        | succ m ih =>
          intro a x hseg r hmr hrx
          cases hrx with
          | refl => omega
          | @step r' _ a' _ hs hrx' =>
            obtain ⟨a₁, ha₁⟩ := (hseg.det 0 (Nat.zero_le _) a (.refl a)).2.2 (Nat.succ_pos m)
            rw [ha₁, List.mem_singleton] at hs; subst a'
            have hsub := ih (hseg.tail ha₁) (by omega) hrx'
            rwa [show r' + 1 - (m + 1) = r' - m by omega]
      obtain ⟨hsp, heq, hnx⟩ := h₂.det (n - t₁) (by omega) e (hsplit t₁ h₁ (by omega) hr)
      exact ⟨le_trans hsp (le_max_right _ _), fun h => heq (by omega), fun h => hnx (by omega)⟩

/-- Along a `DetSeg c d t s`, halting from `d` in `u` steps lifts to halting from `c` in `t + u` steps. -/
private theorem DetSeg.liftHaltsIn {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    {M : StepMachine Q Γ k} {w : Word} {c d : Cfg Q Γ k} {t s u : ℕ}
    (h : DetSeg M w c d t s) (hH : M.HaltsIn w u d) : M.HaltsIn w (t + u) c := by
  induction t generalizing c with
  | zero =>
    have hcd : c = d := (h.det 0 (le_refl 0) c (.refl c)).2.1 rfl
    subst hcd; simpa using hH
  | succ t ih =>
    obtain ⟨b, hb⟩ := (h.det 0 (Nat.zero_le _) c (.refl c)).2.2 (Nat.succ_pos t)
    rw [show t + 1 + u = (t + u) + 1 by omega]
    apply StepMachine.HaltsIn.step
    intro b' hb'; rw [hb, List.mem_singleton] at hb'; subst b'
    exact ih (h.tail hb)

/-- Any reachability `M.Reach w n c e` from the start of a `DetSeg c d t s` either ends inside
the segment (`n ≤ t`, `e.spaceUsed ≤ s`) or passes through `d` (`n ≥ t`, `M.Reach w (n - t) d e`). -/
private theorem DetSeg.splitReach {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    {M : StepMachine Q Γ k} {w : Word} {c d e : Cfg Q Γ k} {t s n : ℕ}
    (h : DetSeg M w c d t s) (hr : M.Reach w n c e) :
    (n ≤ t ∧ e.spaceUsed ≤ s ∧ (n < t → ∃ e', M.nextCfgs w e = [e'])) ∨
    (t ≤ n ∧ M.Reach w (n - t) d e) := by
  induction t generalizing c n with
  | zero =>
    have hcd : c = d := (h.det 0 (le_refl 0) c (.refl c)).2.1 rfl
    subst hcd; exact Or.inr ⟨Nat.zero_le n, by simpa using hr⟩
  | succ t ih =>
    cases hr with
    | refl =>
      obtain ⟨hsp, _, hnx⟩ := h.det 0 (Nat.zero_le _) e (.refl e)
      exact Or.inl ⟨Nat.zero_le _, hsp, fun _ => hnx (Nat.succ_pos t)⟩
    | @step n' _ b' _ hs hr' =>
      obtain ⟨b, hb⟩ := (h.det 0 (Nat.zero_le _) c (.refl c)).2.2 (Nat.succ_pos t)
      rw [hb, List.mem_singleton] at hs; subst b'
      rcases ih (h.tail hb) hr' with ⟨hle, hsp, hnx⟩ | ⟨hle, hr₂⟩
      · exact Or.inl ⟨by omega, hsp, fun hlt => hnx (by omega)⟩
      · exact Or.inr ⟨by omega, by rwa [show n' + 1 - (t + 1) = n' - t by omega]⟩

/-- Helper: `vsimTapes` at `Fin.castAdd k 0` and `Fin.castAdd k 1` and `Fin.natAdd 2 j`. -/
@[simp] private theorem vsimTapes_0 {Γ : Type} {k : ℕ}
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ)) :
    vsimTapes t0 t1 rest (Fin.castAdd k 0) = t0 := by
  simp [vsimTapes]

@[simp] private theorem vsimTapes_1 {Γ : Type} {k : ℕ}
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ)) :
    vsimTapes t0 t1 rest (Fin.castAdd k 1) = t1 := by
  simp [vsimTapes]

@[simp] private theorem vsimTapes_rest {Γ : Type} {k : ℕ}
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ)) (j : Fin k) :
    vsimTapes t0 t1 rest (Fin.natAdd 2 j) = rest j := by
  simp [vsimTapes]

/-- Helper: `CellsHoldWord` preserved when updating a `CompSym` tape with its current symbol. -/
private theorem update_valOr_preserves_bit {Γ : Type} {t : WorkTape (CompSym Γ)} {v : Word}
    (hc : CellsHoldWord t.mapToBit.cells v) (d : Dir) :
    CellsHoldWord (t.update none (WorkSym.valOr none (t.read none)) d).mapToBit.cells v ∧
    (t.update none (WorkSym.valOr none (t.read none)) d).head = moveWork t.head d ∧
    (t.update none (WorkSym.valOr none (t.read none)) d).cells.length ≤ max t.cells.length t.head := by
  cases t with
  | mk hd cs =>
    cases hd with
    | zero =>
      exact ⟨by simpa [WorkTape.update, WorkTape.mapToBit] using hc,
        by simp [WorkTape.update], by simp [WorkTape.update]⟩
    | succ hd =>
      have hcell : (WorkTape.mk (hd + 1) cs).update none
          (WorkSym.valOr none ((WorkTape.mk (hd + 1) cs).read none)) d =
          ⟨moveWork (hd + 1) d, writeCell none cs hd (cs.getD hd none)⟩ := by
        simp [WorkTape.update, WorkTape.read, WorkSym.valOr]
      rw [hcell]
      refine ⟨fun i => ?_, rfl, by rw [writeCell_length]⟩
      have hmap : ∀ (l : List (CompSym Γ)), (l.map CompSym.toBit).getD i .blank =
          CompSym.toBit (l.getD i none) := by
        intro l; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
      rw [WorkTape.mapToBit, hmap, writeCell_getD]
      by_cases hi : i = hd
      · subst hi; simp only [↓reduceIte]; rw [← hmap]; exact hc i
      · simp only [hi, ↓reduceIte]; rw [← hmap]; exact hc i

/-- Space bound helper for updating a `CompSym` tape with its current symbol. -/
private theorem update_valOr_space_le {Γ : Type} {t : WorkTape (CompSym Γ)} {B : ℕ}
    (hsp : t.space ≤ B) {d : Dir} (hmv : moveWork t.head d ≤ B) :
    (t.update none (WorkSym.valOr none (t.read none)) d).space ≤ B := by
  cases t with
  | mk hd cs =>
    cases hd with
    | zero =>
      simp only [WorkTape.update, WorkTape.space, ↓reduceIte] at hsp hmv ⊢
      omega
    | succ hd =>
      simp only [WorkTape.update, WorkTape.read, WorkSym.valOr, WorkTape.space, Nat.succ_ne_zero,
        ↓reduceIte, Nat.add_sub_cancel, writeCell_length] at hsp hmv ⊢
      omega

/-- Helper: `vsimCfg` space bound from uniform bound `B` on `t0`, `t1` and `cM` bound on `rest`. -/
private theorem vsimCfg_space_le {Q Γ : Type} {k : ℕ} {st : VSimState Q} {inH B : ℕ}
    {t0 t1 : WorkTape (CompSym Γ)} {rest : Fin k → WorkTape (CompSym Γ)}
    {cM : Cfg Q Γ k}
    (h0 : t0.space ≤ B) (h1 : t1.space ≤ B) (hR : ∀ j, (rest j).space ≤ (cM.tapes j).space) :
    (vsimCfg st inH t0 t1 rest).spaceUsed ≤ 2 * B + cM.spaceUsed := by
  rw [vsimCfg_spaceUsed]
  unfold Cfg.spaceUsed
  have hsum : (∑ j : Fin k, (rest j).space) ≤ ∑ j : Fin k, (cM.tapes j).space :=
    Finset.sum_le_sum fun j _ => hR j
  omega

/-- Initialization phase of `virtualUnarySimTM M`: from `(virtualUnarySimTM M).init` on input `w`,
deterministically reaches a configuration satisfying `VSimInv M w M.init` in `2 * w.length + 3`
steps using at most `2 * (w.length + 2)` work-tape cells. -/
private theorem vsim_init {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) :
    ∃ cV₀, VSimInv M w M.init cV₀ ∧
      DetSeg (virtualUnarySimTM M) w (virtualUnarySimTM M).init cV₀
        (2 * w.length + 3) (2 * (w.length + 2)) := by
  set B := w.length + 2
  set empRest : Fin k → WorkTape (CompSym Γ) := fun _ => WorkTape.empty
  have hempEq : ∀ j : Fin k, TapeEquiv M.blank ((empRest j).mapToRight M.blank) (M.init.tapes j) :=
    fun j => ⟨rfl, fun i => by simp [empRest, StepMachine.init, WorkTape.empty, WorkTape.mapToRight]⟩
  have hempSp : ∀ j : Fin k, (empRest j).space ≤ (M.init.tapes j).space :=
    fun j => by simp [empRest, StepMachine.init, WorkTape.empty, WorkTape.space]
  have hsp_e : ∀ (st : VSimState Q) (inH h : ℕ) (cs0 : List (CompSym Γ)), h ≤ B → cs0.length ≤ B →
      (vsimCfg st inH ⟨h, cs0⟩ WorkTape.empty empRest).spaceUsed ≤ 2 * B := fun st inH h cs0 hh hl => by
    rw [vsimCfg_spaceUsed]; simp [WorkTape.space, WorkTape.empty, empRest]; omega
  have hinit : (virtualUnarySimTM M).nextCfgs w (virtualUnarySimTM M).init =
      [vsimCfg .copyIn 1 ⟨1, []⟩ WorkTape.empty empRest] := by
    have h0 := vsimCfg_next_eq M w .initMove .copyIn 0 WorkTape.empty WorkTape.empty empRest
      (by simp [StepMachine.isHalting, virtualUnarySimTM]) .right (none, .right)
      (stayCompAct (WorkTape.empty.read none)) (fun j => stayCompAct ((empRest j).read none))
      (by simp [virtualUnarySimTM, vsimTapes, stayCompAct])
    have hcfg_eq : (virtualUnarySimTM M).init = vsimCfg .initMove 0 WorkTape.empty WorkTape.empty empRest := by
      simp only [StepMachine.init, virtualUnarySimTM, vsimCfg]; congr 1; funext i
      refine Fin.addCases (fun i2 => by simp only [vsimTapes, Fin.addCases_left]; split_ifs <;> rfl)
        (fun j => by simp only [vsimTapes, Fin.addCases_right]; rfl) i
    rw [hcfg_eq]; simpa [moveInput, WorkTape.update, WorkTape.empty, moveWork, stayCompAct, empRest] using h0
  have hcopy : ∀ (rem idx : ℕ) (cs0 : List (CompSym Γ)), idx + rem = w.length →
      CellsHoldWord (WorkTape.mk (idx + 1) cs0).mapToBit.cells (w.take idx) → cs0.length ≤ B →
      ∃ cs0', CellsHoldWord (WorkTape.mk w.length cs0').mapToBit.cells (w ++ [true]) ∧ cs0'.length ≤ B ∧
        DetSeg (virtualUnarySimTM M) w (vsimCfg .copyIn (idx + 1) ⟨idx + 1, cs0⟩ WorkTape.empty empRest)
          (vsimCfg .rewInit (w.length + 1) ⟨w.length, cs0'⟩ WorkTape.empty empRest) (rem + 1) (2 * B) := by
    intro rem; induction rem with
    | zero =>
      intro idx cs0 hir hc0 hlen0
      have hidx : idx = w.length := by omega
      subst hidx
      have hc0' : CellsHoldWord (WorkTape.mk (w.length + 1) cs0).mapToBit.cells w := by simpa using hc0
      set cs0' := writeCell none cs0 w.length (CompSym.ofBit .bit1)
      have hcs0' : CellsHoldWord (WorkTape.mk w.length cs0').mapToBit.cells (w ++ [true]) := by
        have hu := WorkTape.mapToBit_update (⟨w.length + 1, cs0⟩ : WorkTape (CompSym Γ)) .bit1 .left
        have h1 : ((WorkTape.mk (w.length + 1) cs0).update none (CompSym.ofBit .bit1) .left).mapToBit.cells =
            (WorkTape.mk w.length cs0').mapToBit.cells := by simp [WorkTape.update, moveWork, cs0', WorkTape.mapToBit]
        rw [← h1, hu]
        simpa [WorkTape.update, WorkTape.mapToBit, BitSym.ofBool] using
          cellsHoldWord_writeCell_append hc0' true
      have hlen0' : cs0'.length ≤ B := writeCell_length_le none cs0 w.length B _ hlen0 (by omega)
      have hstep : (virtualUnarySimTM M).nextCfgs w
          (vsimCfg .copyIn (w.length + 1) ⟨w.length + 1, cs0⟩ WorkTape.empty empRest) =
          [vsimCfg .rewInit (w.length + 1) ⟨w.length, cs0'⟩ WorkTape.empty empRest] := by
        have h0 := vsimCfg_next_eq M w .copyIn .rewInit (w.length + 1) ⟨w.length + 1, cs0⟩ WorkTape.empty empRest
          (by simp [StepMachine.isHalting, virtualUnarySimTM]) .stay (CompSym.ofBit .bit1, .left)
          (stayCompAct (WorkTape.empty.read none)) (fun j => stayCompAct ((empRest j).read none))
          (by have hin : inputSymAt w (w.length + 1) = .rightEnd := by simp [inputSymAt]
              simp [virtualUnarySimTM, hin, stayCompAct])
        simpa [moveInput, WorkTape.update, WorkTape.empty, moveWork, stayCompAct, empRest, cs0'] using h0
      exact ⟨cs0', hcs0', hlen0', ((DetSeg.refl _ _ _).step hstep).weakenSpace
        (max_le (hsp_e _ _ _ _ (by omega) hlen0) (hsp_e _ _ _ _ (by omega) hlen0'))⟩
    | succ rem ih =>
      intro idx cs0 hir hc0 hlen0
      have hlt : idx < w.length := by omega
      set b := w[idx]; set cs0' := writeCell none cs0 idx (CompSym.ofBit (BitSym.ofBool b))
      have hcs0' : CellsHoldWord (WorkTape.mk (idx + 2) cs0').mapToBit.cells (w.take (idx + 1)) := by
        rw [List.take_succ_eq_append_getElem hlt]
        have hu := WorkTape.mapToBit_update (⟨idx + 1, cs0⟩ : WorkTape (CompSym Γ)) (BitSym.ofBool b) .right
        have h1 : ((WorkTape.mk (idx + 1) cs0).update none (CompSym.ofBit (BitSym.ofBool b)) .right).mapToBit.cells =
            (WorkTape.mk (idx + 2) cs0').mapToBit.cells := by simp [WorkTape.update, moveWork, cs0', WorkTape.mapToBit]
        rw [← h1, hu]; have h2 := cellsHoldWord_writeCell_append hc0 b; rwa [List.length_take_of_le (by omega)] at h2
      obtain ⟨cs0'', hcs0'', hlen0'', hrest⟩ :=
        ih (idx + 1) cs0' (by omega) hcs0' (writeCell_length_le none cs0 idx B _ hlen0 (by omega))
      have hstep : (virtualUnarySimTM M).nextCfgs w (vsimCfg .copyIn (idx + 1) ⟨idx + 1, cs0⟩ WorkTape.empty empRest) =
          [vsimCfg .copyIn (idx + 2) ⟨idx + 2, cs0'⟩ WorkTape.empty empRest] := by
        have h0 := vsimCfg_next_eq M w .copyIn .copyIn (idx + 1) ⟨idx + 1, cs0⟩ WorkTape.empty empRest
          (by simp [StepMachine.isHalting, virtualUnarySimTM]) .right (CompSym.ofBit (BitSym.ofBool b), .right)
          (stayCompAct (WorkTape.empty.read none)) (fun j => stayCompAct ((empRest j).read none))
          (by have hin : inputSymAt w (idx + 1) = .sym b := by simp [inputSymAt, hlt, b]
              simp [virtualUnarySimTM, hin, stayCompAct])
        simpa [moveInput, show min (w.length + 1) (idx + 1 + 1) = idx + 2 by omega,
          WorkTape.update, WorkTape.empty, moveWork, stayCompAct, empRest, cs0'] using h0
      exact ⟨cs0'', hcs0'', hlen0'',
        (hrest.step hstep).weakenSpace (max_le (hsp_e _ _ _ _ (by omega) hlen0) (le_refl _))⟩
  have hrew : ∀ (h : ℕ) (cs0 : List (CompSym Γ)), h ≤ B →
      CellsHoldWord (WorkTape.mk h cs0).mapToBit.cells (w ++ [true]) → cs0.length ≤ B →
      ∃ cs0', CellsHoldWord (WorkTape.mk 0 cs0').mapToBit.cells (w ++ [true]) ∧ cs0'.length ≤ B ∧
        DetSeg (virtualUnarySimTM M) w (vsimCfg .rewInit (w.length + 1) ⟨h, cs0⟩ WorkTape.empty empRest)
          (vsimCfg (.run .start M.start) (w.length + 1) ⟨0, cs0'⟩ WorkTape.empty empRest) (h + 1) (2 * B) := by
    intro h; induction h with
    | zero =>
      intro cs0 _ hc0 hlen0
      have hstep : (virtualUnarySimTM M).nextCfgs w (vsimCfg .rewInit (w.length + 1) ⟨0, cs0⟩ WorkTape.empty empRest) =
          [vsimCfg (.run .start M.start) (w.length + 1) ⟨0, cs0⟩ WorkTape.empty empRest] := by
        have h0 := vsimCfg_next_eq M w .rewInit (.run .start M.start) (w.length + 1) ⟨0, cs0⟩ WorkTape.empty empRest
          (by simp [StepMachine.isHalting, virtualUnarySimTM]) .stay (stayCompAct ((WorkTape.mk 0 cs0).read none))
          (stayCompAct (WorkTape.empty.read none)) (fun j => stayCompAct ((empRest j).read none))
          (by simp [virtualUnarySimTM, WorkTape.read, stayCompAct])
        simpa [moveInput, WorkTape.update, WorkTape.empty, moveWork, stayCompAct, empRest] using h0
      exact ⟨cs0, hc0, hlen0, ((DetSeg.refl _ _ _).step hstep).weakenSpace
        (max_le (hsp_e _ _ _ _ (by omega) hlen0) (hsp_e _ _ _ _ (by omega) hlen0))⟩
    | succ h ih =>
      intro cs0 hh hc0 hlen0
      set c := cs0.getD h none; set cs0' := writeCell none cs0 h c
      have hcs0' : CellsHoldWord (WorkTape.mk h cs0').mapToBit.cells (w ++ [true]) := by
        simpa [WorkTape.update, WorkTape.read, WorkSym.valOr, moveWork, c, cs0'] using
          (update_valOr_preserves_bit hc0 .left).1
      obtain ⟨cs0'', hcs0'', hlen0'', hrest⟩ :=
        ih cs0' (by omega) hcs0' (writeCell_length_le none cs0 h B c hlen0 (by omega))
      have hstep : (virtualUnarySimTM M).nextCfgs w
          (vsimCfg .rewInit (w.length + 1) ⟨h + 1, cs0⟩ WorkTape.empty empRest) =
          [vsimCfg .rewInit (w.length + 1) ⟨h, cs0'⟩ WorkTape.empty empRest] := by
        have h0 := vsimCfg_next_eq M w .rewInit .rewInit (w.length + 1) ⟨h + 1, cs0⟩ WorkTape.empty empRest
          (by simp [StepMachine.isHalting, virtualUnarySimTM]) .stay (c, .left)
          (stayCompAct (WorkTape.empty.read none)) (fun j => stayCompAct ((empRest j).read none))
          (by simp [virtualUnarySimTM, WorkTape.read, stayCompAct, c])
        simpa [moveInput, WorkTape.update, WorkTape.empty, moveWork, stayCompAct, empRest, cs0'] using h0
      exact ⟨cs0'', hcs0'', hlen0'', (hrest.step hstep).weakenSpace (max_le (hsp_e _ _ _ _ hh hlen0) (le_refl _))⟩
  obtain ⟨cs0_1, hcs0_1, hlen0_1, hrun_copy⟩ :=
    hcopy w.length 0 [] (by omega) (by intro i; simp [WorkTape.mapToBit]) (by simp)
  obtain ⟨cs0_2, hcs0_2, hlen0_2, hrun_rew⟩ := hrew w.length cs0_1 (by omega) hcs0_1 hlen0_1
  have hcomb := ((hrun_copy.trans hrun_rew).step hinit).weakenSpace
    (max_le (by rw [StepMachine.init_spaceUsed]; omega) (max_le (le_refl _) (le_refl _)))
  refine ⟨vsimCfg (.run .start M.start) (w.length + 1) ⟨0, cs0_2⟩ WorkTape.empty empRest, ?_, ?_⟩
  · refine ⟨rfl, Nat.zero_le _, by simp [vsimCfg], ?_, ?_, by simp [vsimCfg, WorkTape.empty], ?_, ?_, ?_, ?_⟩
    · simp only [vsimCfg, vsimTapes_0]
      rwa [natToBits_succ_eq_natToBin_append_true, natToBin_binToNat]
    · simp only [vsimCfg, vsimTapes_0, WorkTape.space]; omega
    · simp only [vsimCfg, vsimTapes_1, WorkTape.empty, WorkTape.mapToBit, StepMachine.init]
      have hnb0 : natToBits 0 = [] := by unfold natToBits; simp
      rw [hnb0]
      intro i; simp
    · simp only [vsimCfg, vsimTapes_1, WorkTape.empty, WorkTape.space, List.length_nil]; omega
    · intro j; simp only [vsimCfg, vsimTapes_rest]; exact hempEq j
    · intro j; simp only [vsimCfg, vsimTapes_rest]; exact hempSp j
  · rwa [show (w.length + 1) + (w.length + 1) + 1 = 2 * w.length + 3 by omega] at hcomb

/-- Helper: unpacks any `cV` satisfying `VSimInv M w cM cV` as a `vsimCfg`. -/
private theorem vsimCfg_of_inv {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    {M : StepMachine Q Γ k} {w : Word} {cM : Cfg Q Γ k}
    {cV : Cfg (VSimState Q) (CompSym Γ) (2 + k)} (hInv : VSimInv M w cM cV) :
    cV = vsimCfg (.run .start cM.state) cV.inHead
      (cV.tapes (Fin.castAdd k 0)) (cV.tapes (Fin.castAdd k 1))
      (fun j => cV.tapes (Fin.natAdd 2 j)) := by
  cases cV with
  | mk st inH tapes =>
    have hst : st = .run .start cM.state := hInv.st
    subst hst
    simp only [vsimCfg, Cfg.mk.injEq, true_and]
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro i2
      simp only [vsimTapes, Fin.addCases_left]
      rcases i2 with ⟨_ | _ | _, hi⟩
      · rfl
      · simp
      · omega
    · intro j; simp [vsimTapes]

/-- Halting step of `virtualUnarySimTM M`: when `VSimInv M w cM cV` and `cM.state = M.accept`
(resp. `M.reject`), `cV` deterministically transitions in `1` step to `.accept` (resp. `.reject`)
within space `2 * (w.length + 2) + cM.spaceUsed`. -/
private theorem vsim_halt_step {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) {cM : Cfg Q Γ k}
    {cV : Cfg (VSimState Q) (CompSym Γ) (2 + k)} (hInv : VSimInv M w cM cV) :
    (cM.state = M.accept → ∃ d, (virtualUnarySimTM M).nextCfgs w cV = [d] ∧
      d.state = .accept ∧ d.spaceUsed ≤ 2 * (w.length + 2) + cM.spaceUsed) ∧
    (cM.state = M.reject → ∃ d, (virtualUnarySimTM M).nextCfgs w cV = [d] ∧
      d.state = .reject ∧ d.spaceUsed ≤ 2 * (w.length + 2) + cM.spaceUsed) := by
  set t0 := cV.tapes (Fin.castAdd k 0)
  set t1 := cV.tapes (Fin.castAdd k 1)
  set rest : Fin k → WorkTape (CompSym Γ) := fun j => cV.tapes (Fin.natAdd 2 j)
  have hcV_eq : cV = vsimCfg (.run .start cM.state) cV.inHead t0 t1 rest := vsimCfg_of_inv hInv
  have hsp_le : (vsimCfg .accept cV.inHead (stayCompTape t0) (stayCompTape t1)
      (fun j => stayCompTape (rest j))).spaceUsed ≤ 2 * (w.length + 2) + cM.spaceUsed :=
    vsimCfg_space_le (st := .accept) (inH := cV.inHead)
      (le_trans (stayCompTape_spec t0).2.2 hInv.t0Space)
      (le_trans (stayCompTape_spec t1).2.2 hInv.t1Space)
      (fun j => le_trans (stayCompTape_spec (rest j)).2.2 (hInv.restSp j))
  constructor
  · intro hacc
    rw [hcV_eq]
    have hstep := vsimCfg_next_eq M w (.run .start cM.state) .accept cV.inHead t0 t1 rest
      (by simp [StepMachine.isHalting, virtualUnarySimTM]) .stay
      (stayCompAct (t0.read none)) (stayCompAct (t1.read none))
      (fun j => stayCompAct ((rest j).read none))
      (by simp [virtualUnarySimTM, hacc, stayCompAct])
    refine ⟨_, by simpa [moveInput, stayCompTape, stayCompAct] using hstep, rfl, ?_⟩
    simpa [vsimCfg_spaceUsed, stayCompTape] using hsp_le
  · intro hrej
    rw [hcV_eq]
    have hstep := vsimCfg_next_eq M w (.run .start cM.state) .reject cV.inHead t0 t1 rest
      (by simp [StepMachine.isHalting, virtualUnarySimTM]) .stay
      (stayCompAct (t0.read none)) (stayCompAct (t1.read none))
      (fun j => stayCompAct ((rest j).read none))
      (by simp [virtualUnarySimTM, hrej, M.accept_ne_reject.symm, stayCompAct])
    refine ⟨_, by simpa [moveInput, stayCompTape, stayCompAct] using hstep, rfl, ?_⟩
    simpa [vsimCfg_spaceUsed, stayCompTape] using hsp_le

/-- Helper: single lockstep step of `virtualUnarySimTM M` keeping `inH` and `rest` unchanged while
moving both `t0` and `t1` with `valOr` in directions `d0, d1`. -/
private theorem vsim_lr_step {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) {cM : Cfg Q Γ k} {st1 st2 : VSimState Q} {inH steps : ℕ}
    {u0 u1 : WorkTape (CompSym Γ)} {rs : Fin k → WorkTape (CompSym Γ)} {cEnd : Cfg (VSimState Q) (CompSym Γ) (2 + k)}
    (d0 d1 : Dir) (hnh : ¬ (virtualUnarySimTM M).isHalting st1)
    (hdel : (virtualUnarySimTM M).delta st1 (inputSymAt w inH)
        (fun i => (vsimTapes u0 u1 rs i).read none) =
      [(st2, .stay, vsimActs (WorkSym.valOr none (u0.read none), d0)
        (WorkSym.valOr none (u1.read none), d1) (fun j => stayCompAct ((rs j).read none)))])
    (hs0 : u0.space ≤ w.length + 2) (hs1 : u1.space ≤ w.length + 2)
    (hSp : ∀ j, (rs j).space ≤ (cM.tapes j).space)
    (hrest : DetSeg (virtualUnarySimTM M) w
      (vsimCfg st2 inH (u0.update none (WorkSym.valOr none (u0.read none)) d0)
        (u1.update none (WorkSym.valOr none (u1.read none)) d1) (fun j => stayCompTape (rs j)))
      cEnd steps (2 * (w.length + 2) + cM.spaceUsed)) :
    DetSeg (virtualUnarySimTM M) w (vsimCfg st1 inH u0 u1 rs) cEnd (steps + 1)
      (2 * (w.length + 2) + cM.spaceUsed) := by
  have h0 := vsimCfg_next_eq M w st1 st2 inH u0 u1 rs hnh .stay
    (WorkSym.valOr none (u0.read none), d0) (WorkSym.valOr none (u1.read none), d1)
    (fun j => stayCompAct ((rs j).read none)) hdel
  have hstep : (virtualUnarySimTM M).nextCfgs w (vsimCfg st1 inH u0 u1 rs) =
      [vsimCfg st2 inH (u0.update none (WorkSym.valOr none (u0.read none)) d0)
        (u1.update none (WorkSym.valOr none (u1.read none)) d1) (fun j => stayCompTape (rs j))] := by
    simpa [moveInput, stayCompTape, stayCompAct] using h0
  exact (hrest.step hstep).weakenSpace
    (max_le (vsimCfg_space_le (st := st1) (inH := inH) hs0 hs1 hSp) (le_refl _))

/-- Virtual input read phase of `virtualUnarySimTM M`: from `VSimInv M w cM cV` with
`¬ M.isHalting cM.state`, deterministically reaches `.run (.execStep vKind) cM.state` with
`vKind.toInputSym = inputSymAt (unary (binToNat w)) cM.inHead` in at most `2 * (w.length + 2) + 4`
steps while preserving all tape invariants and keeping space `≤ 2 * (w.length + 2) + cM.spaceUsed`. -/
private theorem vsim_readInput {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) {cM : Cfg Q Γ k}
    {cV : Cfg (VSimState Q) (CompSym Γ) (2 + k)} (hInv : VSimInv M w cM cV)
    (hnh : ¬ M.isHalting cM.state) :
    ∃ vKind t0' t1' rest' steps,
      steps ≤ 2 * (w.length + 2) + 4 ∧
      vKind.toInputSym = inputSymAt (unary (binToNat w)) cM.inHead ∧
      t0'.head = 0 ∧ CellsHoldWord t0'.mapToBit.cells (natToBits (binToNat w + 1)) ∧
      t0'.space ≤ w.length + 2 ∧
      t1'.head = 0 ∧ CellsHoldWord t1'.mapToBit.cells (natToBits cM.inHead) ∧
      t1'.space ≤ w.length + 2 ∧
      (∀ j, TapeEquiv M.blank ((rest' j).mapToRight M.blank) (cM.tapes j)) ∧
      (∀ j, (rest' j).space ≤ (cM.tapes j).space) ∧
      DetSeg (virtualUnarySimTM M) w cV
        (vsimCfg (.run (.execStep vKind) cM.state) cV.inHead t0' t1' rest')
        steps (2 * (w.length + 2) + cM.spaceUsed) := by
  set B := w.length + 2; set S := 2 * B + cM.spaceUsed; set m := binToNat w; set p := cM.inHead
  set t0 := cV.tapes (Fin.castAdd k 0); set t1 := cV.tapes (Fin.castAdd k 1)
  set rest : Fin k → WorkTape (CompSym Γ) := fun j => cV.tapes (Fin.natAdd 2 j)
  have hcV_eq : cV = vsimCfg (.run .start cM.state) cV.inHead t0 t1 rest := vsimCfg_of_inv hInv
  have hne_acc : cM.state ≠ M.accept := fun h => hnh (Or.inl h)
  have hne_rej : cM.state ≠ M.reject := fun h => hnh (Or.inr h)
  have hrewCmp : ∀ (vKind : VInKind) (h : ℕ) (u0 u1 : WorkTape (CompSym Γ))
      (rs : Fin k → WorkTape (CompSym Γ)),
      h ≤ B → u0.head = h → u1.head = h →
      CellsHoldWord u0.mapToBit.cells (natToBits (m + 1)) → u0.space ≤ B →
      CellsHoldWord u1.mapToBit.cells (natToBits p) → u1.space ≤ B →
      (∀ j, TapeEquiv M.blank ((rs j).mapToRight M.blank) (cM.tapes j)) →
      (∀ j, (rs j).space ≤ (cM.tapes j).space) →
      ∃ u0' u1' rs',
        u0'.head = 0 ∧ CellsHoldWord u0'.mapToBit.cells (natToBits (m + 1)) ∧ u0'.space ≤ B ∧
        u1'.head = 0 ∧ CellsHoldWord u1'.mapToBit.cells (natToBits p) ∧ u1'.space ≤ B ∧
        (∀ j, TapeEquiv M.blank ((rs' j).mapToRight M.blank) (cM.tapes j)) ∧
        (∀ j, (rs' j).space ≤ (cM.tapes j).space) ∧
        DetSeg (virtualUnarySimTM M) w
          (vsimCfg (.run (.rewCmp vKind) cM.state) cV.inHead u0 u1 rs)
          (vsimCfg (.run (.execStep vKind) cM.state) cV.inHead u0' u1' rs') (h + 1) S := by
    intro vKind h; induction h with
    | zero =>
      intro u0 u1 rs _ hh0 hh1 hc0 hs0 hc1 hs1 hEq hSp
      obtain ⟨hEq', hSp'⟩ := vsim_stayRest_preserves M hEq hSp
      refine ⟨stayCompTape u0, stayCompTape u1, fun j => stayCompTape (rs j),
        (stayCompTape_spec u0).1.trans hh0, stayCompTape_mapToBit_cells hc0, le_trans (stayCompTape_spec u0).2.2 hs0,
        (stayCompTape_spec u1).1.trans hh1, stayCompTape_mapToBit_cells hc1, le_trans (stayCompTape_spec u1).2.2 hs1,
        hEq', hSp', vsim_lr_step M w .stay .stay (by simp [StepMachine.isHalting, virtualUnarySimTM])
          (by simp [virtualUnarySimTM, WorkTape.read, hh0, stayCompAct]) hs0 hs1 hSp
          ((DetSeg.refl _ _ _).weakenSpace (vsimCfg_space_le (st := .run (.execStep vKind) cM.state) (inH := cV.inHead)
            (le_trans (stayCompTape_spec u0).2.2 hs0) (le_trans (stayCompTape_spec u1).2.2 hs1) hSp'))⟩
    | succ h ih =>
      intro u0 u1 rs hh hh0 hh1 hc0 hs0 hc1 hs1 hEq hSp
      have hu0 := update_valOr_preserves_bit hc0 .left; have hu1 := update_valOr_preserves_bit hc1 .left
      have hs0' : (u0.update none (WorkSym.valOr none (u0.read none)) .left).space ≤ B :=
        update_valOr_space_le hs0 (by rw [hh0]; simp [moveWork]; omega)
      have hs1' : (u1.update none (WorkSym.valOr none (u1.read none)) .left).space ≤ B :=
        update_valOr_space_le hs1 (by rw [hh1]; simp [moveWork]; omega)
      obtain ⟨hEq', hSp'⟩ := vsim_stayRest_preserves M hEq hSp
      obtain ⟨u0'', u1'', rs'', hh0'', hc0'', hs0'', hh1'', hc1'', hs1'', hEq'', hSp'', hrest⟩ :=
        ih _ _ _ (by omega) (by simpa [hh0, moveWork] using hu0.2.1) (by simpa [hh1, moveWork] using hu1.2.1)
          hu0.1 hs0' hu1.1 hs1' hEq' hSp'
      exact ⟨u0'', u1'', rs'', hh0'', hc0'', hs0'', hh1'', hc1'', hs1'', hEq'', hSp'',
        vsim_lr_step M w .left .left (by simp [StepMachine.isHalting, virtualUnarySimTM])
          (by simp [virtualUnarySimTM, WorkTape.read, hh0, stayCompAct, WorkSym.valOr]) hs0 hs1 hSp hrest⟩
  set t0_1 : WorkTape (CompSym Γ) := ⟨1, t0.cells⟩; set t1_1 : WorkTape (CompSym Γ) := ⟨1, t1.cells⟩
  set rest_1 : Fin k → WorkTape (CompSym Γ) := fun j => stayCompTape (rest j)
  have ht0_1_upd : t0.update none none .right = t0_1 := by
    have h0 : t0.head = 0 := hInv.t0Head; unfold WorkTape.update; simp only [h0, ↓reduceIte, moveWork, t0_1]
  have ht1_1_upd : t1.update none none .right = t1_1 := by
    have h1 : t1.head = 0 := hInv.t1Head; unfold WorkTape.update; simp only [h1, ↓reduceIte, moveWork, t1_1]
  have hstep1 : (virtualUnarySimTM M).nextCfgs w cV =
      [vsimCfg (.run .chkZero cM.state) cV.inHead t0_1 t1_1 rest_1] := by
    conv_lhs => rw [hcV_eq]
    have h0 := vsimCfg_next_eq M w (.run .start cM.state) (.run .chkZero cM.state) cV.inHead
      t0 t1 rest (by simp [StepMachine.isHalting, virtualUnarySimTM]) .stay
      (none, .right) (none, .right) (fun j => stayCompAct ((rest j).read none))
      (by simp [virtualUnarySimTM, hne_acc, hne_rej, stayCompAct])
    simpa [moveInput, ht0_1_upd, ht1_1_upd, stayCompTape, stayCompAct, rest_1] using h0
  have hsp_cV : cV.spaceUsed ≤ S := by
    rw [hcV_eq]
    exact vsimCfg_space_le (st := .run .start cM.state) (inH := cV.inHead) hInv.t0Space hInv.t1Space hInv.restSp
  have hs0_1 : t0_1.space ≤ B := by
    have h : t0.space ≤ B := hInv.t0Space; unfold WorkTape.space at h ⊢; simp only [t0_1]; omega
  have hs1_1 : t1_1.space ≤ B := by
    have h : t1.space ≤ B := hInv.t1Space; unfold WorkTape.space at h ⊢; simp only [t1_1]; omega
  obtain ⟨hEq_1, hSp_1⟩ := vsim_stayRest_preserves M hInv.restEq hInv.restSp
  have hc0_1 : CellsHoldWord t0_1.mapToBit.cells (natToBits (m + 1)) := hInv.t0Cells
  have hc1_1 : CellsHoldWord t1_1.mapToBit.cells (natToBits p) := hInv.t1Cells
  by_cases hp0 : p = 0
  · have hb1_0 : (t1_1.read none).toBit = .cell .blank := by
      rw [← WorkTape.read_mapToBit, WorkTape.read]
      simp only [WorkTape.mapToBit, t1_1, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self]
      have := hc1_1 0; simp [hp0, natToBits] at this; exact congrArg WorkSym.cell this
    have hu0 := update_valOr_preserves_bit hc0_1 .left; have hu1 := update_valOr_preserves_bit hc1_1 .left
    obtain ⟨hEq_2, hSp_2⟩ := vsim_stayRest_preserves M hEq_1 hSp_1
    obtain ⟨u0', u1', rs', hh0', hc0', hs0', hh1', hc1', hs1', hEq', hSp', hrew⟩ :=
      hrewCmp .leftEnd 0 _ _ _ (by omega) (by simpa [t0_1, moveWork] using hu0.2.1)
        (by simpa [t1_1, moveWork] using hu1.2.1) hu0.1 (update_valOr_space_le hs0_1 (by simp [t0_1, moveWork]))
        hu1.1 (update_valOr_space_le hs1_1 (by simp [t1_1, moveWork])) hEq_2 hSp_2
    have hstep2 := vsim_lr_step M w (st1 := .run .chkZero cM.state) .left .left
      (by simp [StepMachine.isHalting, virtualUnarySimTM]) (by simp [virtualUnarySimTM, hb1_0, stayCompAct])
      hs0_1 hs1_1 hSp_1 hrew
    exact ⟨.leftEnd, u0', u1', rs', 3, by omega, by simp [VInKind.toInputSym, inputSymAt, hp0],
      hh0', hc0', hs0', hh1', hc1', hs1', hEq', hSp', (hstep2.step hstep1).weakenSpace (max_le hsp_cV (le_refl _))⟩
  · have hp_len : 0 < (natToBits p).length := by rw [natToBits_length]; exact Nat.size_pos.mpr (Nat.pos_of_ne_zero hp0)
    have hb1_0 : (t1_1.read none).toBit = .cell (BitSym.ofBool (natToBits p)[0]) := by
      rw [← WorkTape.read_mapToBit, WorkTape.read]
      simp only [WorkTape.mapToBit, t1_1, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self]
      exact congrArg WorkSym.cell (cellsHoldWord_getD_lt hc1_1 hp_len)
    have hlen_m1 : (natToBits (m + 1)).length = w.length + 1 := by
      rw [natToBits_succ_eq_natToBin_append_true, natToBin_binToNat, List.length_append, List.length_singleton]
    have hlen_p : (natToBits p).length ≤ w.length + 1 := by
      rw [natToBits_length]; have hsz_m1 : Nat.size (m + 1) = w.length + 1 := by rw [← natToBits_length, hlen_m1]
      exact le_trans (Nat.size_le_size hInv.inLe) (le_of_eq hsz_m1)
    have hcmp : ∀ (rem idx : ℕ) (u0 u1 : WorkTape (CompSym Γ)) (rs : Fin k → WorkTape (CompSym Γ)),
        idx + rem = w.length + 1 →
        (∀ i < idx, (natToBits (m + 1)).getD i false = (natToBits p).getD i false ∧
          i < (natToBits (m + 1)).length ∧ i < (natToBits p).length) →
        u0.head = idx + 1 → CellsHoldWord u0.mapToBit.cells (natToBits (m + 1)) → u0.space ≤ B →
        u1.head = idx + 1 → CellsHoldWord u1.mapToBit.cells (natToBits p) → u1.space ≤ B →
        (∀ j, TapeEquiv M.blank ((rs j).mapToRight M.blank) (cM.tapes j)) →
        (∀ j, (rs j).space ≤ (cM.tapes j).space) →
        ∃ vKind u0' u1' rs' cSteps, cSteps ≤ rem + (w.length + 2) + 1 ∧
          vKind = (if p = m + 1 then VInKind.rightEnd else VInKind.one) ∧
          u0'.head = 0 ∧ CellsHoldWord u0'.mapToBit.cells (natToBits (m + 1)) ∧ u0'.space ≤ B ∧
          u1'.head = 0 ∧ CellsHoldWord u1'.mapToBit.cells (natToBits p) ∧ u1'.space ≤ B ∧
          (∀ j, TapeEquiv M.blank ((rs' j).mapToRight M.blank) (cM.tapes j)) ∧
          (∀ j, (rs' j).space ≤ (cM.tapes j).space) ∧
          DetSeg (virtualUnarySimTM M) w (vsimCfg (.run .cmpLoop cM.state) cV.inHead u0 u1 rs)
            (vsimCfg (.run (.execStep vKind) cM.state) cV.inHead u0' u1' rs') cSteps S := by
      intro rem; induction rem with
      | zero =>
        intro idx u0 u1 rs hir hpre hh0 hc0 hs0 hh1 hc1 hs1 hEq hSp
        have hidx : idx = w.length + 1 := by omega
        subst hidx
        have heq_bits : natToBits (m + 1) = natToBits p := by
          have hlp : (natToBits p).length = w.length + 1 := by have := (hpre w.length (by omega)).2.2; omega
          apply List.ext_getElem (by omega)
          intro i h1 h2; have hbi := (hpre i (by omega)).1
          rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hbi
        have hpm : p = m + 1 := by
          have := congrArg bitsToNat heq_bits; rw [bitsToNat_natToBits, bitsToNat_natToBits] at this; exact this.symm
        have hb0 : (u0.read none).toBit = .cell .blank := by
          rw [← WorkTape.read_mapToBit, WorkTape.read]
          simp only [WorkTape.mapToBit, hh0, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact congrArg WorkSym.cell (cellsHoldWord_getD_ge hc0 (by omega))
        have hb1 : (u1.read none).toBit = .cell .blank := by
          rw [← WorkTape.read_mapToBit, WorkTape.read]
          simp only [WorkTape.mapToBit, hh1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact congrArg WorkSym.cell (cellsHoldWord_getD_ge hc1 (by omega))
        have hu0 := update_valOr_preserves_bit hc0 .left; have hu1 := update_valOr_preserves_bit hc1 .left
        obtain ⟨hEq_a, hSp_a⟩ := vsim_stayRest_preserves M hEq hSp
        obtain ⟨u0', u1', rs', hh0', hc0', hs0', hh1', hc1', hs1', hEq', hSp', hrew⟩ :=
          hrewCmp .rightEnd (w.length + 1) _ _ _ (by omega)
            (by simpa [hh0, moveWork] using hu0.2.1) (by simpa [hh1, moveWork] using hu1.2.1)
            hu0.1 (update_valOr_space_le hs0 (by rw [hh0]; simp [moveWork]; omega))
            hu1.1 (update_valOr_space_le hs1 (by rw [hh1]; simp [moveWork]; omega)) hEq_a hSp_a
        exact ⟨.rightEnd, u0', u1', rs', w.length + 3, by omega, by simp [hpm], hh0', hc0', hs0', hh1', hc1', hs1',
          hEq', hSp', vsim_lr_step M w .left .left (by simp [StepMachine.isHalting, virtualUnarySimTM])
            (by simp [virtualUnarySimTM, hb0, hb1, stayCompAct]) hs0 hs1 hSp hrew⟩
      | succ rem ih =>
        intro idx u0 u1 rs hir hpre hh0 hc0 hs0 hh1 hc1 hs1 hEq hSp
        have hlt0 : idx < (natToBits (m + 1)).length := by omega
        have hb0 : (u0.read none).toBit = .cell (BitSym.ofBool (natToBits (m + 1))[idx]) := by
          rw [← WorkTape.read_mapToBit, WorkTape.read]
          simp only [WorkTape.mapToBit, hh0, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact congrArg WorkSym.cell (cellsHoldWord_getD_lt hc0 hlt0)
        have hdiff : p ≠ m + 1 → (u0.read none).toBit ≠ (u1.read none).toBit →
            ∃ vKind u0' u1' rs' cSteps, cSteps ≤ rem + 1 + (w.length + 2) + 1 ∧
              vKind = (if p = m + 1 then VInKind.rightEnd else VInKind.one) ∧
              u0'.head = 0 ∧ CellsHoldWord u0'.mapToBit.cells (natToBits (m + 1)) ∧ u0'.space ≤ B ∧
              u1'.head = 0 ∧ CellsHoldWord u1'.mapToBit.cells (natToBits p) ∧ u1'.space ≤ B ∧
              (∀ j, TapeEquiv M.blank ((rs' j).mapToRight M.blank) (cM.tapes j)) ∧
              (∀ j, (rs' j).space ≤ (cM.tapes j).space) ∧
              DetSeg (virtualUnarySimTM M) w (vsimCfg (.run .cmpLoop cM.state) cV.inHead u0 u1 rs)
                (vsimCfg (.run (.execStep vKind) cM.state) cV.inHead u0' u1' rs') cSteps S := by
          intro hpne hne_sym
          have hu0 := update_valOr_preserves_bit hc0 .left; have hu1 := update_valOr_preserves_bit hc1 .left
          obtain ⟨hEq_a, hSp_a⟩ := vsim_stayRest_preserves M hEq hSp
          obtain ⟨u0', u1', rs', hh0', hc0', hs0', hh1', hc1', hs1', hEq', hSp', hrew⟩ :=
            hrewCmp .one idx _ _ _ (by omega)
              (by simpa [hh0, moveWork] using hu0.2.1) (by simpa [hh1, moveWork] using hu1.2.1)
              hu0.1 (update_valOr_space_le hs0 (by rw [hh0]; simp [moveWork]; omega))
              hu1.1 (update_valOr_space_le hs1 (by rw [hh1]; simp [moveWork]; omega)) hEq_a hSp_a
          exact ⟨.one, u0', u1', rs', idx + 2, by omega, by simp [hpne], hh0', hc0', hs0', hh1', hc1', hs1',
            hEq', hSp', vsim_lr_step M w .left .left (by simp [StepMachine.isHalting, virtualUnarySimTM])
              (by simp only [virtualUnarySimTM, vsimTapes_0, vsimTapes_1, hb0]
                  cases h1 : (u1.read none).toBit with
                  | leftEnd => cases (natToBits (m + 1))[idx] <;> simp [BitSym.ofBool, stayCompAct]
                  | cell c =>
                    cases hb_0 : (natToBits (m + 1))[idx] <;> cases c <;>
                      simp [BitSym.ofBool, stayCompAct] at hne_sym ⊢
                    all_goals (exfalso; apply hne_sym; rw [hb0, hb_0, h1]; rfl)) hs0 hs1 hSp hrew⟩
        by_cases hlt1 : idx < (natToBits p).length
        · have hb1 : (u1.read none).toBit = .cell (BitSym.ofBool (natToBits p)[idx]) := by
            rw [← WorkTape.read_mapToBit, WorkTape.read]
            simp only [WorkTape.mapToBit, hh1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact congrArg WorkSym.cell (cellsHoldWord_getD_lt hc1 hlt1)
          by_cases hbit : (natToBits (m + 1))[idx] = (natToBits p)[idx]
          · have hu0 := update_valOr_preserves_bit hc0 .right; have hu1 := update_valOr_preserves_bit hc1 .right
            obtain ⟨hEq_a, hSp_a⟩ := vsim_stayRest_preserves M hEq hSp
            have hpre' : ∀ i < idx + 1, (natToBits (m + 1)).getD i false = (natToBits p).getD i false ∧
                i < (natToBits (m + 1)).length ∧ i < (natToBits p).length := by
              intro i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact hpre i hlt
              · exact ⟨by rw [List.getD_eq_getElem _ _ hlt0, List.getD_eq_getElem _ _ hlt1]; exact hbit, hlt0, hlt1⟩
            obtain ⟨vKind, u0', u1', rs', cSteps, hcSt, hvEq, hh0', hc0', hs0', hh1', hc1', hs1', hEq', hSp', hrest⟩ :=
              ih (idx + 1) _ _ _ (by omega) hpre' (by simpa [hh0, moveWork] using hu0.2.1) hu0.1
                (update_valOr_space_le hs0 (by rw [hh0]; simp [moveWork]; omega))
                (by simpa [hh1, moveWork] using hu1.2.1) hu1.1
                (update_valOr_space_le hs1 (by rw [hh1]; simp [moveWork]; omega)) hEq_a hSp_a
            exact ⟨vKind, u0', u1', rs', cSteps + 1, by omega, hvEq, hh0', hc0', hs0', hh1', hc1', hs1', hEq', hSp',
              vsim_lr_step M w .right .right (by simp [StepMachine.isHalting, virtualUnarySimTM])
                (by simp only [virtualUnarySimTM, vsimTapes_0, vsimTapes_1, hb0, hb1, hbit]
                    cases (natToBits p)[idx] <;> simp [BitSym.ofBool, stayCompAct]) hs0 hs1 hSp hrest⟩
          · exact hdiff (fun heq => hbit (by simp [heq])) (by
              rw [hb0, hb1]; intro h; apply hbit
              cases h0 : (natToBits (m + 1))[idx] <;> cases h1 : (natToBits p)[idx]
              · rfl
              · rw [h0, h1] at h; cases h
              · rw [h0, h1] at h; cases h
              · rfl)
        · have hb1 : (u1.read none).toBit = .cell .blank := by
            rw [← WorkTape.read_mapToBit, WorkTape.read]
            simp only [WorkTape.mapToBit, hh1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact congrArg WorkSym.cell (cellsHoldWord_getD_ge hc1 (by omega))
          exact hdiff (fun heq => hlt1 (by rw [heq]; exact hlt0)) (by
            rw [hb0, hb1]; cases (natToBits (m + 1))[idx] <;> simp [BitSym.ofBool])
    obtain ⟨hEq_2, hSp_2⟩ := vsim_stayRest_preserves M hEq_1 hSp_1
    obtain ⟨vKind, u0', u1', rs', cSteps, hcSt, hvEq, hh0', hc0', hs0', hh1', hc1', hs1', hEq', hSp', hrun_cmp⟩ :=
      hcmp (w.length + 1) 0 (stayCompTape t0_1) (stayCompTape t1_1) (fun j => stayCompTape (rest_1 j))
        (by omega) (by intro _ h; omega) (stayCompTape_spec t0_1).1 (stayCompTape_mapToBit_cells hc0_1)
        (le_trans (stayCompTape_spec t0_1).2.2 hs0_1) (stayCompTape_spec t1_1).1 (stayCompTape_mapToBit_cells hc1_1)
        (le_trans (stayCompTape_spec t1_1).2.2 hs1_1) hEq_2 hSp_2
    have hstep2 := vsim_lr_step M w (st1 := .run .chkZero cM.state) .stay .stay
      (by simp [StepMachine.isHalting, virtualUnarySimTM])
      (by simp only [virtualUnarySimTM, vsimTapes_1, hb1_0]
          cases (natToBits p)[0] <;> simp [BitSym.ofBool, stayCompAct]) hs0_1 hs1_1 hSp_1 hrun_cmp
    refine ⟨vKind, u0', u1', rs', cSteps + 2, by omega, ?_, hh0', hc0', hs0', hh1', hc1', hs1', hEq', hSp',
      (hstep2.step hstep1).weakenSpace (max_le hsp_cV (le_refl _))⟩
    subst hvEq
    by_cases hpm : p = m + 1
    · simp [hpm, VInKind.toInputSym, inputSymAt, unary]
    · have hlt : p - 1 < m := by have := hInv.inLe; omega
      simp [hpm, hp0, hlt, VInKind.toInputSym, inputSymAt, unary]

/-- Rewinding tape `1` from `head = h ≤ w.length + 2` back to `head = 0` in `.run .rewHead q'`,
ending in `.run .start q'` with `VSimInv` preserved. -/
private theorem vsim_rewHead {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (cM : Cfg Q Γ k) (inH h : ℕ)
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ))
    (hin : cM.inHead ≤ binToNat w + 1)
    (hh0 : t0.head = 0) (hc0 : CellsHoldWord t0.mapToBit.cells (natToBits (binToNat w + 1)))
    (hs0 : t0.space ≤ w.length + 2)
    (hh1 : t1.head = h) (hhle : h ≤ w.length + 2)
    (hc1 : CellsHoldWord t1.mapToBit.cells (natToBits cM.inHead)) (hs1 : t1.space ≤ w.length + 2)
    (hEq : ∀ j, TapeEquiv M.blank ((rest j).mapToRight M.blank) (cM.tapes j))
    (hSp : ∀ j, (rest j).space ≤ (cM.tapes j).space) :
    ∃ cV', VSimInv M w cM cV' ∧
      DetSeg (virtualUnarySimTM M) w
        (vsimCfg (.run .rewHead cM.state) inH t0 t1 rest)
        cV' (h + 1) (2 * (w.length + 2) + cM.spaceUsed) := by
  induction h generalizing t0 t1 rest with
  | zero =>
    have hstep : (virtualUnarySimTM M).nextCfgs w (vsimCfg (.run .rewHead cM.state) inH t0 t1 rest) =
        [vsimCfg (.run .start cM.state) inH (stayCompTape t0) (stayCompTape t1) (fun j => stayCompTape (rest j))] := by
      simpa [moveInput, stayCompTape, stayCompAct] using
        vsimCfg_next_eq M w (.run .rewHead cM.state) (.run .start cM.state) inH t0 t1 rest
          (by simp [StepMachine.isHalting, virtualUnarySimTM]) .stay
          (stayCompAct (t0.read none)) (stayCompAct (t1.read none)) (fun j => stayCompAct ((rest j).read none))
          (by simp [virtualUnarySimTM, WorkTape.read, hh1, stayCompAct])
    obtain ⟨hEq', hSp'⟩ := vsim_stayRest_preserves M hEq hSp
    refine ⟨vsimCfg (.run .start cM.state) inH (stayCompTape t0) (stayCompTape t1) (fun j => stayCompTape (rest j)),
      ⟨rfl, hin, by simpa [vsimCfg, vsimTapes_0] using (stayCompTape_spec t0).1.trans hh0,
        by simpa [vsimCfg, vsimTapes_0] using stayCompTape_mapToBit_cells hc0,
        by simpa [vsimCfg, vsimTapes_0] using le_trans (stayCompTape_spec t0).2.2 hs0,
        by simpa [vsimCfg, vsimTapes_1] using (stayCompTape_spec t1).1.trans hh1,
        by simpa [vsimCfg, vsimTapes_1] using stayCompTape_mapToBit_cells hc1,
        by simpa [vsimCfg, vsimTapes_1] using le_trans (stayCompTape_spec t1).2.2 hs1,
        fun j => by simpa [vsimCfg, vsimTapes_rest] using hEq' j,
        fun j => by simpa [vsimCfg, vsimTapes_rest] using hSp' j⟩,
      ((DetSeg.refl _ _ _).step hstep).weakenSpace
        (max_le (vsimCfg_space_le (st := .run .rewHead cM.state) (inH := inH) hs0 hs1 hSp)
          (vsimCfg_space_le (st := .run .start cM.state) (inH := inH)
            (le_trans (stayCompTape_spec t0).2.2 hs0) (le_trans (stayCompTape_spec t1).2.2 hs1) hSp'))⟩
  | succ h ih =>
    have hu1 := update_valOr_preserves_bit hc1 .left
    obtain ⟨hEq', hSp'⟩ := vsim_stayRest_preserves M hEq hSp
    obtain ⟨cV', hInv', hrest⟩ := ih (stayCompTape t0) (t1.update none (WorkSym.valOr none (t1.read none)) .left)
      (fun j => stayCompTape (rest j)) ((stayCompTape_spec t0).1.trans hh0) (stayCompTape_mapToBit_cells hc0)
      (le_trans (stayCompTape_spec t0).2.2 hs0) (by simpa [hh1, moveWork] using hu1.2.1) (by omega) hu1.1
      (update_valOr_space_le hs1 (by rw [hh1]; simp [moveWork]; omega)) hEq' hSp'
    have hstep : (virtualUnarySimTM M).nextCfgs w (vsimCfg (.run .rewHead cM.state) inH t0 t1 rest) =
        [vsimCfg (.run .rewHead cM.state) inH (stayCompTape t0)
          (t1.update none (WorkSym.valOr none (t1.read none)) .left) (fun j => stayCompTape (rest j))] := by
      simpa [moveInput, stayCompTape, stayCompAct] using
        vsimCfg_next_eq M w (.run .rewHead cM.state) (.run .rewHead cM.state) inH t0 t1 rest
          (by simp [StepMachine.isHalting, virtualUnarySimTM]) .stay
          (stayCompAct (t0.read none)) (WorkSym.valOr none (t1.read none), .left)
          (fun j => stayCompAct ((rest j).read none))
          (by simp [virtualUnarySimTM, WorkTape.read, hh1, stayCompAct, WorkSym.valOr])
    exact ⟨cV', hInv', (hrest.step hstep).weakenSpace
      (max_le (vsimCfg_space_le (st := .run .rewHead cM.state) (inH := inH) hs0 hs1 hSp) (le_refl _))⟩

/-- Helper: updating a `CompSym` tape at `head = idx + 1` with `CompSym.ofBit b` updates its
`mapToBit` cells cleanly and preserves `space ≤ B` when `moveWork (idx + 1) d ≤ B`. -/
private theorem update_ofBit_spec {Γ : Type} {t : WorkTape (CompSym Γ)} {idx B : ℕ}
    (hh : t.head = idx + 1) (hsp : t.space ≤ B) (b : BitSym) (d : Dir)
    (hmv : moveWork (idx + 1) d ≤ B) :
    (t.update none (CompSym.ofBit b) d).head = moveWork (idx + 1) d ∧
    (t.update none (CompSym.ofBit b) d).mapToBit.cells = writeCell .blank t.mapToBit.cells idx b ∧
    (t.update none (CompSym.ofBit b) d).space ≤ B := by
  have hu := WorkTape.mapToBit_update t b d
  refine ⟨by simp [WorkTape.update, hh], ?_, ?_⟩
  · have := congrArg WorkTape.cells hu
    simpa [WorkTape.update, WorkTape.mapToBit, hh] using this
  · cases t with
    | mk hd cs =>
      simp only at hh
      subst hh
      simp only [WorkTape.update, WorkTape.space, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, writeCell_length] at hsp ⊢
      omega

/-- Helper: sets the first bit of the second replicate block (`b` copies of `a₁`, `a + 1` copies of `a₂`). -/
private theorem replicate_set_mid (a₁ a₂ : Bool) (b a : ℕ) (tail : Word) :
    (List.replicate b a₁ ++ List.replicate (a + 1) a₂ ++ tail).set b a₁ =
      List.replicate (b + 1) a₁ ++ List.replicate a a₂ ++ tail := by
  have hb1 : b < (List.replicate b a₁ ++ List.replicate (a + 1) a₂).length := by simp
  have hnb : ¬ (b < (List.replicate b a₁).length) := by simp
  rw [List.set_append, ite_eq_left_iff.mpr (fun h' => absurd hb1 h'),
    List.set_append, ite_eq_right_iff.mpr (fun h' => absurd h' hnb)]
  simp only [List.length_replicate, Nat.sub_self, List.replicate_succ, List.set_cons_zero]
  have hrep : List.replicate b a₁ ++ [a₁] = a₁ :: List.replicate b a₁ := by
    rw [← List.replicate_succ', List.replicate_succ]
  calc List.replicate b a₁ ++ (a₁ :: List.replicate a a₂) ++ tail
      = (List.replicate b a₁ ++ [a₁]) ++ List.replicate a a₂ ++ tail := by simp [List.append_assoc]
    _ = (a₁ :: List.replicate b a₁) ++ List.replicate a a₂ ++ tail := by rw [hrep]

/-- Helper: sets the head element after a replicate prefix (`List.replicate r a ++ b :: tail`). -/
private theorem replicate_set_head (a b b' : Bool) (r : ℕ) (tail : Word) :
    (List.replicate r a ++ b :: tail).set r b' = List.replicate r a ++ b' :: tail := by
  have hnr : ¬ (r < (List.replicate r a).length) := by simp
  rw [List.set_append, ite_eq_right_iff.mpr (fun h' => absurd h' hnr)]; simp

/-- Helper: single step of `virtualUnarySimTM M` keeping `inH`, `t0`, and `rest` unchanged while
updating `t1` with `(sym1, dir1)`. -/
private theorem vsim_stay0_step {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) {cM : Cfg Q Γ k} {st1 st2 : VSimState Q} {inH steps : ℕ}
    {u0 u1 : WorkTape (CompSym Γ)} {rs : Fin k → WorkTape (CompSym Γ)} {cEnd : Cfg (VSimState Q) (CompSym Γ) (2 + k)}
    (sym1 : CompSym Γ) (dir1 : Dir)
    (hnh : ¬ (virtualUnarySimTM M).isHalting st1)
    (hdel : (virtualUnarySimTM M).delta st1 (inputSymAt w inH)
        (fun i => (vsimTapes u0 u1 rs i).read none) =
      [(st2, .stay, vsimActs (stayCompAct (u0.read none)) (sym1, dir1)
        (fun j => stayCompAct ((rs j).read none)))])
    (hs0 : u0.space ≤ w.length + 2) (hs1 : u1.space ≤ w.length + 2)
    (hSp : ∀ j, (rs j).space ≤ (cM.tapes j).space)
    (hrest : DetSeg (virtualUnarySimTM M) w
      (vsimCfg st2 inH (stayCompTape u0) (u1.update none sym1 dir1) (fun j => stayCompTape (rs j)))
      cEnd steps (2 * (w.length + 2) + cM.spaceUsed)) :
    DetSeg (virtualUnarySimTM M) w (vsimCfg st1 inH u0 u1 rs) cEnd (steps + 1)
      (2 * (w.length + 2) + cM.spaceUsed) := by
  have h0 := vsimCfg_next_eq M w st1 st2 inH u0 u1 rs hnh .stay
    (stayCompAct (u0.read none)) (sym1, dir1) (fun j => stayCompAct ((rs j).read none)) hdel
  have hstep : (virtualUnarySimTM M).nextCfgs w (vsimCfg st1 inH u0 u1 rs) =
      [vsimCfg st2 inH (stayCompTape u0) (u1.update none sym1 dir1) (fun j => stayCompTape (rs j))] := by
    simpa [moveInput, stayCompTape, stayCompAct] using h0
  exact (hrest.step hstep).weakenSpace
    (max_le (vsimCfg_space_le (st := st1) (inH := inH) hs0 hs1 hSp) (le_refl _))

/-- Binary increment phase (`.run .incCarry`): increments tape `1` from `natToBits p` to
`natToBits (p + 1)` (where `p + 1 ≤ binToNat w + 1`) and rewinds tape `1` to `head = 0`,
reaching a configuration satisfying `VSimInv M w cM` in at most `2 * (w.length + 2) + 2` steps. -/
private theorem vsim_inc {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (cM : Cfg Q Γ k) (p inH : ℕ)
    (hpEq : cM.inHead = p + 1) (hpLe : p + 1 ≤ binToNat w + 1)
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ))
    (hh0 : t0.head = 0) (hc0 : CellsHoldWord t0.mapToBit.cells (natToBits (binToNat w + 1)))
    (hs0 : t0.space ≤ w.length + 2)
    (hh1 : t1.head = 1) (hc1 : CellsHoldWord t1.mapToBit.cells (natToBits p))
    (hs1 : t1.space ≤ w.length + 2)
    (hEq : ∀ j, TapeEquiv M.blank ((rest j).mapToRight M.blank) (cM.tapes j))
    (hSp : ∀ j, (rest j).space ≤ (cM.tapes j).space) :
    ∃ cV' steps, steps ≤ 2 * (w.length + 2) + 2 ∧ VSimInv M w cM cV' ∧
      DetSeg (virtualUnarySimTM M) w
        (vsimCfg (.run .incCarry cM.state) inH t0 t1 rest)
        cV' steps (2 * (w.length + 2) + cM.spaceUsed) := by
  set B := w.length + 2; set S := 2 * B + cM.spaceUsed
  obtain ⟨q, hv_p, hv_succ⟩ := natToBits_succ_decomp p
  set r := trailingOnes p; set tail := if q = 0 then [] else false :: natToBits q
  have hrlen : r + 1 ≤ w.length + 1 := by
    have h1 : Nat.size (binToNat w + 1) = w.length + 1 := by
      rw [← natToBits_length, natToBits_succ_eq_natToBin_append_true, natToBin_binToNat,
        List.length_append, List.length_singleton]
    have hsz := le_trans (Nat.size_le_size hpLe) (le_of_eq h1)
    have h := congrArg List.length hv_succ; rw [natToBits_length] at h
    simp only [List.length_append, List.length_replicate, List.length_cons] at h; omega
  have hloop : ∀ (a b : ℕ) (u0 u1 : WorkTape (CompSym Γ)) (rs : Fin k → WorkTape (CompSym Γ)),
      b + a = r → u0.head = 0 → CellsHoldWord u0.mapToBit.cells (natToBits (binToNat w + 1)) →
      u0.space ≤ B → u1.head = b + 1 →
      CellsHoldWord u1.mapToBit.cells (List.replicate b false ++ List.replicate a true ++ tail) →
      u1.space ≤ B → (∀ j, TapeEquiv M.blank ((rs j).mapToRight M.blank) (cM.tapes j)) →
      (∀ j, (rs j).space ≤ (cM.tapes j).space) →
      ∃ cV', VSimInv M w cM cV' ∧
        DetSeg (virtualUnarySimTM M) w (vsimCfg (.run .incCarry cM.state) inH u0 u1 rs) cV' (a + r + 2) S := by
    intro a; induction a with
    | zero =>
      intro b u0 u1 rs hba hu0h hu0c hu0s hu1h hu1c hu1s hE hS
      have hb : b = r := by omega
      subst hb
      have hu1c' : CellsHoldWord u1.mapToBit.cells (List.replicate r false ++ tail) := by simpa using hu1c
      have hread_r : u1.mapToBit.cells.getD r .blank = if q = 0 then .blank else .bit0 := by
        by_cases hq : q = 0
        · simp only [hq, ↓reduceIte]; exact cellsHoldWord_getD_ge (by simpa [tail, hq] using hu1c') (by simp)
        · simp only [hq, ↓reduceIte]
          have h := cellsHoldWord_getD_lt (by simpa [tail, hq] using hu1c')
            (show r < (List.replicate r false ++ false :: natToBits q).length by simp)
          rw [List.getElem_append_right (by simp)] at h; simpa [BitSym.ofBool] using h
      have hb1 : (u1.read none).toBit = .cell (if q = 0 then .blank else .bit0) := by
        rw [← WorkTape.read_mapToBit, WorkTape.read]
        simp only [WorkTape.mapToBit, hu1h, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact congrArg WorkSym.cell hread_r
      obtain ⟨hu1h', hu1c_eq, hu1s'⟩ := update_ofBit_spec hu1h hu1s .bit1 .left (by simp [moveWork]; omega)
      have hc1_new : CellsHoldWord (u1.update none (CompSym.ofBit .bit1) .left).mapToBit.cells
          (natToBits cM.inHead) := by
        rw [hpEq, hv_succ, hu1c_eq]
        by_cases hq : q = 0
        · have h1 : CellsHoldWord u1.mapToBit.cells (List.replicate r false) := by simpa [tail, hq] using hu1c'
          simpa [hq, natToBits, BitSym.ofBool] using cellsHoldWord_writeCell_append h1 true
        · have h1 : CellsHoldWord u1.mapToBit.cells (List.replicate r false ++ false :: natToBits q) := by
            simpa [tail, hq] using hu1c'
          have h2 := cellsHoldWord_writeCell_eq h1
            (show r < (List.replicate r false ++ false :: natToBits q).length by simp) (b := true)
          rw [replicate_set_head] at h2; simpa [BitSym.ofBool] using h2
      obtain ⟨hE', hS'⟩ := vsim_stayRest_preserves M hE hS
      obtain ⟨cV', hInv', hrew⟩ := vsim_rewHead M w cM inH r (stayCompTape u0)
        (u1.update none (CompSym.ofBit .bit1) .left) (fun j => stayCompTape (rs j)) (by omega)
        ((stayCompTape_spec u0).1.trans hu0h) (stayCompTape_mapToBit_cells hu0c)
        (le_trans (stayCompTape_spec u0).2.2 hu0s) (by simpa [moveWork] using hu1h') (by omega) hc1_new hu1s' hE' hS'
      refine ⟨cV', hInv', ?_⟩
      have hst := vsim_stay0_step M w (st1 := .run .incCarry cM.state) (CompSym.ofBit .bit1) .left
        (by simp [StepMachine.isHalting, virtualUnarySimTM])
        (by simp only [virtualUnarySimTM, vsimTapes_1, hb1]; split_ifs <;> simp [stayCompAct]) hu0s hu1s hS hrew
      simpa [Nat.zero_add, Nat.add_assoc] using hst
    | succ a ih =>
      intro b u0 u1 rs hba hu0h hu0c hu0s hu1h hu1c hu1s hE hS
      have hlt : b < (List.replicate b false ++ List.replicate (a + 1) true ++ tail).length := by simp
      have hread_b : u1.mapToBit.cells.getD b .blank = .bit1 := by
        rw [cellsHoldWord_getD_lt hu1c hlt, List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp [BitSym.ofBool]
      have hb1 : (u1.read none).toBit = .cell .bit1 := by
        rw [← WorkTape.read_mapToBit, WorkTape.read]
        simp only [WorkTape.mapToBit, hu1h, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact congrArg WorkSym.cell hread_b
      obtain ⟨hu1h', hu1c_eq, hu1s'⟩ := update_ofBit_spec hu1h hu1s .bit0 .right (by simp [moveWork]; omega)
      have hc1' : CellsHoldWord (u1.update none (CompSym.ofBit .bit0) .right).mapToBit.cells
          (List.replicate (b + 1) false ++ List.replicate a true ++ tail) := by
        rw [hu1c_eq]; have h := cellsHoldWord_writeCell_eq hu1c hlt (b := false)
        rw [replicate_set_mid] at h; simpa [BitSym.ofBool] using h
      obtain ⟨hE', hS'⟩ := vsim_stayRest_preserves M hE hS
      obtain ⟨cV', hInv', hrest⟩ := ih (b + 1) (stayCompTape u0) (u1.update none (CompSym.ofBit .bit0) .right)
        (fun j => stayCompTape (rs j)) (by omega) ((stayCompTape_spec u0).1.trans hu0h)
        (stayCompTape_mapToBit_cells hu0c) (le_trans (stayCompTape_spec u0).2.2 hu0s)
        (by simpa [moveWork] using hu1h') hc1' hu1s' hE' hS'
      refine ⟨cV', hInv', ?_⟩
      have hrun := vsim_stay0_step M w (st1 := .run .incCarry cM.state) (CompSym.ofBit .bit0) .right
        (by simp [StepMachine.isHalting, virtualUnarySimTM])
        (by simp [virtualUnarySimTM, hb1, stayCompAct]) hu0s hu1s hS hrest
      rwa [show a + r + 2 + 1 = (a + 1) + r + 2 by omega] at hrun
  obtain ⟨cV', hInv', hrun⟩ := hloop r 0 t0 t1 rest (by omega) hh0 hc0 hs0 hh1
    (by simpa [hv_p, tail] using hc1) hs1 hEq hSp
  exact ⟨cV', r + r + 2, by omega, hInv', hrun⟩

/-- Binary decrement phase (`.run .decBorrow`): decrements tape `1` from `natToBits (p + 1)` to
`natToBits p` (where `p + 1 ≤ binToNat w + 1`) and rewinds tape `1` to `head = 0`, reaching
`VSimInv M w cM` in at most `2 * (w.length + 2) + 4` steps. -/
private theorem vsim_dec {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (cM : Cfg Q Γ k) (p inH : ℕ)
    (hpEq : cM.inHead = p) (hpLe : p + 1 ≤ binToNat w + 1)
    (t0 t1 : WorkTape (CompSym Γ)) (rest : Fin k → WorkTape (CompSym Γ))
    (hh0 : t0.head = 0) (hc0 : CellsHoldWord t0.mapToBit.cells (natToBits (binToNat w + 1)))
    (hs0 : t0.space ≤ w.length + 2)
    (hh1 : t1.head = 1) (hc1 : CellsHoldWord t1.mapToBit.cells (natToBits (p + 1)))
    (hs1 : t1.space ≤ w.length + 2)
    (hEq : ∀ j, TapeEquiv M.blank ((rest j).mapToRight M.blank) (cM.tapes j))
    (hSp : ∀ j, (rest j).space ≤ (cM.tapes j).space) :
    ∃ cV' steps, steps ≤ 2 * (w.length + 2) + 4 ∧ VSimInv M w cM cV' ∧
      DetSeg (virtualUnarySimTM M) w
        (vsimCfg (.run .decBorrow cM.state) inH t0 t1 rest)
        cV' steps (2 * (w.length + 2) + cM.spaceUsed) := by
  set B := w.length + 2; set S := 2 * B + cM.spaceUsed
  obtain ⟨q, hv_p, hv_succ⟩ := natToBits_succ_decomp p
  set r := trailingOnes p
  have hrlen : r + 1 ≤ w.length + 1 := by
    have h1 : Nat.size (binToNat w + 1) = w.length + 1 := by
      rw [← natToBits_length, natToBits_succ_eq_natToBin_append_true, natToBin_binToNat,
        List.length_append, List.length_singleton]
    have hsz := le_trans (Nat.size_le_size hpLe) (le_of_eq h1)
    have h := congrArg List.length hv_succ; rw [natToBits_length] at h
    simp only [List.length_append, List.length_replicate, List.length_cons] at h; omega
  have hscan : ∀ (a b : ℕ) (u0 u1 : WorkTape (CompSym Γ)) (rs : Fin k → WorkTape (CompSym Γ)),
      b + a = r → u0.head = 0 → CellsHoldWord u0.mapToBit.cells (natToBits (binToNat w + 1)) →
      u0.space ≤ B → u1.head = b + 1 →
      CellsHoldWord u1.mapToBit.cells (List.replicate b true ++ List.replicate a false ++ true :: natToBits q) →
      u1.space ≤ B → (∀ j, TapeEquiv M.blank ((rs j).mapToRight M.blank) (cM.tapes j)) →
      (∀ j, (rs j).space ≤ (cM.tapes j).space) →
      ∃ u0' u1' rs', u0'.head = 0 ∧ CellsHoldWord u0'.mapToBit.cells (natToBits (binToNat w + 1)) ∧ u0'.space ≤ B ∧
        u1'.head = r + 1 ∧ CellsHoldWord u1'.mapToBit.cells (List.replicate r true ++ true :: natToBits q) ∧
        u1'.space ≤ B ∧ (∀ j, TapeEquiv M.blank ((rs' j).mapToRight M.blank) (cM.tapes j)) ∧
        (∀ j, (rs' j).space ≤ (cM.tapes j).space) ∧
        DetSeg (virtualUnarySimTM M) w (vsimCfg (.run .decBorrow cM.state) inH u0 u1 rs)
          (vsimCfg (.run .decBorrow cM.state) inH u0' u1' rs') a S := by
    intro a; induction a with
    | zero =>
      intro b u0 u1 rs hba hu0h hu0c hu0s hu1h hu1c hu1s hE hS
      have hb : b = r := by omega
      subst hb
      exact ⟨u0, u1, rs, hu0h, hu0c, hu0s, hu1h, by simpa using hu1c, hu1s, hE, hS,
        (DetSeg.refl _ _ _).weakenSpace (vsimCfg_space_le (st := .run .decBorrow cM.state) (inH := inH) hu0s hu1s hS)⟩
    | succ a ih =>
      intro b u0 u1 rs hba hu0h hu0c hu0s hu1h hu1c hu1s hE hS
      have hlt : b < (List.replicate b true ++ List.replicate (a + 1) false ++ true :: natToBits q).length := by simp
      have hread_b : u1.mapToBit.cells.getD b .blank = .bit0 := by
        rw [cellsHoldWord_getD_lt hu1c hlt, List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp [BitSym.ofBool]
      have hb1 : (u1.read none).toBit = .cell .bit0 := by
        rw [← WorkTape.read_mapToBit, WorkTape.read]
        simp only [WorkTape.mapToBit, hu1h, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact congrArg WorkSym.cell hread_b
      obtain ⟨hu1h', hu1c_eq, hu1s'⟩ := update_ofBit_spec hu1h hu1s .bit1 .right (by simp [moveWork]; omega)
      have hc1' : CellsHoldWord (u1.update none (CompSym.ofBit .bit1) .right).mapToBit.cells
          (List.replicate (b + 1) true ++ List.replicate a false ++ true :: natToBits q) := by
        rw [hu1c_eq]; have h := cellsHoldWord_writeCell_eq hu1c hlt (b := true)
        rw [replicate_set_mid] at h; simpa [BitSym.ofBool] using h
      obtain ⟨hE', hS'⟩ := vsim_stayRest_preserves M hE hS
      obtain ⟨u0'', u1'', rs'', h0h, h0c, h0s, h1h, h1c, h1s, hE'', hS'', hrest⟩ :=
        ih (b + 1) (stayCompTape u0) (u1.update none (CompSym.ofBit .bit1) .right) (fun j => stayCompTape (rs j))
          (by omega) ((stayCompTape_spec u0).1.trans hu0h) (stayCompTape_mapToBit_cells hu0c)
          (le_trans (stayCompTape_spec u0).2.2 hu0s) (by simpa [moveWork] using hu1h') hc1' hu1s' hE' hS'
      exact ⟨u0'', u1'', rs'', h0h, h0c, h0s, h1h, h1c, h1s, hE'', hS'',
        vsim_stay0_step M w (CompSym.ofBit .bit1) .right (by simp [StepMachine.isHalting, virtualUnarySimTM])
          (by simp [virtualUnarySimTM, hb1, stayCompAct]) hu0s hu1s hS hrest⟩
  obtain ⟨u0_1, u1_1, rs_1, h0h1, h0c1, h0s1, h1h1, h1c1, h1s1, hE1, hS1, hrun_scan⟩ :=
    hscan r 0 t0 t1 rest (by omega) hh0 hc0 hs0 hh1 (by simpa [hv_succ] using hc1) hs1 hEq hSp
  have hlt_r : r < (List.replicate r true ++ true :: natToBits q).length := by simp
  have hread_r : u1_1.mapToBit.cells.getD r .blank = .bit1 := by
    rw [cellsHoldWord_getD_lt h1c1 hlt_r, List.getElem_append_right (by simp)]; simp [BitSym.ofBool]
  have hb1_r : (u1_1.read none).toBit = .cell .bit1 := by
    rw [← WorkTape.read_mapToBit, WorkTape.read]
    simp only [WorkTape.mapToBit, h1h1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact congrArg WorkSym.cell hread_r
  set u0_2 := stayCompTape u0_1; set u1_2 := u1_1.update none (CompSym.ofBit .bit0) .right
  set rs_2 : Fin k → WorkTape (CompSym Γ) := fun j => stayCompTape (rs_1 j)
  obtain ⟨h1h2, h1c2_eq, h1s2⟩ := update_ofBit_spec h1h1 h1s1 .bit0 .right (by simp [moveWork]; omega)
  have h1c2 : CellsHoldWord u1_2.mapToBit.cells (List.replicate r true ++ false :: natToBits q) := by
    rw [h1c2_eq]; have h := cellsHoldWord_writeCell_eq h1c1 hlt_r (b := false)
    rw [replicate_set_head] at h; simpa [BitSym.ofBool] using h
  obtain ⟨hE2, hS2⟩ := vsim_stayRest_preserves M hE1 hS1
  have h0h2 : u0_2.head = 0 := (stayCompTape_spec u0_1).1.trans h0h1
  have h0c2 : CellsHoldWord u0_2.mapToBit.cells (natToBits (binToNat w + 1)) := stayCompTape_mapToBit_cells h0c1
  have h0s2 : u0_2.space ≤ B := le_trans (stayCompTape_spec u0_1).2.2 h0s1
  have h1h2' : u1_2.head = r + 2 := by simpa [moveWork] using h1h2
  have hflip := fun {cEnd st}
      (hrest : DetSeg (virtualUnarySimTM M) w (vsimCfg (.run .decTrim cM.state) inH u0_2 u1_2 rs_2) cEnd st S) =>
    vsim_stay0_step M w (st1 := .run .decBorrow cM.state) (CompSym.ofBit .bit0) .right
      (by simp [StepMachine.isHalting, virtualUnarySimTM])
      (by simp [virtualUnarySimTM, hb1_r, stayCompAct]) h0s1 h1s1 hS1 hrest
  by_cases hq : q = 0
  · have hv_p' : natToBits p = List.replicate r true := by simpa [hq] using hv_p
    have hnb0 : natToBits 0 = [] := by unfold natToBits; simp
    have h1c2' : CellsHoldWord u1_2.mapToBit.cells (List.replicate r true ++ [false]) := by simpa [hq, hnb0] using h1c2
    have hb1_r1 : (u1_2.read none).toBit = .cell .blank := by
      rw [← WorkTape.read_mapToBit, WorkTape.read]
      simp only [WorkTape.mapToBit, h1h2', Nat.succ_ne_zero, ↓reduceIte, show r + 2 - 1 = r + 1 by omega]
      exact congrArg WorkSym.cell (cellsHoldWord_getD_ge h1c2' (by simp))
    set u0_3 := stayCompTape u0_2; set u1_3 := u1_2.update none (WorkSym.valOr none (u1_2.read none)) .left
    set rs_3 : Fin k → WorkTape (CompSym Γ) := fun j => stayCompTape (rs_2 j)
    have hu1_3 := update_valOr_preserves_bit h1c2' .left
    have h1s3 : u1_3.space ≤ B := update_valOr_space_le h1s2 (by rw [h1h2']; simp [moveWork]; omega)
    obtain ⟨hE3, hS3⟩ := vsim_stayRest_preserves M hE2 hS2
    have h1h3 : u1_3.head = r + 1 := by simpa [h1h2', moveWork] using hu1_3.2.1
    obtain ⟨h1h4, h1c4_eq, h1s4⟩ := update_ofBit_spec h1h3 h1s3 .blank .left (by simp [moveWork]; omega)
    have h1c4 : CellsHoldWord (u1_3.update none none .left).mapToBit.cells (natToBits cM.inHead) := by
      rw [hpEq, hv_p']; change CellsHoldWord (u1_3.update none (CompSym.ofBit .blank) .left).mapToBit.cells _
      rw [h1c4_eq]; simpa using cellsHoldWord_erase_last hu1_3.1
    obtain ⟨hE4, hS4⟩ := vsim_stayRest_preserves M hE3 hS3
    obtain ⟨cV', hInv', hrew⟩ := vsim_rewHead M w cM inH r (stayCompTape u0_3) (u1_3.update none none .left)
      (fun j => stayCompTape (rs_3 j)) (by omega)
      ((stayCompTape_spec u0_3).1.trans ((stayCompTape_spec u0_2).1.trans h0h2))
      (stayCompTape_mapToBit_cells (stayCompTape_mapToBit_cells h0c2))
      (le_trans (stayCompTape_spec u0_3).2.2 (le_trans (stayCompTape_spec u0_2).2.2 h0s2))
      (by simpa [CompSym.ofBit, moveWork] using h1h4) (by omega) h1c4 h1s4 hE4 hS4
    have herase := vsim_stay0_step M w (st1 := .run .decErase cM.state) (u0 := u0_3) (u1 := u1_3) (rs := rs_3)
      none .left (by simp [StepMachine.isHalting, virtualUnarySimTM]) (by simp [virtualUnarySimTM, stayCompAct])
      (le_trans (stayCompTape_spec u0_2).2.2 h0s2) h1s3 hS3 hrew
    have htrim := vsim_stay0_step M w (st1 := .run .decTrim cM.state) (u0 := u0_2) (u1 := u1_2) (rs := rs_2)
      (WorkSym.valOr none (u1_2.read none)) .left (by simp [StepMachine.isHalting, virtualUnarySimTM])
      (by simp [virtualUnarySimTM, hb1_r1, stayCompAct]) h0s2 h1s2 hS2 herase
    exact ⟨cV', r + (r + 1 + 1 + 1 + 1), by omega, hInv',
      (hrun_scan.trans (hflip htrim)).weakenSpace (max_le (le_refl _) (le_refl _))⟩
  · have hv_p' : natToBits p = List.replicate r true ++ false :: natToBits q := by simpa [hq] using hv_p
    have hlt_r1 : r + 1 < (List.replicate r true ++ false :: natToBits q).length := by
      have := Nat.size_pos.mpr (Nat.pos_of_ne_zero hq); rw [← natToBits_length] at this; simp; omega
    have hb1_r1 : (u1_2.read none).toBit =
        .cell (BitSym.ofBool (List.replicate r true ++ false :: natToBits q)[r + 1]) := by
      rw [← WorkTape.read_mapToBit, WorkTape.read]
      simp only [WorkTape.mapToBit, h1h2', Nat.succ_ne_zero, ↓reduceIte, show r + 2 - 1 = r + 1 by omega]
      exact congrArg WorkSym.cell (cellsHoldWord_getD_lt h1c2 hlt_r1)
    have hu1_3 := update_valOr_preserves_bit h1c2 .left
    have h1s3 : (u1_2.update none (WorkSym.valOr none (u1_2.read none)) .left).space ≤ B :=
      update_valOr_space_le h1s2 (by rw [h1h2']; simp [moveWork]; omega)
    obtain ⟨hE3, hS3⟩ := vsim_stayRest_preserves M hE2 hS2
    obtain ⟨cV', hInv', hrew⟩ := vsim_rewHead M w cM inH (r + 1) (stayCompTape u0_2)
      (u1_2.update none (WorkSym.valOr none (u1_2.read none)) .left) (fun j => stayCompTape (rs_2 j))
      (by omega) ((stayCompTape_spec u0_2).1.trans h0h2) (stayCompTape_mapToBit_cells h0c2)
      (le_trans (stayCompTape_spec u0_2).2.2 h0s2) (by simpa [h1h2', moveWork] using hu1_3.2.1)
      (by omega) (by rw [hpEq, hv_p']; exact hu1_3.1) h1s3 hE3 hS3
    have htrim := vsim_stay0_step M w (st1 := .run .decTrim cM.state) (u0 := u0_2) (u1 := u1_2) (rs := rs_2)
      (WorkSym.valOr none (u1_2.read none)) .left
      (by simp [StepMachine.isHalting, virtualUnarySimTM])
      (by simp only [virtualUnarySimTM, vsimTapes_1, hb1_r1]
          cases (List.replicate r true ++ false :: natToBits q)[r + 1] <;> simp [BitSym.ofBool, stayCompAct])
      h0s2 h1s2 hS2 hrew
    exact ⟨cV', r + (r + 1 + 1 + 1 + 1), by omega, hInv',
      (hrun_scan.trans (hflip htrim)).weakenSpace (max_le (le_refl _) (le_refl _))⟩

/-- Macro-step correspondence for `virtualUnarySimTM M`: from `VSimInv M w cM cV` with
`¬ M.isHalting cM.state`, `cV` deterministically reaches a branching configuration `cExec` within
`2 * B + 4` steps (space `≤ 2 * B + cM.spaceUsed`) whose outgoing transitions correspond 1-to-1
with `M.nextCfgs (unary (binToNat w)) cM`, each followed by a deterministic head-update segment
of at most `2 * B + 4` steps (space `≤ 2 * B + cM'.spaceUsed`) back to `VSimInv M w cM' cV'`. -/
private theorem vsim_macroStep {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) {cM : Cfg Q Γ k}
    {cV : Cfg (VSimState Q) (CompSym Γ) (2 + k)} (hInv : VSimInv M w cM cV)
    (hnh : ¬ M.isHalting cM.state) :
    ∃ cExec sRead, sRead ≤ 2 * (w.length + 2) + 4 ∧
      cExec.state ≠ .accept ∧
      DetSeg (virtualUnarySimTM M) w cV cExec sRead (2 * (w.length + 2) + cM.spaceUsed) ∧
      List.Forall₂ (fun cM' cBranch =>
        ∃ cV' sUpd, sUpd ≤ 2 * (w.length + 2) + 4 ∧ VSimInv M w cM' cV' ∧
          DetSeg (virtualUnarySimTM M) w cBranch cV' sUpd (2 * (w.length + 2) + cM'.spaceUsed))
        (M.nextCfgs (unary (binToNat w)) cM) ((virtualUnarySimTM M).nextCfgs w cExec) := by
  set B := w.length + 2
  set m := binToNat w
  obtain ⟨vKind, t0, t1, rest, sRead, hsRead, hvSym, hh0, hc0, hs0, hh1, hc1, hs1, hEq, hSp, hRead⟩ :=
    vsim_readInput M w hInv hnh
  set cExec := vsimCfg (.run (.execStep vKind) cM.state) cV.inHead t0 t1 rest
  refine ⟨cExec, sRead, hsRead, by simp [cExec, vsimCfg], hRead, ?_⟩
  have hnhM : ¬ (cM.state = M.accept ∨ cM.state = M.reject) := hnh
  have hnhV : ¬ (cExec.state = (virtualUnarySimTM M).accept ∨
      cExec.state = (virtualUnarySimTM M).reject) := by
    simp [cExec, vsimCfg, virtualUnarySimTM]
  have hsyms : (fun j : Fin k => ((vsimTapes t0 t1 rest (Fin.natAdd 2 j)).read none).toRight M.blank) =
      (fun j : Fin k => (cM.tapes j).read M.blank) := by
    funext j
    simp only [vsimTapes_rest]
    rw [← WorkTape.read_mapToRight M.blank (rest j)]
    exact tapeEquiv_read (hEq j)
  have hnextV : (virtualUnarySimTM M).nextCfgs w cExec =
      (M.delta cM.state (inputSymAt (unary m) cM.inHead)
        (fun j => (cM.tapes j).read M.blank)).map (fun (q', dIn, mActs) =>
          let rActs : Fin k → CompSym Γ × Dir := fun j =>
            (CompSym.ofRight M.blank (mActs j).1, (mActs j).2)
          let s0 := stayCompAct (t0.read none)
          let s1 := stayCompAct (t1.read none)
          (virtualUnarySimTM M).applyTr w.length cExec
            (match dIn, vKind with
            | .right, .leftEnd => (.run .incCarry q', .stay, vsimActs s0 (none, .right) rActs)
            | .right, .one => (.run .incCarry q', .stay, vsimActs s0 (none, .right) rActs)
            | .left, .one => (.run .decBorrow q', .stay, vsimActs s0 (none, .right) rActs)
            | .left, .rightEnd => (.run .decBorrow q', .stay, vsimActs s0 (none, .right) rActs)
            | _, _ => (.run .start q', .stay, vsimActs s0 s1 rActs))) := by
    unfold StepMachine.nextCfgs
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnhV)]
    have hdelta : (virtualUnarySimTM M).delta cExec.state (inputSymAt w cExec.inHead)
        (fun i => (cExec.tapes i).read (virtualUnarySimTM M).blank) =
        (M.delta cM.state (inputSymAt (unary m) cM.inHead)
          (fun j => (cM.tapes j).read M.blank)).map (fun (q', dIn, mActs) =>
            let rActs : Fin k → CompSym Γ × Dir := fun j =>
              (CompSym.ofRight M.blank (mActs j).1, (mActs j).2)
            let s0 := stayCompAct (t0.read none)
            let s1 := stayCompAct (t1.read none)
            match dIn, vKind with
            | .right, .leftEnd => (.run .incCarry q', .stay, vsimActs s0 (none, .right) rActs)
            | .right, .one => (.run .incCarry q', .stay, vsimActs s0 (none, .right) rActs)
            | .left, .one => (.run .decBorrow q', .stay, vsimActs s0 (none, .right) rActs)
            | .left, .rightEnd => (.run .decBorrow q', .stay, vsimActs s0 (none, .right) rActs)
            | _, _ => (.run .start q', .stay, vsimActs s0 s1 rActs)) := by
      simp only [cExec, vsimCfg, virtualUnarySimTM, vsimTapes_0, vsimTapes_1, hvSym, hsyms]
      congr 1; funext ⟨q', dIn, mActs⟩; cases dIn <;> cases vKind <;> rfl
    rw [hdelta, List.map_map]
    rfl
  rw [hnextV]
  unfold StepMachine.nextCfgs
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnhM)]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.mpr ⟨rfl, fun idx hi _ => ?_⟩
  simp only [StepMachine.applyTr]
  generalize (M.delta cM.state (inputSymAt (unary m) cM.inHead)
    (fun j => (cM.tapes j).read M.blank)).get ⟨idx, hi⟩ = tr
  rcases tr with ⟨q', dIn, mActs⟩
  set cM' : Cfg Q Γ k := ⟨q', moveInput (unary m).length cM.inHead dIn,
    fun j => (cM.tapes j).update M.blank (mActs j).1 (mActs j).2⟩
  set rNew : Fin k → WorkTape (CompSym Γ) := fun j =>
    (rest j).update none (CompSym.ofRight M.blank (mActs j).1) (mActs j).2
  have hEq' : ∀ j : Fin k, TapeEquiv M.blank ((rNew j).mapToRight M.blank) (cM'.tapes j) := by
    intro j
    simp only [rNew, cM']
    rw [WorkTape.mapToRight_update]
    exact tapeEquiv_update (hEq j) (mActs j).1 (mActs j).2
  have hSp' : ∀ j : Fin k, (rNew j).space ≤ (cM'.tapes j).space := by
    intro j
    exact workTape_update_space_le none M.blank (hEq j).1 (hSp j) _ _ _
  have h0h' : (stayCompTape t0).head = 0 := (stayCompTape_spec t0).1.trans hh0
  have h0c' : CellsHoldWord (stayCompTape t0).mapToBit.cells (natToBits (m + 1)) :=
    stayCompTape_mapToBit_cells hc0
  have h0s' : (stayCompTape t0).space ≤ B := le_trans (stayCompTape_spec t0).2.2 hs0
  have hulen : (unary m).length = m := List.length_replicate
  have hmk_tapes : ∀ (a0 a1 : CompSym Γ × Dir),
      (fun i : Fin (2 + k) => (vsimTapes t0 t1 rest i).update none
        (vsimActs a0 a1 (fun j => (CompSym.ofRight M.blank (mActs j).1, (mActs j).2)) i).1
        (vsimActs a0 a1 (fun j => (CompSym.ofRight M.blank (mActs j).1, (mActs j).2)) i).2) =
      vsimTapes (t0.update none a0.1 a0.2) (t1.update none a1.1 a1.2) rNew := by
    intro a0 a1; funext i
    refine Fin.addCases ?_ ?_ i
    · intro i2; simp only [vsimTapes, vsimActs, Fin.addCases_left]
      by_cases h0 : i2 = 0 <;> simp [h0]
    · intro j; simp [vsimTapes, vsimActs, rNew]
  have hinc_case : cM.inHead < m + 1 →
      dIn = .right →
      ∃ cV' sUpd, sUpd ≤ 2 * B + 4 ∧ VSimInv M w cM' cV' ∧
        DetSeg (virtualUnarySimTM M) w
          (vsimCfg (.run .incCarry q') cV.inHead (stayCompTape t0) (t1.update none none .right) rNew)
          cV' sUpd (2 * B + cM'.spaceUsed) := by
    intro hlt hd
    have hhd_eq : cM'.inHead = cM.inHead + 1 := by simp [cM', moveInput, hulen, hd]; omega
    have ht1_upd : t1.update none none .right = ⟨1, t1.cells⟩ := by
      unfold WorkTape.update; simp [hh1, moveWork]
    have hs1_1 : (t1.update none none .right).space ≤ B := by
      rw [ht1_upd]; unfold WorkTape.space at hs1 ⊢; dsimp only; omega
    obtain ⟨cV', sUpd, hsUpd, hInv', hrun⟩ :=
      vsim_inc M w cM' cM.inHead cV.inHead hhd_eq (by omega)
        (stayCompTape t0) (t1.update none none .right) rNew
        h0h' h0c' h0s' (by rw [ht1_upd]) (by rw [ht1_upd]; exact hc1) hs1_1 hEq' hSp'
    exact ⟨cV', sUpd, by omega, hInv', hrun⟩
  have hdec_case : 1 ≤ cM.inHead →
      dIn = .left →
      ∃ cV' sUpd, sUpd ≤ 2 * B + 4 ∧ VSimInv M w cM' cV' ∧
        DetSeg (virtualUnarySimTM M) w
          (vsimCfg (.run .decBorrow q') cV.inHead (stayCompTape t0) (t1.update none none .right) rNew)
          cV' sUpd (2 * B + cM'.spaceUsed) := by
    intro hpos hd
    have hhd_eq : cM'.inHead = cM.inHead - 1 := by simp [cM', moveInput, hd]
    have ht1_upd : t1.update none none .right = ⟨1, t1.cells⟩ := by
      unfold WorkTape.update; simp [hh1, moveWork]
    have hs1_1 : (t1.update none none .right).space ≤ B := by
      rw [ht1_upd]; unfold WorkTape.space at hs1 ⊢; dsimp only; omega
    have h1 : cM.inHead = (cM.inHead - 1) + 1 := by omega
    obtain ⟨cV', sUpd, hsUpd, hInv', hrun⟩ :=
      vsim_dec M w cM' (cM.inHead - 1) cV.inHead hhd_eq (by have := hInv.inLe; omega)
        (stayCompTape t0) (t1.update none none .right) rNew
        h0h' h0c' h0s' (by rw [ht1_upd]) (by rw [ht1_upd, ← h1]; exact hc1) hs1_1 hEq' hSp'
    exact ⟨cV', sUpd, by omega, hInv', hrun⟩
  have hstay_case : cM'.inHead = cM.inHead →
      ∃ cV' sUpd, sUpd ≤ 2 * B + 4 ∧ VSimInv M w cM' cV' ∧
        DetSeg (virtualUnarySimTM M) w
          (vsimCfg (.run .start q') cV.inHead (stayCompTape t0) (stayCompTape t1) rNew)
          cV' sUpd (2 * B + cM'.spaceUsed) := by
    intro hhd_eq
    have hInv' : VSimInv M w cM' (vsimCfg (.run .start q') cV.inHead (stayCompTape t0) (stayCompTape t1) rNew) := by
      refine ⟨rfl, by rw [hhd_eq]; exact hInv.inLe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [vsimCfg, vsimTapes_0, vsimTapes_1, vsimTapes_rest]
      · exact h0h'
      · exact h0c'
      · exact h0s'
      · exact (stayCompTape_spec t1).1.trans hh1
      · rw [hhd_eq]; exact stayCompTape_mapToBit_cells hc1
      · exact le_trans (stayCompTape_spec t1).2.2 hs1
      · exact hEq'
      · exact hSp'
    have hsp := vsimCfg_space_le (st := .run .start q') (inH := cV.inHead)
      h0s' (le_trans (stayCompTape_spec t1).2.2 hs1) hSp'
    exact ⟨_, 0, by omega, hInv', (DetSeg.refl _ _ _).weakenSpace hsp⟩
  cases dIn <;> cases vKind
  · have hp0 : cM.inHead = 0 := by
      unfold VInKind.toInputSym inputSymAt at hvSym
      by_cases h0 : cM.inHead = 0
      · exact h0
      · simp only [h0, ↓reduceIte, unary, List.length_replicate] at hvSym
        by_cases h1 : cM.inHead - 1 < binToNat w <;> simp [h1] at hvSym
    simpa [cExec, cM', vsimCfg, moveInput, stayCompTape, stayCompAct, vsimTapes_0, vsimTapes_1,
      hmk_tapes, virtualUnarySimTM] using hstay_case (by simp [cM', moveInput, hp0])
  · have hpos : 1 ≤ cM.inHead := by
      unfold VInKind.toInputSym inputSymAt at hvSym
      by_cases h0 : cM.inHead = 0
      · simp [h0] at hvSym
      · omega
    simpa [cExec, cM', vsimCfg, moveInput, stayCompTape, stayCompAct, vsimTapes_0, vsimTapes_1,
      hmk_tapes, virtualUnarySimTM] using hdec_case hpos rfl
  · have hpos : 1 ≤ cM.inHead := by
      unfold VInKind.toInputSym inputSymAt at hvSym
      by_cases h0 : cM.inHead = 0
      · simp [h0] at hvSym
      · omega
    simpa [cExec, cM', vsimCfg, moveInput, stayCompTape, stayCompAct, vsimTapes_0, vsimTapes_1,
      hmk_tapes, virtualUnarySimTM] using hdec_case hpos rfl
  · simpa [cExec, cM', vsimCfg, moveInput, stayCompTape, stayCompAct, vsimTapes_0, vsimTapes_1,
      hmk_tapes, virtualUnarySimTM] using hstay_case (by simp [cM', moveInput])
  · simpa [cExec, cM', vsimCfg, moveInput, stayCompTape, stayCompAct, vsimTapes_0, vsimTapes_1,
      hmk_tapes, virtualUnarySimTM] using hstay_case (by simp [cM', moveInput])
  · simpa [cExec, cM', vsimCfg, moveInput, stayCompTape, stayCompAct, vsimTapes_0, vsimTapes_1,
      hmk_tapes, virtualUnarySimTM] using hstay_case (by simp [cM', moveInput])
  · have hp0 : cM.inHead = 0 := by
      unfold VInKind.toInputSym inputSymAt at hvSym
      by_cases h0 : cM.inHead = 0
      · exact h0
      · simp only [h0, ↓reduceIte, unary, List.length_replicate] at hvSym
        by_cases h1 : cM.inHead - 1 < binToNat w <;> simp [h1] at hvSym
    simpa [cExec, cM', vsimCfg, moveInput, stayCompTape, stayCompAct, vsimTapes_0, vsimTapes_1,
      hmk_tapes, virtualUnarySimTM] using hinc_case (by omega) rfl
  · have hlt : cM.inHead < m + 1 := by
      unfold VInKind.toInputSym inputSymAt at hvSym
      by_cases h0 : cM.inHead = 0
      · simp [h0] at hvSym
      · simp only [h0, ↓reduceIte, unary, List.length_replicate] at hvSym
        by_cases h1 : cM.inHead - 1 < binToNat w <;> [omega; simp [h1] at hvSym]
    simpa [cExec, cM', vsimCfg, moveInput, stayCompTape, stayCompAct, vsimTapes_0, vsimTapes_1,
      hmk_tapes, virtualUnarySimTM] using hinc_case hlt rfl
  · have hpm : cM.inHead = m + 1 := by
      have hle := hInv.inLe
      unfold VInKind.toInputSym inputSymAt at hvSym
      by_cases h0 : cM.inHead = 0
      · simp [h0] at hvSym
      · simp only [h0, ↓reduceIte, unary, List.length_replicate] at hvSym
        by_cases h1 : cM.inHead - 1 < binToNat w <;> [simp [h1] at hvSym; omega]
    simpa [cExec, cM', vsimCfg, moveInput, stayCompTape, stayCompAct, vsimTapes_0, vsimTapes_1,
      hmk_tapes, virtualUnarySimTM] using hstay_case (by simp [cM', moveInput, hulen, hpm])

/-- Halting simulation: if `VSimInv M w cM cV` and `M.HaltsIn (unary (binToNat w)) t cM`, then
`(virtualUnarySimTM M)` halts from `cV` within `t * (4 * (w.length + 2) + 10) + 1` steps. -/
private theorem vsim_haltsIn {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) {t : ℕ} {cM : Cfg Q Γ k}
    {cV : Cfg (VSimState Q) (CompSym Γ) (2 + k)} (hInv : VSimInv M w cM cV)
    (hH : M.HaltsIn (unary (binToNat w)) t cM) :
    (virtualUnarySimTM M).HaltsIn w (t * (4 * (w.length + 2) + 10) + 1) cV := by
  set K := 4 * (w.length + 2) + 10
  have hhalt_of : ∀ {cM' : Cfg Q Γ k} {cV' : Cfg (VSimState Q) (CompSym Γ) (2 + k)},
      VSimInv M w cM' cV' → M.isHalting cM'.state → (virtualUnarySimTM M).HaltsIn w 1 cV' := by
    intro cM' cV' hI hst
    rcases hst with hacc | hrej
    · obtain ⟨d, hnext, hdacc, _⟩ := (vsim_halt_step M w hI).1 hacc
      exact StepMachine.HaltsIn.step fun d' hd' => by
        rw [hnext, List.mem_singleton] at hd'; subst hd'; exact .halt (Or.inl hdacc)
    · obtain ⟨d, hnext, hdrej, _⟩ := (vsim_halt_step M w hI).2 hrej
      exact StepMachine.HaltsIn.step fun d' hd' => by
        rw [hnext, List.mem_singleton] at hd'; subst hd'; exact .halt (Or.inr hdrej)
  induction hH generalizing cV with
  | @halt t' cM hst =>
    exact (virtualUnarySimTM M).haltsIn_mono w (by omega) (hhalt_of hInv hst)
  | @step t' cM _ ih =>
    by_cases hst : M.isHalting cM.state
    · exact (virtualUnarySimTM M).haltsIn_mono w (by omega) (hhalt_of hInv hst)
    · obtain ⟨cExec, sRead, hsRead, _, hRead, hFor⟩ := vsim_macroStep M w hInv hst
      have hH_exec : (virtualUnarySimTM M).HaltsIn w (2 * (w.length + 2) + 5 + t' * K + 1) cExec := by
        apply StepMachine.HaltsIn.step
        intro cBr hcBr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcBr
        have hiM : i < (M.nextCfgs (unary (binToNat w)) cM).length := by rw [hFor.length_eq]; exact hi
        obtain ⟨cV', sUpd, hsUpd, hInv', hUpd⟩ := (List.forall₂_iff_get.mp hFor).2 i hiM hi
        have hH' := ih (M.nextCfgs (unary (binToNat w)) cM)[i] (List.getElem_mem hiM) hInv'
        exact (virtualUnarySimTM M).haltsIn_mono w (by omega) (hUpd.liftHaltsIn hH')
      exact (virtualUnarySimTM M).haltsIn_mono w (by rw [Nat.add_mul, Nat.one_mul]; omega)
        (hRead.liftHaltsIn hH_exec)

/-- Forward reachability lifting: every `M`-accepting run from `cM` lifts to an accepting run of
`virtualUnarySimTM M` from `cV`. -/
private theorem vsim_accepts_of_M {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) {n : ℕ} {cM dM : Cfg Q Γ k}
    {cV : Cfg (VSimState Q) (CompSym Γ) (2 + k)} (hInv : VSimInv M w cM cV)
    (hr : M.Reach (unary (binToNat w)) n cM dM) (hacc : dM.state = M.accept) :
    (virtualUnarySimTM M).Accepts w cV := by
  induction hr generalizing cV with
  | refl =>
    obtain ⟨d, hnext, hdacc, _⟩ := (vsim_halt_step M w hInv).1 hacc
    exact ⟨1, d, .step (by rw [hnext]; exact List.mem_singleton_self _) (.refl d), hdacc⟩
  | @step n' a b c hs hr' ih =>
    have hnh : ¬ M.isHalting a.state := by
      intro hst
      unfold StepMachine.nextCfgs at hs
      have hst' : a.state = M.accept ∨ a.state = M.reject := hst
      simp [hst'] at hs
    obtain ⟨cExec, sRead, _, _, hRead, hFor⟩ := vsim_macroStep M w hInv hnh
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hiV : i < ((virtualUnarySimTM M).nextCfgs w cExec).length := by rw [← hFor.length_eq]; exact hi
    obtain ⟨cV', sUpd, _, hInv', hUpd⟩ := (List.forall₂_iff_get.mp hFor).2 i hi hiV
    obtain ⟨nV, dV, hrV, hdV⟩ := ih hInv' hacc
    have hstep1 : (virtualUnarySimTM M).Reach w (sUpd + 1) cExec cV' :=
      .step (List.getElem_mem hiV) hUpd.reach
    exact ⟨sRead + (sUpd + 1) + nV, dV,
      (virtualUnarySimTM M).reach_trans w ((virtualUnarySimTM M).reach_trans w hRead.reach hstep1) hrV,
      hdV⟩

/-- Backward reachability and space projection: every configuration `eV` reachable from `cV`
(satisfying `VSimInv M w cM cV`) has space at most `2 * (w.length + 2) + S` (whenever `M` has
space bound `S` from `cM`), and if `eV.state = .accept` then `M.Accepts (unary (binToNat w)) cM`. -/
private theorem vsim_reach_proj {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (S : ℕ) :
    ∀ (n : ℕ) {cM : Cfg Q Γ k} {cV eV : Cfg (VSimState Q) (CompSym Γ) (2 + k)},
      VSimInv M w cM cV →
      M.SpaceBound (unary (binToNat w)) S cM →
      (virtualUnarySimTM M).Reach w n cV eV →
      eV.spaceUsed ≤ 2 * (w.length + 2) + S ∧
        (eV.state = .accept → M.Accepts (unary (binToNat w)) cM) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro cM cV eV hInv hS hr
    have hcM_sp : cM.spaceUsed ≤ S := hS 0 cM (.refl cM)
    by_cases hst : M.isHalting cM.state
    · have hcase : ∀ (d : Cfg (VSimState Q) (CompSym Γ) (2 + k)),
          (virtualUnarySimTM M).nextCfgs w cV = [d] →
          d.spaceUsed ≤ 2 * (w.length + 2) + cM.spaceUsed →
          (d.state = .accept ∨ d.state = .reject) →
          (d.state = .accept → M.Accepts (unary (binToNat w)) cM) →
          eV.spaceUsed ≤ 2 * (w.length + 2) + S ∧ (eV.state = .accept → M.Accepts (unary (binToNat w)) cM) := by
        intro d hnext hdsp hdhl hdacc
        cases hr with
        | refl =>
          refine ⟨?_, fun h => by rw [hInv.st] at h; cases h⟩
          rw [vsimCfg_of_inv hInv]
          have := vsimCfg_space_le (st := .run .start cM.state) (inH := cV.inHead) hInv.t0Space hInv.t1Space hInv.restSp
          omega
        | @step n' _ b' _ hs hr' =>
          rw [hnext, List.mem_singleton] at hs; subst b'
          cases hr' with
          | refl => exact ⟨by omega, hdacc⟩
          | @step _ _ b'' _ hs' _ =>
            unfold StepMachine.nextCfgs at hs'
            rcases hdhl with h1 | h1 <;> simp [virtualUnarySimTM, h1] at hs'
      rcases hst with hacc | hrej
      · obtain ⟨d, hnext, hdacc, hdsp⟩ := (vsim_halt_step M w hInv).1 hacc
        exact hcase d hnext hdsp (Or.inl hdacc) (fun _ => ⟨0, cM, .refl cM, hacc⟩)
      · obtain ⟨d, hnext, hdrej, hdsp⟩ := (vsim_halt_step M w hInv).2 hrej
        exact hcase d hnext hdsp (Or.inr hdrej) (fun h => by rw [hdrej] at h; cases h)
    · obtain ⟨cExec, sRead, _, hExecNe, hRead, hFor⟩ := vsim_macroStep M w hInv hst
      rcases hRead.splitReach hr with ⟨hle, hsp, hnx⟩ | ⟨hle, hr_exec⟩
      · refine ⟨by omega, fun hacc => ?_⟩
        by_cases hlt : n < sRead
        · obtain ⟨e', he'⟩ := hnx hlt
          unfold StepMachine.nextCfgs at he'
          simp [virtualUnarySimTM, hacc] at he'
        · have hne : n = sRead := by omega
          have heq : eV = cExec := (hRead.det n hle eV hr).2.1 hne
          rw [heq] at hacc
          exact absurd hacc hExecNe
      · generalize hrem : n - sRead = rem at hr_exec
        cases hr_exec with
        | refl =>
          have hsp := (hRead.det sRead (le_refl _) eV hRead.reach).1
          exact ⟨by omega, fun hacc => absurd hacc hExecNe⟩
        | @step n' _ cBr _ hs hr_br =>
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
          have hiM : i < (M.nextCfgs (unary (binToNat w)) cM).length := by rw [hFor.length_eq]; exact hi
          set cM' := (M.nextCfgs (unary (binToNat w)) cM)[i]
          have hcM'_mem : cM' ∈ M.nextCfgs (unary (binToNat w)) cM := List.getElem_mem hiM
          have hS' : M.SpaceBound (unary (binToNat w)) S cM' := fun r d hrd =>
            hS (r + 1) d (.step hcM'_mem hrd)
          have hcM'_sp : cM'.spaceUsed ≤ S := hS' 0 cM' (.refl cM')
          obtain ⟨cV', sUpd, _, hInv', hUpd⟩ := (List.forall₂_iff_get.mp hFor).2 i hiM hi
          rcases hUpd.splitReach hr_br with ⟨hle2, hsp2, hnx2⟩ | ⟨hle2, hr_v'⟩
          · have hsp2' : eV.spaceUsed ≤ 2 * (w.length + 2) + cM'.spaceUsed := hsp2
            refine ⟨by omega, fun hacc => ?_⟩
            by_cases hlt2 : n' < sUpd
            · obtain ⟨e', he'⟩ := hnx2 hlt2
              unfold StepMachine.nextCfgs at he'
              simp [virtualUnarySimTM, hacc] at he'
            · have heq : eV = cV' := (hUpd.det n' hle2 eV hr_br).2.1 (by omega)
              rw [heq, hInv'.st] at hacc; cases hacc
          · have hlt_n : n' - sUpd < n := by omega
            obtain ⟨hsp_rec, hacc_rec⟩ := ih (n' - sUpd) hlt_n hInv' hS' hr_v'
            refine ⟨hsp_rec, fun hacc => ?_⟩
            obtain ⟨m', d', hrd', hdacc'⟩ := hacc_rec hacc
            exact ⟨m' + 1, d', .step hcM'_mem hrd', hdacc'⟩

/-- **Time-Bounded Specification of `virtualUnarySimTM M`:**
If `M` decides `toTally L` in time `T₂`, then `virtualUnarySimTM M` decides `L` in time `T₁`
whenever `2 * |w| + 4 + T₂(binToNat w) * (4 * |w| + 18) ≤ T₁(|w|)`. -/
theorem virtualUnarySimTM_decidesInTime {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) {T₂ T₁ : ℕ → ℕ} {L : Language}
    (hM : M.DecidesInTime T₂ (toTally L))
    (hBound : ∀ w : Word,
      2 * w.length + 4 + T₂ (binToNat w) * (4 * (w.length + 2) + 10) ≤ T₁ w.length) :
    (virtualUnarySimTM M).DecidesInTime T₁ L := by
  intro w
  obtain ⟨cV₀, hInv₀, hInit⟩ := vsim_init M w
  obtain ⟨hH₂, hA₂⟩ := hM (unary (binToNat w))
  have hulen : (unary (binToNat w)).length = binToNat w := List.length_replicate
  rw [hulen] at hH₂ hA₂
  have hH_v0 := vsim_haltsIn M w hInv₀ hH₂
  have hH_full : (virtualUnarySimTM M).HaltsIn w (T₁ w.length) (virtualUnarySimTM M).init :=
    (virtualUnarySimTM M).haltsIn_mono w (by have := hBound w; omega) (hInit.liftHaltsIn hH_v0)
  refine ⟨hH_full, ?_⟩
  rw [StepMachine.acceptsIn_iff_accepts_of_haltsIn hH_full,
      mem_toTally_iff L w, ← hA₂, StepMachine.acceptsIn_iff_accepts_of_haltsIn hH₂]
  constructor
  · rintro ⟨n, eV, hr, hacc⟩
    rcases hInit.splitReach hr with ⟨hle, _, hnx⟩ | ⟨_, hr₀⟩
    · by_cases hlt : n < 2 * w.length + 3
      · obtain ⟨e', he'⟩ := hnx hlt
        unfold StepMachine.nextCfgs at he'
        simp [virtualUnarySimTM, hacc] at he'
      · have heq : eV = cV₀ := (hInit.det n hle eV hr).2.1 (by omega)
        rw [heq, hInv₀.st] at hacc; cases hacc
    · have hS₂ : M.SpaceBound (unary (binToNat w)) (T₂ (binToNat w) * k) M.init := by
        intro r d hrd
        have hr_le := StepMachine.reach_le_of_haltsIn hH₂ hrd
        have hsp := M.spaceUsed_reach_le _ hrd
        rw [StepMachine.init_spaceUsed, Nat.zero_add] at hsp
        exact le_trans hsp (Nat.mul_le_mul_right k hr_le)
      exact (vsim_reach_proj M w (T₂ (binToNat w) * k) _ hInv₀ hS₂ hr₀).2 hacc
  · rintro ⟨n, dM, hrM, hdacc⟩
    obtain ⟨nV, dV, hrV, hdV⟩ := vsim_accepts_of_M M w hInv₀ hrM hdacc
    exact ⟨2 * w.length + 3 + nV, dV, (virtualUnarySimTM M).reach_trans w hInit.reach hrV, hdV⟩

/-- **Space-Bounded Specification of `virtualUnarySimTM M`:**
If `M` decides `toTally L` in space `S₂`, then `virtualUnarySimTM M` decides `L` in space `S₁`
whenever `2 * (|w| + 2) + S₂(binToNat w) ≤ S₁(|w|)`. -/
theorem virtualUnarySimTM_decidesInSpace {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {k : ℕ}
    (M : StepMachine Q Γ k) {S₂ S₁ : ℕ → ℕ} {L : Language}
    (hM : M.DecidesInSpace S₂ (toTally L))
    (hBound : ∀ w : Word, 2 * (w.length + 2) + S₂ (binToNat w) ≤ S₁ w.length) :
    (virtualUnarySimTM M).DecidesInSpace S₁ L := by
  intro w
  obtain ⟨cV₀, hInv₀, hInit⟩ := vsim_init M w
  obtain ⟨⟨t₂, hH₂⟩, hS₂, hA₂⟩ := hM (unary (binToNat w))
  have hulen : (unary (binToNat w)).length = binToNat w := List.length_replicate
  rw [hulen] at hS₂
  refine ⟨⟨2 * w.length + 3 + (t₂ * (4 * (w.length + 2) + 10) + 1),
      hInit.liftHaltsIn (vsim_haltsIn M w hInv₀ hH₂)⟩, ?_, ?_⟩
  · intro n eV hr
    have hbw := hBound w
    rcases hInit.splitReach hr with ⟨_, hsp, _⟩ | ⟨_, hr₀⟩
    · omega
    · have := (vsim_reach_proj M w (S₂ (binToNat w)) _ hInv₀ hS₂ hr₀).1
      omega
  · rw [mem_toTally_iff L w, ← hA₂]
    constructor
    · rintro ⟨n, eV, hr, hacc⟩
      rcases hInit.splitReach hr with ⟨hle, _, hnx⟩ | ⟨_, hr₀⟩
      · by_cases hlt : n < 2 * w.length + 3
        · obtain ⟨e', he'⟩ := hnx hlt
          unfold StepMachine.nextCfgs at he'
          simp [virtualUnarySimTM, hacc] at he'
        · have heq : eV = cV₀ := (hInit.det n hle eV hr).2.1 (by omega)
          rw [heq, hInv₀.st] at hacc; cases hacc
      · exact (vsim_reach_proj M w (S₂ (binToNat w)) _ hInv₀ hS₂ hr₀).2 hacc
    · rintro ⟨n, dM, hrM, hdacc⟩
      obtain ⟨nV, dV, hrV, hdV⟩ := vsim_accepts_of_M M w hInv₀ hrM hdacc
      exact ⟨2 * w.length + 3 + nV, dV, (virtualUnarySimTM M).reach_trans w hInit.reach hrV, hdV⟩

/-! ## Section 2: Flagship Theorem 2 — Exact Exponential-Tally Correspondences -/

/-- Shared arithmetic bound for `E/NE → P/NP(toTally)`. -/
private theorem tally_forward_exp_to_poly_bound (c d : ℕ) (u : Word) :
    8 * u.length + 12 + 1 +
      (match (if isUnaryWord u then some (natToBin u.length) else none) with
       | some v => d * (2 ^ (c * (v.length + 1)) + 1)
       | none => 0) ≤
    (d * (2 ^ c + 1) + 13) * ((u.length + 1) ^ (c + 1) + 1) := by
  have hlin : u.length + 1 ≤ (u.length + 1) ^ (c + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos u.length) (Nat.succ_le_succ (Nat.zero_le c))
  cases hu : isUnaryWord u with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have := Nat.mul_le_mul_right ((u.length + 1) ^ (c + 1) + 1) (show 13 ≤ d * (2 ^ c + 1) + 13 by omega); omega
  | true =>
    simp only [↓reduceIte]; rw [natToBin_length]
    have hpow_log : 2 ^ Nat.log 2 (u.length + 1) ≤ u.length + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero u.length)
    have hexp : 2 ^ (c * (Nat.log 2 (u.length + 1) + 1)) ≤ 2 ^ c * (u.length + 1) ^ c := by
      calc 2 ^ (c * (Nat.log 2 (u.length + 1) + 1)) = 2 ^ (c * Nat.log 2 (u.length + 1)) * 2 ^ c := by
              rw [Nat.mul_add, Nat.mul_one, pow_add]
        _ = 2 ^ c * (2 ^ Nat.log 2 (u.length + 1)) ^ c := by rw [Nat.mul_comm, Nat.mul_comm c, pow_mul]
        _ ≤ 2 ^ c * (u.length + 1) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_log c)
    have hmul1 : 2 ^ c * (u.length + 1) ^ c ≤ 2 ^ c * (u.length + 1) ^ (c + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ c))
    have hstep1 : 2 ^ (c * (Nat.log 2 (u.length + 1) + 1)) + 1 ≤
        (2 ^ c + 1) * ((u.length + 1) ^ (c + 1) + 1) := by
      have hle : 2 ^ (c * (Nat.log 2 (u.length + 1) + 1)) ≤ 2 ^ c * (u.length + 1) ^ (c + 1) :=
        le_trans hexp hmul1
      have hmul : 2 ^ c * (u.length + 1) ^ (c + 1) + 1 ≤ (2 ^ c + 1) * ((u.length + 1) ^ (c + 1) + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      omega
    have h2 : d * (2 ^ (c * (Nat.log 2 (u.length + 1) + 1)) + 1) ≤
        d * (2 ^ c + 1) * ((u.length + 1) ^ (c + 1) + 1) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left d hstep1
    calc 8 * u.length + 12 + 1 + d * (2 ^ (c * (Nat.log 2 (u.length + 1) + 1)) + 1)
        ≤ 13 * ((u.length + 1) ^ (c + 1) + 1) + d * (2 ^ c + 1) * ((u.length + 1) ^ (c + 1) + 1) :=
          Nat.add_le_add (by omega) h2
      _ = (d * (2 ^ c + 1) + 13) * ((u.length + 1) ^ (c + 1) + 1) := by rw [← Nat.add_mul, Nat.add_comm 13]

/-- Shared arithmetic bound for `P/NP(toTally) → E/NE` via `virtualUnarySimTM`. -/
private theorem tally_backward_poly_to_exp_bound (p d : ℕ) (w : Word) :
    2 * w.length + 4 + (d * ((binToNat w + 1) ^ p + 1)) * (4 * (w.length + 2) + 10) ≤
    (36 * d + 4) * (2 ^ ((p + 1) * (w.length + 1)) + 1) := by
  have hpow_p : (binToNat w + 1) ^ p ≤ 2 ^ (p * (w.length + 1)) := by
    calc (binToNat w + 1) ^ p ≤ (2 ^ (w.length + 1)) ^ p :=
            Nat.pow_le_pow_left (le_of_lt (binToNat_succ_lt_two_pow w)) p
      _ = 2 ^ (p * (w.length + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hpow_pos : 1 ≤ 2 ^ (p * (w.length + 1)) := Nat.one_le_pow _ 2 (by omega)
  have hlin_pow : w.length + 1 ≤ 2 ^ (w.length + 1) := succ_le_two_pow_succ w.length
  have hprod : ((binToNat w + 1) ^ p + 1) * (4 * (w.length + 2) + 10) ≤ 36 * 2 ^ ((p + 1) * (w.length + 1)) := by
    have hexp_eq : p * (w.length + 1) + (w.length + 1) = (p + 1) * (w.length + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    calc ((binToNat w + 1) ^ p + 1) * (4 * (w.length + 2) + 10)
        ≤ (2 * 2 ^ (p * (w.length + 1))) * (18 * 2 ^ (w.length + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 36 * (2 ^ (p * (w.length + 1)) * 2 ^ (w.length + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ _), ← Nat.mul_assoc]
      _ = 36 * 2 ^ ((p + 1) * (w.length + 1)) := by rw [← pow_add, hexp_eq]
  have hterm2 : (d * ((binToNat w + 1) ^ p + 1)) * (4 * (w.length + 2) + 10) ≤
      (36 * d) * (2 ^ ((p + 1) * (w.length + 1)) + 1) := by
    calc (d * ((binToNat w + 1) ^ p + 1)) * (4 * (w.length + 2) + 10)
        ≤ d * (36 * 2 ^ ((p + 1) * (w.length + 1))) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left d hprod
      _ ≤ (36 * d) * (2 ^ ((p + 1) * (w.length + 1)) + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm d 36]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hpow1 : 2 ^ (w.length + 1) ≤ 2 ^ ((p + 1) * (w.length + 1)) :=
    Nat.pow_le_pow_right (by omega) (by simpa using Nat.mul_le_mul_right (w.length + 1) (Nat.succ_pos p))
  calc 2 * w.length + 4 + (d * ((binToNat w + 1) ^ p + 1)) * (4 * (w.length + 2) + 10)
      ≤ 4 * (2 ^ ((p + 1) * (w.length + 1)) + 1) + (36 * d) * (2 ^ ((p + 1) * (w.length + 1)) + 1) :=
        Nat.add_le_add (by omega) hterm2
    _ = (36 * d + 4) * (2 ^ ((p + 1) * (w.length + 1)) + 1) := by rw [← Nat.add_mul, Nat.add_comm 4]

/-- **Book (1974), Exponential-Tally Correspondence (`E ↔ P`):**
A binary language `L` lies in `E = DTIME(2^{O(n)})` if and only if `toTally L ∈ P`. -/
theorem inE_iff_toTally_inP (L : Language) : InE L ↔ InP (toTally L) := by
  constructor
  · rintro ⟨c, d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hDet, hM⟩
    exact ⟨c + 1, d * (2 ^ c + 1) + 13, by omega, _, _, inferInstance, inferInstance,
      inferInstance, inferInstance, _, composeTransducer natToBinTM M,
      composeTransducer_isDet natToBinTM_isDet hDet,
      composeTransducer_decidesInTime natToBinTM M (fun m => 8 * m + 12)
        (fun m => Nat.log 2 (m + 1) + 2) _ _ _ _ _ natToBinTM_spec hM
        (toTally_eq_match_natToBin L) (tally_forward_exp_to_poly_bound c d)⟩
  · rintro ⟨p, d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hDet, hM⟩
    exact ⟨p + 1, 36 * d + 4, by omega, _, _, inferInstance, inferInstance, inferInstance,
      inferInstance, _, virtualUnarySimTM M, virtualUnarySimTM_isDet hDet,
      virtualUnarySimTM_decidesInTime M hM (tally_backward_poly_to_exp_bound p d)⟩

/-- **Book (1974), Nondeterministic Exponential-Tally Correspondence (`NE ↔ NP`):**
A binary language `L` lies in `NE = NTIME(2^{O(n)})` if and only if `toTally L ∈ NP`. -/
theorem inNE_iff_toTally_inNP (L : Language) : InNE L ↔ InNP (toTally L) := by
  constructor
  · rintro ⟨c, d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩
    exact ⟨c + 1, d * (2 ^ c + 1) + 13, by omega, _, _, inferInstance, inferInstance,
      inferInstance, inferInstance, _, composeTransducer natToBinTM M,
      composeTransducer_decidesInTime natToBinTM M (fun m => 8 * m + 12)
        (fun m => Nat.log 2 (m + 1) + 2) _ _ _ _ _ natToBinTM_spec hM
        (toTally_eq_match_natToBin L) (tally_forward_exp_to_poly_bound c d)⟩
  · rintro ⟨p, d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩
    exact ⟨p + 1, 36 * d + 4, by omega, _, _, inferInstance, inferInstance, inferInstance,
      inferInstance, _, virtualUnarySimTM M,
      virtualUnarySimTM_decidesInTime M hM (tally_backward_poly_to_exp_bound p d)⟩

/-- Shared arithmetic bound for `EXP/NEXP → QP/NQP(toTally)`. -/
private theorem tally_forward_expPoly_to_qp_bound (p d : ℕ) (u : Word) :
    8 * u.length + 12 + 1 +
      (match (if isUnaryWord u then some (natToBin u.length) else none) with
       | some v => d * (2 ^ ((v.length + 1) ^ p) + 1)
       | none => 0) ≤
    (d + 13) * (2 ^ ((Nat.log 2 (u.length + 2) + 1) ^ (p + 1)) + 1) := by
  have hlin : u.length + 1 ≤ 2 ^ ((Nat.log 2 (u.length + 2) + 1) ^ (p + 1)) := by
    have h1 : u.length + 2 < 2 ^ (Nat.log 2 (u.length + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (u.length + 2)
    have h2 : Nat.log 2 (u.length + 2) + 1 ≤ (Nat.log 2 (u.length + 2) + 1) ^ (p + 1) := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos (Nat.log 2 (u.length + 2)))
        (Nat.succ_le_succ (Nat.zero_le p))
    exact le_of_lt (lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) h2))
  cases hu : isUnaryWord u with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hmul : 13 * (2 ^ ((Nat.log 2 (u.length + 2) + 1) ^ (p + 1)) + 1) ≤
        (d + 13) * (2 ^ ((Nat.log 2 (u.length + 2) + 1) ^ (p + 1)) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  | true =>
    simp only [↓reduceIte]
    rw [natToBin_length]
    have hlog : Nat.log 2 (u.length + 1) + 1 ≤ Nat.log 2 (u.length + 2) + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right (Nat.le_succ _)) 1
    have hpow : (Nat.log 2 (u.length + 1) + 1) ^ p ≤ (Nat.log 2 (u.length + 2) + 1) ^ (p + 1) :=
      le_trans (Nat.pow_le_pow_left hlog p) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ p))
    have h2 : d * (2 ^ ((Nat.log 2 (u.length + 1) + 1) ^ p) + 1) ≤
        d * (2 ^ ((Nat.log 2 (u.length + 2) + 1) ^ (p + 1)) + 1) :=
      Nat.mul_le_mul_left d (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hpow) 1)
    have h1 : 8 * u.length + 12 + 1 ≤ 13 * (2 ^ ((Nat.log 2 (u.length + 2) + 1) ^ (p + 1)) + 1) := by
      omega
    calc 8 * u.length + 12 + 1 + d * (2 ^ ((Nat.log 2 (u.length + 1) + 1) ^ p) + 1)
        ≤ 13 * (2 ^ ((Nat.log 2 (u.length + 2) + 1) ^ (p + 1)) + 1) +
          d * (2 ^ ((Nat.log 2 (u.length + 2) + 1) ^ (p + 1)) + 1) := Nat.add_le_add h1 h2
      _ = (d + 13) * (2 ^ ((Nat.log 2 (u.length + 2) + 1) ^ (p + 1)) + 1) := by
          rw [← Nat.add_mul, Nat.add_comm 13 d]

/-- Auxiliary bound `Nat.log 2 (binToNat w + 2) ≤ w.length + 1`. -/
private theorem log_binToNat_add_two_le (w : Word) :
    Nat.log 2 (binToNat w + 2) ≤ w.length + 1 := by
  apply Nat.lt_succ_iff.mp
  apply Nat.log_lt_of_lt_pow (by omega)
  have h1 : binToNat w + 1 < 2 ^ (w.length + 1) := binToNat_succ_lt_two_pow w
  have h2 : 2 ^ (w.length + 1) < 2 ^ (w.length + 2) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  omega

/-- Shared arithmetic bound for `QP/NQP(toTally) → EXP/NEXP` via `virtualUnarySimTM`. -/
private theorem tally_backward_qp_to_expPoly_bound (p d : ℕ) (w : Word) :
    2 * w.length + 4 +
      (d * (2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p) + 1)) * (4 * (w.length + 2) + 10) ≤
    (36 * d * 2 ^ (2 ^ p + 2) + 4) * (2 ^ ((w.length + 1) ^ (p + 2 ^ p + 2)) + 1) := by
  set K := p + 2 ^ p + 2
  have hlog : Nat.log 2 (binToNat w + 2) + 1 ≤ 2 * (w.length + 1) := by
    have := log_binToNat_add_two_le w; omega
  have hexp_le : (Nat.log 2 (binToNat w + 2) + 1) ^ p + (w.length + 1) ≤
      (2 ^ p + 2) + (w.length + 1) ^ K := by
    have h1 : (Nat.log 2 (binToNat w + 2) + 1) ^ p ≤ 2 ^ p + (w.length + 1) ^ (p + 2 ^ p) :=
      le_trans (Nat.pow_le_pow_left hlog p)
        (by rw [Nat.mul_pow]; exact const_mul_pow_le_const_add_pow (2 ^ p) p w.length)
    have h2 : (w.length + 1) ^ (p + 2 ^ p) + (w.length + 1) ≤ 2 * (w.length + 1) ^ (p + 2 ^ p + 1) := by
      have ha : (w.length + 1) ^ (p + 2 ^ p) ≤ (w.length + 1) ^ (p + 2 ^ p + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
      have hb : w.length + 1 ≤ (w.length + 1) ^ (p + 2 ^ p + 1) := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.succ_pos (p + 2 ^ p))
      omega
    have h3 : 2 * (w.length + 1) ^ (p + 2 ^ p + 1) ≤ 2 + (w.length + 1) ^ K := by
      by_cases hw : w.length = 0
      · simp [hw]
      · have hle : 2 ≤ w.length + 1 := by omega
        calc 2 * (w.length + 1) ^ (p + 2 ^ p + 1)
            ≤ (w.length + 1) * (w.length + 1) ^ (p + 2 ^ p + 1) := Nat.mul_le_mul_right _ hle
          _ = (w.length + 1) ^ K := by rw [Nat.mul_comm, ← pow_succ]
          _ ≤ 2 + (w.length + 1) ^ K := Nat.le_add_left _ _
    omega
  have hpow_pos : 1 ≤ 2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p) := Nat.one_le_pow _ 2 (by omega)
  have hlin_pow : w.length + 1 ≤ 2 ^ (w.length + 1) := succ_le_two_pow_succ w.length
  have hfac : 4 * (w.length + 2) + 10 ≤ 18 * 2 ^ (w.length + 1) := by omega
  have hprod : (2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p) + 1) * (4 * (w.length + 2) + 10) ≤
      36 * 2 ^ (2 ^ p + 2) * 2 ^ ((w.length + 1) ^ K) := by
    calc (2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p) + 1) * (4 * (w.length + 2) + 10)
        ≤ (2 * 2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p)) * (18 * 2 ^ (w.length + 1)) :=
          Nat.mul_le_mul (by omega) hfac
      _ = 36 * (2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p) * 2 ^ (w.length + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ _), ← Nat.mul_assoc]
      _ = 36 * 2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p + (w.length + 1)) := by rw [← pow_add]
      _ ≤ 36 * 2 ^ ((2 ^ p + 2) + (w.length + 1) ^ K) :=
          Nat.mul_le_mul_left 36 (Nat.pow_le_pow_right (by omega) hexp_le)
      _ = 36 * 2 ^ (2 ^ p + 2) * 2 ^ ((w.length + 1) ^ K) := by rw [pow_add, Nat.mul_assoc]
  have hterm2 : (d * (2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p) + 1)) * (4 * (w.length + 2) + 10) ≤
      (36 * d * 2 ^ (2 ^ p + 2)) * (2 ^ ((w.length + 1) ^ K) + 1) := by
    calc (d * (2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p) + 1)) * (4 * (w.length + 2) + 10)
        = d * ((2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p) + 1) * (4 * (w.length + 2) + 10)) :=
          Nat.mul_assoc _ _ _
      _ ≤ d * (36 * 2 ^ (2 ^ p + 2) * 2 ^ ((w.length + 1) ^ K)) := Nat.mul_le_mul_left d hprod
      _ = (36 * d * 2 ^ (2 ^ p + 2)) * 2 ^ ((w.length + 1) ^ K) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm d 36]
      _ ≤ (36 * d * 2 ^ (2 ^ p + 2)) * (2 ^ ((w.length + 1) ^ K) + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hpow1 : 2 ^ (w.length + 1) ≤ 2 ^ ((w.length + 1) ^ K) := by
    apply Nat.pow_le_pow_right (by omega)
    simpa using Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.succ_pos (p + 2 ^ p + 1))
  have hterm1 : 2 * w.length + 4 ≤ 4 * (2 ^ ((w.length + 1) ^ K) + 1) := by omega
  calc 2 * w.length + 4 +
        (d * (2 ^ ((Nat.log 2 (binToNat w + 2) + 1) ^ p) + 1)) * (4 * (w.length + 2) + 10)
      ≤ 4 * (2 ^ ((w.length + 1) ^ K) + 1) +
        (36 * d * 2 ^ (2 ^ p + 2)) * (2 ^ ((w.length + 1) ^ K) + 1) := Nat.add_le_add hterm1 hterm2
    _ = (36 * d * 2 ^ (2 ^ p + 2) + 4) * (2 ^ ((w.length + 1) ^ K) + 1) := by
        rw [← Nat.add_mul, Nat.add_comm 4]

/-- **Book (1974), Deterministic Exponential-Quasipolynomial Tally Correspondence (`EXP ↔ QP`):**
`L ∈ EXP` if and only if `toTally L ∈ QP`. -/
theorem inEXP_iff_toTally_inQP (L : Language) : InEXP L ↔ InQP (toTally L) := by
  constructor
  · rintro ⟨p, d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hDet, hM⟩
    exact ⟨p + 1, d + 13, by omega, _, _, inferInstance, inferInstance, inferInstance,
      inferInstance, _, composeTransducer natToBinTM M,
      composeTransducer_isDet natToBinTM_isDet hDet,
      composeTransducer_decidesInTime natToBinTM M (fun m => 8 * m + 12)
        (fun m => Nat.log 2 (m + 1) + 2) _ _ _ _ _ natToBinTM_spec hM
        (toTally_eq_match_natToBin L) (tally_forward_expPoly_to_qp_bound p d)⟩
  · rintro ⟨p, d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hDet, hM⟩
    exact ⟨p + 2 ^ p + 2, 36 * d * 2 ^ (2 ^ p + 2) + 4, by omega, _, _, inferInstance,
      inferInstance, inferInstance, inferInstance, _, virtualUnarySimTM M,
      virtualUnarySimTM_isDet hDet,
      virtualUnarySimTM_decidesInTime M hM (tally_backward_qp_to_expPoly_bound p d)⟩

/-- **Book (1974), Nondeterministic Exponential-Quasipolynomial Tally Correspondence (`NEXP ↔ NQP`):**
`L ∈ NEXP` if and only if `toTally L ∈ NQP`. -/
theorem inNEXP_iff_toTally_inNQP (L : Language) : InNEXP L ↔ InNQP (toTally L) := by
  constructor
  · rintro ⟨p, d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩
    exact ⟨p + 1, d + 13, by omega, _, _, inferInstance, inferInstance, inferInstance,
      inferInstance, _, composeTransducer natToBinTM M,
      composeTransducer_decidesInTime natToBinTM M (fun m => 8 * m + 12)
        (fun m => Nat.log 2 (m + 1) + 2) _ _ _ _ _ natToBinTM_spec hM
        (toTally_eq_match_natToBin L) (tally_forward_expPoly_to_qp_bound p d)⟩
  · rintro ⟨p, d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩
    exact ⟨p + 2 ^ p + 2, 36 * d * 2 ^ (2 ^ p + 2) + 4, by omega, _, _, inferInstance,
      inferInstance, inferInstance, inferInstance, _, virtualUnarySimTM M,
      virtualUnarySimTM_decidesInTime M hM (tally_backward_qp_to_expPoly_bound p d)⟩

/-- Shared arithmetic bound for `LINSPACE/NLINSPACE → LOGSPACE/NL(toTally)`. -/
private theorem tally_forward_lin_to_log_bound (d : ℕ) (u : Word) :
    2 * (Nat.log 2 (u.length + 1) + 2) + 1 +
      (match (if isUnaryWord u then some (natToBin u.length) else none) with
       | some v => d * (v.length + 1 + 1)
       | none => 0) ≤
    (d + 5) * (Nat.log 2 (u.length + 2) + 1 + 1) := by
  have hlog_mono : Nat.log 2 (u.length + 1) ≤ Nat.log 2 (u.length + 2) :=
    Nat.log_mono_right (Nat.le_succ _)
  cases hu : isUnaryWord u with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hmul : 5 * (Nat.log 2 (u.length + 2) + 1 + 1) ≤
        (d + 5) * (Nat.log 2 (u.length + 2) + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  | true =>
    simp only [↓reduceIte]
    have hlen : (natToBin u.length).length = Nat.log 2 (u.length + 1) := natToBin_length u.length
    have hdm : d * ((natToBin u.length).length + 1 + 1) ≤ d * (Nat.log 2 (u.length + 2) + 1 + 1) := by
      rw [hlen]; exact Nat.mul_le_mul_left d (by omega)
    have h1 : 2 * (Nat.log 2 (u.length + 1) + 2) + 1 ≤ 5 * (Nat.log 2 (u.length + 2) + 1 + 1) := by
      omega
    calc 2 * (Nat.log 2 (u.length + 1) + 2) + 1 + d * ((natToBin u.length).length + 1 + 1)
        ≤ 5 * (Nat.log 2 (u.length + 2) + 1 + 1) + d * (Nat.log 2 (u.length + 2) + 1 + 1) :=
          Nat.add_le_add h1 hdm
      _ = (d + 5) * (Nat.log 2 (u.length + 2) + 1 + 1) := by rw [← Nat.add_mul, Nat.add_comm 5 d]

/-- Shared arithmetic bound for `LOGSPACE/NL(toTally) → LINSPACE/NLINSPACE`. -/
private theorem tally_backward_log_to_lin_bound (d : ℕ) (w : Word) :
    2 * (w.length + 2) + d * (Nat.log 2 (binToNat w + 2) + 1 + 1) ≤
    (2 * d + 2) * (w.length + 1 + 1) := by
  have hlog : Nat.log 2 (binToNat w + 2) ≤ w.length + 1 := log_binToNat_add_two_le w
  have hdm : d * (Nat.log 2 (binToNat w + 2) + 1 + 1) ≤ (2 * d) * (w.length + 1 + 1) := by
    calc d * (Nat.log 2 (binToNat w + 2) + 1 + 1)
        ≤ d * (2 * (w.length + 1 + 1)) := Nat.mul_le_mul_left d (by omega)
      _ = (2 * d) * (w.length + 1 + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm d 2]
  calc 2 * (w.length + 2) + d * (Nat.log 2 (binToNat w + 2) + 1 + 1)
      ≤ 2 * (w.length + 1 + 1) + (2 * d) * (w.length + 1 + 1) := Nat.add_le_add (by omega) hdm
    _ = (2 * d + 2) * (w.length + 1 + 1) := by rw [← Nat.add_mul, Nat.add_comm 2]

/-- **Book (1974), Deterministic Linear-Space vs Log-Space Tally Correspondence (`LINSPACE ↔ L`):**
A binary language `L` lies in `LINSPACE = DSPACE(O(n))` if and only if `toTally L ∈ LOGSPACE`. -/
theorem inLinSpace_iff_toTally_inLogSpace (L : Language) : InLINSPACE L ↔ InLOGSPACE (toTally L) := by
  constructor
  · rintro ⟨d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hDet, hM⟩
    exact ⟨d + 5, by omega, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      _, composeTransducer natToBinTM M, composeTransducer_isDet natToBinTM_isDet hDet,
      composeTransducer_decidesInSpace natToBinTM M (fun m => 8 * m + 12)
        (fun m => Nat.log 2 (m + 1) + 2) _ _ _ _ _ natToBinTM_spec hM
        (toTally_eq_match_natToBin L) (tally_forward_lin_to_log_bound d)⟩
  · rintro ⟨d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hDet, hM⟩
    exact ⟨2 * d + 2, by omega, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      _, virtualUnarySimTM M, virtualUnarySimTM_isDet hDet,
      virtualUnarySimTM_decidesInSpace M hM (tally_backward_log_to_lin_bound d)⟩

/-- **Book (1974), Nondeterministic Linear-Space vs Log-Space Tally Correspondence (`NLINSPACE ↔ NL`):**
A binary language `L` lies in `NLINSPACE = NSPACE(O(n))` if and only if `toTally L ∈ NL`. -/
theorem inNLinSpace_iff_toTally_inNL (L : Language) : InNLINSPACE L ↔ InNL (toTally L) := by
  constructor
  · rintro ⟨d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩
    exact ⟨d + 5, by omega, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      _, composeTransducer natToBinTM M,
      composeTransducer_decidesInSpace natToBinTM M (fun m => 8 * m + 12)
        (fun m => Nat.log 2 (m + 1) + 2) _ _ _ _ _ natToBinTM_spec hM
        (toTally_eq_match_natToBin L) (tally_forward_lin_to_log_bound d)⟩
  · rintro ⟨d, hd, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩
    exact ⟨2 * d + 2, by omega, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      _, virtualUnarySimTM M,
      virtualUnarySimTM_decidesInSpace M hM (tally_backward_log_to_lin_bound d)⟩

/-! ## Section 3: Flagship Theorem 1 — General Upward Translational / Padding Lemmas -/

/-- Helper relating `padLang` to the `unpad_transducer` output function. -/
private theorem padLang_eq_match_unpad (pad : ℕ → ℕ) (L : Language) (u : Word) :
    padLang pad L u =
      match (match stripPad u with
             | some w => if u.length = pad w.length then some w else none
             | none => none) with
      | some v => L v
      | none => false := by
  unfold padLang
  cases stripPad u with
  | none => rfl
  | some w =>
    by_cases hlen : u.length = pad w.length
    · simp [hlen]
    · simp [hlen]

/-- Shared arithmetic helper for linear-overhead padding bounds. -/
private theorem pad_lin_overhead (c₁ a m fm : ℕ) (h : m ≤ a * (fm + 1)) :
    c₁ * (m + 1) + 1 ≤ (c₁ * (a + 1) + 1) * (fm + 1) := by
  have hstep : m + 1 ≤ (a + 1) * (fm + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hmul : c₁ * (m + 1) ≤ c₁ * ((a + 1) * (fm + 1)) := Nat.mul_le_mul_left c₁ hstep
  rw [← Nat.mul_assoc] at hmul; rw [Nat.add_mul, Nat.one_mul]; omega

/-- Padding pushforward for nondeterministic time:
`L ∈ NTIME(O(f ∘ pad)) → padLang pad L ∈ NTIME(O(f))` whenever `f` is at least linear. -/
theorem padLang_in_nDetTimeClass {f pad : ℕ → ℕ} (hpad : TimeConstructiblePad pad)
    (hf : ∃ a : ℕ, ∀ n, n ≤ a * (f n + 1)) {L : Language}
    (hL : NDetTimeClass (fun n => f (pad n)) L) : NDetTimeClass f (padLang pad L) := by
  rcases hf with ⟨a, ha⟩
  rcases hpad.unpad_transducer with ⟨Q₁, hQ₁, hdQ₁, k₁, M₁, c₁, hD₁, hM₁⟩
  rcases hL with ⟨c₂, hc₂, Q₂, Γ₂, hQ₂, hdQ₂, hΓ₂, hdΓ₂, k₂, M₂, hM₂⟩
  refine ⟨c₁ * (a + 1) + c₂ + 1, by omega, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, _, composeTransducer M₁ M₂, ?_⟩
  apply composeTransducer_decidesInTime M₁ M₂ (fun n => c₁ * (n + 1)) (fun n => c₁ * (n + 1))
    (fun n => c₂ * (f (pad n) + 1)) (fun n => (c₁ * (a + 1) + c₂ + 1) * (f n + 1))
    (padLang pad L) L _ hM₁ hM₂ (padLang_eq_match_unpad pad L)
  intro u
  have h1 := pad_lin_overhead c₁ a u.length (f u.length) (ha u.length)
  have hmono : (c₁ * (a + 1) + 1) * (f u.length + 1) ≤ (c₁ * (a + 1) + c₂ + 1) * (f u.length + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  cases stripPad u with
  | none => simp only [Nat.add_zero]; omega
  | some w =>
    by_cases hlen : u.length = pad w.length
    · simp only [hlen, ↓reduceIte]
      calc c₁ * (pad w.length + 1) + 1 + c₂ * (f (pad w.length) + 1)
          ≤ (c₁ * (a + 1) + 1) * (f (pad w.length) + 1) + c₂ * (f (pad w.length) + 1) := by
            rw [← hlen]; exact Nat.add_le_add_right h1 _
        _ = (c₁ * (a + 1) + c₂ + 1) * (f (pad w.length) + 1) := by rw [← Nat.add_mul]; congr 1; omega
    · simp only [hlen, ↓reduceIte, Nat.add_zero]; omega

/-- Padding pullback for deterministic time:
`padLang pad L ∈ DTIME(O(f)) → L ∈ DTIME(O(f ∘ pad))` whenever `f` is at least linear. -/
theorem of_padLang_in_detTimeClass {f pad : ℕ → ℕ} (hpad : TimeConstructiblePad pad)
    (hf : ∃ a : ℕ, ∀ n, n ≤ a * (f n + 1)) {L : Language}
    (hL : DetTimeClass f (padLang pad L)) : DetTimeClass (fun n => f (pad n)) L := by
  rcases hf with ⟨a, ha⟩
  rcases hpad.pad_transducer with ⟨Q₁, hQ₁, hdQ₁, k₁, M₁, c₁, hD₁, hM₁⟩
  rcases hL with ⟨c₂, hc₂, Q₂, Γ₂, hQ₂, hdQ₂, hΓ₂, hdΓ₂, k₂, M₂, hD₂, hM₂⟩
  refine ⟨c₁ * (a + 1) + c₂ + 1, by omega, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, _, composeTransducer M₁ M₂, composeTransducer_isDet hD₁ hD₂, ?_⟩
  apply composeTransducer_decidesInTime M₁ M₂ (fun n => c₁ * (pad n + 1)) (fun n => c₁ * (pad n + 1))
    (fun m => c₂ * (f m + 1)) (fun n => (c₁ * (a + 1) + c₂ + 1) * (f (pad n) + 1))
    L (padLang pad L) (fun w => some (padWord pad w)) hM₁ hM₂
    (fun w => Bool.eq_iff_iff.mpr (mem_padLang_iff hpad.grow L w).symm)
  intro w
  dsimp only; rw [padWord_length hpad.grow w]
  have h1 := pad_lin_overhead c₁ a (pad w.length) (f (pad w.length)) (ha (pad w.length))
  calc c₁ * (pad w.length + 1) + 1 + c₂ * (f (pad w.length) + 1)
      ≤ (c₁ * (a + 1) + 1) * (f (pad w.length) + 1) + c₂ * (f (pad w.length) + 1) :=
        Nat.add_le_add_right h1 _
    _ = (c₁ * (a + 1) + c₂ + 1) * (f (pad w.length) + 1) := by rw [← Nat.add_mul]; congr 1; omega

/-- **Flagship Theorem 1a (Ruby-Fischer 1965 / Book 1972, 1974 General Time Translational Lemma):**
For any time-constructible padding function `pad` and any at-least-linear time bounds `f₁, f₂`:
if `NTIME(O(f₁)) ⊆ DTIME(O(f₂))`, then `NTIME(O(f₁ ∘ pad)) ⊆ DTIME(O(f₂ ∘ pad))`. -/
theorem book74_translational_ntime_subset_dtime {f₁ f₂ pad : ℕ → ℕ}
    (hpad : TimeConstructiblePad pad)
    (hf₁ : ∃ a : ℕ, ∀ n, n ≤ a * (f₁ n + 1))
    (hf₂ : ∃ a : ℕ, ∀ n, n ≤ a * (f₂ n + 1))
    (hsub : ∀ L : Language, NDetTimeClass f₁ L → DetTimeClass f₂ L) :
    ∀ L : Language, NDetTimeClass (fun n => f₁ (pad n)) L → DetTimeClass (fun n => f₂ (pad n)) L :=
  fun L hL => of_padLang_in_detTimeClass hpad hf₂ (hsub (padLang pad L) (padLang_in_nDetTimeClass hpad hf₁ hL))

/-- **Flagship Theorem 1b (Symmetric Time Translational Collapse):**
`DTIME(O(f)) = NTIME(O(f)) → DTIME(O(f ∘ pad)) = NTIME(O(f ∘ pad))`. -/
theorem book74_translational_dtime_ntime {f pad : ℕ → ℕ}
    (hpad : TimeConstructiblePad pad)
    (hf : ∃ a : ℕ, ∀ n, n ≤ a * (f n + 1))
    (heq : ∀ L : Language, DetTimeClass f L ↔ NDetTimeClass f L) :
    ∀ L : Language, DetTimeClass (fun n => f (pad n)) L ↔ NDetTimeClass (fun n => f (pad n)) L :=
  fun L => ⟨detTimeClass_subset_nDetTimeClass,
    book74_translational_ntime_subset_dtime hpad hf hf (fun M hM => (heq M).mpr hM) L⟩

/-- Padding pushforward for nondeterministic space:
`L ∈ NSPACE(O(s ∘ pad)) → padLang pad L ∈ NSPACE(O(s))` whenever `s` is at least linear. -/
theorem padLang_in_nDetSpaceClass {s pad : ℕ → ℕ} (hpad : SpaceConstructiblePad pad)
    (hs : ∃ a : ℕ, ∀ n, n ≤ a * (s n + 1)) {L : Language}
    (hL : NDetSpaceClass (fun n => s (pad n)) L) : NDetSpaceClass s (padLang pad L) := by
  rcases hs with ⟨a, ha⟩
  rcases hpad.unpad_transducer with ⟨Q₁, hQ₁, hdQ₁, k₁, M₁, T₁, c₁, hD₁, hM₁⟩
  rcases hL with ⟨c₂, hc₂, Q₂, Γ₂, hQ₂, hdQ₂, hΓ₂, hdΓ₂, k₂, M₂, hM₂⟩
  refine ⟨2 * c₁ * (a + 1) + c₂ + 1, by omega, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, _, composeTransducer M₁ M₂, ?_⟩
  apply composeTransducer_decidesInSpace M₁ M₂ T₁ (fun n => c₁ * (n + 1))
    (fun n => c₂ * (s (pad n) + 1)) (fun n => (2 * c₁ * (a + 1) + c₂ + 1) * (s n + 1))
    (padLang pad L) L _ hM₁ hM₂ (padLang_eq_match_unpad pad L)
  intro u
  have h1 : 2 * (c₁ * (u.length + 1)) + 1 ≤ (2 * c₁ * (a + 1) + 1) * (s u.length + 1) := by
    rw [← Nat.mul_assoc]; exact pad_lin_overhead (2 * c₁) a u.length (s u.length) (ha u.length)
  have hmono : (2 * c₁ * (a + 1) + 1) * (s u.length + 1) ≤ (2 * c₁ * (a + 1) + c₂ + 1) * (s u.length + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  cases stripPad u with
  | none => simp only [Nat.add_zero]; omega
  | some w =>
    by_cases hlen : u.length = pad w.length
    · simp only [hlen, ↓reduceIte]
      calc 2 * (c₁ * (pad w.length + 1)) + 1 + c₂ * (s (pad w.length) + 1)
          ≤ (2 * c₁ * (a + 1) + 1) * (s (pad w.length) + 1) + c₂ * (s (pad w.length) + 1) := by
            rw [← hlen]; exact Nat.add_le_add_right h1 _
        _ = (2 * c₁ * (a + 1) + c₂ + 1) * (s (pad w.length) + 1) := by rw [← Nat.add_mul]; congr 1; omega
    · simp only [hlen, ↓reduceIte, Nat.add_zero]; omega

/-- Padding pullback for deterministic space:
`padLang pad L ∈ DSPACE(O(s)) → L ∈ DSPACE(O(s ∘ pad))` whenever `s` is at least linear. -/
theorem of_padLang_in_detSpaceClass {s pad : ℕ → ℕ} (hpad : SpaceConstructiblePad pad)
    (hs : ∃ a : ℕ, ∀ n, n ≤ a * (s n + 1)) {L : Language}
    (hL : DetSpaceClass s (padLang pad L)) : DetSpaceClass (fun n => s (pad n)) L := by
  rcases hs with ⟨a, ha⟩
  rcases hpad.pad_transducer with ⟨Q₁, hQ₁, hdQ₁, k₁, M₁, T₁, c₁, hD₁, hM₁⟩
  rcases hL with ⟨c₂, hc₂, Q₂, Γ₂, hQ₂, hdQ₂, hΓ₂, hdΓ₂, k₂, M₂, hD₂, hM₂⟩
  refine ⟨2 * c₁ * (a + 1) + c₂ + 1, by omega, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, _, composeTransducer M₁ M₂, composeTransducer_isDet hD₁ hD₂, ?_⟩
  apply composeTransducer_decidesInSpace M₁ M₂ T₁ (fun n => c₁ * (pad n + 1))
    (fun m => c₂ * (s m + 1)) (fun n => (2 * c₁ * (a + 1) + c₂ + 1) * (s (pad n) + 1))
    L (padLang pad L) (fun w => some (padWord pad w)) hM₁ hM₂
    (fun w => Bool.eq_iff_iff.mpr (mem_padLang_iff hpad.grow L w).symm)
  intro w
  dsimp only; rw [padWord_length hpad.grow w]
  have h1 : 2 * (c₁ * (pad w.length + 1)) + 1 ≤ (2 * c₁ * (a + 1) + 1) * (s (pad w.length) + 1) := by
    rw [← Nat.mul_assoc]; exact pad_lin_overhead (2 * c₁) a (pad w.length) (s (pad w.length)) (ha (pad w.length))
  calc 2 * (c₁ * (pad w.length + 1)) + 1 + c₂ * (s (pad w.length) + 1)
      ≤ (2 * c₁ * (a + 1) + 1) * (s (pad w.length) + 1) + c₂ * (s (pad w.length) + 1) :=
        Nat.add_le_add_right h1 _
    _ = (2 * c₁ * (a + 1) + c₂ + 1) * (s (pad w.length) + 1) := by rw [← Nat.add_mul]; congr 1; omega

/-- **Flagship Theorem 1c (General Space Translational Lemma):**
For any space-constructible padding function `pad` and any at-least-linear space bounds `s₁, s₂`:
if `NSPACE(O(s₁)) ⊆ DSPACE(O(s₂))`, then `NSPACE(O(s₁ ∘ pad)) ⊆ DSPACE(O(s₂ ∘ pad))`. -/
theorem book74_translational_nspace_subset_dspace {s₁ s₂ pad : ℕ → ℕ}
    (hpad : SpaceConstructiblePad pad)
    (hs₁ : ∃ a : ℕ, ∀ n, n ≤ a * (s₁ n + 1))
    (hs₂ : ∃ a : ℕ, ∀ n, n ≤ a * (s₂ n + 1))
    (hsub : ∀ L : Language, NDetSpaceClass s₁ L → DetSpaceClass s₂ L) :
    ∀ L : Language, NDetSpaceClass (fun n => s₁ (pad n)) L → DetSpaceClass (fun n => s₂ (pad n)) L :=
  fun L hL => of_padLang_in_detSpaceClass hpad hs₂ (hsub (padLang pad L) (padLang_in_nDetSpaceClass hpad hs₁ hL))

/-- **Flagship Theorem 1d (Symmetric Space Translational Collapse):**
`DSPACE(O(s)) = NSPACE(O(s)) → DSPACE(O(s ∘ pad)) = NSPACE(O(s ∘ pad))`. -/
theorem book74_translational_dspace_nspace {s pad : ℕ → ℕ}
    (hpad : SpaceConstructiblePad pad)
    (hs : ∃ a : ℕ, ∀ n, n ≤ a * (s n + 1))
    (heq : ∀ L : Language, DetSpaceClass s L ↔ NDetSpaceClass s L) :
    ∀ L : Language, DetSpaceClass (fun n => s (pad n)) L ↔ NDetSpaceClass (fun n => s (pad n)) L :=
  fun L => ⟨detSpaceClass_subset_nDetSpaceClass,
    book74_translational_nspace_subset_dspace hpad hs hs (fun M hM => (heq M).mpr hM) L⟩

/-! ## Section 4: Concrete Quadratic Padding (`quadPad`) & Upward Collapse Corollaries -/

/-- Canonical quadratic padding function `quadPad n = (n + 1)^2 + n + 1`. Iterating `quadPad`
`d` times bridges linear exponents to arbitrary polynomial exponents `(n + 1)^(2^d)`. -/
def quadPad (n : ℕ) : ℕ := (n + 1) * (n + 1) + n + 1

/-- Strict growth of `quadPad`. -/
theorem quadPad_grow (n : ℕ) : n + 1 ≤ quadPad n := by unfold quadPad; omega

/-- Helper: space bound for `t2Cfg` from head and cell-list length bounds. -/
private theorem t2_sp {Q : Type} {q : Q} {inH h0 h1 s0 s1 : ℕ} {cs0 cs1 : List BitSym}
    (hh0 : h0 ≤ s0) (hl0 : cs0.length ≤ s0) (hh1 : h1 ≤ s1) (hl1 : cs1.length ≤ s1) :
    (t2Cfg q inH ⟨h0, cs0⟩ ⟨h1, cs1⟩).spaceUsed ≤ s0 + s1 :=
  t2Cfg_space_le (by simp [WorkTape.space]; omega) (by simp [WorkTape.space]; omega)

/-- Control states for the 2-tape deterministic quadratic prefix-padding transducer `quadPadTM`. -/
inductive QuadPadState : Type
  -- Initial step advancing input and both work heads from `0` to `1`.
  | init
  -- Measuring `|w|` by writing `1^|w|` onto tape `1`.
  | copyLen
  -- Walking tape `1` left from `n + 1` to `0`, emitting `n + 1` ones onto tape `0`.
  | emit
  -- Checking whether `inH = 0` (emit delimiter `0` and move to `copyW`) or rewinding tape `1` right.
  | rew1
  -- Copying `w` left-to-right onto tape `0` after the `false` delimiter.
  | copyW
  -- Rewinding output tape `0` back to `0` before accepting.
  | rewOut
  -- Accepting halting state.
  | accept
  -- Rejecting halting state.
  | reject
  deriving DecidableEq

/-- Finite enumeration of `QuadPadState`. -/
instance : Fintype QuadPadState :=
  ⟨⟨([.init, .copyLen, .emit, .rew1, .copyW, .rewOut, .accept, .reject] : List QuadPadState), by decide⟩,
    fun q => by cases q <;> decide⟩

/-- Concrete deterministic 2-tape transducer mapping `w ↦ padWord quadPad w` in `O(quadPad |w|)`
time and space. -/
def quadPadTM : StepMachine QuadPadState BitSym 2 where
  start := .init
  accept := .accept
  reject := .reject
  blank := .blank
  accept_ne_reject := by decide
  delta q inSym ws :=
    let w0 := ws 0; let w1 := ws 1
    let act (a0 a1 : BitSym × Dir) : Fin 2 → BitSym × Dir := fun i => if i = 0 then a0 else a1
    let s0 := (w0.valOr .blank, .stay); let s1 := (w1.valOr .blank, .stay)
    match q with
    | .init => [(.copyLen, .right, act (.blank, .right) (.blank, .right))]
    | .copyLen => match inSym with
      | .sym _ => [(.copyLen, .right, act s0 (.bit1, .right))]
      | .rightEnd => [(.emit, .stay, act s0 s1)]
      | .leftEnd => [(.reject, .stay, act s0 s1)]
    | .emit => match w1 with
      | .leftEnd => [(.rew1, .left, act s0 (.blank, .right))]
      | .cell c => [(.emit, .stay, act (.bit1, .right) (c, .left))]
    | .rew1 => match inSym with
      | .leftEnd => [(.copyW, .right, act (.bit0, .right) s1)]
      | _ => match w1 with
        | .cell .blank => [(.emit, .stay, act s0 (.blank, .stay))]
        | .cell c => [(.rew1, .stay, act s0 (c, .right))]
        | .leftEnd => [(.reject, .stay, act s0 s1)]
    | .copyW => match inSym with
      | .sym b => [(.copyW, .right, act (BitSym.ofBool b, .right) s1)]
      | .rightEnd => [(.rewOut, .stay, act s0 s1)]
      | .leftEnd => [(.reject, .stay, act s0 s1)]
    | .rewOut => match w0 with
      | .leftEnd => [(.accept, .stay, act (.blank, .stay) s1)]
      | .cell c => [(.rewOut, .stay, act (c, .left) s1)]
    | .accept => []
    | .reject => []

/-- `quadPadTM` is deterministic. -/
theorem quadPadTM_isDet : quadPadTM.IsDet := by
  intro q inSym ws
  cases q with
  | copyLen => cases inSym <;> simp [quadPadTM]
  | emit => cases hw : ws 1 <;> simp [quadPadTM, hw]
  | rew1 => cases inSym <;> cases hw : ws 1 with
    | leftEnd => simp [quadPadTM, hw]
    | cell c => cases c <;> simp [quadPadTM, hw]
  | copyW => cases inSym <;> simp [quadPadTM]
  | rewOut => cases hw : ws 0 <;> simp [quadPadTM, hw]
  | _ => simp [quadPadTM]

/-- Short space-checked stay helper for `BitSym` tapes. -/
private theorem stayMk {h : ℕ} {cs : List BitSym} {w : Word} {B : ℕ}
    (hc : CellsHoldWord cs w) (hh : h ≤ B) (hl : cs.length ≤ B) :
    ∃ cs', WorkTape.update .blank ⟨h, cs⟩ (((WorkTape.mk h cs).read .blank).valOr .blank) .stay = ⟨h, cs'⟩ ∧
      CellsHoldWord cs' w ∧ cs'.length ≤ B :=
  stayTape_mk (h := h) hc (show (WorkTape.mk h cs).space ≤ B by simp [WorkTape.space]; omega)

/-- Specification of `quadPadTM`: computes `padWord quadPad w` in `6 * (quadPad |w| + 1)` time
and space. -/
theorem quadPadTM_spec (w : Word) :
    TransducerOutput quadPadTM w (6 * (quadPad w.length + 1)) (6 * (quadPad w.length + 1))
      (some (padWord quadPad w)) := by
  set n := w.length; set s0 := quadPad n + 1; set s1 := n + 1
  have hs0_def : s0 = (n + 1) * (n + 1) + n + 2 := by dsimp only [s0]; unfold quadPad; omega
  have hcopyLen : ∀ (rem k : ℕ) (cs0 cs1 : List BitSym), k + rem = n →
      CellsHoldWord cs0 [] → cs0.length ≤ s0 → CellsHoldWord cs1 (unary k) → cs1.length ≤ s1 →
      ∃ cs0' cs1', CellsHoldWord cs0' [] ∧ cs0'.length ≤ s0 ∧
        CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ s1 ∧
        DetRunSpec quadPadTM w (t2Cfg .copyLen (k + 1) ⟨1, cs0⟩ ⟨k + 1, cs1⟩)
          (t2Cfg .emit (n + 1) ⟨1, cs0'⟩ ⟨n + 1, cs1'⟩) (rem + 1) (s0 + s1) := by
    intro rem; induction rem with
    | zero =>
      intro k cs0 cs1 hkr hc0 hl0 hc1 hl1
      have hk : k = n := by omega
      subst hk
      obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := 1) hc0 (by omega) hl0
      obtain ⟨cs1', hst1, hc1', hl1'⟩ := stayMk (h := n + 1) hc1 (by omega) hl1
      exact ⟨cs0', cs1', hc0', hl0', hc1', hl1',
        t2_step quadPadTM rfl w ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0' (by omega) hl1'))
          .stay (((WorkTape.mk 1 cs0).read .blank).valOr .blank, .stay)
          (((WorkTape.mk (n + 1) cs1).read .blank).valOr .blank, .stay)
          (by simp [StepMachine.isHalting, quadPadTM])
          (by have hin : inputSymAt w (n + 1) = .rightEnd := by simp [inputSymAt, n]
              simp [quadPadTM, hin]) rfl hst0 hst1 (t2_sp (by omega) hl0 (by omega) hl1)⟩
    | succ rem ih =>
      intro k cs0 cs1 hkr hc0 hl0 hc1 hl1
      have hklt : k < n := by omega
      obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := 1) hc0 (by omega) hl0
      set cs1' := writeCell .blank cs1 k .bit1
      have hc1' : CellsHoldWord cs1' (unary (k + 1)) := by
        simpa [unary, List.replicate_succ', BitSym.ofBool, cs1'] using cellsHoldWord_writeCell_append hc1 true
      obtain ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', hrest⟩ :=
        ih (k + 1) cs0' cs1' (by omega) hc0' hl0' hc1' (writeCell_length_le .blank cs1 k s1 _ hl1 (by omega))
      exact ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'',
        t2_step quadPadTM rfl w hrest .right
          (((WorkTape.mk 1 cs0).read .blank).valOr .blank, .stay) (.bit1, .right)
          (by simp [StepMachine.isHalting, quadPadTM])
          (by have hin : inputSymAt w (k + 1) = .sym w[k] := by simp [inputSymAt, show k < w.length by omega]
              simp [quadPadTM, hin]) (by simp [moveInput]; omega) hst0
          (by simp [WorkTape.update, moveWork, cs1']) (t2_sp (by omega) hl0 (by omega) hl1)⟩
  have hemit : ∀ (h inH emitted : ℕ) (cs0 cs1 : List BitSym),
      h ≤ n + 1 → emitted + h ≤ (n + 1) * (n + 1) →
      CellsHoldWord cs0 (unary emitted) → cs0.length ≤ s0 →
      CellsHoldWord cs1 (unary n) → cs1.length ≤ s1 →
      ∃ cs0' cs1', CellsHoldWord cs0' (unary (emitted + h)) ∧ cs0'.length ≤ s0 ∧
        CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ s1 ∧
        DetRunSpec quadPadTM w (t2Cfg .emit inH ⟨emitted + 1, cs0⟩ ⟨h, cs1⟩)
          (t2Cfg .emit inH ⟨emitted + h + 1, cs0'⟩ ⟨0, cs1'⟩) h (s0 + s1) := by
    intro h; induction h with
    | zero =>
      intro inH emitted cs0 cs1 _ _ hc0 hl0 hc1 hl1
      exact ⟨cs0, cs1, by simpa using hc0, hl0, hc1, hl1,
        (DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0 (by omega) hl1)⟩
    | succ h ih =>
      intro inH emitted cs0 cs1 hh hlim hc0 hl0 hc1 hl1
      set cs0' := writeCell .blank cs0 emitted .bit1
      set cs1' := writeCell .blank cs1 h (cs1.getD h .blank)
      have hc0' : CellsHoldWord cs0' (unary (emitted + 1)) := by
        simpa [unary, List.replicate_succ', BitSym.ofBool, cs0'] using cellsHoldWord_writeCell_append hc0 true
      obtain ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', hrest⟩ :=
        ih inH (emitted + 1) cs0' cs1' (by omega) (by omega) hc0'
          (writeCell_length_le .blank cs0 emitted s0 _ hl0 (by omega))
          (cellsHoldWord_write_self hc1 h) (writeCell_length_le .blank cs1 h s1 _ hl1 (by omega))
      refine ⟨cs0'', cs1'', by rwa [show emitted + 1 + h = emitted + (h + 1) by omega] at h0'', hl0'', h1'', hl1'', ?_⟩
      have hrun := t2_step quadPadTM rfl w (q := .emit) (inH := inH) (t0 := ⟨emitted + 1, cs0⟩) (t1 := ⟨h + 1, cs1⟩)
        hrest .stay (.bit1, .right) (cs1.getD h .blank, .left)
        (by simp [StepMachine.isHalting, quadPadTM])
        (by simp only [quadPadTM, fin2_one_ne_zero, ↓reduceIte, WorkTape.read, Nat.succ_ne_zero, Nat.add_sub_cancel])
        rfl (by simp [WorkTape.update, moveWork, cs0']) (by simp [WorkTape.update, moveWork, cs1'])
        (t2_sp (by omega) hl0 (by omega) hl1)
      rwa [show emitted + 1 + h + 1 = emitted + (h + 1) + 1 by omega] at hrun
  have hrew1 : ∀ (rem k inH emitted : ℕ) (cs0 cs1 : List BitSym),
      k + rem = n → 1 ≤ inH → inH ≤ n + 1 → emitted ≤ (n + 1) * (n + 1) →
      CellsHoldWord cs0 (unary emitted) → cs0.length ≤ s0 →
      CellsHoldWord cs1 (unary n) → cs1.length ≤ s1 →
      ∃ cs0' cs1', CellsHoldWord cs0' (unary emitted) ∧ cs0'.length ≤ s0 ∧
        CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ s1 ∧
        DetRunSpec quadPadTM w (t2Cfg .rew1 inH ⟨emitted + 1, cs0⟩ ⟨k + 1, cs1⟩)
          (t2Cfg .emit inH ⟨emitted + 1, cs0'⟩ ⟨n + 1, cs1'⟩) (rem + 1) (s0 + s1) := by
    intro rem; induction rem with
    | zero =>
      intro k inH emitted cs0 cs1 hkr hin1 _ hlim hc0 hl0 hc1 hl1
      have hk : k = n := by omega
      subst hk
      have hbl : cs1.getD n .blank = .blank := cellsHoldWord_getD_ge hc1 (by simp [unary, n])
      set cs1' := writeCell .blank cs1 n .blank
      obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := emitted + 1) hc0 (by omega) hl0
      have hl1' : cs1'.length ≤ s1 := writeCell_length_le .blank cs1 n s1 .blank hl1 (by omega)
      have hin_ne : inputSymAt w inH ≠ .leftEnd := by
        intro h; unfold inputSymAt at h; simp [show inH ≠ 0 by omega] at h; split_ifs at h
      refine ⟨cs0', cs1', hc0', hl0', by have h := cellsHoldWord_write_self hc1 n; rwa [hbl] at h, hl1',
        t2_step quadPadTM rfl w ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0' (by omega) hl1'))
          .stay (((WorkTape.mk (emitted + 1) cs0).read .blank).valOr .blank, .stay) (.blank, .stay)
          (by simp [StepMachine.isHalting, quadPadTM])
          (by cases hin : inputSymAt w inH with
              | leftEnd => exact absurd hin hin_ne
              | _ => simp only [quadPadTM, fin2_one_ne_zero, ↓reduceIte, WorkTape.read,
                  Nat.succ_ne_zero, Nat.add_sub_cancel, hbl]) rfl hst0
          (by simp [WorkTape.update, moveWork, cs1']) (t2_sp (by omega) hl0 (by omega) hl1)⟩
    | succ rem ih =>
      intro k inH emitted cs0 cs1 hkr hin1 hin2 hlim hc0 hl0 hc1 hl1
      have h1k : cs1.getD k .blank = .bit1 := by
        simpa [unary, BitSym.ofBool] using cellsHoldWord_getD_lt hc1 (show k < (unary n).length by simp [unary]; omega)
      set cs1' := writeCell .blank cs1 k .bit1
      obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := emitted + 1) hc0 (by omega) hl0
      obtain ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', hrest⟩ :=
        ih (k + 1) inH emitted cs0' cs1' (by omega) hin1 hin2 hlim hc0' hl0'
          (by have h := cellsHoldWord_write_self hc1 k; rwa [h1k] at h)
          (writeCell_length_le .blank cs1 k s1 .bit1 hl1 (by omega))
      have hin_ne : inputSymAt w inH ≠ .leftEnd := by
        intro h; unfold inputSymAt at h; simp [show inH ≠ 0 by omega] at h; split_ifs at h
      exact ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'',
        t2_step quadPadTM rfl w hrest .stay
          (((WorkTape.mk (emitted + 1) cs0).read .blank).valOr .blank, .stay) (.bit1, .right)
          (by simp [StepMachine.isHalting, quadPadTM])
          (by cases hin : inputSymAt w inH with
              | leftEnd => exact absurd hin hin_ne
              | _ => simp only [quadPadTM, fin2_one_ne_zero, ↓reduceIte, WorkTape.read,
                  Nat.succ_ne_zero, Nat.add_sub_cancel, h1k]) rfl hst0
          (by simp [WorkTape.update, moveWork, cs1']) (t2_sp (by omega) hl0 (by omega) hl1)⟩
  have houter : ∀ (iters emitted : ℕ) (cs0 cs1 : List BitSym),
      1 ≤ iters → iters ≤ n + 1 → emitted + iters * (n + 1) = (n + 1) * (n + 1) →
      CellsHoldWord cs0 (unary emitted) → cs0.length ≤ s0 →
      CellsHoldWord cs1 (unary n) → cs1.length ≤ s1 →
      ∃ cs0' cs1' steps, steps ≤ iters * (2 * n + 3) ∧
        CellsHoldWord cs0' (unary ((n + 1) * (n + 1)) ++ [false]) ∧ cs0'.length ≤ s0 ∧
        CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ s1 ∧
        DetRunSpec quadPadTM w (t2Cfg .emit iters ⟨emitted + 1, cs0⟩ ⟨n + 1, cs1⟩)
          (t2Cfg .copyW 1 ⟨(n + 1) * (n + 1) + 2, cs0'⟩ ⟨1, cs1'⟩) steps (s0 + s1) := by
    intro iters; induction iters with
    | zero => intro _ _ _ h; omega
    | succ iters ih =>
      intro emitted cs0 cs1 _ hle hsum hc0 hl0 hc1 hl1
      have hlim : emitted + (n + 1) ≤ (n + 1) * (n + 1) := by
        have := Nat.mul_le_mul_right (n + 1) (show 1 ≤ iters + 1 by omega); simp only [Nat.one_mul] at this; omega
      obtain ⟨cs0_1, cs1_1, h0_1, hl0_1, h1_1, hl1_1, hrun_e⟩ :=
        hemit (n + 1) (iters + 1) emitted cs0 cs1 (le_refl _) hlim hc0 hl0 hc1 hl1
      obtain ⟨cs0_s, hst0, h0_s, hl0_s⟩ := stayMk (h := emitted + (n + 1) + 1) h0_1 (by omega) hl0_1
      cases iters with
      | zero =>
        have hem_eq : emitted + (n + 1) = (n + 1) * (n + 1) := by omega
        set cs0_f := writeCell .blank cs0_s ((n + 1) * (n + 1)) .bit0
        have hc0_f : CellsHoldWord cs0_f (unary ((n + 1) * (n + 1)) ++ [false]) := by
          have h := cellsHoldWord_writeCell_append (by rwa [hem_eq] at h0_s) false
          simpa [unary, BitSym.ofBool, cs0_f] using h
        have hl0_f : cs0_f.length ≤ s0 := writeCell_length_le .blank cs0_s _ s0 _ hl0_s (by omega)
        obtain ⟨cs1_f, hst1_2, h1_f, hl1_f⟩ := stayMk (h := 1) h1_1 (by omega) hl1_1
        have hstep2 := t2_step quadPadTM rfl w (q := .rew1) (inH := 0)
          (t0 := ⟨emitted + (n + 1) + 1, cs0_s⟩) (t1 := ⟨1, cs1_1⟩)
          ((DetRunSpec.refl quadPadTM w (t2Cfg .copyW 1 ⟨(n + 1) * (n + 1) + 2, cs0_f⟩ ⟨1, cs1_f⟩)).weakenSpace
            (t2_sp (by omega) hl0_f (by omega) hl1_f))
          .right (.bit0, .right) (((WorkTape.mk 1 cs1_1).read .blank).valOr .blank, .stay)
          (by simp [StepMachine.isHalting, quadPadTM]) (by simp [quadPadTM, inputSymAt])
          (by simp [moveInput]) (by simp [WorkTape.update, moveWork, hem_eq, cs0_f]) hst1_2
          (t2_sp (by omega) hl0_s (by omega) hl1_1)
        have htail := t2_step quadPadTM rfl w (q := .emit) (inH := 1)
          (t0 := ⟨emitted + (n + 1) + 1, cs0_1⟩) (t1 := ⟨0, cs1_1⟩)
          hstep2 .left (((WorkTape.mk (emitted + (n + 1) + 1) cs0_1).read .blank).valOr .blank, .stay) (.blank, .right)
          (by simp [StepMachine.isHalting, quadPadTM]) (by simp [quadPadTM, WorkTape.read])
          (by simp [moveInput]) hst0 (by simp [WorkTape.update, moveWork]) (t2_sp (by omega) hl0_1 (by omega) hl1_1)
        exact ⟨cs0_f, cs1_f, (n + 1) + 2, by omega, hc0_f, hl0_f, h1_f, hl1_f,
          (hrun_e.trans quadPadTM_isDet htail).weakenSpace (max_le (le_refl _) (le_refl _))⟩
      | succ iters =>
        obtain ⟨cs0_2, cs1_2, h0_2, hl0_2, h1_2, hl1_2, hrun_r⟩ :=
          hrew1 n 0 (iters + 1) (emitted + (n + 1)) cs0_s cs1_1 (by omega) (by omega) (by omega)
            hlim h0_s hl0_s h1_1 hl1_1
        obtain ⟨cs0_f, cs1_f, steps_r, hst_r, h0_f, hl0_f, h1_f, hl1_f, hrun_ih⟩ :=
          ih (emitted + (n + 1)) cs0_2 cs1_2 (by omega) (by omega)
            (by rw [Nat.add_mul, Nat.one_mul] at hsum; omega) h0_2 hl0_2 h1_2 hl1_2
        have hmid := t2_step quadPadTM rfl w (q := .emit) (inH := iters + 2)
          (t0 := ⟨emitted + (n + 1) + 1, cs0_1⟩) (t1 := ⟨0, cs1_1⟩)
          ((hrun_r.trans quadPadTM_isDet hrun_ih).weakenSpace (max_le (le_refl _) (le_refl _)))
          .left (((WorkTape.mk (emitted + (n + 1) + 1) cs0_1).read .blank).valOr .blank, .stay) (.blank, .right)
          (by simp [StepMachine.isHalting, quadPadTM]) (by simp [quadPadTM, WorkTape.read])
          (by simp [moveInput]) hst0 (by simp [WorkTape.update, moveWork]) (t2_sp (by omega) hl0_1 (by omega) hl1_1)
        refine ⟨cs0_f, cs1_f, (n + 1) + ((n + 1) + steps_r + 1), ?_, h0_f, hl0_f, h1_f, hl1_f,
          (hrun_e.trans quadPadTM_isDet hmid).weakenSpace (max_le (le_refl _) (le_refl _))⟩
        rw [Nat.add_mul, Nat.one_mul]; omega
  have hcopyW : ∀ (rem k : ℕ) (cs0 cs1 : List BitSym), k + rem = n →
      CellsHoldWord cs0 (unary ((n + 1) * (n + 1)) ++ [false] ++ w.take k) → cs0.length ≤ s0 →
      CellsHoldWord cs1 (unary n) → cs1.length ≤ s1 →
      ∃ cs0' cs1', CellsHoldWord cs0' (padWord quadPad w) ∧ cs0'.length ≤ s0 ∧
        CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ s1 ∧
        DetRunSpec quadPadTM w (t2Cfg .copyW (k + 1) ⟨(n + 1) * (n + 1) + 2 + k, cs0⟩ ⟨1, cs1⟩)
          (t2Cfg .rewOut (n + 1) ⟨quadPad n + 1, cs0'⟩ ⟨1, cs1'⟩) (rem + 1) (s0 + s1) := by
    intro rem; induction rem with
    | zero =>
      intro k cs0 cs1 hkr hc0 hl0 hc1 hl1
      have hk : k = n := by omega
      subst hk
      have hpad_eq : unary ((n + 1) * (n + 1)) ++ [false] ++ w.take n = padWord quadPad w := by
        unfold padWord unary quadPad
        rw [List.take_length, show (n + 1) * (n + 1) + n + 1 - n - 1 = (n + 1) * (n + 1) by omega]
      have hc0p : CellsHoldWord cs0 (padWord quadPad w) := by rwa [hpad_eq] at hc0
      obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := (n + 1) * (n + 1) + 2 + n) hc0p (by omega) hl0
      obtain ⟨cs1', hst1, hc1', hl1'⟩ := stayMk (h := 1) hc1 (by omega) hl1
      have hpos : (n + 1) * (n + 1) + 2 + n = quadPad n + 1 := by unfold quadPad; omega
      refine ⟨cs0', cs1', hc0', hl0', hc1', hl1', ?_⟩
      rw [← hpos]
      exact t2_step quadPadTM rfl w ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0' (by omega) hl1'))
        .stay (((WorkTape.mk ((n + 1) * (n + 1) + 2 + n) cs0).read .blank).valOr .blank, .stay)
        (((WorkTape.mk 1 cs1).read .blank).valOr .blank, .stay)
        (by simp [StepMachine.isHalting, quadPadTM])
        (by have hin : inputSymAt w (n + 1) = .rightEnd := by simp [inputSymAt, n]
            simp [quadPadTM, hin]) rfl hst0 hst1 (t2_sp (by omega) hl0 (by omega) hl1)
    | succ rem ih =>
      intro k cs0 cs1 hkr hc0 hl0 hc1 hl1
      have hklt : k < n := by omega
      set cs0' := writeCell .blank cs0 ((n + 1) * (n + 1) + 1 + k) (BitSym.ofBool w[k])
      have hc0' : CellsHoldWord cs0' (unary ((n + 1) * (n + 1)) ++ [false] ++ w.take (k + 1)) := by
        rw [List.take_succ_eq_append_getElem hklt]
        have h := cellsHoldWord_writeCell_append hc0 w[k]
        have hlen : (unary ((n + 1) * (n + 1)) ++ [false] ++ w.take k).length = (n + 1) * (n + 1) + 1 + k := by
          simp [unary, List.length_take_of_le (show k ≤ w.length by omega)]; omega
        rw [hlen] at h; simpa [List.append_assoc, cs0'] using h
      obtain ⟨cs1', hst1, hc1', hl1'⟩ := stayMk (h := 1) hc1 (by omega) hl1
      obtain ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', hrest⟩ :=
        ih (k + 1) cs0' cs1' (by omega) hc0' (writeCell_length_le .blank cs0 _ s0 _ hl0 (by omega)) hc1' hl1'
      exact ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'',
        t2_step quadPadTM rfl w hrest .right (BitSym.ofBool w[k], .right)
          (((WorkTape.mk 1 cs1).read .blank).valOr .blank, .stay)
          (by simp [StepMachine.isHalting, quadPadTM])
          (by have hin : inputSymAt w (k + 1) = .sym w[k] := by simp [inputSymAt, show k < w.length by omega]
              simp [quadPadTM, hin]) (by simp [moveInput]; omega)
          (by simp [WorkTape.update, moveWork, cs0',
                show (n + 1) * (n + 1) + 2 + k - 1 = (n + 1) * (n + 1) + 1 + k by omega]; omega) hst1
          (t2_sp (by omega) hl0 (by omega) hl1)⟩
  have hrewOut : ∀ (h : ℕ) (cs0 cs1 : List BitSym),
      h ≤ s0 → CellsHoldWord cs0 (padWord quadPad w) → cs0.length ≤ s0 →
      CellsHoldWord cs1 (unary n) → cs1.length ≤ s1 →
      ∃ cs0' cs1', CellsHoldWord cs0' (padWord quadPad w) ∧
        DetRunSpec quadPadTM w (t2Cfg .rewOut (n + 1) ⟨h, cs0⟩ ⟨1, cs1⟩)
          (t2Cfg .accept (n + 1) ⟨0, cs0'⟩ ⟨1, cs1'⟩) (h + 1) (s0 + s1) := by
    intro h; induction h with
    | zero =>
      intro cs0 cs1 _ hc0 hl0 hc1 hl1
      obtain ⟨cs1', hst1, _, hl1'⟩ := stayMk (h := 1) hc1 (by omega) hl1
      exact ⟨cs0, cs1', hc0,
        t2_step quadPadTM rfl w ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0 (by omega) hl1'))
          .stay (.blank, .stay) (((WorkTape.mk 1 cs1).read .blank).valOr .blank, .stay)
          (by simp [StepMachine.isHalting, quadPadTM]) (by simp [quadPadTM, WorkTape.read])
          rfl (by simp [WorkTape.update, moveWork]) hst1 (t2_sp (by omega) hl0 (by omega) hl1)⟩
    | succ h ih =>
      intro cs0 cs1 hh hc0 hl0 hc1 hl1
      set cs0' := writeCell .blank cs0 h (cs0.getD h .blank)
      obtain ⟨cs1', hst1, hc1', hl1'⟩ := stayMk (h := 1) hc1 (by omega) hl1
      obtain ⟨cs0'', cs1'', hc0'', hrest⟩ := ih cs0' cs1' (by omega)
        (cellsHoldWord_write_self hc0 h) (writeCell_length_le .blank cs0 h s0 _ hl0 (by omega)) hc1' hl1'
      exact ⟨cs0'', cs1'', hc0'',
        t2_step quadPadTM rfl w hrest .stay (cs0.getD h .blank, .left)
          (((WorkTape.mk 1 cs1).read .blank).valOr .blank, .stay)
          (by simp [StepMachine.isHalting, quadPadTM])
          (by simp only [quadPadTM, ↓reduceIte, WorkTape.read, Nat.succ_ne_zero, Nat.add_sub_cancel]; rfl)
          rfl (by simp [WorkTape.update, moveWork, cs0']) hst1 (t2_sp (by omega) hl0 (by omega) hl1)⟩
  obtain ⟨cs0_1, cs1_1, h0_1, hl0_1, h1_1, hl1_1, hrun_cl⟩ :=
    hcopyLen n 0 [] [] (by omega) (by intro i; simp) (by simp) (by intro i; simp [unary]) (by simp)
  obtain ⟨cs0_2, cs1_2, st_o, hst_o, h0_2, hl0_2, h1_2, hl1_2, hrun_o⟩ :=
    houter (n + 1) 0 cs0_1 cs1_1 (by omega) (le_refl _) (by omega) (by simpa [unary] using h0_1) hl0_1 h1_1 hl1_1
  obtain ⟨cs0_3, cs1_3, h0_3, hl0_3, h1_3, hl1_3, hrun_cw⟩ :=
    hcopyW n 0 cs0_2 cs1_2 (by omega) (by simpa using h0_2) hl0_2 h1_2 hl1_2
  obtain ⟨cs0_4, cs1_4, h0_4, hrun_r⟩ := hrewOut (quadPad n + 1) cs0_3 cs1_3 (le_refl _) h0_3 hl0_3 h1_3 hl1_3
  have hinit_eq : quadPadTM.init = t2Cfg .init 0 ⟨0, []⟩ ⟨0, []⟩ := by
    unfold StepMachine.init t2Cfg WorkTape.empty quadPadTM; congr 1; funext i; split_ifs <;> rfl
  have hchain := (((hrun_cl.trans quadPadTM_isDet hrun_o).trans quadPadTM_isDet
    (by simpa using hrun_cw)).trans quadPadTM_isDet hrun_r).weakenSpace
      (max_le (max_le (max_le (le_refl _) (le_refl _)) (le_refl _)) (le_refl _))
  have hfull := t2_step quadPadTM rfl w (q := .init) (inH := 0) (t0 := ⟨0, []⟩) (t1 := ⟨0, []⟩)
    hchain .right (.blank, .right) (.blank, .right)
    (by simp [StepMachine.isHalting, quadPadTM]) (by simp [quadPadTM]) (by simp [moveInput])
    (by simp [WorkTape.update, moveWork]) (by simp [WorkTape.update, moveWork])
    (t2_sp (by omega) (by simp) (by omega) (by simp))
  rw [← hinit_eq] at hfull
  have hmul : (n + 1) * (2 * n + 3) = 2 * ((n + 1) * (n + 1)) + (n + 1) := by
    rw [show 2 * n + 3 = (n + 1) + (n + 1) + 1 by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  have htime : (n + 1) + st_o + (n + 1) + (quadPad n + 1 + 1) + 1 ≤ 6 * (quadPad n + 1) := by
    have hq := quadPad_grow n; unfold quadPad at *; omega
  have hsp : s0 + s1 ≤ 6 * (quadPad n + 1) := by have := quadPad_grow n; omega
  exact hfull.toTransducerOutput rfl quadPadTM_isDet htime hsp (some (padWord quadPad w)) ⟨rfl, rfl, h0_4⟩

/-- Control states for the 2-tape deterministic quadratic prefix-unpadding transducer `quadUnpadTM`. -/
inductive QuadUnpadState : Type
  -- Initial step advancing input and work heads from `0` to `1`.
  | init
  -- Scanning right past leading `1`s until hitting the delimiter `0`.
  | skipOnes
  -- Copying `w` left-to-right onto tape `0` and `1^|w|` onto tape `1`.
  | copyW
  -- Walking input and tape `1` left by `|w| + 1` steps back to the last leading `1`.
  | backW
  -- Inner check loop matching `|w| + 1` leading `1`s per outer step while advancing tape `1`.
  | chkFwd
  -- Outer boundary / tape `1` rewind: accept iff `t0 = 0` and `inH = 0`.
  | rew1
  -- Accepting halting state.
  | accept
  -- Rejecting halting state.
  | reject
  deriving DecidableEq

/-- Finite enumeration of `QuadUnpadState`. -/
instance : Fintype QuadUnpadState :=
  ⟨⟨([.init, .skipOnes, .copyW, .backW, .chkFwd, .rew1, .accept, .reject] : List QuadUnpadState), by decide⟩,
    fun q => by cases q <;> decide⟩

/-- Concrete deterministic 2-tape verifier/unpadder for prefix `quadPad` running in `O(|u|)` time
and space on every word `u`. -/
def quadUnpadTM : StepMachine QuadUnpadState BitSym 2 where
  start := .init
  accept := .accept
  reject := .reject
  blank := .blank
  accept_ne_reject := by decide
  delta q inSym ws :=
    let w0 := ws 0; let w1 := ws 1
    let act (a0 a1 : BitSym × Dir) : Fin 2 → BitSym × Dir := fun i => if i = 0 then a0 else a1
    let s0 := (w0.valOr .blank, .stay); let s1 := (w1.valOr .blank, .stay)
    match q with
    | .init => [(.skipOnes, .right, act (.blank, .right) (.blank, .right))]
    | .skipOnes => match inSym with
      | .sym true => [(.skipOnes, .right, act s0 s1)]
      | .sym false => [(.copyW, .right, act s0 s1)]
      | _ => [(.reject, .stay, act s0 s1)]
    | .copyW => match inSym with
      | .sym b => [(.copyW, .right, act (BitSym.ofBool b, .right) (.bit1, .right))]
      | .rightEnd => [(.backW, .left, act s0 s1)]
      | .leftEnd => [(.reject, .stay, act s0 s1)]
    | .backW => match w1 with
      | .leftEnd => [(.chkFwd, .stay, act s0 (.blank, .right))]
      | .cell c => [(.backW, .left, act s0 (c, .left))]
    | .chkFwd => match inSym with
      | .sym true => match w1 with
        | .cell .blank => [(.rew1, .left, act (w0.valOr .blank, .left) (.blank, .left))]
        | .cell c => [(.chkFwd, .left, act s0 (c, .right))]
        | .leftEnd => [(.reject, .stay, act s0 s1)]
      | _ => [(.reject, .stay, act s0 s1)]
    | .rew1 => match w0 with
      | .leftEnd => match inSym with
        | .leftEnd => [(.accept, .stay, act (.blank, .stay) s1)]
        | _ => [(.reject, .stay, act s0 s1)]
      | .cell _ => match w1 with
        | .leftEnd => [(.chkFwd, .stay, act s0 (.blank, .right))]
        | .cell c => [(.rew1, .stay, act s0 (c, .left))]
    | .accept => []
    | .reject => []

/-- `quadUnpadTM` is deterministic. -/
theorem quadUnpadTM_isDet : quadUnpadTM.IsDet := by
  intro q inSym ws
  cases q with
  | skipOnes => cases inSym with
    | sym b => cases b <;> simp [quadUnpadTM]
    | _ => simp [quadUnpadTM]
  | copyW => cases inSym <;> simp [quadUnpadTM]
  | backW => cases hw : ws 1 <;> simp [quadUnpadTM, hw]
  | chkFwd => cases inSym with
    | sym b => cases b with
      | false => simp [quadUnpadTM]
      | true => cases hw : ws 1 with
        | leftEnd => simp [quadUnpadTM, hw]
        | cell c => cases c <;> simp [quadUnpadTM, hw]
    | _ => simp [quadUnpadTM]
  | rew1 => cases hw0 : ws 0 with
    | leftEnd => cases inSym <;> simp [quadUnpadTM, hw0]
    | cell _ => cases hw1 : ws 1 <;> simp [quadUnpadTM, hw0, hw1]
  | _ => simp [quadUnpadTM]

/-- Specification of `quadUnpadTM`: verifies and strips prefix `quadPad` in `6 * (|u| + 1)` time
and space on every word `u`. -/
theorem quadUnpadTM_spec (u : Word) :
    TransducerOutput quadUnpadTM u (6 * (u.length + 1)) (6 * (u.length + 1))
      (match stripPad u with
       | some w => if u.length = quadPad w.length then some w else none
       | none => none) := by
  set L := u.length; set S := L + 1
  have hinit_eq : quadUnpadTM.init = t2Cfg .init 0 ⟨0, []⟩ ⟨0, []⟩ := by
    unfold StepMachine.init t2Cfg WorkTape.empty quadUnpadTM; congr 1; funext i; split_ifs <;> rfl
  have hskip : ∀ (rem k : ℕ) (cs0 cs1 : List BitSym) (hle : k + rem ≤ u.length),
      (∀ i, k ≤ i → (hi : i < k + rem) → u[i]'(by omega) = true) →
      CellsHoldWord cs0 [] → cs0.length ≤ S → CellsHoldWord cs1 [] → cs1.length ≤ S →
      ∃ cs0' cs1', CellsHoldWord cs0' [] ∧ cs0'.length ≤ S ∧ CellsHoldWord cs1' [] ∧ cs1'.length ≤ S ∧
        DetRunSpec quadUnpadTM u (t2Cfg .skipOnes (k + 1) ⟨1, cs0⟩ ⟨1, cs1⟩)
          (t2Cfg .skipOnes (k + rem + 1) ⟨1, cs0'⟩ ⟨1, cs1'⟩) rem (S + S) := by
    intro rem; induction rem with
    | zero =>
      intro k cs0 cs1 _ _ hc0 hl0 hc1 hl1
      exact ⟨cs0, cs1, hc0, hl0, hc1, hl1, (DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0 (by omega) hl1)⟩
    | succ rem ih =>
      intro k cs0 cs1 hle htr hc0 hl0 hc1 hl1
      have hklt : k < u.length := by omega
      have hkt : u[k]'hklt = true := htr k (le_refl _) (by omega)
      obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := 1) hc0 (by omega) hl0
      obtain ⟨cs1', hst1, hc1', hl1'⟩ := stayMk (h := 1) hc1 (by omega) hl1
      obtain ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', hrest⟩ :=
        ih (k + 1) cs0' cs1' (by omega) (fun i h1 h2 => htr i (by omega) (by omega)) hc0' hl0' hc1' hl1'
      refine ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', ?_⟩
      have hrun := t2_step quadUnpadTM rfl u (q := .skipOnes) (inH := k + 1) (t0 := ⟨1, cs0⟩) (t1 := ⟨1, cs1⟩)
        hrest .right (((WorkTape.mk 1 cs0).read .blank).valOr .blank, .stay)
        (((WorkTape.mk 1 cs1).read .blank).valOr .blank, .stay)
        (by simp [StepMachine.isHalting, quadUnpadTM])
        (by have hin : inputSymAt u (k + 1) = .sym true := by simp [inputSymAt, hklt, hkt]
            simp [quadUnpadTM, hin]) (by simp [moveInput]; omega) hst0 hst1 (t2_sp (by omega) hl0 (by omega) hl1)
      rwa [show k + 1 + rem + 1 = k + (rem + 1) + 1 by omega] at hrun
  cases hsp : stripPad u with
  | none =>
    have hall := eq_true_of_stripPad_eq_none hsp
    obtain ⟨cs0_1, cs1_1, hc0_1, hl0_1, hc1_1, hl1_1, hrun_sk⟩ := hskip L 0 [] [] (by omega)
      (fun i _ h2 => hall i (by omega)) (by intro i; simp) (by simp) (by intro i; simp) (by simp)
    obtain ⟨cs0_2, hst0, _, hl0_2⟩ := stayMk (h := 1) hc0_1 (by omega) hl0_1
    obtain ⟨cs1_2, hst1, _, hl1_2⟩ := stayMk (h := 1) hc1_1 (by omega) hl1_1
    have hrej := t2_step quadUnpadTM rfl u (q := .skipOnes) (inH := L + 1) (t0 := ⟨1, cs0_1⟩) (t1 := ⟨1, cs1_1⟩)
      ((DetRunSpec.refl quadUnpadTM u (t2Cfg .reject (L + 1) ⟨1, cs0_2⟩ ⟨1, cs1_2⟩)).weakenSpace
        (t2_sp (by omega) hl0_2 (by omega) hl1_2))
      .stay (((WorkTape.mk 1 cs0_1).read .blank).valOr .blank, .stay)
      (((WorkTape.mk 1 cs1_1).read .blank).valOr .blank, .stay)
      (by simp [StepMachine.isHalting, quadUnpadTM])
      (by have hin : inputSymAt u (L + 1) = .rightEnd := by simp [inputSymAt, L]
          simp [quadUnpadTM, hin]) rfl hst0 hst1 (t2_sp (by omega) hl0_1 (by omega) hl1_1)
    have hsk0 : DetRunSpec quadUnpadTM u (t2Cfg .skipOnes 1 ⟨1, []⟩ ⟨1, []⟩)
        (t2Cfg .skipOnes (L + 1) ⟨1, cs0_1⟩ ⟨1, cs1_1⟩) L (S + S) := by simpa using hrun_sk
    have hfull := t2_step quadUnpadTM rfl u (q := .init) (inH := 0) (t0 := ⟨0, []⟩) (t1 := ⟨0, []⟩)
      ((hsk0.trans quadUnpadTM_isDet hrej).weakenSpace (max_le (le_refl _) (le_refl _)))
      .right (.blank, .right) (.blank, .right) (by simp [StepMachine.isHalting, quadUnpadTM])
      (by simp [quadUnpadTM]) (by simp [moveInput]) (by simp [WorkTape.update, moveWork])
      (by simp [WorkTape.update, moveWork]) (t2_sp (by omega) (by simp) (by omega) (by simp))
    rw [← hinit_eq] at hfull
    exact hfull.toTransducerOutput rfl quadUnpadTM_isDet (by omega) (by omega) none rfl
  | some w =>
    obtain ⟨r, hu_eq⟩ := (stripPad_eq_some_iff u w).mp hsp
    set n := w.length
    have hL_eq : u.length = r + 1 + n := by simp [hu_eq, n]; omega
    have hu_one : ∀ i (hi : i < r), u[i]'(by omega) = true := by
      intro i hi
      simp [hu_eq, List.getElem_append_left (show i < (List.replicate r true).length by simp; omega)]
    have hu_sep : u[r]'(by omega) = false := by
      simp [hu_eq, List.getElem_append_right (show (List.replicate r true).length ≤ r by simp)]
    have hu_w : ∀ k (hk : k < n), u[r + 1 + k]'(by omega) = w[k]'hk := by
      intro k hk
      simp only [hu_eq, List.append_assoc, List.singleton_append]
      rw [List.getElem_append_right (by simp; omega)]
      simp [show r + 1 + k - r = k + 1 by omega]
    obtain ⟨cs0_1, cs1_1, hc0_1, hl0_1, hc1_1, hl1_1, hrun_sk⟩ := hskip r 0 [] [] (by omega)
      (fun i _ h2 => hu_one i (by omega)) (by intro i; simp) (by simp) (by intro i; simp) (by simp)
    obtain ⟨cs0_2, hst0_s, hc0_2, hl0_2⟩ := stayMk (h := 1) hc0_1 (by omega) hl0_1
    obtain ⟨cs1_2, hst1_s, hc1_2, hl1_2⟩ := stayMk (h := 1) hc1_1 (by omega) hl1_1
    have hcopyW : ∀ (rem k : ℕ) (cs0 cs1 : List BitSym), k + rem = n →
        CellsHoldWord cs0 (w.take k) → cs0.length ≤ S → CellsHoldWord cs1 (unary k) → cs1.length ≤ S →
        ∃ cs0' cs1', CellsHoldWord cs0' w ∧ cs0'.length ≤ S ∧
          CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ S ∧
          DetRunSpec quadUnpadTM u (t2Cfg .copyW (r + 2 + k) ⟨k + 1, cs0⟩ ⟨k + 1, cs1⟩)
            (t2Cfg .backW L ⟨n + 1, cs0'⟩ ⟨n + 1, cs1'⟩) (rem + 1) (S + S) := by
      intro rem; induction rem with
      | zero =>
        intro k cs0 cs1 hkr hc0 hl0 hc1 hl1
        have hk : k = n := by omega
        subst hk
        have hc0w : CellsHoldWord cs0 w := by simpa [n] using hc0
        obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := n + 1) hc0w (by omega) hl0
        obtain ⟨cs1', hst1, hc1', hl1'⟩ := stayMk (h := n + 1) hc1 (by omega) hl1
        exact ⟨cs0', cs1', hc0', hl0', hc1', hl1',
          t2_step quadUnpadTM rfl u ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0' (by omega) hl1'))
            .left (((WorkTape.mk (n + 1) cs0).read .blank).valOr .blank, .stay)
            (((WorkTape.mk (n + 1) cs1).read .blank).valOr .blank, .stay)
            (by simp [StepMachine.isHalting, quadUnpadTM])
            (by have hin : inputSymAt u (r + 2 + n) = .rightEnd := by unfold inputSymAt; simp [hL_eq]
                simp [quadUnpadTM, hin]) (by simp [moveInput]; omega) hst0 hst1 (t2_sp (by omega) hl0 (by omega) hl1)⟩
      | succ rem ih =>
        intro k cs0 cs1 hkr hc0 hl0 hc1 hl1
        have hklt : k < n := by omega
        set cs0' := writeCell .blank cs0 k (BitSym.ofBool w[k])
        set cs1' := writeCell .blank cs1 k .bit1
        have hc0' : CellsHoldWord cs0' (w.take (k + 1)) := by
          rw [List.take_succ_eq_append_getElem hklt]
          have h := cellsHoldWord_writeCell_append hc0 w[k]; rwa [List.length_take_of_le (by omega)] at h
        have hc1' : CellsHoldWord cs1' (unary (k + 1)) := by
          simpa [unary, List.replicate_succ', BitSym.ofBool, cs1'] using cellsHoldWord_writeCell_append hc1 true
        obtain ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', hrest⟩ :=
          ih (k + 1) cs0' cs1' (by omega) hc0' (writeCell_length_le .blank cs0 k S _ hl0 (by omega))
            hc1' (writeCell_length_le .blank cs1 k S _ hl1 (by omega))
        exact ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'',
          t2_step quadUnpadTM rfl u hrest .right (BitSym.ofBool w[k], .right) (.bit1, .right)
            (by simp [StepMachine.isHalting, quadUnpadTM])
            (by have hin : inputSymAt u (r + 2 + k) = .sym w[k] := by
                  unfold inputSymAt
                  simp [show r + 2 + k - 1 = r + 1 + k by omega, show r + 1 + k < u.length by omega, hu_w k hklt]
                simp [quadUnpadTM, hin]) (by simp [moveInput]; omega)
            (by simp [WorkTape.update, moveWork, cs0']) (by simp [WorkTape.update, moveWork, cs1'])
            (t2_sp (by omega) hl0 (by omega) hl1)⟩
    have hbackW : ∀ (h : ℕ) (cs0 cs1 : List BitSym), h ≤ n + 1 →
        CellsHoldWord cs0 w → cs0.length ≤ S → CellsHoldWord cs1 (unary n) → cs1.length ≤ S →
        ∃ cs0' cs1', CellsHoldWord cs0' w ∧ cs0'.length ≤ S ∧
          CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ S ∧
          DetRunSpec quadUnpadTM u (t2Cfg .backW (r + h) ⟨n + 1, cs0⟩ ⟨h, cs1⟩)
            (t2Cfg .chkFwd r ⟨n + 1, cs0'⟩ ⟨1, cs1'⟩) (h + 1) (S + S) := by
      intro h; induction h with
      | zero =>
        intro cs0 cs1 _ hc0 hl0 hc1 hl1
        obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := n + 1) hc0 (by omega) hl0
        exact ⟨cs0', cs1, hc0', hl0', hc1, hl1,
          t2_step quadUnpadTM rfl u ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0' (by omega) hl1))
            .stay (((WorkTape.mk (n + 1) cs0).read .blank).valOr .blank, .stay) (.blank, .right)
            (by simp [StepMachine.isHalting, quadUnpadTM]) (by simp [quadUnpadTM, WorkTape.read])
            (by simp [moveInput]) hst0 (by simp [WorkTape.update, moveWork]) (t2_sp (by omega) hl0 (by omega) hl1)⟩
      | succ h ih =>
        intro cs0 cs1 hh hc0 hl0 hc1 hl1
        obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := n + 1) hc0 (by omega) hl0
        set cs1' := writeCell .blank cs1 h (cs1.getD h .blank)
        obtain ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', hrest⟩ := ih cs0' cs1' (by omega) hc0' hl0'
          (cellsHoldWord_write_self hc1 h) (writeCell_length_le .blank cs1 h S _ hl1 (by omega))
        exact ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'',
          t2_step quadUnpadTM rfl u hrest .left
            (((WorkTape.mk (n + 1) cs0).read .blank).valOr .blank, .stay) (cs1.getD h .blank, .left)
            (by simp [StepMachine.isHalting, quadUnpadTM])
            (by simp only [quadUnpadTM, fin2_one_ne_zero, ↓reduceIte, WorkTape.read,
                  Nat.succ_ne_zero, Nat.add_sub_cancel])
            (by simp [moveInput]) hst0 (by simp [WorkTape.update, moveWork, cs1'])
            (t2_sp (by omega) hl0 (by omega) hl1)⟩
    have hrew1_u : ∀ (h outer remO : ℕ) (cs0 cs1 : List BitSym),
        h ≤ n → 1 ≤ outer → outer ≤ n + 1 → remO ≤ r →
        CellsHoldWord cs0 w → cs0.length ≤ S → CellsHoldWord cs1 (unary n) → cs1.length ≤ S →
        ∃ cs0' cs1', CellsHoldWord cs0' w ∧ cs0'.length ≤ S ∧
          CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ S ∧
          DetRunSpec quadUnpadTM u (t2Cfg .rew1 remO ⟨outer, cs0⟩ ⟨h, cs1⟩)
            (t2Cfg .chkFwd remO ⟨outer, cs0'⟩ ⟨1, cs1'⟩) (h + 1) (S + S) := by
      intro h; induction h with
      | zero =>
        intro outer remO cs0 cs1 _ ho1 ho2 _ hc0 hl0 hc1 hl1
        obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := outer) hc0 (by omega) hl0
        exact ⟨cs0', cs1, hc0', hl0', hc1, hl1,
          t2_step quadUnpadTM rfl u ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0' (by omega) hl1))
            .stay (((WorkTape.mk outer cs0).read .blank).valOr .blank, .stay) (.blank, .right)
            (by simp [StepMachine.isHalting, quadUnpadTM])
            (by simp [quadUnpadTM, WorkTape.read, show outer ≠ 0 by omega])
            rfl hst0 (by simp [WorkTape.update, moveWork]) (t2_sp (by omega) hl0 (by omega) hl1)⟩
      | succ h ih =>
        intro outer remO cs0 cs1 hh ho1 ho2 hrr hc0 hl0 hc1 hl1
        obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := outer) hc0 (by omega) hl0
        set cs1' := writeCell .blank cs1 h (cs1.getD h .blank)
        obtain ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', hrest⟩ :=
          ih outer remO cs0' cs1' (by omega) ho1 ho2 hrr hc0' hl0'
            (cellsHoldWord_write_self hc1 h) (writeCell_length_le .blank cs1 h S _ hl1 (by omega))
        exact ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'',
          t2_step quadUnpadTM rfl u hrest .stay
            (((WorkTape.mk outer cs0).read .blank).valOr .blank, .stay) (cs1.getD h .blank, .left)
            (by simp [StepMachine.isHalting, quadUnpadTM])
            (by simp only [quadUnpadTM, ↓reduceIte, fin2_one_ne_zero, WorkTape.read,
                  show outer ≠ 0 by omega, Nat.succ_ne_zero, Nat.add_sub_cancel])
            rfl hst0 (by simp [WorkTape.update, moveWork, cs1']) (t2_sp (by omega) hl0 (by omega) hl1)⟩
    have hchkBlock : ∀ (rem k outer remO : ℕ) (cs0 cs1 : List BitSym),
        k + rem = n → 1 ≤ outer → outer ≤ n + 1 → remO ≤ r →
        CellsHoldWord cs0 w → cs0.length ≤ S → CellsHoldWord cs1 (unary n) → cs1.length ≤ S →
        (rem + 1 ≤ remO →
          ∃ cs0' cs1', CellsHoldWord cs0' w ∧ cs0'.length ≤ S ∧
            CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ S ∧
            DetRunSpec quadUnpadTM u (t2Cfg .chkFwd remO ⟨outer, cs0⟩ ⟨k + 1, cs1⟩)
              (t2Cfg .rew1 (remO - (rem + 1)) ⟨outer - 1, cs0'⟩ ⟨n, cs1'⟩) (rem + 1) (S + S)) ∧
        (remO < rem + 1 →
          ∃ cEnd, cEnd.state = .reject ∧
            DetRunSpec quadUnpadTM u (t2Cfg .chkFwd remO ⟨outer, cs0⟩ ⟨k + 1, cs1⟩)
              cEnd (remO + 1) (S + S)) := by
      intro rem; induction rem with
      | zero =>
        intro k outer remO cs0 cs1 hkr ho1 ho2 hrr hc0 hl0 hc1 hl1
        have hk : k = n := by omega
        subst hk
        have hbl : cs1.getD n .blank = .blank := cellsHoldWord_getD_ge hc1 (by simp [unary, n])
        constructor
        · intro hpos
          have h1 : u[remO - 1]'(by omega) = true := hu_one (remO - 1) (by omega)
          set cs0' := writeCell .blank cs0 (outer - 1) (cs0.getD (outer - 1) .blank)
          set cs1' := writeCell .blank cs1 n .blank
          have hl0' : cs0'.length ≤ S := writeCell_length_le .blank cs0 _ S _ hl0 (by omega)
          have hl1' : cs1'.length ≤ S := writeCell_length_le .blank cs1 n S _ hl1 (by omega)
          refine ⟨cs0', cs1', cellsHoldWord_write_self hc0 (outer - 1), hl0',
            by have h := cellsHoldWord_write_self hc1 n; rwa [hbl] at h, hl1',
            t2_step quadUnpadTM rfl u ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0' (by omega) hl1'))
              .left (((WorkTape.mk outer cs0).read .blank).valOr .blank, .left) (.blank, .left)
              (by simp [StepMachine.isHalting, quadUnpadTM])
              (by have hin : inputSymAt u remO = .sym true := by
                    unfold inputSymAt; simp [show remO ≠ 0 by omega, show remO - 1 < u.length by omega, h1]
                  simp only [quadUnpadTM, hin, fin2_one_ne_zero, ↓reduceIte, WorkTape.read,
                    Nat.succ_ne_zero, Nat.add_sub_cancel, hbl]) (by simp [moveInput])
              (by simp [WorkTape.update, WorkTape.read, WorkSym.valOr, moveWork, show outer ≠ 0 by omega, cs0'])
              (by simp [WorkTape.update, moveWork, cs1']) (t2_sp (by omega) hl0 (by omega) hl1)⟩
        · intro hz
          have h0 : remO = 0 := by omega
          subst h0
          obtain ⟨cs0', hst0, _, hl0'⟩ := stayMk (h := outer) hc0 (by omega) hl0
          obtain ⟨cs1', hst1, _, hl1'⟩ := stayMk (h := n + 1) hc1 (by omega) hl1
          exact ⟨t2Cfg .reject 0 ⟨outer, cs0'⟩ ⟨n + 1, cs1'⟩, rfl,
            t2_step quadUnpadTM rfl u ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0' (by omega) hl1'))
              .stay (((WorkTape.mk outer cs0).read .blank).valOr .blank, .stay)
              (((WorkTape.mk (n + 1) cs1).read .blank).valOr .blank, .stay)
              (by simp [StepMachine.isHalting, quadUnpadTM]) (by simp [quadUnpadTM, inputSymAt])
              rfl hst0 hst1 (t2_sp (by omega) hl0 (by omega) hl1)⟩
      | succ rem ih =>
        intro k outer remO cs0 cs1 hkr ho1 ho2 hrr hc0 hl0 hc1 hl1
        have h1k : cs1.getD k .blank = .bit1 := by
          simpa [unary, BitSym.ofBool] using
            cellsHoldWord_getD_lt hc1 (show k < (unary n).length by simp [unary]; omega)
        have hstep1 : 1 ≤ remO → ∃ cs0' cs1', CellsHoldWord cs0' w ∧ cs0'.length ≤ S ∧
            CellsHoldWord cs1' (unary n) ∧ cs1'.length ≤ S ∧
            ∀ cEnd st, DetRunSpec quadUnpadTM u (t2Cfg .chkFwd (remO - 1) ⟨outer, cs0'⟩ ⟨k + 2, cs1'⟩) cEnd st (S + S) →
              DetRunSpec quadUnpadTM u (t2Cfg .chkFwd remO ⟨outer, cs0⟩ ⟨k + 1, cs1⟩) cEnd (st + 1) (S + S) := by
          intro hpos
          have h1 : u[remO - 1]'(by omega) = true := hu_one (remO - 1) (by omega)
          obtain ⟨cs0', hst0, hc0', hl0'⟩ := stayMk (h := outer) hc0 (by omega) hl0
          set cs1' := writeCell .blank cs1 k .bit1
          refine ⟨cs0', cs1', hc0', hl0', by have h := cellsHoldWord_write_self hc1 k; rwa [h1k] at h,
            writeCell_length_le .blank cs1 k S _ hl1 (by omega), fun cEnd st hrest =>
            t2_step quadUnpadTM rfl u hrest .left
              (((WorkTape.mk outer cs0).read .blank).valOr .blank, .stay) (.bit1, .right)
              (by simp [StepMachine.isHalting, quadUnpadTM])
              (by have hin : inputSymAt u remO = .sym true := by
                    unfold inputSymAt; simp [show remO ≠ 0 by omega, show remO - 1 < u.length by omega, h1]
                  simp only [quadUnpadTM, hin, fin2_one_ne_zero, ↓reduceIte, WorkTape.read,
                    Nat.succ_ne_zero, Nat.add_sub_cancel, h1k]) (by simp [moveInput]) hst0
              (by simp [WorkTape.update, moveWork, cs1']) (t2_sp (by omega) hl0 (by omega) hl1)⟩
        constructor
        · intro hge
          obtain ⟨cs0', cs1', hc0', hl0', hc1', hl1', hst⟩ := hstep1 (by omega)
          obtain ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', hrest⟩ :=
            (ih (k + 1) outer (remO - 1) cs0' cs1' (by omega) ho1 ho2 (by omega) hc0' hl0' hc1' hl1').1 (by omega)
          refine ⟨cs0'', cs1'', h0'', hl0'', h1'', hl1'', ?_⟩
          have hrun := hst _ _ hrest
          rwa [show remO - 1 - (rem + 1) = remO - (rem + 1 + 1) by omega] at hrun
        · intro hlt
          cases remO with
          | zero =>
            obtain ⟨cs0', hst0, _, hl0'⟩ := stayMk (h := outer) hc0 (by omega) hl0
            obtain ⟨cs1', hst1, _, hl1'⟩ := stayMk (h := k + 1) hc1 (by omega) hl1
            exact ⟨t2Cfg .reject 0 ⟨outer, cs0'⟩ ⟨k + 1, cs1'⟩, rfl,
              t2_step quadUnpadTM rfl u ((DetRunSpec.refl _ _ _).weakenSpace (t2_sp (by omega) hl0' (by omega) hl1'))
                .stay (((WorkTape.mk outer cs0).read .blank).valOr .blank, .stay)
                (((WorkTape.mk (k + 1) cs1).read .blank).valOr .blank, .stay)
                (by simp [StepMachine.isHalting, quadUnpadTM]) (by simp [quadUnpadTM, inputSymAt])
                rfl hst0 hst1 (t2_sp (by omega) hl0 (by omega) hl1)⟩
          | succ remO =>
            obtain ⟨cs0', cs1', hc0', hl0', hc1', hl1', hst⟩ := hstep1 (by omega)
            obtain ⟨cEnd, hrej, hrest⟩ :=
              (ih (k + 1) outer remO cs0' cs1' (by omega) ho1 ho2 (by omega) hc0' hl0' hc1' hl1').2 (by omega)
            exact ⟨cEnd, hrej, hst cEnd _ (by simpa using hrest)⟩
    have houter_u : ∀ (outer remO : ℕ) (cs0 cs1 : List BitSym),
        1 ≤ outer → outer ≤ n + 1 → remO ≤ r →
        CellsHoldWord cs0 w → cs0.length ≤ S → CellsHoldWord cs1 (unary n) → cs1.length ≤ S →
        ∃ cEnd steps, steps ≤ 2 * remO + 2 ∧
          (if remO = outer * (n + 1) then
            cEnd.state = .accept ∧ (cEnd.tapes 0).head = 0 ∧ CellsHoldWord (cEnd.tapes 0).cells w
          else cEnd.state = .reject) ∧
          DetRunSpec quadUnpadTM u (t2Cfg .chkFwd remO ⟨outer, cs0⟩ ⟨1, cs1⟩) cEnd steps (S + S) := by
      intro outer; induction outer with
      | zero => intro _ _ _ h; omega
      | succ outer ih =>
        intro remO cs0 cs1 _ ho2 hrr hc0 hl0 hc1 hl1
        by_cases hblock : n + 1 ≤ remO
        · obtain ⟨cs0_1, cs1_1, h0_1, hl0_1, h1_1, hl1_1, hrun_b⟩ :=
            (hchkBlock n 0 (outer + 1) remO cs0 cs1 (by omega) (by omega) ho2 hrr hc0 hl0 hc1 hl1).1 hblock
          cases outer with
          | zero =>
            obtain ⟨cs1_f, hst1_f, _, hl1_f⟩ := stayMk (h := n) h1_1 (by omega) hl1_1
            by_cases heq : remO = 1 * (n + 1)
            · have hz : remO - (n + 1) = 0 := by omega
              have hfin := t2_step quadUnpadTM rfl u (q := .rew1) (inH := remO - (n + 1))
                (t0 := ⟨0, cs0_1⟩) (t1 := ⟨n, cs1_1⟩)
                ((DetRunSpec.refl quadUnpadTM u (t2Cfg .accept (remO - (n + 1)) ⟨0, cs0_1⟩ ⟨n, cs1_f⟩)).weakenSpace
                  (t2_sp (by omega) hl0_1 (by omega) hl1_f))
                .stay (.blank, .stay) (((WorkTape.mk n cs1_1).read .blank).valOr .blank, .stay)
                (by simp [StepMachine.isHalting, quadUnpadTM])
                (by simp [quadUnpadTM, WorkTape.read, inputSymAt, hz]) rfl
                (by simp [WorkTape.update, moveWork]) hst1_f (t2_sp (by omega) hl0_1 (by omega) hl1_1)
              exact ⟨t2Cfg .accept (remO - (n + 1)) ⟨0, cs0_1⟩ ⟨n, cs1_f⟩, (n + 1) + 1, by omega,
                by simp [heq, t2Cfg, h0_1],
                (hrun_b.trans quadUnpadTM_isDet hfin).weakenSpace (max_le (le_refl _) (le_refl _))⟩
            · have h1 := hu_one (remO - (n + 1) - 1) (by omega)
              have hfin := t2_step quadUnpadTM rfl u (q := .rew1) (inH := remO - (n + 1))
                (t0 := ⟨0, cs0_1⟩) (t1 := ⟨n, cs1_1⟩)
                ((DetRunSpec.refl quadUnpadTM u (t2Cfg .reject (remO - (n + 1)) ⟨0, cs0_1⟩ ⟨n, cs1_f⟩)).weakenSpace
                  (t2_sp (by omega) hl0_1 (by omega) hl1_f))
                .stay (.blank, .stay) (((WorkTape.mk n cs1_1).read .blank).valOr .blank, .stay)
                (by simp [StepMachine.isHalting, quadUnpadTM])
                (by have hin : inputSymAt u (remO - (n + 1)) = .sym true := by
                      unfold inputSymAt
                      simp [show remO - (n + 1) ≠ 0 by omega, show remO - (n + 1) - 1 < u.length by omega, h1]
                    simp [quadUnpadTM, WorkTape.read, WorkSym.valOr, hin]) rfl
                (by simp [WorkTape.update, moveWork]) hst1_f (t2_sp (by omega) hl0_1 (by omega) hl1_1)
              exact ⟨t2Cfg .reject (remO - (n + 1)) ⟨0, cs0_1⟩ ⟨n, cs1_f⟩, (n + 1) + 1, by omega,
                by simp [show remO ≠ n + 1 by omega, t2Cfg],
                (hrun_b.trans quadUnpadTM_isDet hfin).weakenSpace (max_le (le_refl _) (le_refl _))⟩
          | succ outer =>
            obtain ⟨cs0_2, cs1_2, h0_2, hl0_2, h1_2, hl1_2, hrun_r⟩ :=
              hrew1_u n (outer + 1) (remO - (n + 1)) cs0_1 cs1_1 (le_refl _) (by omega) (by omega)
                (by omega) h0_1 hl0_1 h1_1 hl1_1
            obtain ⟨cEnd, st_ih, hst_ih, hend, hrun_ih⟩ :=
              ih (remO - (n + 1)) cs0_2 cs1_2 (by omega) (by omega) (by omega) h0_2 hl0_2 h1_2 hl1_2
            have heq_iff : (remO = (outer + 1 + 1) * (n + 1)) ↔ (remO - (n + 1) = (outer + 1) * (n + 1)) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact ⟨cEnd, (n + 1) + ((n + 1) + st_ih), by omega, by simpa [heq_iff] using hend,
              (hrun_b.trans quadUnpadTM_isDet ((hrun_r.trans quadUnpadTM_isDet hrun_ih).weakenSpace
                (max_le (le_refl _) (le_refl _)))).weakenSpace (max_le (le_refl _) (le_refl _))⟩
        · obtain ⟨cEnd, hrej, hrun_rej⟩ :=
            (hchkBlock n 0 (outer + 1) remO cs0 cs1 (by omega) (by omega) ho2 hrr hc0 hl0 hc1 hl1).2 (by omega)
          have hne : remO ≠ (outer + 1) * (n + 1) := by
            have := Nat.mul_le_mul_right (n + 1) (show 1 ≤ outer + 1 by omega); simp only [Nat.one_mul] at this; omega
          exact ⟨cEnd, remO + 1, by omega, by simp [hne, hrej], hrun_rej⟩
    obtain ⟨cs0_3, cs1_3, h0_3, hl0_3, h1_3, hl1_3, hrun_cw⟩ :=
      hcopyW n 0 cs0_2 cs1_2 (by omega) (by simpa using hc0_2) hl0_2 (by simpa [unary] using hc1_2) hl1_2
    obtain ⟨cs0_4, cs1_4, h0_4, hl0_4, h1_4, hl1_4, hrun_bw⟩ :=
      hbackW (n + 1) cs0_3 cs1_3 (le_refl _) h0_3 hl0_3 h1_3 hl1_3
    obtain ⟨cEnd, st_o, hst_o, hend, hrun_o⟩ :=
      houter_u (n + 1) r cs0_4 cs1_4 (by omega) (le_refl _) (le_refl _) h0_4 hl0_4 h1_4 hl1_4
    have hcw0 : DetRunSpec quadUnpadTM u (t2Cfg .copyW (r + 2) ⟨1, cs0_2⟩ ⟨1, cs1_2⟩)
        (t2Cfg .backW L ⟨n + 1, cs0_3⟩ ⟨n + 1, cs1_3⟩) (n + 1) (S + S) := by simpa using hrun_cw
    have hbw0 : DetRunSpec quadUnpadTM u (t2Cfg .backW L ⟨n + 1, cs0_3⟩ ⟨n + 1, cs1_3⟩)
        (t2Cfg .chkFwd r ⟨n + 1, cs0_4⟩ ⟨1, cs1_4⟩) (n + 1 + 1) (S + S) := by
      rwa [show r + (n + 1) = L by omega] at hrun_bw
    have hsep := t2_step quadUnpadTM rfl u (q := .skipOnes) (inH := r + 1) (t0 := ⟨1, cs0_1⟩) (t1 := ⟨1, cs1_1⟩)
      (((hcw0.trans quadUnpadTM_isDet hbw0).trans quadUnpadTM_isDet hrun_o).weakenSpace
          (max_le (max_le (le_refl _) (le_refl _)) (le_refl _)))
      .right (((WorkTape.mk 1 cs0_1).read .blank).valOr .blank, .stay)
      (((WorkTape.mk 1 cs1_1).read .blank).valOr .blank, .stay)
      (by simp [StepMachine.isHalting, quadUnpadTM])
      (by have hin : inputSymAt u (r + 1) = .sym false := by
            unfold inputSymAt; simp [show r < u.length by omega, hu_sep]
          simp [quadUnpadTM, hin]) (by simp [moveInput]; omega) hst0_s hst1_s (t2_sp (by omega) hl0_1 (by omega) hl1_1)
    have hsk0 : DetRunSpec quadUnpadTM u (t2Cfg .skipOnes 1 ⟨1, []⟩ ⟨1, []⟩)
        (t2Cfg .skipOnes (r + 1) ⟨1, cs0_1⟩ ⟨1, cs1_1⟩) r (S + S) := by simpa using hrun_sk
    have hfull := t2_step quadUnpadTM rfl u (q := .init) (inH := 0) (t0 := ⟨0, []⟩) (t1 := ⟨0, []⟩)
      ((hsk0.trans quadUnpadTM_isDet hsep).weakenSpace (max_le (le_refl _) (le_refl _)))
      .right (.blank, .right) (.blank, .right) (by simp [StepMachine.isHalting, quadUnpadTM])
      (by simp [quadUnpadTM]) (by simp [moveInput]) (by simp [WorkTape.update, moveWork])
      (by simp [WorkTape.update, moveWork]) (t2_sp (by omega) (by simp) (by omega) (by simp))
    rw [← hinit_eq] at hfull
    have htime : r + ((n + 1) + (n + 1 + 1) + st_o + 1) + 1 ≤ 6 * S := by dsimp only [S, L]; omega
    have hsp_b : S + S ≤ 6 * S := by omega
    have hcond : (L = quadPad w.length) ↔ (r = (n + 1) * (n + 1)) := by
      dsimp only [L, n]; unfold quadPad; omega
    dsimp only
    by_cases hq : L = quadPad w.length
    · simp only [hq, ↓reduceIte]
      have hacc : cEnd.state = .accept ∧ (cEnd.tapes 0).head = 0 ∧ CellsHoldWord (cEnd.tapes 0).cells w := by
        simpa [hcond.mp hq] using hend
      exact hfull.toTransducerOutput rfl quadUnpadTM_isDet htime hsp_b (some w) ⟨hacc.1, hacc.2.1, hacc.2.2⟩
    · simp only [hq, ↓reduceIte]
      have hrej : cEnd.state = .reject := by
        simpa [show ¬ (r = (n + 1) * (n + 1)) from mt hcond.mpr hq] using hend
      exact hfull.toTransducerOutput rfl quadUnpadTM_isDet htime hsp_b none hrej

/-- `quadPad` is a concrete time-constructible padding function. -/
theorem quadPad_timeConstructible : TimeConstructiblePad quadPad where
  grow := quadPad_grow
  pad_transducer := ⟨QuadPadState, inferInstance, inferInstance, 1, quadPadTM, 6, quadPadTM_isDet, quadPadTM_spec⟩
  unpad_transducer :=
    ⟨QuadUnpadState, inferInstance, inferInstance, 1, quadUnpadTM, 6, quadUnpadTM_isDet, quadUnpadTM_spec⟩

/-- `quadPad` is a concrete space-constructible padding function. -/
theorem quadPad_spaceConstructible : SpaceConstructiblePad quadPad :=
  quadPad_timeConstructible.toSpace

/-- **Iterated Quadratic Padding (Time):** `E = NE → EXP = NEXP`. -/
theorem book74_E_eq_NE_implies_EXP_eq_NEXP (hE : ∀ L : Language, InE L ↔ InNE L) :
    ∀ L : Language, InEXP L ↔ InNEXP L := by
  have hstep : ∀ (d c : ℕ) (L : Language), NDetTimeClass (fun n => 2 ^ ((c + 1) * (n + 1) ^ (2 ^ d))) L → InEXP L := by
    intro d; induction d with
    | zero => intro c L hL; exact inE_subset_inEXP ((hE L).mpr ⟨c + 1, by simpa using hL⟩)
    | succ d ih =>
      intro c L hL
      have hlin : ∃ a : ℕ, ∀ m, m ≤ a * (2 ^ ((c + 1) * (m + 1) ^ (2 ^ d)) + 1) := ⟨1, fun m => by
        have hp : m + 1 ≤ (m + 1) ^ (2 ^ d) := by
          simpa using Nat.pow_le_pow_right (show 0 < m + 1 by omega) (Nat.one_le_pow d 2 (by omega))
        have h1 : m + 1 ≤ (c + 1) * (m + 1) ^ (2 ^ d) := le_trans hp (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))
        have h2 : m ≤ 2 ^ ((c + 1) * (m + 1) ^ (2 ^ d)) :=
          le_trans (le_trans (Nat.le_succ m) Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (show 0 < 2 by omega) h1)
        omega⟩
      have hL' : NDetTimeClass (fun n => 2 ^ ((c + 1) * (quadPad n + 1) ^ (2 ^ d))) L :=
        nDetTimeClass_mono hL ⟨1, fun n => by
          have hq : (n + 1) ^ 2 ≤ quadPad n + 1 := by rw [sq]; unfold quadPad; omega
          have hdom : (c + 1) * (n + 1) ^ (2 ^ (d + 1)) ≤ (c + 1) * (quadPad n + 1) ^ (2 ^ d) := by
            rw [pow_succ', pow_mul]; exact Nat.mul_le_mul_left (c + 1) (Nat.pow_le_pow_left hq (2 ^ d))
          have := Nat.pow_le_pow_right (show 0 < 2 by omega) hdom; omega⟩
      obtain ⟨k, hpad_exp⟩ := ih c (padLang quadPad L) (padLang_in_nDetTimeClass quadPad_timeConstructible hlin hL')
      have hpad_exp1 : DetTimeClass (fun m => 2 ^ ((m + 1) ^ (k + 1))) (padLang quadPad L) :=
        detTimeClass_mono hpad_exp ⟨1, fun m => by
          have := Nat.pow_le_pow_right (show 0 < 2 by omega)
            (Nat.pow_le_pow_right (show 0 < m + 1 by omega) (show k ≤ k + 1 by omega)); omega⟩
      have hlin1 : ∃ a : ℕ, ∀ m, m ≤ a * (2 ^ ((m + 1) ^ (k + 1)) + 1) := ⟨1, fun m => by
        have hp : m + 1 ≤ (m + 1) ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right (show 0 < m + 1 by omega) (show 1 ≤ k + 1 by omega)
        have h2 : m ≤ 2 ^ ((m + 1) ^ (k + 1)) :=
          le_trans (le_trans (Nat.le_succ m) Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (show 0 < 2 by omega) hp)
        omega⟩
      have hL_det := of_padLang_in_detTimeClass quadPad_timeConstructible hlin1 hpad_exp1
      refine ⟨4 * (k + 1), detTimeClass_mono hL_det ⟨2 ^ (3 ^ (k + 1)), fun n => ?_⟩⟩
      cases n with
      | zero => simp [quadPad]; omega
      | succ n =>
        have hq4 : quadPad (n + 1) + 1 ≤ (n + 2) ^ 4 := by
          have hsq : n + 3 ≤ 2 * ((n + 2) * (n + 2)) := by
            have := Nat.le_mul_of_pos_right (n + 2) (show 0 < n + 2 by omega); omega
          have h3 : quadPad (n + 1) + 1 ≤ 3 * ((n + 2) * (n + 2)) := by
            change (n + 2) * (n + 2) + (n + 1) + 1 + 1 ≤ 3 * ((n + 2) * (n + 2)); omega
          have h4 : 3 ≤ (n + 2) * (n + 2) := by
            have := Nat.mul_le_mul (show 2 ≤ n + 2 by omega) (show 2 ≤ n + 2 by omega); omega
          calc quadPad (n + 1) + 1 ≤ 3 * ((n + 2) * (n + 2)) := h3
            _ ≤ ((n + 2) * (n + 2)) * ((n + 2) * (n + 2)) := Nat.mul_le_mul_right _ h4
            _ = (n + 2) ^ 4 := by simp [pow_succ, Nat.mul_assoc]
        have hpk : (quadPad (n + 1) + 1) ^ (k + 1) ≤ (n + 2) ^ (4 * (k + 1)) := by
          rw [pow_mul]; exact Nat.pow_le_pow_left hq4 (k + 1)
        have hpow := Nat.pow_le_pow_right (show 0 < 2 by omega) hpk
        exact le_trans (by omega : 2 ^ ((quadPad (n + 1) + 1) ^ (k + 1)) ≤ 1 * (2 ^ ((n + 2) ^ (4 * (k + 1))) + 1))
          (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega)))
  intro L; refine ⟨fun ⟨k, hk⟩ => ⟨k, detTimeClass_subset_nDetTimeClass hk⟩, fun ⟨k, hk⟩ => ?_⟩
  exact hstep k 0 L (nDetTimeClass_mono hk ⟨1, fun n => by
    have hp := Nat.pow_le_pow_right (show 0 < n + 1 by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by omega) hp; simp only [Nat.zero_add, Nat.one_mul]; omega⟩)

/-- **Flagship Theorem 1c (Book 1974 Upward Time Collapse):** `P = NP → (E = NE ∧ EXP = NEXP)`. -/
theorem book74_P_eq_NP_implies_E_eq_NE_and_EXP_eq_NEXP (hPNP : ∀ L : Language, InP L ↔ InNP L) :
    (∀ L : Language, InE L ↔ InNE L) ∧ (∀ L : Language, InEXP L ↔ InNEXP L) := by
  have hENE : ∀ L : Language, InE L ↔ InNE L := fun L => by
    rw [inE_iff_toTally_inP, inNE_iff_toTally_inNP]; exact hPNP (toTally L)
  exact ⟨hENE, book74_E_eq_NE_implies_EXP_eq_NEXP hENE⟩

/-- **Iterated Quadratic Padding (Space):** `LINSPACE = NLINSPACE → PSPACE = NPSPACE`. -/
theorem book74_linSpace_eq_nLinSpace_implies_PSPACE_eq_NPSPACE (hLin : ∀ L : Language, InLINSPACE L ↔ InNLINSPACE L) :
    ∀ L : Language, InPSPACE L ↔ InNPSPACE L := by
  have hstep : ∀ (d : ℕ) (L : Language), NDetSpaceClass (fun n => (n + 1) ^ (2 ^ d)) L → InPSPACE L := by
    intro d; induction d with
    | zero => intro L hL; exact ⟨1, by simpa [InLINSPACE] using (hLin L).mpr (by simpa [InNLINSPACE] using hL)⟩
    | succ d ih =>
      intro L hL
      have hlin : ∃ a : ℕ, ∀ m, m ≤ a * ((m + 1) ^ (2 ^ d) + 1) := ⟨1, fun m => by
        have hp : m + 1 ≤ (m + 1) ^ (2 ^ d) := by
          simpa using Nat.pow_le_pow_right (show 0 < m + 1 by omega) (Nat.one_le_pow d 2 (by omega))
        omega⟩
      have hL' : NDetSpaceClass (fun n => (quadPad n + 1) ^ (2 ^ d)) L :=
        nDetSpaceClass_mono hL ⟨1, fun n => by
          have hq : (n + 1) ^ 2 ≤ quadPad n + 1 := by rw [sq]; unfold quadPad; omega
          rw [pow_succ', pow_mul]; have := Nat.pow_le_pow_left hq (2 ^ d); omega⟩
      obtain ⟨k, hpad_ps⟩ := ih (padLang quadPad L) (padLang_in_nDetSpaceClass quadPad_spaceConstructible hlin hL')
      have hpad_ps1 : DetSpaceClass (fun m => (m + 1) ^ (k + 1)) (padLang quadPad L) :=
        detSpaceClass_mono hpad_ps ⟨1, fun m => by
          have := Nat.pow_le_pow_right (show 0 < m + 1 by omega) (show k ≤ k + 1 by omega); omega⟩
      have hlin1 : ∃ a : ℕ, ∀ m, m ≤ a * ((m + 1) ^ (k + 1) + 1) := ⟨1, fun m => by
        have hp : m + 1 ≤ (m + 1) ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right (show 0 < m + 1 by omega) (show 1 ≤ k + 1 by omega)
        omega⟩
      have hL_ds := of_padLang_in_detSpaceClass quadPad_spaceConstructible hlin1 hpad_ps1
      refine ⟨2 * (k + 1), detSpaceClass_mono hL_ds ⟨3 ^ (k + 1), fun n => ?_⟩⟩
      have hq3 : quadPad n + 1 ≤ 3 * (n + 1) ^ 2 := by
        have h1 : n + 2 ≤ 2 * ((n + 1) * (n + 1)) := by
          have := Nat.le_mul_of_pos_right (n + 1) (show 0 < n + 1 by omega); omega
        rw [sq]; unfold quadPad; omega
      have hpk : (quadPad n + 1) ^ (k + 1) ≤ 3 ^ (k + 1) * (n + 1) ^ (2 * (k + 1)) := by
        calc (quadPad n + 1) ^ (k + 1) ≤ (3 * (n + 1) ^ 2) ^ (k + 1) := Nat.pow_le_pow_left hq3 (k + 1)
          _ = 3 ^ (k + 1) * ((n + 1) ^ 2) ^ (k + 1) := mul_pow _ _ _
          _ = 3 ^ (k + 1) * (n + 1) ^ (2 * (k + 1)) := by rw [← pow_mul]
      exact le_trans hpk (Nat.mul_le_mul_left _ (Nat.le_succ _))
  intro L; refine ⟨fun ⟨k, hk⟩ => ⟨k, detSpaceClass_subset_nDetSpaceClass hk⟩, fun ⟨k, hk⟩ => ?_⟩
  exact hstep k L (nDetSpaceClass_mono hk ⟨1, fun n => by
    have := Nat.pow_le_pow_right (show 0 < n + 1 by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := k))); omega⟩)

/-- **Flagship Theorem 1d (Book 1974 Upward Space Collapse):** `L = NL → (LINSPACE = NLINSPACE ∧ PSPACE = NPSPACE)`. -/
theorem book74_L_eq_NL_implies_LinSpace_and_PSPACE (hLNL : ∀ L : Language, InLOGSPACE L ↔ InNL L) :
    (∀ L : Language, InLINSPACE L ↔ InNLINSPACE L) ∧ (∀ L : Language, InPSPACE L ↔ InNPSPACE L) := by
  have hLin : ∀ L : Language, InLINSPACE L ↔ InNLINSPACE L := fun L => by
    rw [inLinSpace_iff_toTally_inLogSpace, inNLinSpace_iff_toTally_inNL]; exact hLNL (toTally L)
  exact ⟨hLin, book74_linSpace_eq_nLinSpace_implies_PSPACE_eq_NPSPACE hLin⟩

end PNP.Book74
