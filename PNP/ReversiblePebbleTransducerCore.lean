/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import PNP.EM65FiniteTransducerCore
import PNP.RS59FiniteAutomataCore
import PNP.RS59TwoWayCrossingTableCore

/-!
# Reversible Pebble Transducers Core Model (`k-PT=` and `k-PT`)

This module formalizes the syntax, circular-word operational semantics, determinism,
reverse-determinism, reversibility, output reversal, two-way equivalence, and anchor bridges for
pebble transducers following:

- Luc Dartois, Paul Gastin, Loïc Germerie Guizouarn, and Shankaranarayanan Krishna,
  *"Reversible Pebble Transducers"*, `arXiv:2506.11334` (CONCUR 2025), Sections 2, 4.1, and
  Appendix A.

## Main Components

1. **Circular Tape & Head Movement (`HeadDir`, `circTape`, `moveHead`):**
   Circular tape `#u` of length `|u| + 1` with endmarker `none` at index `0`, state-based head
   directions `{stay, right, left}`, and involution laws for `HeadDir.rev`.
2. **Pebble Stack, Guards & Operations (`PebTest`, `PebOp`, `PebOp.rev`, `PebOp.transformTest`):**
   Stack-disciplined `k`-pebble guards (`head = pᵢ`, `pᵢ = pⱼ`, Boolean combinations), basic
   equality-free fragment (`PebTest.IsBasic`), reversible stack operations (`nop`, `drop i`,
   `lift i`), and the Section 4.1 guard transformer `PebOp.transformTest`.
3. **Operational Semantics, Reversibility, & Output Reversal (`PebTransducer`, `revPT`):**
   Forward and backward transition enabling, determinism (`IsDet`), reverse-determinism
   (`IsRevDet`), reversibility (`IsReversible`), and Section 4.1 output reversal `revPT`.
4. **Appendix A (`TwoWayTrans` ↔ `0-PT`) & Anchor Bridges:**
   Between-letter two-way transducers `TwoWayTrans`, reversibility-preserving equivalences
   `zeroPTToTwoWay` (`Lemma A.1`) and `toZeroPT` (`Lemma A.2`), and bridges to
   `RS59FiniteAutomataCore.RS59DFA` (`dfaToZeroPT`),
   `RS59TwoWayCrossingTableCore.shepherdsonDFA` (`shepherdsonZeroPT`), and
   `EM65FiniteTransducerCore.NormFST` (`normFSTToZeroPT`). (`GI09PebbleTwoWayCore` bridges live in
   `PNP.ReversiblePebbleCompositionTheorem`.)
-/

set_option autoImplicit false

namespace PNP.ReversiblePebbleTransducerCore

open PNP.EM65FiniteTransducerCore
open PNP.RS59FiniteAutomataCore
open PNP.RS59TwoWayCrossingTableCore

/-! ## Section 1: Circular Tape and Head Movement -/

/-- Head movement polarity assigned to each state of a pebble transducer (`Q_0`, `Q_{+1}`,
`Q_{-1}`). -/
inductive HeadDir where
  -- Head remains on the current cell (`0`).
  | stay
  -- Head moves one cell clockwise on `#u` (`+1`).
  | right
  -- Head moves one cell counter-clockwise on `#u` (`-1`).
  | left
  deriving DecidableEq, Repr

namespace HeadDir

/-- Reverses head movement polarity (`right ↔ left`, `stay ↔ stay`). -/
def rev : HeadDir → HeadDir
  | .stay => .stay
  | .right => .left
  | .left => .right

/-- `HeadDir.rev` is an involution. -/
@[simp] theorem rev_rev (d : HeadDir) : d.rev.rev = d := by
  cases d <;> rfl

end HeadDir

/-- Circular tape `#u` represented as `none :: u.map some`, with endmarker `# = none` at index `0`
and input symbol `u[i - 1]` at index `i` (`1 ≤ i ≤ u.length`). -/
def circTape {α : Type} (u : List α) : List (Option α) :=
  none :: u.map some

/-- Length of `circTape u` is `u.length + 1`. -/
@[simp] theorem circTape_length {α : Type} (u : List α) :
    (circTape u).length = u.length + 1 := by
  simp [circTape]

/-- Reads the symbol at extended position `h : Fin (u.length + 1)` on `#u`. -/
def readCirc {α : Type} (u : List α) (h : Fin (u.length + 1)) : Option α :=
  (circTape u)[h.val]'(by simp [h.isLt])

/-- Position `0` on `#u` always holds the circular endmarker `none` (`#`). -/
@[simp] theorem readCirc_zero {α : Type} (u : List α) :
    readCirc u ⟨0, Nat.zero_lt_succ u.length⟩ = none := by
  simp [readCirc, circTape]

/-- Nonzero position `i + 1` on `#u` holds `some u[i]`. -/
@[simp] theorem readCirc_succ {α : Type} (u : List α) (i : ℕ) (hi : i < u.length) :
    readCirc u ⟨i + 1, Nat.succ_lt_succ hi⟩ = some u[i] := by
  simp [readCirc, circTape]

/-- `readCirc u h = none` if and only if `h.val = 0`. -/
theorem readCirc_eq_none_iff {α : Type} (u : List α) (h : Fin (u.length + 1)) :
    readCirc u h = none ↔ h.val = 0 := by
  rcases h with ⟨v, hv⟩
  cases v with
  | zero => simp [readCirc, circTape]
  | succ i => simp [readCirc, circTape]

/-- Advances head position `h : Fin (n + 1)` by direction `d` modulo `n + 1`. -/
def moveHead {n : ℕ} (d : HeadDir) (h : Fin (n + 1)) : Fin (n + 1) :=
  match d with
  | .stay => h
  | .right => if hr : h.val + 1 < n + 1 then ⟨h.val + 1, hr⟩ else ⟨0, Nat.zero_lt_succ n⟩
  | .left => if hz : h.val = 0 then ⟨n, Nat.lt_succ_self n⟩ else ⟨h.val - 1, by omega⟩

private theorem moveHead_val {n : ℕ} (d : HeadDir) (h : Fin (n + 1)) :
    (moveHead d h).val = match d with
      | .stay => h.val
      | .right => if h.val + 1 < n + 1 then h.val + 1 else 0
      | .left => if h.val = 0 then n else h.val - 1 := by
  cases d <;> simp only [moveHead] <;> split_ifs <;> rfl

/-- Moving by `d.rev` undoes moving by `d`. -/
@[simp] theorem moveHead_rev_cancel {n : ℕ} (d : HeadDir) (h : Fin (n + 1)) :
    moveHead d.rev (moveHead d h) = h := by
  apply Fin.ext
  have hlt := h.isLt
  cases d with
  | stay => rfl
  | right =>
      by_cases h1 : h.val + 1 < n + 1
      · simp [moveHead_val, HeadDir.rev, h1]
      · have hveq : h.val = n := by omega
        simp [moveHead_val, HeadDir.rev, hveq]
  | left =>
      by_cases h0 : h.val = 0
      · simp [moveHead_val, HeadDir.rev, h0]
      · have h1 : h.val - 1 + 1 < n + 1 := by omega
        simp [moveHead_val, HeadDir.rev, h0, h1]; omega

/-- Moving by `d` undoes moving by `d.rev`. -/
@[simp] theorem moveHead_cancel_rev {n : ℕ} (d : HeadDir) (h : Fin (n + 1)) :
    moveHead d (moveHead d.rev h) = h := by
  simpa using moveHead_rev_cancel d.rev h

/-- `moveHead d` is injective on `Fin (n + 1)`. -/
theorem moveHead_injective {n : ℕ} (d : HeadDir) :
    Function.Injective (moveHead (n := n) d) := by
  intro h₁ h₂ heq
  have := congrArg (moveHead d.rev) heq
  simpa using this

/-- `moveHead d h₁ = h₂ ↔ h₁ = moveHead d.rev h₂`. -/
theorem moveHead_eq_iff {n : ℕ} (d : HeadDir) (h₁ h₂ : Fin (n + 1)) :
    moveHead d h₁ = h₂ ↔ h₁ = moveHead d.rev h₂ := by
  constructor
  · intro h; subst h; simp
  · intro h; subst h; simp

/-! ## Section 2: Pebble Tests and Stack Operations -/

/-- Guard formula over a `k`-pebble stack (`i : Fin k` denotes pebble `i.val + 1`). -/
inductive PebTest (k : ℕ) where
  -- Constant true guard.
  | tt
  -- Constant false guard.
  | ff
  -- Tests that pebble `i` is dropped and equals the reading head (`h = pᵢ`).
  | headEq (i : Fin k)
  -- Tests that pebbles `i` and `j` are both dropped and at the same position (`pᵢ = pⱼ`).
  | pebEq (i j : Fin k)
  -- Boolean negation of a guard.
  | not (φ : PebTest k)
  -- Conjunction of two guards.
  | and (φ₁ φ₂ : PebTest k)
  deriving DecidableEq, Repr

namespace PebTest

/-- Syntactic predicate characterizing basic tests free of `pebEq` atoms. -/
def isBasic {k : ℕ} : PebTest k → Bool
  | .tt => true
  | .ff => true
  | .headEq _ => true
  | .pebEq _ _ => false
  | .not φ => φ.isBasic
  | .and φ₁ φ₂ => φ₁.isBasic && φ₂.isBasic

/-- Propositional wrapper for `PebTest.isBasic`. -/
def IsBasic {k : ℕ} (φ : PebTest k) : Prop :=
  φ.isBasic = true

/-- Evaluates a guard `φ` against pebble stack `peb : List ℕ` and head position `h : ℕ`. -/
def sat {k : ℕ} (peb : List ℕ) (h : ℕ) : PebTest k → Bool
  | .tt => true
  | .ff => false
  | .headEq i => if hi : i.val < peb.length then decide (h = peb[i.val]) else false
  | .pebEq i j =>
      if hij : i.val < peb.length ∧ j.val < peb.length then
        decide (peb[i.val]'hij.1 = peb[j.val]'hij.2)
      else false
  | .not φ => !φ.sat peb h
  | .and φ₁ φ₂ => φ₁.sat peb h && φ₂.sat peb h

/-- `sat` agrees with `Bool` negation. -/
@[simp] theorem sat_not {k : ℕ} (peb : List ℕ) (h : ℕ) (φ : PebTest k) :
    (PebTest.not φ).sat peb h = !φ.sat peb h := rfl

/-- `sat` agrees with `Bool` conjunction. -/
@[simp] theorem sat_and {k : ℕ} (peb : List ℕ) (h : ℕ) (φ₁ φ₂ : PebTest k) :
    (PebTest.and φ₁ φ₂).sat peb h = (φ₁.sat peb h && φ₂.sat peb h) := rfl

/-- `sat` of `pebEq i i` characterizes `i.val < peb.length`. -/
@[simp] theorem sat_pebEq_self {k : ℕ} (peb : List ℕ) (h : ℕ) (i : Fin k) :
    (PebTest.pebEq i i).sat peb h = decide (i.val < peb.length) := by
  by_cases hi : i.val < peb.length
  · simp [sat, hi]
  · simp [sat, hi]

/-- Conjunction of a list of tests. -/
def andList {k : ℕ} : List (PebTest k) → PebTest k
  | [] => .tt
  | φ :: rest => .and φ (andList rest)

/-- `andList` is basic whenever every element is basic. -/
theorem andList_isBasic {k : ℕ} (l : List (PebTest k))
    (hl : ∀ φ ∈ l, φ.IsBasic) : (andList l).IsBasic := by
  induction l with
  | nil => rfl
  | cons φ rest ih =>
      simp only [andList, IsBasic, isBasic, Bool.and_eq_true]
      exact ⟨hl φ (by simp), ih (fun ψ hψ => hl ψ (by simp [hψ]))⟩

/-- `andList` is satisfied iff every constituent guard is satisfied. -/
theorem sat_andList {k : ℕ} (peb : List ℕ) (h : ℕ) (l : List (PebTest k)) :
    (andList l).sat peb h = true ↔ ∀ φ ∈ l, φ.sat peb h = true := by
  induction l with
  | nil => simp [andList, sat]
  | cons φ rest ih =>
      simp [andList, sat_and, Bool.and_eq_true, ih]

/-- Guard asserting that no pebbles are currently dropped (`peb = []`). -/
def pebEmpty (k : ℕ) : PebTest k :=
  match k with
  | 0 => .tt
  | _ + 1 => .not (.pebEq ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩)

/-- `pebEmpty k` holds iff `peb = []` (assuming `peb.length ≤ k`). -/
theorem sat_pebEmpty_iff {k : ℕ} {peb : List ℕ} {h : ℕ} :
    (pebEmpty k).sat peb h = true ↔ (k = 0 ∨ peb = []) := by
  cases k with
  | zero => simp [pebEmpty, sat]
  | succ k' =>
      simp only [pebEmpty, sat_not, sat_pebEq_self, Bool.not_eq_true',
        decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · intro hp; exact Or.inr hp
      · rintro (hk | hp)
        · cases hk
        · exact hp

/-- Shifts all pebble indices in a guard up by offset `d`. -/
def shift {k : ℕ} (d : ℕ) (φ : PebTest k) : PebTest (d + k) :=
  match φ with
  | .tt => .tt
  | .ff => .ff
  | .headEq i => .headEq ⟨d + i.val, by omega⟩
  | .pebEq i j => .pebEq ⟨d + i.val, by omega⟩ ⟨d + j.val, by omega⟩
  | .not ψ => .not (ψ.shift d)
  | .and ψ₁ ψ₂ => .and (ψ₁.shift d) (ψ₂.shift d)

/-- Shifting by `d` preserves evaluation when `pref.length = d`. -/
theorem sat_shift {k d : ℕ} (pref suf : List ℕ) (hlen : pref.length = d) (h : ℕ)
    (φ : PebTest k) :
    (φ.shift d).sat (pref ++ suf) h = φ.sat suf h := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | headEq i =>
      dsimp only [shift, sat]
      by_cases hi : i.val < suf.length
      · have hlt : d + i.val < (pref ++ suf).length := by simp [hlen]; omega
        simp only [hlt, hi, ↓reduceDIte]
        have hget : (pref ++ suf)[d + i.val]'hlt = suf[i.val]'hi := by
          rw [List.getElem_append_right (by omega)]
          simp [hlen]
        simp [hget]
      · have hlt : ¬ (d + i.val < (pref ++ suf).length) := by simp [hlen]; omega
        split_ifs
        simp
  | pebEq i j =>
      dsimp only [shift, sat]
      by_cases hij : i.val < suf.length ∧ j.val < suf.length
      · have hlt : d + i.val < (pref ++ suf).length ∧ d + j.val < (pref ++ suf).length := by
          simp [hlen]; omega
        split_ifs
        have hi1 : (pref ++ suf)[d + i.val]'hlt.1 = suf[i.val]'hij.1 := by
          rw [List.getElem_append_right (by omega)]; simp [hlen]
        have hj1 : (pref ++ suf)[d + j.val]'hlt.2 = suf[j.val]'hij.2 := by
          rw [List.getElem_append_right (by omega)]; simp [hlen]
        simp [hi1, hj1]
      · have hlt : ¬ (d + i.val < (pref ++ suf).length ∧ d + j.val < (pref ++ suf).length) := by
          simp [hlen]; omega
        split_ifs
        simp
  | not ψ ih => simp [shift, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [shift, ih₁, ih₂]

/-- Embeds a `PebTest k` into `PebTest m` when `k ≤ m`. -/
def widen {k m : ℕ} (hkm : k ≤ m) : PebTest k → PebTest m
  | .tt => .tt
  | .ff => .ff
  | .headEq i => .headEq ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩
  | .pebEq i j => .pebEq ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩
  | .not ψ => .not (ψ.widen hkm)
  | .and ψ₁ ψ₂ => .and (ψ₁.widen hkm) (ψ₂.widen hkm)

/-- `widen` preserves `sat`. -/
@[simp] theorem sat_widen {k m : ℕ} (hkm : k ≤ m) (peb : List ℕ) (h : ℕ) (φ : PebTest k) :
    (φ.widen hkm).sat peb h = φ.sat peb h := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | headEq i => simp [widen, sat]
  | pebEq i j => simp [widen, sat]
  | not ψ ih => simp [widen, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [widen, ih₁, ih₂]

end PebTest

/-- Stack operation on a `k`-pebble transducer (`i : Fin k` denotes pebble `i.val + 1`). -/
inductive PebOp (k : ℕ) where
  -- Leave the pebble stack unchanged.
  | nop
  -- Push the current head position as pebble `i` (requires `peb.length = i.val`).
  | drop (i : Fin k)
  -- Pop pebble `i` (requires `peb.length = i.val + 1` and `h = peb[i.val]`).
  | lift (i : Fin k)
  deriving DecidableEq, Repr

namespace PebOp

/-- Reverse operation (`nop ↔ nop`, `drop i ↔ lift i`). -/
def rev {k : ℕ} : PebOp k → PebOp k
  | .nop => .nop
  | .drop i => .lift i
  | .lift i => .drop i

/-- `PebOp.rev` is an involution. -/
@[simp] theorem rev_rev {k : ℕ} (op : PebOp k) : op.rev.rev = op := by
  cases op <;> rfl

/-- Checks whether `op` is enabled at abstract stack `peb : List ℕ` and head `h : ℕ`. -/
def enabled {k : ℕ} (peb : List ℕ) (h : ℕ) : PebOp k → Bool
  | .nop => true
  | .drop i => decide (peb.length = i.val)
  | .lift i =>
      if hi : i.val < peb.length then
        decide (peb.length = i.val + 1 ∧ h = peb[i.val])
      else false

/-- Applies `op` to an abstract stack `peb : List ℕ` at head `h : ℕ`. -/
def apply {k : ℕ} (peb : List ℕ) (h : ℕ) : PebOp k → List ℕ
  | .nop => peb
  | .drop _ => peb ++ [h]
  | .lift _ => peb.dropLast

/-- Applies `op` to a typed pebble stack `peb : List (Fin (n + 1))` at head `h : Fin (n + 1)`. -/
def applyFin {k n : ℕ} (peb : List (Fin (n + 1))) (h : Fin (n + 1)) :
    PebOp k → List (Fin (n + 1))
  | .nop => peb
  | .drop _ => peb ++ [h]
  | .lift _ => peb.dropLast

/-- `applyFin` commutes with mapping `Fin.val`. -/
@[simp] theorem applyFin_map_val {k n : ℕ} (peb : List (Fin (n + 1))) (h : Fin (n + 1))
    (op : PebOp k) :
    (applyFin peb h op).map Fin.val = apply (peb.map Fin.val) h.val op := by
  cases op <;> simp [applyFin, apply, List.map_dropLast]

/-- `enabled` of `op` keeps `|apply peb h op| ≤ k` whenever `|peb| ≤ k`. -/
theorem apply_length_le {k : ℕ} {peb : List ℕ} {h : ℕ} {op : PebOp k}
    (hlen : peb.length ≤ k) (hen : op.enabled peb h = true) :
    (op.apply peb h).length ≤ k := by
  cases op with
  | nop => simpa [apply] using hlen
  | drop i =>
      simp only [enabled, decide_eq_true_eq] at hen
      simp [apply, hen]
      exact i.isLt
  | lift i =>
      simp only [apply, List.length_dropLast]
      omega

/-- If `op` is enabled at `(peb, h)`, then `op.rev` is enabled at `(op.apply peb h, h)`. -/
theorem rev_enabled_of_enabled {k : ℕ} {peb : List ℕ} {h : ℕ} {op : PebOp k}
    (hen : op.enabled peb h = true) :
    op.rev.enabled (op.apply peb h) h = true := by
  cases op with
  | nop => rfl
  | drop i =>
      simp only [enabled, decide_eq_true_eq] at hen
      have hlen : (peb ++ [h]).length = i.val + 1 := by simp [hen]
      have hi : i.val < (peb ++ [h]).length := by omega
      have hget : (peb ++ [h])[i.val]'hi = h := by
        rw [List.getElem_append_right (by omega)]
        simp [hen]
      simp [rev, enabled, apply, hlen, hget]
  | lift i =>
      simp only [enabled] at hen
      split_ifs at hen with hi
      simp only [decide_eq_true_eq] at hen
      simp [rev, enabled, apply, hen.1]

/-- If `op` is enabled at `(peb, h)`, `op.rev.apply (op.apply peb h) h = peb`. -/
theorem rev_apply_cancel {k : ℕ} {peb : List ℕ} {h : ℕ} {op : PebOp k}
    (hen : op.enabled peb h = true) :
    op.rev.apply (op.apply peb h) h = peb := by
  cases op with
  | nop => rfl
  | drop i =>
      simp [rev, apply, List.dropLast_append_of_ne_nil]
  | lift i =>
      simp only [enabled] at hen
      split_ifs at hen with hi
      simp only [decide_eq_true_eq] at hen
      rcases hen with ⟨hlen, heq⟩
      have hne : peb ≠ [] := by
        intro h0; subst h0; simp at hi
      have hlast : peb.getLast hne = h := by
        rw [List.getLast_eq_getElem]
        have hidx : peb.length - 1 = i.val := by omega
        simp [hidx, heq]
      simpa [rev, apply, hlast] using List.dropLast_append_getLast hne

/-- Typed cancellation for `applyFin`. -/
theorem rev_applyFin_cancel {k n : ℕ} {peb : List (Fin (n + 1))} {h : Fin (n + 1)}
    {op : PebOp k} (hen : op.enabled (peb.map Fin.val) h.val = true) :
    op.rev.applyFin (op.applyFin peb h) h = peb := by
  apply List.map_injective_iff.mpr Fin.val_injective
  simp only [applyFin_map_val]
  exact rev_apply_cancel hen

/-- Guard formula `op̄` expressing `op.enabled` when `peb.length ≤ k`. -/
def guard {k : ℕ} : PebOp k → PebTest k
  | .nop => .tt
  | .drop i =>
      if h0 : i.val = 0 then
        .not (.pebEq i i)
      else
        .and (.pebEq ⟨i.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩) (.not (.pebEq i i))
  | .lift i =>
      if hs : i.val + 1 < k then
        .and (.headEq i) (.not (.pebEq ⟨i.val + 1, hs⟩ ⟨i.val + 1, hs⟩))
      else
        .headEq i

/-- `guard op` is satisfied iff `op` is enabled (assuming `peb.length ≤ k`). -/
theorem guard_sat_iff {k : ℕ} {peb : List ℕ} (hlen : peb.length ≤ k) (h : ℕ) (op : PebOp k) :
    op.guard.sat peb h = true ↔ op.enabled peb h = true := by
  cases op with
  | nop => simp [guard, enabled, PebTest.sat]
  | drop i =>
      dsimp only [guard, enabled]
      split_ifs with h0
      · simp [PebTest.sat_not, PebTest.sat_pebEq_self, h0]
      · simp [PebTest.sat_and, PebTest.sat_pebEq_self]
        omega
  | lift i =>
      dsimp only [guard, enabled]
      by_cases hs : i.val + 1 < k <;> by_cases hi : i.val < peb.length
      · simp [hs, hi, PebTest.sat]; omega
      · simp [hs, hi, PebTest.sat]
      · simp [hs, hi, PebTest.sat]; omega
      · simp [hs, hi, PebTest.sat]

/-- Shifts pebble operation indices up by `d`. -/
def shift {k : ℕ} (d : ℕ) : PebOp k → PebOp (d + k)
  | .nop => .nop
  | .drop i => .drop ⟨d + i.val, by omega⟩
  | .lift i => .lift ⟨d + i.val, by omega⟩

/-- Shifting `op` preserves `enabled` when `pref.length = d`. -/
theorem shift_enabled_iff {k d : ℕ} (pref suf : List ℕ) (hlen : pref.length = d) (h : ℕ)
    (op : PebOp k) :
    (op.shift d).enabled (pref ++ suf) h = op.enabled suf h := by
  cases op with
  | nop => rfl
  | drop i => simp [shift, enabled, hlen]
  | lift i =>
      dsimp only [shift, enabled]
      by_cases hi : i.val < suf.length
      · have hlt : d + i.val < (pref ++ suf).length := by simp [hlen]; omega
        simp only [hlt, hi, ↓reduceDIte]
        have hget : (pref ++ suf)[d + i.val]'hlt = suf[i.val]'hi := by
          rw [List.getElem_append_right (by omega)]; simp [hlen]
        simp [hlen, hget, Nat.add_assoc]
      · have hlt : ¬ (d + i.val < (pref ++ suf).length) := by simp [hlen]; omega
        split_ifs
        simp

/-- Shifting `op` commutes with `apply` whenever `op` is enabled on `suf`. -/
theorem shift_apply {k d : ℕ} (pref suf : List ℕ) (h : ℕ) {op : PebOp k}
    (hen : op.enabled suf h = true) :
    (op.shift d).apply (pref ++ suf) h = pref ++ op.apply suf h := by
  cases op with
  | nop => rfl
  | drop _ => simp [shift, apply]
  | lift i =>
      have hsuf : suf ≠ [] := by
        intro h0; subst h0; simp [enabled] at hen
      simp [shift, apply, List.dropLast_append_of_ne_nil hsuf]

/-- Transforms a guard `φ` through operation `op` (`op(φ)` in Section 4.1) so that
`(transformTest op φ).sat (op.apply peb h) h = φ.sat peb h` whenever `op.enabled peb h = true`. -/
def transformTest {k : ℕ} (op : PebOp k) (φ : PebTest k) : PebTest k :=
  match op with
  | .nop => φ
  | .drop ℓ =>
      match φ with
      | .tt => .tt
      | .ff => .ff
      | .headEq i => if i.val < ℓ.val then .headEq i else .ff
      | .pebEq i j => if i.val < ℓ.val ∧ j.val < ℓ.val then .pebEq i j else .ff
      | .not ψ => .not (transformTest (.drop ℓ) ψ)
      | .and ψ₁ ψ₂ => .and (transformTest (.drop ℓ) ψ₁) (transformTest (.drop ℓ) ψ₂)
  | .lift ℓ =>
      match φ with
      | .tt => .tt
      | .ff => .ff
      | .headEq i =>
          if i.val < ℓ.val then .headEq i
          else if i.val = ℓ.val then .tt
          else .ff
      | .pebEq i j =>
          if i.val < ℓ.val ∧ j.val < ℓ.val then .pebEq i j
          else if i.val < ℓ.val ∧ j.val = ℓ.val then .headEq i
          else if j.val < ℓ.val ∧ i.val = ℓ.val then .headEq j
          else if i.val = ℓ.val ∧ j.val = ℓ.val then .tt
          else .ff
      | .not ψ => .not (transformTest (.lift ℓ) ψ)
      | .and ψ₁ ψ₂ => .and (transformTest (.lift ℓ) ψ₁) (transformTest (.lift ℓ) ψ₂)

/-- Fundamental forward-backward test invariance for `transformTest`. -/
theorem sat_transformTest {k : ℕ} {peb : List ℕ} {h : ℕ} {op : PebOp k}
    (hen : op.enabled peb h = true) (φ : PebTest k) :
    (op.transformTest φ).sat (op.apply peb h) h = φ.sat peb h := by
  induction φ with
  | tt => cases op <;> rfl
  | ff => cases op <;> rfl
  | headEq i =>
      cases op with
      | nop => rfl
      | drop ℓ =>
          simp only [enabled, decide_eq_true_eq] at hen; dsimp only [transformTest, apply]
          by_cases hlt : i.val < ℓ.val
          · have hi1 : i.val < peb.length := by omega
            simp only [hlt, ↓reduceIte, PebTest.sat, hi1, show i.val < (peb ++ [h]).length by simp; omega,
              ↓reduceDIte, List.getElem_append_left hi1]
          · simp [hlt, PebTest.sat, show ¬(i.val < peb.length) by omega]
      | lift ℓ =>
          simp only [enabled] at hen; split_ifs at hen with hℓ; simp only [decide_eq_true_eq] at hen
          rcases hen with ⟨hlen, hhead⟩; dsimp only [apply]
          by_cases hlt : i.val < ℓ.val
          · have hi1 : i.val < peb.length := by omega
            have hi2 : i.val < peb.dropLast.length := by simp [hlen]; omega
            simp only [transformTest, hlt, ↓reduceIte, PebTest.sat, hi1, hi2, ↓reduceDIte, List.getElem_dropLast hi2]
          · by_cases heq : i.val = ℓ.val
            · cases Fin.ext heq
              simp only [transformTest, Nat.lt_irrefl, ↓reduceIte, PebTest.sat, hℓ, ↓reduceDIte,
                hhead, decide_true]
            · simp only [transformTest, hlt, heq, ↓reduceIte, PebTest.sat,
                show ¬(i.val < peb.length) by omega, ↓reduceDIte]
  | pebEq i j =>
      cases op with
      | nop => rfl
      | drop ℓ =>
          simp only [enabled, decide_eq_true_eq] at hen; dsimp only [apply]
          by_cases hlt : i.val < ℓ.val ∧ j.val < ℓ.val
          · have hij1 : i.val < peb.length ∧ j.val < peb.length := by omega
            have hij2 : i.val < (peb ++ [h]).length ∧ j.val < (peb ++ [h]).length := by simp; omega
            simp only [transformTest, hlt.1, hlt.2, and_self, ↓reduceIte, PebTest.sat, hij1.1,
              hij1.2, hij2.1, hij2.2, ↓reduceDIte, List.getElem_append_left hij1.1, List.getElem_append_left hij1.2]
          · simp only [transformTest, eq_false hlt, ↓reduceIte, PebTest.sat,
              eq_false (show ¬(i.val < peb.length ∧ j.val < peb.length) by omega), ↓reduceDIte]
      | lift ℓ =>
          simp only [enabled] at hen; split_ifs at hen with hℓ; simp only [decide_eq_true_eq] at hen
          rcases hen with ⟨hlen, hhead⟩; dsimp only [apply]
          by_cases h1 : i.val < ℓ.val ∧ j.val < ℓ.val
          · have hij1 : i.val < peb.length ∧ j.val < peb.length := by omega
            have hij2 : i.val < peb.dropLast.length ∧ j.val < peb.dropLast.length := by simp [hlen]; omega
            simp only [transformTest, h1.1, h1.2, and_self, ↓reduceIte, PebTest.sat, hij1.1,
              hij1.2, hij2.1, hij2.2, ↓reduceDIte, List.getElem_dropLast hij2.1, List.getElem_dropLast hij2.2]
          · by_cases h2 : i.val < ℓ.val ∧ j.val = ℓ.val
            · have hij1 : i.val < peb.length ∧ j.val < peb.length := by omega
              have hi2 : i.val < peb.dropLast.length := by simp [hlen]; omega
              have hgj : peb[j.val]'hij1.2 = h :=
                (by simp [h2.2] : peb[j.val]'hij1.2 = peb[ℓ.val]'hℓ).trans hhead.symm
              rw [show transformTest (.lift ℓ) (.pebEq i j) = .headEq i by
                simp only [transformTest]; split_ifs; rfl]
              simp only [PebTest.sat, hi2, hij1.1, hij1.2, and_self, ↓reduceDIte,
                List.getElem_dropLast hi2, hgj, eq_comm]
            · by_cases h3 : j.val < ℓ.val ∧ i.val = ℓ.val
              · have hij1 : i.val < peb.length ∧ j.val < peb.length := by omega
                have hj2 : j.val < peb.dropLast.length := by simp [hlen]; omega
                have hgi : peb[i.val]'hij1.1 = h :=
                  (by simp [h3.2] : peb[i.val]'hij1.1 = peb[ℓ.val]'hℓ).trans hhead.symm
                rw [show transformTest (.lift ℓ) (.pebEq i j) = .headEq j by
                  simp only [transformTest]; split_ifs; rfl]
                simp only [PebTest.sat, hj2, hij1.1, hij1.2, and_self, ↓reduceDIte,
                  List.getElem_dropLast hj2, hgi]
              · by_cases h4 : i.val = ℓ.val ∧ j.val = ℓ.val
                · have hij1 : i.val < peb.length ∧ j.val < peb.length := by omega
                  rw [show transformTest (.lift ℓ) (.pebEq i j) = .tt by
                    simp only [transformTest]; split_ifs; rfl]
                  simp [PebTest.sat, hij1.1, hij1.2,
                    show peb[i.val]'hij1.1 = peb[j.val]'hij1.2 by simp [h4.1, h4.2]]
                · rw [show transformTest (.lift ℓ) (.pebEq i j) = .ff by
                    simp only [transformTest]; split_ifs; rfl]
                  simp only [PebTest.sat,
                    eq_false (show ¬(i.val < peb.length ∧ j.val < peb.length) by omega),
                    ↓reduceDIte]
  | not _ ih =>
      cases op <;> simp only [transformTest, PebTest.sat_not] <;>
        (simp only [apply] at ih ⊢; try exact congrArg Bool.not ih)
  | and _ _ ih₁ ih₂ =>
      cases op <;> simp only [transformTest, PebTest.sat_and] <;>
        (simp only [apply] at ih₁ ih₂ ⊢; try exact congrArg₂ (· && ·) ih₁ ih₂)

end PebOp

/-- Every test on `0` pebbles evaluates independently of the stack and head. -/
@[simp] theorem PebTest.sat_zero (φ : PebTest 0) (peb : List ℕ) (h : ℕ) :
    φ.sat peb h = φ.sat [] 0 := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | headEq i => exact i.elim0
  | pebEq i _ => exact i.elim0
  | not _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Every operation on `0` pebbles is `.nop`. -/
theorem PebOp.eq_nop_zero (op : PebOp 0) : op = .nop := by
  cases op with
  | nop => rfl
  | drop i => exact i.elim0
  | lift i => exact i.elim0

/-! ## Section 3: Pebble Transducer Operational Semantics and Reversibility -/

/-- A single transition `(src, sym, test, op, out, dst)` of a `k`-pebble transducer. -/
structure PebTrans (Q α Γ : Type) (k : ℕ) where
  -- Source state.
  src : Q
  -- Input letter read (`none` denotes `#`, `some a` denotes `a ∈ α`).
  sym : Option α
  -- Guard tested on the current pebble stack and head.
  test : PebTest k
  -- Pebble stack operation (`nop`, `drop i`, or `lift i`).
  op : PebOp k
  -- Output word emitted along the transition.
  out : List Γ
  -- Target state whose `dir` decides the head movement.
  dst : Q
  deriving DecidableEq, Repr

/-- A `k`-pebble transducer with optional equality tests (`k-PT=`). -/
structure PebTransducer (Q α Γ : Type) (k : ℕ) where
  -- Head movement polarity of each state (`Q_0 ⊎ Q_{+1} ⊎ Q_{-1}`).
  dir : Q → HeadDir
  -- Initial state `q_i`.
  start : Q
  -- Accepting state `q_f`.
  accept : Q
  -- Finite list of transitions `δ`.
  trans : List (PebTrans Q α Γ k)

namespace PebTransducer

/-- Runtime configuration `(q, peb, head)` of a `k`-pebble transducer on input `u`. -/
structure Cfg (Q : Type) (k n : ℕ) where
  -- Current control state.
  state : Q
  -- Stack of dropped pebble positions on `#u`.
  peb : List (Fin (n + 1))
  -- Current reading-head position on `#u`.
  head : Fin (n + 1)
  deriving DecidableEq, Repr

/-- Initial configuration `(q_i, [], 0)` on input `u`. -/
def initCfg {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) (u : List α) :
    Cfg Q k u.length :=
  ⟨T.start, [], ⟨0, Nat.zero_lt_succ u.length⟩⟩

/-- Final accepting configuration `(q_f, [], 0)` on input `u`. -/
def acceptCfg {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) (u : List α) :
    Cfg Q k u.length :=
  ⟨T.accept, [], ⟨0, Nat.zero_lt_succ u.length⟩⟩

/-- Canonical endpoint discipline (`Section 2`): `q_i, q_f ∈ Q_0`, `q_i ≠ q_f`, no incoming edges
to `q_i`, and no outgoing edges from `q_f`. -/
def IsCanonicalEndpoints {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) : Prop :=
  T.dir T.start = .stay ∧
    T.dir T.accept = .stay ∧
    T.start ≠ T.accept ∧
    (∀ t ∈ T.trans, t.dst ≠ T.start ∧ t.src ≠ T.accept)

/-- Predicate stating that `T` is a basic `k`-pebble transducer (no `pebEq` tests). -/
def IsBasic {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) : Prop :=
  ∀ t ∈ T.trans, t.test.IsBasic

/-- Predicate stating that every transition emits at most one output symbol. -/
def IsSingleOutput {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) : Prop :=
  ∀ t ∈ T.trans, t.out.length ≤ 1

/-- Predicate stating that transitions with `op ≠ nop` target stationary states (`Q_0`). -/
def IsStaticPebOps {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) : Prop :=
  ∀ t ∈ T.trans, t.op ≠ .nop → T.dir t.dst = .stay

/-- Checks whether transition `t` is enabled at abstract stack `peb` (`|peb| ≤ k`) and head `h`. -/
def enabledAt {Q α Γ : Type} {k : ℕ} (peb : List ℕ) (h : ℕ) (t : PebTrans Q α Γ k) : Bool :=
  decide (peb.length ≤ k) && t.test.sat peb h && t.op.enabled peb h

/-- Checks whether transition `t` is reverse-enabled at abstract stack `peb'` (`|peb'| ≤ k`) and
pre-move head `h_prev`. -/
def revEnabledAt {Q α Γ : Type} {k : ℕ} (peb' : List ℕ) (h_prev : ℕ)
    (t : PebTrans Q α Γ k) : Bool :=
  decide (peb'.length ≤ k) &&
    t.op.rev.enabled peb' h_prev &&
    t.test.sat (t.op.rev.apply peb' h_prev) h_prev

/-- Equivalence between `revEnabledAt peb' h_prev t` and existence of a valid pre-state `peb`. -/
theorem revEnabledAt_iff_exists_enabledAt {Q α Γ : Type} {k : ℕ}
    {peb' : List ℕ} {h_prev : ℕ} {t : PebTrans Q α Γ k} :
    revEnabledAt peb' h_prev t = true ↔
      ∃ peb, enabledAt peb h_prev t = true ∧ t.op.apply peb h_prev = peb' := by
  constructor
  · intro hrev
    simp only [revEnabledAt, Bool.and_eq_true, decide_eq_true_eq] at hrev
    rcases hrev with ⟨⟨hle', hrev_en⟩, hsat⟩
    refine ⟨t.op.rev.apply peb' h_prev, ?_, ?_⟩
    · have hen : t.op.enabled (t.op.rev.apply peb' h_prev) h_prev = true := by
        simpa using PebOp.rev_enabled_of_enabled hrev_en
      have hlen : (t.op.rev.apply peb' h_prev).length ≤ k :=
        PebOp.apply_length_le hle' hrev_en
      simp [enabledAt, hlen, hsat, hen]
    · simpa using PebOp.rev_apply_cancel hrev_en
  · rintro ⟨peb, hen, rfl⟩
    simp only [enabledAt, Bool.and_eq_true, decide_eq_true_eq] at hen
    rcases hen with ⟨⟨hle, hsat⟩, hop⟩
    have hlen' : (t.op.apply peb h_prev).length ≤ k := PebOp.apply_length_le hle hop
    have hrev_en : t.op.rev.enabled (t.op.apply peb h_prev) h_prev = true :=
      PebOp.rev_enabled_of_enabled hop
    have hback : t.op.rev.apply (t.op.apply peb h_prev) h_prev = peb :=
      PebOp.rev_apply_cancel hop
    simp [revEnabledAt, hlen', hrev_en, hback, hsat]

/-- Single configuration step `c₁ --t--> c₂` of `T` on input word `u`. -/
def Step {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) (u : List α)
    (c₁ : Cfg Q k u.length) (t : PebTrans Q α Γ k) (c₂ : Cfg Q k u.length) : Prop :=
  t ∈ T.trans ∧
    c₁.state = t.src ∧
    readCirc u c₁.head = t.sym ∧
    enabledAt (c₁.peb.map Fin.val) c₁.head.val t = true ∧
    c₂ = ⟨t.dst, t.op.applyFin c₁.peb c₁.head, moveHead (T.dir t.dst) c₁.head⟩

/-- Inductive multi-step run relation emitting output `out : List Γ`. -/
inductive Run {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) (u : List α) :
    Cfg Q k u.length → Cfg Q k u.length → List Γ → Prop where
  -- Zero-step empty run.
  | nil (c : Cfg Q k u.length) : T.Run u c c []
  -- Prepending a single valid transition step `c₁ --t--> c₂`.
  | step {c₁ c₂ c₃ : Cfg Q k u.length} {t : PebTrans Q α Γ k} {v : List Γ}
      (hs : T.Step u c₁ t c₂) (hr : T.Run u c₂ c₃ v) :
      T.Run u c₁ c₃ (t.out ++ v)

/-- Concatenation of two consecutive runs. -/
theorem Run.append {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k} {u : List α}
    {c₁ c₂ c₃ : Cfg Q k u.length} {v₁ v₂ : List Γ}
    (h₁ : T.Run u c₁ c₂ v₁) (h₂ : T.Run u c₂ c₃ v₂) :
    T.Run u c₁ c₃ (v₁ ++ v₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | step hs _ ih =>
      rw [List.append_assoc]
      exact Run.step hs (ih h₂)

/-- Single-step run. -/
theorem Run.single {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k} {u : List α}
    {c₁ c₂ : Cfg Q k u.length} {t : PebTrans Q α Γ k}
    (hs : T.Step u c₁ t c₂) : T.Run u c₁ c₂ t.out := by
  simpa using Run.step hs (Run.nil c₂)

/-- Every intermediate configuration in a nonempty run maintains `peb.length ≤ k`. -/
theorem Step.dst_peb_length_le {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    {u : List α} {c₁ c₂ : Cfg Q k u.length} {t : PebTrans Q α Γ k}
    (hs : T.Step u c₁ t c₂) : c₂.peb.length ≤ k := by
  rcases hs with ⟨_, _, _, hen, rfl⟩
  simp only [enabledAt, Bool.and_eq_true, decide_eq_true_eq] at hen
  have hlen : (c₁.peb.map Fin.val).length ≤ k := hen.1.1
  have hres := PebOp.apply_length_le hlen hen.2
  rw [← PebOp.applyFin_map_val, List.length_map] at hres
  exact hres

/-- A run preserves the pebble stack size bound `≤ k`. -/
theorem Run.dst_peb_length_le {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    {u : List α} {c₁ c₂ : Cfg Q k u.length} {v : List Γ}
    (hc₁ : c₁.peb.length ≤ k) (hr : T.Run u c₁ c₂ v) : c₂.peb.length ≤ k := by
  induction hr with
  | nil _ => exact hc₁
  | step hs _ ih => exact ih (hs.dst_peb_length_le)

/-- Acceptance predicate: there exists an accepting run from `initCfg u` to `acceptCfg u`. -/
def AcceptingRun {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) (u : List α)
    (v : List Γ) : Prop :=
  T.Run u (T.initCfg u) (T.acceptCfg u) v

/-- Word relation `sem T ⊆ List α × List Γ` realized by transducer `T`. -/
def rel {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) : Set (List α × List Γ) :=
  {p | T.AcceptingRun p.1 p.2}

/-- Membership characterization for `T.rel`. -/
theorem mem_rel_iff {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k)
    (u : List α) (v : List Γ) :
    (u, v) ∈ T.rel ↔ T.AcceptingRun u v := Iff.rfl

/-- Determinism (`Section 2`): at most one transition per `(src, sym)` can be simultaneously
enabled at any `(peb, h)` with `peb.length ≤ k`. -/
def IsDet {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) : Prop :=
  ∀ t₁ ∈ T.trans, ∀ t₂ ∈ T.trans,
    t₁.src = t₂.src → t₁.sym = t₂.sym →
    (∃ peb h, enabledAt peb h t₁ = true ∧ enabledAt peb h t₂ = true) →
    t₁ = t₂

/-- Reverse-determinism (`Section 2`): at most one transition per `(dst, sym)` can be
simultaneously reverse-enabled at any `(peb', h_prev)` with `peb'.length ≤ k`. -/
def IsRevDet {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) : Prop :=
  ∀ t₁ ∈ T.trans, ∀ t₂ ∈ T.trans,
    t₁.dst = t₂.dst → t₁.sym = t₂.sym →
    (∃ peb' h_prev, revEnabledAt peb' h_prev t₁ = true ∧ revEnabledAt peb' h_prev t₂ = true) →
    t₁ = t₂

/-- A pebble transducer is reversible iff it is both deterministic and reverse-deterministic. -/
def IsReversible {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) : Prop :=
  T.IsDet ∧ T.IsRevDet

/-- Determinism implies unique forward stepping on any word `u`. -/
theorem step_unique_of_isDet {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hDet : T.IsDet) {u : List α} {c c₁ c₂ : Cfg Q k u.length} {t₁ t₂ : PebTrans Q α Γ k}
    (hs₁ : T.Step u c t₁ c₁) (hs₂ : T.Step u c t₂ c₂) : t₁ = t₂ ∧ c₁ = c₂ := by
  rcases hs₁ with ⟨ht₁, hsrc₁, hsym₁, hen₁, rfl⟩
  rcases hs₂ with ⟨ht₂, hsrc₂, hsym₂, hen₂, rfl⟩
  have hteq : t₁ = t₂ :=
    hDet t₁ ht₁ t₂ ht₂ (hsrc₁.symm.trans hsrc₂) (hsym₁.symm.trans hsym₂)
      ⟨c.peb.map Fin.val, c.head.val, hen₁, hen₂⟩
  subst hteq
  exact ⟨rfl, rfl⟩

/-- Reverse-determinism implies unique backward stepping on any word `u`. -/
theorem step_unique_rev_of_isRevDet {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hRev : T.IsRevDet) {u : List α} {c₁ c₂ c : Cfg Q k u.length} {t₁ t₂ : PebTrans Q α Γ k}
    (hpeb₁ : c₁.peb.length ≤ k) (hpeb₂ : c₂.peb.length ≤ k)
    (hs₁ : T.Step u c₁ t₁ c) (hs₂ : T.Step u c₂ t₂ c) : t₁ = t₂ ∧ c₁ = c₂ := by
  rcases hs₁ with ⟨ht₁, hsrc₁, hsym₁, hen₁, hc₁⟩
  rcases hs₂ with ⟨ht₂, hsrc₂, hsym₂, hen₂, hc₂⟩
  have hdst : t₁.dst = t₂.dst := by
    have h1 : c.state = t₁.dst := by rw [hc₁]
    have h2 : c.state = t₂.dst := by rw [hc₂]
    exact h1.symm.trans h2
  have hhead : c₁.head = c₂.head := by
    have h1 : c.head = moveHead (T.dir t₁.dst) c₁.head := by rw [hc₁]
    have h2 : c.head = moveHead (T.dir t₂.dst) c₂.head := by rw [hc₂]
    rw [hdst] at h1
    exact moveHead_injective (T.dir t₂.dst) (h1.symm.trans h2)
  have hsym : t₁.sym = t₂.sym := by
    rw [← hsym₁, ← hsym₂, hhead]
  have hpeb_eq : t₁.op.apply (c₁.peb.map Fin.val) c₁.head.val =
      t₂.op.apply (c₂.peb.map Fin.val) c₁.head.val := by
    have h1 : c.peb = t₁.op.applyFin c₁.peb c₁.head := by rw [hc₁]
    have h2 : c.peb = t₂.op.applyFin c₂.peb c₂.head := by rw [hc₂]
    have hm := congrArg (List.map Fin.val) (h1.symm.trans h2)
    simpa [PebOp.applyFin_map_val, hhead] using hm
  have hr₁ : revEnabledAt (c.peb.map Fin.val) c₁.head.val t₁ = true := by
    rw [revEnabledAt_iff_exists_enabledAt]
    refine ⟨c₁.peb.map Fin.val, hen₁, ?_⟩
    have h1 : c.peb = t₁.op.applyFin c₁.peb c₁.head := by rw [hc₁]
    simpa [PebOp.applyFin_map_val] using congrArg (List.map Fin.val) h1.symm
  have hr₂ : revEnabledAt (c.peb.map Fin.val) c₁.head.val t₂ = true := by
    rw [revEnabledAt_iff_exists_enabledAt]
    refine ⟨c₂.peb.map Fin.val, ?_, ?_⟩
    · simpa [hhead] using hen₂
    · rw [← hpeb_eq]
      have h1 : c.peb = t₁.op.applyFin c₁.peb c₁.head := by rw [hc₁]
      simpa [PebOp.applyFin_map_val] using congrArg (List.map Fin.val) h1.symm
  have hteq : t₁ = t₂ :=
    hRev t₁ ht₁ t₂ ht₂ hdst hsym ⟨c.peb.map Fin.val, c₁.head.val, hr₁, hr₂⟩
  subst hteq
  refine ⟨rfl, ?_⟩
  rcases c₁ with ⟨s₁, p₁, hd₁⟩
  rcases c₂ with ⟨s₂, p₂, hd₂⟩
  dsimp only at hsrc₁ hsrc₂ hhead
  subst hhead
  have hs_eq : s₁ = s₂ := hsrc₁.trans hsrc₂.symm
  subst hs_eq
  have hp_eq : p₁ = p₂ := by
    have h1 : c.peb = t₁.op.applyFin p₁ hd₁ := by rw [hc₁]
    have h2 : c.peb = t₁.op.applyFin p₂ hd₁ := by rw [hc₂]
    have hen₁' : t₁.op.enabled (p₁.map Fin.val) hd₁.val = true := by
      simp only [enabledAt, Bool.and_eq_true] at hen₁; exact hen₁.2
    have hen₂' : t₁.op.enabled (p₂.map Fin.val) hd₁.val = true := by
      simp only [enabledAt, Bool.and_eq_true] at hen₂; exact hen₂.2
    have hc_back := congrArg (fun p => t₁.op.rev.applyFin p hd₁) (h1.symm.trans h2)
    simpa [PebOp.rev_applyFin_cancel hen₁', PebOp.rev_applyFin_cancel hen₂'] using hc_back
  subst hp_eq
  rfl

/-- Determinism with canonical endpoints makes `T.rel` a partial function. -/
theorem rel_functional_of_isDet {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hCan : T.IsCanonicalEndpoints) (hDet : T.IsDet) {u : List α} {v₁ v₂ : List Γ}
    (h₁ : (u, v₁) ∈ T.rel) (h₂ : (u, v₂) ∈ T.rel) : v₁ = v₂ := by
  have hrun : ∀ {c₁ c₂ : Cfg Q k u.length} {v₁ v₂ : List Γ},
      T.Run u c₁ c₂ v₁ → T.Run u c₁ c₂ v₂ → c₂ = T.acceptCfg u → v₁ = v₂ := by
    intro c₁ c₂ v₁ v₂ r₁ r₂ hce
    induction r₁ generalizing v₂ with
    | nil c =>
        cases r₂ with
        | nil _ => rfl
        | step hs _ =>
            rcases hs with ⟨ht, hsrc, _, _, _⟩
            rw [hce] at hsrc
            exact ((hCan.2.2.2 _ ht).2 hsrc.symm).elim
    | step hs₁ r₁ ih =>
        cases r₂ with
        | nil _ =>
            rcases hs₁ with ⟨ht, hsrc, _, _, _⟩
            rw [hce] at hsrc
            exact ((hCan.2.2.2 _ ht).2 hsrc.symm).elim
        | step hs₂ r₂ =>
            obtain ⟨rfl, rfl⟩ := step_unique_of_isDet hDet hs₁ hs₂
            rw [ih r₂ hce]
  exact hrun h₁ h₂ rfl

/-- Deterministic next-transition selector for `runDetBounded`. -/
def stepDet {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] {k : ℕ}
    (T : PebTransducer Q α Γ k) (u : List α) (c : Cfg Q k u.length) :
    Option (PebTrans Q α Γ k) :=
  T.trans.find? (fun t =>
    decide (c.state = t.src ∧ readCirc u c.head = t.sym) &&
      enabledAt (c.peb.map Fin.val) c.head.val t)

/-- Executable bounded simulator for deterministic `k`-pebble transducers (for kernel `decide`
witnesses). Returns `some v` if `T.acceptCfg u` is reached within `fuel` steps, and `none`
otherwise. -/
def runDetBounded {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] {k : ℕ}
    (T : PebTransducer Q α Γ k) (u : List α) :
    ℕ → Cfg Q k u.length → List Γ → Option (List Γ)
  | 0, c, acc => if c = T.acceptCfg u then some acc else none
  | fuel + 1, c, acc =>
      if c = T.acceptCfg u then some acc
      else
        match T.stepDet u c with
        | none => none
        | some t =>
            let c' : Cfg Q k u.length :=
              ⟨t.dst, t.op.applyFin c.peb c.head, moveHead (T.dir t.dst) c.head⟩
            runDetBounded T u fuel c' (acc ++ t.out)

/-- Soundness of `runDetBounded`: `some v` always produces a valid `Run`. -/
theorem runDetBounded_sound {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] {k : ℕ}
    (T : PebTransducer Q α Γ k) (u : List α) :
    ∀ (fuel : ℕ) (c : Cfg Q k u.length) (acc v : List Γ),
      runDetBounded T u fuel c acc = some v →
      ∃ suf, v = acc ++ suf ∧ T.Run u c (T.acceptCfg u) suf := by
  intro fuel
  induction fuel with
  | zero =>
      intro c acc v hrun
      by_cases heq : c = T.acceptCfg u
      · simp only [runDetBounded, heq, ↓reduceIte, Option.some.injEq] at hrun
        subst hrun; subst heq; exact ⟨[], by simp, Run.nil _⟩
      · simp only [runDetBounded, heq, ↓reduceIte] at hrun
        cases hrun
  | succ fuel ih =>
      intro c acc v hrun
      by_cases heq : c = T.acceptCfg u
      · simp only [runDetBounded, heq, ↓reduceIte, Option.some.injEq] at hrun
        subst hrun; subst heq; exact ⟨[], by simp, Run.nil _⟩
      · simp only [runDetBounded, heq, ↓reduceIte] at hrun
        cases hf : T.stepDet u c with
        | none =>
            rw [hf] at hrun
            cases hrun
        | some t =>
            rw [hf] at hrun
            dsimp only at hrun
            simp only [stepDet] at hf
            have htmem : t ∈ T.trans := List.mem_of_find?_eq_some hf
            have htpred := List.find?_some hf
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htpred
            have hstep : T.Step u c t
                ⟨t.dst, t.op.applyFin c.peb c.head, moveHead (T.dir t.dst) c.head⟩ :=
              ⟨htmem, htpred.1.1, htpred.1.2, htpred.2, rfl⟩
            obtain ⟨suf, rfl, hrest⟩ := ih _ _ _ hrun
            exact ⟨t.out ++ suf, by simp [List.append_assoc], Run.step hstep hrest⟩

/-- Convenience soundness corollary starting from `T.initCfg u`. -/
theorem mem_rel_of_runDetBounded {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] {k : ℕ}
    (T : PebTransducer Q α Γ k) (u : List α) (fuel : ℕ) (v : List Γ)
    (hrun : runDetBounded T u fuel (T.initCfg u) [] = some v) :
    (u, v) ∈ T.rel := by
  obtain ⟨suf, hEq, hr⟩ := runDetBounded_sound T u fuel (T.initCfg u) [] v hrun
  simp only [List.nil_append] at hEq
  subst hEq
  exact hr

/-- Executable determinism check for finite state/alphabet `PebTransducer` over explicit position
bounds (used for concrete finite checks). -/
def checkSatOverlap {Q α Γ : Type} {k : ℕ} (t₁ t₂ : PebTrans Q α Γ k)
    (pebs : List (List ℕ)) (hs : List ℕ) : Bool :=
  pebs.any (fun peb => hs.any (fun h => enabledAt peb h t₁ && enabledAt peb h t₂))

/-! ## Section 4: Output Reversal (`Section 4.1`) -/

/-- Reverses a single transition `t`: swaps endpoints, transforms guard by `op`, reverses `op`,
and reverses the output word `t.out`. -/
def revTrans {Q α Γ : Type} {k : ℕ} (t : PebTrans Q α Γ k) : PebTrans Q α Γ k where
  src := t.dst
  sym := t.sym
  test := t.op.transformTest t.test
  op := t.op.rev
  out := t.out.reverse
  dst := t.src

/-- Constructs the output-reversing transducer `T^r` (`Section 4.1`). -/
def revPT {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) : PebTransducer Q α Γ k where
  dir := fun q => (T.dir q).rev
  start := T.accept
  accept := T.start
  trans := T.trans.map revTrans

/-- `revPT` preserves canonical endpoints. -/
theorem revPT_isCanonical {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hCan : T.IsCanonicalEndpoints) : T.revPT.IsCanonicalEndpoints := by
  rcases hCan with ⟨hs, ha, hne, htrans⟩
  refine ⟨by simp [revPT, ha, HeadDir.rev], by simp [revPT, hs, HeadDir.rev], hne.symm, ?_⟩
  intro t ht
  simp only [revPT, List.mem_map] at ht
  rcases ht with ⟨t₀, ht₀, rfl⟩
  exact ⟨(htrans t₀ ht₀).2, (htrans t₀ ht₀).1⟩

/-- `revEnabledAt` for `t` equals `enabledAt` for `revTrans t`. -/
theorem enabledAt_revTrans_iff {Q α Γ : Type} {k : ℕ} (peb' : List ℕ) (h_prev : ℕ)
    (t : PebTrans Q α Γ k) :
    enabledAt peb' h_prev (revTrans t) = revEnabledAt peb' h_prev t := by
  unfold enabledAt revEnabledAt revTrans
  dsimp only
  by_cases hlen : peb'.length ≤ k
  · by_cases hrev : t.op.rev.enabled peb' h_prev = true
    · have hback : t.op.transformTest t.test = t.op.transformTest t.test := rfl
      have hsat : (t.op.transformTest t.test).sat peb' h_prev =
          t.test.sat (t.op.rev.apply peb' h_prev) h_prev := by
        have hen_back : t.op.enabled (t.op.rev.apply peb' h_prev) h_prev = true := by
          simpa [PebOp.rev_rev] using PebOp.rev_enabled_of_enabled hrev
        have heq := PebOp.sat_transformTest hen_back t.test
        have hcan : t.op.apply (t.op.rev.apply peb' h_prev) h_prev = peb' := by
          simpa [PebOp.rev_rev] using PebOp.rev_apply_cancel hrev
        rw [hcan] at heq
        exact heq
      simp [hlen, hrev, hsat]
    · have hrevf : t.op.rev.enabled peb' h_prev = false := Bool.eq_false_iff.mpr hrev
      simp [hlen, hrevf]
  · simp [hlen]

/-- `revEnabledAt` for `revTrans t` equals `enabledAt` for `t`. -/
theorem revEnabledAt_revTrans_iff {Q α Γ : Type} {k : ℕ} (peb : List ℕ) (h : ℕ)
    (t : PebTrans Q α Γ k) :
    revEnabledAt peb h (revTrans t) = enabledAt peb h t := by
  by_cases hlen : peb.length ≤ k
  · simp only [revEnabledAt, enabledAt, revTrans, PebOp.rev_rev, hlen, decide_true, Bool.true_and]
    by_cases hen : t.op.enabled peb h = true
    · have hsat := PebOp.sat_transformTest hen t.test
      simp [hen, hsat]
    · have henf : t.op.enabled peb h = false := Bool.eq_false_iff.mpr hen
      simp [henf]
  · simp [revEnabledAt, enabledAt, hlen]

/-- `T.IsRevDet` implies `(revPT T).IsDet`. -/
theorem revPT_isDet_of_isRevDet {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hRev : T.IsRevDet) : T.revPT.IsDet := by
  intro t₁ ht₁ t₂ ht₂ hsrc hsym ⟨peb, h, he₁, he₂⟩
  simp only [revPT, List.mem_map] at ht₁ ht₂
  rcases ht₁ with ⟨a₁, ha₁, rfl⟩
  rcases ht₂ with ⟨a₂, ha₂, rfl⟩
  rw [enabledAt_revTrans_iff] at he₁ he₂
  have haeq : a₁ = a₂ := hRev a₁ ha₁ a₂ ha₂ hsrc hsym ⟨peb, h, he₁, he₂⟩
  subst haeq
  rfl

/-- `T.IsDet` implies `(revPT T).IsRevDet`. -/
theorem revPT_isRevDet_of_isDet {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hDet : T.IsDet) : T.revPT.IsRevDet := by
  intro t₁ ht₁ t₂ ht₂ hdst hsym ⟨peb', h_prev, hr₁, hr₂⟩
  simp only [revPT, List.mem_map] at ht₁ ht₂
  rcases ht₁ with ⟨a₁, ha₁, rfl⟩
  rcases ht₂ with ⟨a₂, ha₂, rfl⟩
  rw [revEnabledAt_revTrans_iff] at hr₁ hr₂
  have haeq : a₁ = a₂ := hDet a₁ ha₁ a₂ ha₂ hdst hsym ⟨peb', h_prev, hr₁, hr₂⟩
  subst haeq
  rfl

/-- `revPT` preserves reversibility (`IsReversible`). -/
theorem revPT_isReversible {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hRev : T.IsReversible) : T.revPT.IsReversible :=
  ⟨revPT_isDet_of_isRevDet hRev.2, revPT_isRevDet_of_isDet hRev.1⟩

/-- Forward single-step reversal (`Eq. (1)`, `Section 4.1`): every forward step of `T` yields a
matching step of `T.revPT`. -/
theorem step_revPT_of_step {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) (u : List α)
    {c₁ c₂ : Cfg Q k u.length} {t : PebTrans Q α Γ k} (hs : T.Step u c₁ t c₂) :
    T.revPT.Step u
      ⟨c₂.state, c₂.peb, moveHead (T.dir c₂.state).rev c₂.head⟩
      (revTrans t)
      ⟨c₁.state, c₁.peb, moveHead (T.dir c₁.state).rev c₁.head⟩ := by
  rcases hs with ⟨ht, hsrc, hsym, hen, rfl⟩
  refine ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, rfl, ?_, ?_, ?_⟩
  · simpa [revTrans] using hsym
  · rw [enabledAt_revTrans_iff, revEnabledAt_iff_exists_enabledAt]
    refine ⟨c₁.peb.map Fin.val, by simpa using hen, ?_⟩
    simp [PebOp.applyFin_map_val]
  · simp only [revTrans, moveHead_rev_cancel]
    have hen_op : t.op.enabled (c₁.peb.map Fin.val) c₁.head.val = true := by
      simp only [enabledAt, Bool.and_eq_true] at hen; exact hen.2
    rw [PebOp.rev_applyFin_cancel hen_op]
    cases c₁ with
    | mk s p hd =>
        dsimp only at hsrc
        subst hsrc
        rfl

/-- Backward single-step reversal (`Eq. (1)`, `Section 4.1`): every step of `T.revPT` between
reversed configurations lifts to a matching forward step of `T`. -/
theorem exists_step_of_revPT_step {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) (u : List α)
    {c₁ c₂ : Cfg Q k u.length} {t' : PebTrans Q α Γ k}
    (hs' : T.revPT.Step u
      ⟨c₂.state, c₂.peb, moveHead (T.dir c₂.state).rev c₂.head⟩
      t'
      ⟨c₁.state, c₁.peb, moveHead (T.dir c₁.state).rev c₁.head⟩) :
    ∃ t, T.Step u c₁ t c₂ ∧ revTrans t = t' := by
  rcases hs' with ⟨ht', hsrc', hsym', hen', hc'⟩
  simp only [revPT, List.mem_map] at ht'
  rcases ht' with ⟨t, ht, rfl⟩
  have hc1_s : c₁.state = t.src := by
    have hs := congrArg Cfg.state hc'
    simpa [revTrans] using hs
  have hc2_s : c₂.state = t.dst := hsrc'
  have he2 : moveHead (T.dir t.dst).rev c₂.head = c₁.head := by
    have hh := congrArg Cfg.head hc'
    simp only [revPT, revTrans, hc2_s, hc1_s] at hh
    exact (moveHead_injective (T.dir t.src).rev hh).symm
  have he_c2 : c₂.head = moveHead (T.dir t.dst) c₁.head := by
    have := congrArg (moveHead (T.dir t.dst)) he2
    simpa using this
  rw [enabledAt_revTrans_iff] at hen'
  have hrev_at_t : revEnabledAt (c₂.peb.map Fin.val) c₁.head.val t = true := by
    simpa [hc2_s, ← he2] using hen'
  rw [revEnabledAt_iff_exists_enabledAt] at hrev_at_t
  rcases hrev_at_t with ⟨peb0, hen0, happ0⟩
  have hpeb_c2 : c₁.peb = t.op.rev.applyFin c₂.peb c₁.head := by
    have hp := congrArg Cfg.peb hc'
    simpa [revTrans, hc2_s, he2] using hp
  have hrev_en : t.op.rev.enabled (c₂.peb.map Fin.val) c₁.head.val = true := by
    have hen_raw : revEnabledAt (c₂.peb.map Fin.val) c₁.head.val t = true := by
      rw [revEnabledAt_iff_exists_enabledAt]
      exact ⟨peb0, hen0, happ0⟩
    simp only [revEnabledAt, Bool.and_eq_true] at hen_raw
    exact hen_raw.1.2
  have hpeb_fwd : c₂.peb = t.op.applyFin c₁.peb c₁.head := by
    rw [hpeb_c2]
    have hc := PebOp.rev_applyFin_cancel hrev_en
    simpa [PebOp.rev_rev] using hc.symm
  have hpeb_map : c₁.peb.map Fin.val = t.op.rev.apply (c₂.peb.map Fin.val) c₁.head.val := by
    simp [hpeb_c2]
  have hpeb_map_eq : peb0 = c₁.peb.map Fin.val := by
    rw [hpeb_map]
    have hen0' : t.op.enabled peb0 c₁.head.val = true := by
      simp only [enabledAt, Bool.and_eq_true] at hen0; exact hen0.2
    have hback := congrArg (fun p => t.op.rev.apply p c₁.head.val) happ0
    simpa [PebOp.rev_apply_cancel hen0'] using hback
  refine ⟨t, ⟨ht, hc1_s, ?_, ?_, ?_⟩, rfl⟩
  · simpa [revTrans, hc2_s, he2] using hsym'
  · rw [← hpeb_map_eq]
    exact hen0
  · cases c₂
    dsimp only at hc2_s hpeb_fwd he_c2
    subst hc2_s
    rw [hpeb_fwd, he_c2]

/-- Multi-step reversal equivalence for runs. -/
theorem run_iff_revPT_run {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) (u : List α)
    (c₁ c₂ : Cfg Q k u.length) (v : List Γ) :
    T.Run u c₁ c₂ v ↔
      T.revPT.Run u
        ⟨c₂.state, c₂.peb, moveHead (T.dir c₂.state).rev c₂.head⟩
        ⟨c₁.state, c₁.peb, moveHead (T.dir c₁.state).rev c₁.head⟩
        v.reverse := by
  constructor
  · intro hr
    induction hr with
    | nil c => simpa using Run.nil _
    | step hs _ ih =>
        have hstep := step_revPT_of_step T u hs
        have hrev_single : T.revPT.Run u _ _ _ := Run.single hstep
        simpa [revTrans, List.reverse_append] using ih.append hrev_single
  · intro hr
    have hgen : ∀ (d₁ d₂ : Cfg Q k u.length) (w : List Γ),
        T.revPT.Run u d₁ d₂ w →
        ∀ c₁ c₂ : Cfg Q k u.length,
          d₁ = ⟨c₂.state, c₂.peb, moveHead (T.dir c₂.state).rev c₂.head⟩ →
          d₂ = ⟨c₁.state, c₁.peb, moveHead (T.dir c₁.state).rev c₁.head⟩ →
          T.Run u c₁ c₂ w.reverse := by
      intro d₁ d₂ w hrr
      induction hrr with
      | nil d =>
          intro c₁ c₂ hd₁ hd₂
          rw [hd₁] at hd₂
          injection hd₂ with hs hp hh
          rw [hs] at hh
          have hh' := moveHead_injective (T.dir c₁.state).rev hh
          have hceq : c₁ = c₂ := by
            cases c₁; cases c₂; simp_all
          subst hceq
          simpa using Run.nil c₁
      | @step d₁ d_mid d₂ t' w' hs' _ ih =>
          intro c₁ c₂ hd₁ hd₂
          subst hd₁
          let cmid : Cfg Q k u.length :=
            ⟨d_mid.state, d_mid.peb, moveHead (T.dir d_mid.state) d_mid.head⟩
          have hdmid : d_mid = ⟨cmid.state, cmid.peb, moveHead (T.dir cmid.state).rev cmid.head⟩ := by
            cases d_mid; simp [cmid]
          have hs'' : T.revPT.Step u
              ⟨c₂.state, c₂.peb, moveHead (T.dir c₂.state).rev c₂.head⟩
              t'
              ⟨cmid.state, cmid.peb, moveHead (T.dir cmid.state).rev cmid.head⟩ := by
            simpa [hdmid] using hs'
          obtain ⟨t, hstep_fwd, rfl⟩ := exists_step_of_revPT_step T u hs''
          have htail := ih c₁ cmid hdmid hd₂
          simpa [revTrans, List.reverse_append] using htail.append (Run.single hstep_fwd)
    have hr' := hgen _ _ v.reverse hr c₁ c₂ rfl rfl
    simpa using hr'

/-- Output reversal theorem (`Section 4.1`): `T.revPT` realizes the exact reversed output relation
`(u, v) ∈ T.revPT.rel ↔ (u, v.reverse) ∈ T.rel`. -/
theorem revPT_rel {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k)
    (hstart : T.dir T.start = .stay) (hacc : T.dir T.accept = .stay)
    (u : List α) (v : List Γ) :
    (u, v) ∈ T.revPT.rel ↔ (u, v.reverse) ∈ T.rel := by
  simp only [mem_rel_iff, AcceptingRun]
  have h1 : (⟨T.accept, [], ⟨0, Nat.zero_lt_succ u.length⟩⟩ : Cfg Q k u.length) =
      ⟨(T.acceptCfg u).state, (T.acceptCfg u).peb,
        moveHead (T.dir (T.acceptCfg u).state).rev (T.acceptCfg u).head⟩ := by
    simp [acceptCfg, hacc, HeadDir.rev, moveHead]
  have h2 : (⟨T.start, [], ⟨0, Nat.zero_lt_succ u.length⟩⟩ : Cfg Q k u.length) =
      ⟨(T.initCfg u).state, (T.initCfg u).peb,
        moveHead (T.dir (T.initCfg u).state).rev (T.initCfg u).head⟩ := by
    simp [initCfg, hstart, HeadDir.rev, moveHead]
  have hr := run_iff_revPT_run T u (T.initCfg u) (T.acceptCfg u) v.reverse
  simp only [List.reverse_reverse] at hr
  rw [← h1, ← h2] at hr
  exact hr.symm

end PebTransducer

/-! ## Section 5: Appendix A (`0-PT` ↔ Between-Letter `TwoWayTrans`) -/

/-- Polarity of a between-letter two-way transducer state (`Q⁺` forward, `Q⁻` backward). -/
inductive Polarity where
  -- Forward state reading the symbol immediately to the right (`h + 1/2`).
  | fwd
  -- Backward state reading the symbol immediately to the left (`h - 1/2`).
  | bwd
  deriving DecidableEq, Repr

/-- A transition `(src, sym, out, dst)` of a between-letter two-way transducer. -/
structure TwoWayEdge (Q α Γ : Type) where
  -- Source state.
  src : Q
  -- Endmarked tape symbol (`leftEnd`, `sym a`, or `rightEnd`).
  sym : TapeSym α
  -- Emitted output word.
  out : List Γ
  -- Target state.
  dst : Q
  deriving DecidableEq, Repr

/-- Between-letter two-way finite transducer (`Appendix A`). -/
structure TwoWayTrans (Q α Γ : Type) where
  -- Polarity partition `Q = Q⁺ ⊎ Q⁻`.
  pol : Q → Polarity
  -- Initial forward state `q_i ∈ Q⁺`.
  start : Q
  -- Accepting forward state `q_f ∈ Q⁺`.
  accept : Q
  -- Finite list of transitions `δ`.
  trans : List (TwoWayEdge Q α Γ)

namespace TwoWayTrans

/-- Endmarker and endpoint conventions for `TwoWayTrans` (`Appendix A`). -/
def IsWellFormed {Q α Γ : Type} (T : TwoWayTrans Q α Γ) : Prop :=
  T.pol T.start = .fwd ∧
    T.pol T.accept = .fwd ∧
    T.start ≠ T.accept ∧
    (∀ e ∈ T.trans, e.dst ≠ T.start ∧ e.src ≠ T.accept) ∧
    (∀ e ∈ T.trans, e.src = T.start → e.sym = .leftEnd) ∧
    (∀ e ∈ T.trans, e.dst = T.accept → e.sym = .rightEnd) ∧
    (∀ e ∈ T.trans, e.sym = .leftEnd →
      (T.pol e.src = .bwd ∨ e.src = T.start) ∧ T.pol e.dst = .fwd ∧ e.dst ≠ T.accept) ∧
    (∀ e ∈ T.trans, e.sym = .rightEnd →
      T.pol e.src = .fwd ∧ e.src ≠ T.start ∧ (e.dst = T.accept ∨ T.pol e.dst = .bwd))

/-- Full endmarked tape `⊢ u ⊣` (`RS59FiniteAutomataCore.TwoWayDFA.fullTape`). -/
def tape {α : Type} (u : List α) : List (TapeSym α) :=
  TwoWayDFA.fullTape u

/-- Symbol to the right (`h`) or left (`h - 1`) of between-letter head `h : ℕ`. -/
def readBetween {α : Type} (u : List α) (pol : Polarity) (h : ℕ) : Option (TapeSym α) :=
  match pol with
  | .fwd => (tape u)[h]?
  | .bwd => if h = 0 then none else (tape u)[h - 1]?

/-- Indexing `tape u` at `0` yields `.leftEnd`. -/
@[simp] theorem tape_getElem_zero {α : Type} (u : List α) :
    (tape u)[0]'(by simp [tape]) = .leftEnd := by
  simp [tape, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]

/-- Indexing `tape u` at `u.length + 1` yields `.rightEnd`. -/
@[simp] theorem tape_getElem_last {α : Type} (u : List α) :
    (tape u)[u.length + 1]'(by simp [tape]) = .rightEnd := by
  simp [tape, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]

/-- Indexing `tape u` at an interior cell `1 ≤ i ≤ u.length` yields `.sym u[i - 1]`. -/
theorem tape_getElem_interior {α : Type} (u : List α) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ u.length) :
    (tape u)[i]'(by simp [tape]; omega) = .sym (u[i - 1]'(by omega)) := by
  simp only [tape, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
  cases i with
  | zero => omega
  | succ j =>
      simp only [List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp; omega)]
      simp

/-- `(tape u)[i] = .leftEnd ↔ i = 0`. -/
theorem tape_eq_leftEnd_iff {α : Type} (u : List α) {i : ℕ} (hi : i < (tape u).length) :
    (tape u)[i]'hi = .leftEnd ↔ i = 0 := by
  have hlen : (tape u).length = u.length + 2 := TwoWayDFA.fullTape_length u
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · by_cases hle : i ≤ u.length
    · rw [tape_getElem_interior u hpos hle]; simp [hpos.ne']
    · have heq : i = u.length + 1 := by omega
      subst heq; simp

/-- `(tape u)[i] = .rightEnd ↔ i = u.length + 1`. -/
theorem tape_eq_rightEnd_iff {α : Type} (u : List α) {i : ℕ} (hi : i < (tape u).length) :
    (tape u)[i]'hi = .rightEnd ↔ i = u.length + 1 := by
  have hlen : (tape u).length = u.length + 2 := TwoWayDFA.fullTape_length u
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · by_cases hle : i ≤ u.length
    · rw [tape_getElem_interior u hpos hle]; simp; omega
    · have heq : i = u.length + 1 := by omega
      subst heq; simp

private theorem readBetween_fwd_zero {α : Type} (u : List α) :
    readBetween u .fwd 0 = some .leftEnd := by
  have hlt : 0 < (tape u).length := by simp [tape]
  simp [readBetween, List.getElem?_eq_getElem hlt]

private theorem readBetween_fwd_eq {α : Type} (u : List α) {pos : ℕ}
    (h1 : 1 ≤ pos) (h2 : pos ≤ u.length + 1) :
    readBetween u .fwd pos =
      some (if hlt : pos = u.length + 1 then .rightEnd else .sym (u[pos - 1]'(by omega))) := by
  simp only [readBetween]
  have hlen : (tape u).length = u.length + 2 := TwoWayDFA.fullTape_length u
  have hltp : pos < (tape u).length := by omega
  rw [List.getElem?_eq_getElem hltp]
  congr 1
  split_ifs with heq
  · have hget := tape_getElem_last u
    have hidx : (tape u)[pos]'hltp = (tape u)[u.length + 1]'(by omega) := by congr 1
    rw [hidx, hget]
  · have hget := tape_getElem_interior u (i := pos) (by omega) (by omega)
    rw [hget]

private theorem readBetween_bwd_eq {α : Type} (u : List α) {pos : ℕ}
    (h1 : 1 ≤ pos) (h2 : pos ≤ u.length + 1) :
    readBetween u .bwd pos =
      some (if h1' : pos = 1 then .leftEnd else .sym (u[pos - 2]'(by omega))) := by
  have hnz : pos ≠ 0 := by omega
  simp only [readBetween, hnz, ↓reduceIte]
  have hlen : (tape u).length = u.length + 2 := TwoWayDFA.fullTape_length u
  have hltp : pos - 1 < (tape u).length := by omega
  rw [List.getElem?_eq_getElem hltp]
  congr 1
  split_ifs with heq
  · have hget := tape_getElem_zero u
    have hidx : (tape u)[pos - 1]'hltp = (tape u)[0]'(by omega) := by congr 1; omega
    rw [hidx, hget]
  · have hget := tape_getElem_interior u (i := pos - 1) (by omega) (by omega)
    rw [hget]; congr 2

/-- Between-letter head update determined by source and target polarities. -/
def stepBetween (pSrc pDst : Polarity) (h : ℕ) : ℕ :=
  match pSrc, pDst with
  | .fwd, .fwd => h + 1
  | .fwd, .bwd => h
  | .bwd, .bwd => h - 1
  | .bwd, .fwd => h

/-- Single-step relation `(q₁, h₁) --e--> (q₂, h₂)` of a `TwoWayTrans` on `⊢ u ⊣`. -/
def Step {Q α Γ : Type} (T : TwoWayTrans Q α Γ) (u : List α)
    (c₁ : Q × ℕ) (e : TwoWayEdge Q α Γ) (c₂ : Q × ℕ) : Prop :=
  e ∈ T.trans ∧
    c₁.1 = e.src ∧
    readBetween u (T.pol e.src) c₁.2 = some e.sym ∧
    (T.pol e.src = .bwd → 0 < c₁.2) ∧
    c₂ = (e.dst, stepBetween (T.pol e.src) (T.pol e.dst) c₁.2)

/-- Inductive multi-step run of a `TwoWayTrans` on `⊢ u ⊣`. -/
inductive Run {Q α Γ : Type} (T : TwoWayTrans Q α Γ) (u : List α) :
    Q × ℕ → Q × ℕ → List Γ → Prop where
  -- Zero-step empty run.
  | nil (c : Q × ℕ) : T.Run u c c []
  -- Prepending a single two-way step.
  | step {c₁ c₂ c₃ : Q × ℕ} {e : TwoWayEdge Q α Γ} {v : List Γ}
      (hs : T.Step u c₁ e c₂) (hr : T.Run u c₂ c₃ v) :
      T.Run u c₁ c₃ (e.out ++ v)

/-- Concatenation of two consecutive `TwoWayTrans` runs. -/
theorem Run.append {Q α Γ : Type} {T : TwoWayTrans Q α Γ} {u : List α}
    {c₁ c₂ c₃ : Q × ℕ} {v₁ v₂ : List Γ}
    (h₁ : T.Run u c₁ c₂ v₁) (h₂ : T.Run u c₂ c₃ v₂) :
    T.Run u c₁ c₃ (v₁ ++ v₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | step hs _ ih => rw [List.append_assoc]; exact Run.step hs (ih h₂)

/-- Single-step `TwoWayTrans` run. -/
theorem Run.single {Q α Γ : Type} {T : TwoWayTrans Q α Γ} {u : List α}
    {c₁ c₂ : Q × ℕ} {e : TwoWayEdge Q α Γ}
    (hs : T.Step u c₁ e c₂) : T.Run u c₁ c₂ e.out := by
  simpa using Run.step hs (Run.nil c₂)

/-- Accepted word relation `T.rel ⊆ List α × List Γ` from `(start, 0)` to `(accept, |u| + 2)`. -/
def rel {Q α Γ : Type} (T : TwoWayTrans Q α Γ) : Set (List α × List Γ) :=
  {p | T.Run p.1 (T.start, 0) (T.accept, p.1.length + 2) p.2}

/-- Determinism of `TwoWayTrans`: unique edge per `(src, sym)`. -/
def IsDet {Q α Γ : Type} (T : TwoWayTrans Q α Γ) : Prop :=
  ∀ e₁ ∈ T.trans, ∀ e₂ ∈ T.trans, e₁.src = e₂.src → e₁.sym = e₂.sym → e₁ = e₂

/-- Reverse-determinism of `TwoWayTrans`: unique edge per `(dst, sym)`. -/
def IsRevDet {Q α Γ : Type} (T : TwoWayTrans Q α Γ) : Prop :=
  ∀ e₁ ∈ T.trans, ∀ e₂ ∈ T.trans, e₁.dst = e₂.dst → e₁.sym = e₂.sym → e₁ = e₂

/-- Reversibility of `TwoWayTrans`. -/
def IsReversible {Q α Γ : Type} (T : TwoWayTrans Q α Γ) : Prop :=
  T.IsDet ∧ T.IsRevDet

/-- Configuration invariant for any well-formed `TwoWayTrans`: every non-initial non-accepting
reachable configuration satisfies `1 ≤ h ≤ |u| + 1`. -/
def ValidCfg {Q α Γ : Type} (T : TwoWayTrans Q α Γ) (u : List α) (c : Q × ℕ) : Prop :=
  (c.1 = T.start ∧ c.2 = 0) ∨
    (c.1 = T.accept ∧ c.2 = u.length + 2) ∨
    (c.1 ≠ T.start ∧ c.1 ≠ T.accept ∧ 1 ≤ c.2 ∧ c.2 ≤ u.length + 1)

/-- `ValidCfg` holds at `(T.start, 0)`. -/
theorem validCfg_start {Q α Γ : Type} (T : TwoWayTrans Q α Γ) (u : List α) :
    T.ValidCfg u (T.start, 0) :=
  Or.inl ⟨rfl, rfl⟩

/-- `ValidCfg` holds at `(T.accept, u.length + 2)`. -/
theorem validCfg_accept {Q α Γ : Type} (T : TwoWayTrans Q α Γ) (u : List α) :
    T.ValidCfg u (T.accept, u.length + 2) :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- `ValidCfg` is preserved by every `Step` of a well-formed `TwoWayTrans`. -/
theorem Step.validCfg {Q α Γ : Type} {T : TwoWayTrans Q α Γ} (hWF : T.IsWellFormed)
    {u : List α} {c₁ c₂ : Q × ℕ} {e : TwoWayEdge Q α Γ}
    (hv : T.ValidCfg u c₁) (hs : T.Step u c₁ e c₂) : T.ValidCfg u c₂ := by
  rcases hWF with ⟨hs_fwd, ha_fwd, hs_ne, h_ends, h_init, h_acc, h_left, h_right⟩
  rcases hs with ⟨he, hsrc, hread, _, hc2⟩
  have hlen : (tape u).length = u.length + 2 := TwoWayDFA.fullTape_length u
  have hdst_ne_s : e.dst ≠ T.start := (h_ends e he).1
  have hsrc_ne_a : e.src ≠ T.accept := (h_ends e he).2
  subst hc2
  rcases hv with ⟨hc1s, hc1h⟩ | ⟨hc1a, _⟩ | ⟨hc1ns, hc1na, hc1ge, hc1le⟩
  · have he_s : e.src = T.start := hsrc.symm.trans hc1s
    have hsym_l : e.sym = .leftEnd := h_init e he he_s
    have hdst_pol : T.pol e.dst = .fwd := (h_left e he hsym_l).2.1
    have hdst_ne_a : e.dst ≠ T.accept := (h_left e he hsym_l).2.2
    have hsrc_pol : T.pol e.src = .fwd := by rw [he_s]; exact hs_fwd
    simp only [stepBetween, hsrc_pol, hdst_pol, hc1h]
    exact Or.inr (Or.inr ⟨hdst_ne_s, hdst_ne_a, by omega, by omega⟩)
  · exact (hsrc_ne_a (hsrc.symm.trans hc1a)).elim
  · cases hp1 : T.pol e.src with
    | fwd =>
        simp only [readBetween, hp1] at hread
        have hlt : c₁.2 < (tape u).length := by omega
        rw [List.getElem?_eq_getElem hlt] at hread
        injection hread with hread
        cases hp2 : T.pol e.dst with
        | fwd =>
            simp only [stepBetween]
            by_cases hlast : c₁.2 = u.length + 1
            · have hsym_r : e.sym = .rightEnd := by
                rw [← hread, tape_eq_rightEnd_iff]
                exact hlast
              rcases (h_right e he hsym_r).2.2 with hda | hdb
              · exact Or.inr (Or.inl ⟨hda, by omega⟩)
              · rw [hp2] at hdb; cases hdb
            · have hsym_nr : e.sym ≠ .rightEnd := by
                intro hr
                rw [← hread, tape_eq_rightEnd_iff] at hr
                exact hlast hr
              have hda : e.dst ≠ T.accept := fun h => hsym_nr (h_acc e he h)
              exact Or.inr (Or.inr ⟨hdst_ne_s, hda, by omega, by omega⟩)
        | bwd =>
            have hda : e.dst ≠ T.accept := by
              intro h; rw [h, ha_fwd] at hp2; cases hp2
            exact Or.inr (Or.inr ⟨hdst_ne_s, hda, hc1ge, hc1le⟩)
    | bwd =>
        simp only [readBetween, hp1] at hread
        have hnz : c₁.2 ≠ 0 := by omega
        have hlt : c₁.2 - 1 < (tape u).length := by omega
        have hzf : (c₁.2 = 0) = False := eq_false hnz
        simp only [hzf, ↓reduceIte, List.getElem?_eq_getElem hlt] at hread
        injection hread with hread
        have hne_r : (tape u)[c₁.2 - 1]'hlt ≠ .rightEnd := by
          intro hr
          rw [tape_eq_rightEnd_iff] at hr
          omega
        have hda : e.dst ≠ T.accept := fun h => by
          have hr : (tape u)[c₁.2 - 1]'hlt = .rightEnd := hread.trans (h_acc e he h)
          exact hne_r hr
        cases hp2 : T.pol e.dst with
        | fwd =>
            simp only [stepBetween]
            exact Or.inr (Or.inr ⟨hdst_ne_s, hda, hc1ge, hc1le⟩)
        | bwd =>
            simp only [stepBetween]
            by_cases h1 : c₁.2 = 1
            · have hsym_l : e.sym = .leftEnd := by
                rw [← hread, tape_eq_leftEnd_iff]
                omega
              have hdf := (h_left e he hsym_l).2.1
              rw [hp2] at hdf; cases hdf
            · exact Or.inr (Or.inr ⟨hdst_ne_s, hda, by omega, by omega⟩)

/-- Maps a `ValidCfg` of a well-formed `TwoWayTrans` to its `0`-pebble circular-tape head
position (`Appendix A`). -/
def toCircHead {Q α Γ : Type} [DecidableEq Q] (T : TwoWayTrans Q α Γ) (u : List α)
    (c : Q × ℕ) : Fin (u.length + 1) :=
  if c.1 = T.start ∨ c.1 = T.accept then
    ⟨0, Nat.zero_lt_succ u.length⟩
  else
    match T.pol c.1 with
    | .fwd => if hlt : c.2 < u.length + 1 then ⟨c.2, hlt⟩ else ⟨0, Nat.zero_lt_succ u.length⟩
    | .bwd => if hlt : c.2 - 1 < u.length + 1 then ⟨c.2 - 1, hlt⟩ else ⟨0, Nat.zero_lt_succ u.length⟩

private theorem toCircHead_of_start {Q α Γ : Type} [DecidableEq Q] (T : TwoWayTrans Q α Γ)
    (u : List α) {c : Q × ℕ} (hs : c.1 = T.start) :
    toCircHead T u c = ⟨0, Nat.zero_lt_succ u.length⟩ := by
  dsimp only [toCircHead]
  rw [ite_eq_left_iff]
  intro h
  exact (h (Or.inl hs)).elim

private theorem toCircHead_start {Q α Γ : Type} [DecidableEq Q] (T : TwoWayTrans Q α Γ)
    (u : List α) :
    toCircHead T u (T.start, 0) = ⟨0, Nat.zero_lt_succ u.length⟩ :=
  toCircHead_of_start T u rfl

private theorem toCircHead_accept {Q α Γ : Type} [DecidableEq Q] (T : TwoWayTrans Q α Γ)
    (u : List α) (n : ℕ) :
    toCircHead T u (T.accept, n) = ⟨0, Nat.zero_lt_succ u.length⟩ := by
  dsimp only [toCircHead]
  rw [ite_eq_left_iff]
  intro h
  exact (h (Or.inr rfl)).elim

private theorem toCircHead_bwd {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    {u : List α} {c : Q × ℕ} (hns : c.1 ≠ T.start) (hna : c.1 ≠ T.accept)
    (hp : T.pol c.1 = .bwd) (hlt : c.2 - 1 < u.length + 1) :
    toCircHead T u c = ⟨c.2 - 1, hlt⟩ := by
  dsimp only [toCircHead]
  simp [hns, hna, hp, hlt]

private theorem toCircHead_fwd {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    {u : List α} {c : Q × ℕ} (hns : c.1 ≠ T.start) (hna : c.1 ≠ T.accept)
    (hp : T.pol c.1 = .fwd) (hlt : c.2 < u.length + 1) :
    toCircHead T u c = ⟨c.2, hlt⟩ := by
  dsimp only [toCircHead]
  simp [hns, hna, hp, hlt]

private theorem toCircHead_fwd_last {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    {u : List α} {c : Q × ℕ} (hns : c.1 ≠ T.start) (hna : c.1 ≠ T.accept)
    (hp : T.pol c.1 = .fwd) (hge : ¬ c.2 < u.length + 1) :
    toCircHead T u c = ⟨0, Nat.zero_lt_succ u.length⟩ := by
  dsimp only [toCircHead]
  simp [hns, hna, hp, hge]

private theorem toCircHead_val {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    {u : List α} {c : Q × ℕ} (hns : c.1 ≠ T.start) (hna : c.1 ≠ T.accept)
    (hb : T.pol c.1 = .bwd → c.2 - 1 < u.length + 1) :
    (toCircHead T u c).val = match T.pol c.1 with
      | .fwd => if c.2 < u.length + 1 then c.2 else 0
      | .bwd => c.2 - 1 := by
  dsimp only [toCircHead]
  simp only [hns, hna, or_self, ↓reduceIte]
  cases hp : T.pol c.1 with
  | fwd => split_ifs <;> rfl
  | bwd => simp [hb hp]

/-- Translates a `TwoWayTrans` (`n` states) into an equivalent `0`-pebble transducer with `n`
states (`Appendix A, Lemma A.2`). -/
def toZeroPT {Q α Γ : Type} [DecidableEq Q] (T : TwoWayTrans Q α Γ) :
    PebTransducer Q α Γ 0 where
  dir := fun q =>
    if q = T.start ∨ q = T.accept then .stay
    else match T.pol q with
      | .fwd => .right
      | .bwd => .left
  start := T.start
  accept := T.accept
  trans := T.trans.map fun e =>
    { src := e.src
      sym := match e.sym with
        | .leftEnd => none
        | .sym a => some a
        | .rightEnd => none
      test := .tt
      op := .nop
      out := e.out
      dst := e.dst }

/-- `toZeroPT T` is basic (since `k = 0` and all tests are `.tt`). -/
theorem toZeroPT_isBasic {Q α Γ : Type} [DecidableEq Q] (T : TwoWayTrans Q α Γ) :
    (toZeroPT T).IsBasic := by
  intro t ht
  simp only [toZeroPT, List.mem_map] at ht
  rcases ht with ⟨_, _, rfl⟩
  rfl

/-- `toZeroPT` preserves canonical endpoints whenever `T` is well-formed. -/
theorem toZeroPT_isCanonical {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    (hWF : T.IsWellFormed) : (toZeroPT T).IsCanonicalEndpoints := by
  rcases hWF with ⟨_, _, hne, hends, _⟩
  refine ⟨by simp [toZeroPT], by simp [toZeroPT], hne, ?_⟩
  intro t ht
  simp only [toZeroPT, List.mem_map] at ht
  rcases ht with ⟨e, he, rfl⟩
  exact hends e he

/-- `toZeroPT` preserves determinism whenever `T` is well-formed (`Lemma A.2`). -/
theorem toZeroPT_isDet {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    (hWF : T.IsWellFormed) (hDet : T.IsDet) : (toZeroPT T).IsDet := by
  rcases hWF with ⟨hs_fwd, _, _, _, h_init, _, h_left, h_right⟩
  intro t₁ ht₁ t₂ ht₂ hsrc hsym _
  simp only [toZeroPT, List.mem_map] at ht₁ ht₂
  rcases ht₁ with ⟨e₁, he₁, rfl⟩
  rcases ht₂ with ⟨e₂, he₂, rfl⟩
  dsimp only at hsrc hsym
  have he_sym : e₁.sym = e₂.sym := by
    cases hs1 : e₁.sym <;> cases hs2 : e₂.sym <;> simp_all
    · have hl1 := h_left e₁ he₁ hs1
      have hr2 := h_right e₂ he₂ hs2
      rcases hl1.1 with hp1 | hs_eq
      · rw [hsrc, hr2.1] at hp1; cases hp1
      · exact (hr2.2.1 (hsrc.symm.trans hs_eq)).elim
    · have hr1 := h_right e₁ he₁ hs1
      have hl2 := h_left e₂ he₂ hs2
      rcases hl2.1 with hp2 | hs_eq
      · rw [← hsrc, hr1.1] at hp2; cases hp2
      · exact (hr1.2.1 (hsrc.trans hs_eq)).elim
  have heq : e₁ = e₂ := hDet e₁ he₁ e₂ he₂ hsrc he_sym
  subst heq
  rfl

/-- `toZeroPT` preserves reverse-determinism whenever `T` is well-formed (`Lemma A.2`). -/
theorem toZeroPT_isRevDet {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    (hWF : T.IsWellFormed) (hRev : T.IsRevDet) : (toZeroPT T).IsRevDet := by
  rcases hWF with ⟨_, ha_fwd, _, _, _, h_acc, h_left, h_right⟩
  intro t₁ ht₁ t₂ ht₂ hdst hsym _
  simp only [toZeroPT, List.mem_map] at ht₁ ht₂
  rcases ht₁ with ⟨e₁, he₁, rfl⟩
  rcases ht₂ with ⟨e₂, he₂, rfl⟩
  dsimp only at hdst hsym
  have he_sym : e₁.sym = e₂.sym := by
    cases hs1 : e₁.sym <;> cases hs2 : e₂.sym <;> simp_all
    · have hl1 := h_left e₁ he₁ hs1
      have hr2 := h_right e₂ he₂ hs2
      rcases hr2.2.2 with ha2 | hb2
      · exact (hl1.2.2 (hdst.trans ha2)).elim
      · rw [← hdst, hl1.2.1] at hb2; cases hb2
    · have hr1 := h_right e₁ he₁ hs1
      have hl2 := h_left e₂ he₂ hs2
      rcases hr1.2.2 with ha1 | hb1
      · exact (hl2.2.2 (hdst.symm.trans ha1)).elim
      · rw [hdst, hl2.2.1] at hb1; cases hb1
  have heq : e₁ = e₂ := hRev e₁ he₁ e₂ he₂ hdst he_sym
  subst heq
  rfl

/-- `toZeroPT` preserves reversibility (`Lemma A.2`). -/
theorem toZeroPT_isReversible {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    (hWF : T.IsWellFormed) (hRev : T.IsReversible) : (toZeroPT T).IsReversible :=
  ⟨toZeroPT_isDet hWF hRev.1, toZeroPT_isRevDet hWF hRev.2⟩

/-- Maps a two-way tape symbol to the corresponding `0`-pebble circular-tape `Option α` symbol. -/
def tapeSymToOption {α : Type} : TapeSym α → Option α
  | .leftEnd => none
  | .sym a => some a
  | .rightEnd => none

private theorem readCirc_toCircHead {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    (hWF : T.IsWellFormed) {u : List α} {c : Q × ℕ} (hv : T.ValidCfg u c)
    {s : TapeSym α} (hread : readBetween u (T.pol c.1) c.2 = some s) :
    readCirc u (toCircHead T u c) = tapeSymToOption s := by
  have hlen : (tape u).length = u.length + 2 := TwoWayDFA.fullTape_length u
  rcases hv with ⟨hcs, hch⟩ | ⟨hca, hch⟩ | ⟨hcns, hcna, hcge, hcle⟩
  · have hpol : T.pol c.1 = .fwd := by rw [hcs]; exact hWF.1
    simp only [readBetween, hpol, hch, tape, TwoWayDFA.fullTape, TwoWayDFA.prefixTape] at hread
    injection hread with hread
    cases hread
    rw [toCircHead_of_start T u hcs, readCirc_zero, tapeSymToOption]
  · exfalso
    have hpol : T.pol c.1 = .fwd := by rw [hca]; exact hWF.2.1
    simp only [readBetween, hpol, hch] at hread
    have hn : (tape u)[u.length + 2]? = none := List.getElem?_eq_none (by omega)
    rw [hn] at hread
    cases hread
  · cases hp : T.pol c.1 with
    | fwd =>
        rw [hp, readBetween_fwd_eq u hcge hcle] at hread
        injection hread with hs; rw [← hs]
        by_cases hlt1 : c.2 < u.length + 1
        · have hne : c.2 ≠ u.length + 1 := by omega
          rw [toCircHead_fwd hcns hcna hp hlt1]
          have hheadi : (⟨c.2, hlt1⟩ : Fin (u.length + 1)) = ⟨(c.2 - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hheadi, readCirc_succ u (c.2 - 1) (by omega)]; simp [hne, tapeSymToOption]
        · have heq : c.2 = u.length + 1 := by omega
          rw [toCircHead_fwd_last hcns hcna hp hlt1]
          have h0 : readCirc u (0 : Fin (u.length + 1)) = none := (readCirc_eq_none_iff u 0).mpr rfl
          simp [heq, h0, tapeSymToOption]
    | bwd =>
        rw [hp, readBetween_bwd_eq u hcge hcle] at hread
        injection hread with hs; rw [← hs]
        have hlt1 : c.2 - 1 < u.length + 1 := by omega
        rw [toCircHead_bwd hcns hcna hp hlt1]
        by_cases hz : c.2 = 1
        · have hhead0 : (⟨c.2 - 1, hlt1⟩ : Fin (u.length + 1)) =
              ⟨0, Nat.zero_lt_succ u.length⟩ := Fin.ext (by dsimp only; omega)
          rw [hhead0, readCirc_zero]; simp [hz, tapeSymToOption]
        · have hheadi : (⟨c.2 - 1, hlt1⟩ : Fin (u.length + 1)) = ⟨(c.2 - 2) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hheadi, readCirc_succ u (c.2 - 2) (by omega)]; simp [hz, tapeSymToOption]

private theorem toZeroPT_step_forward {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    (hWF : T.IsWellFormed) {u : List α} {c₁ c₂ : Q × ℕ} {e : TwoWayEdge Q α Γ}
    (hv : T.ValidCfg u c₁) (hs : T.Step u c₁ e c₂) :
    (toZeroPT T).Step u ⟨c₁.1, [], toCircHead T u c₁⟩
      { src := e.src
        sym := match e.sym with | .leftEnd => none | .sym a => some a | .rightEnd => none
        test := .tt
        op := .nop
        out := e.out
        dst := e.dst }
      ⟨c₂.1, [], toCircHead T u c₂⟩ := by
  have hv2 := hs.validCfg hWF hv
  rcases hs with ⟨he, hsrc, hread, hpos, hc2⟩
  have hread' : readCirc u (toCircHead T u c₁) =
      match e.sym with | .leftEnd => none | .sym a => some a | .rightEnd => none := by
    simpa [tapeSymToOption] using readCirc_toCircHead hWF hv (by rw [hsrc]; exact hread)
  refine ⟨List.mem_map.mpr ⟨e, he, rfl⟩, hsrc, hread', ?_, ?_⟩
  · simp [PebTransducer.enabledAt, PebTest.sat, PebOp.enabled]
  · have hhead : moveHead ((toZeroPT T).dir e.dst) (toCircHead T u c₁) = toCircHead T u c₂ := by
      have hlen : (tape u).length = u.length + 2 := TwoWayDFA.fullTape_length u
      have hdst_ns : e.dst ≠ T.start := (hWF.2.2.2.1 e he).1
      have hsrc_na : e.src ≠ T.accept := (hWF.2.2.2.1 e he).2
      subst hc2
      rcases hv with ⟨hc1s, hc1h⟩ | ⟨hc1a, _⟩ | ⟨hc1ns, hc1na, hc1ge, hc1le⟩
      · have he_s : e.src = T.start := hsrc.symm.trans hc1s
        have hsym_l : e.sym = .leftEnd := hWF.2.2.2.2.1 e he he_s
        have hdst_p : T.pol e.dst = .fwd := (hWF.2.2.2.2.2.2.1 e he hsym_l).2.1
        have hdst_na : e.dst ≠ T.accept := (hWF.2.2.2.2.2.2.1 e he hsym_l).2.2
        have hsrc_p : T.pol e.src = .fwd := by rw [he_s]; exact hWF.1
        simp only [toZeroPT, hdst_ns, hdst_na, or_self, ↓reduceIte, hdst_p,
          toCircHead, hc1s, true_or, stepBetween, hsrc_p, hc1h]
        by_cases hu : u.length = 0
        · simp [moveHead, hu]
        · have h1 : 1 < u.length + 1 := by omega
          simp [moveHead, h1]
      · exact (hsrc_na (hsrc.symm.trans hc1a)).elim
      · by_cases hda : e.dst = T.accept
        · have hsym_r : e.sym = .rightEnd := hWF.2.2.2.2.2.1 e he hda
          have hp1 : T.pol e.src = .fwd := (hWF.2.2.2.2.2.2.2 e he hsym_r).1
          have hlt : c₁.2 < (tape u).length := by omega
          have hr_c : readBetween u .fwd c₁.2 = some .rightEnd := by
            simpa [hsrc, hp1, hsym_r] using hread
          simp only [readBetween, List.getElem?_eq_getElem hlt, Option.some.injEq] at hr_c
          rw [tape_eq_rightEnd_iff] at hr_c
          rw [toCircHead_fwd_last (u := u) (c := c₁) hc1ns hc1na (by rw [hsrc]; exact hp1)
            (by omega), hda, toCircHead_accept]
          simp [toZeroPT, moveHead]
        · rcases hv2 with ⟨h2s, _⟩ | ⟨h2a, _⟩ | ⟨_, _, h2ge, h2le⟩
          · exact (hdst_ns h2s).elim
          · exact (hda h2a).elim
          · apply Fin.ext
            have hvc2 := toCircHead_val (T := T) (u := u)
              (c := (e.dst, stepBetween (T.pol e.src) (T.pol e.dst) c₁.2))
              hdst_ns hda (fun _ => by omega)
            have hvc1 := toCircHead_val (T := T) (u := u) (c := c₁) hc1ns hc1na (fun _ => by omega)
            have hp_c1 : T.pol c₁.1 = T.pol e.src := by rw [hsrc]
            dsimp only at hvc2 h2ge h2le
            rw [hvc2, moveHead_val, hvc1]
            cases hp1 : T.pol e.src <;> cases hp2 : T.pol e.dst <;>
              (simp only [toZeroPT, hdst_ns, hda, or_self, ↓reduceIte, hp1, hp2, hp_c1,
                stepBetween] at h2ge h2le ⊢)
            · have h1 : c₁.2 < u.length + 1 := by omega
              simp only [h1, ↓reduceIte]
              by_cases h2 : c₁.2 + 1 < u.length + 1 <;> simp [h2]
            · by_cases h1 : c₁.2 < u.length + 1
              · have hnz : c₁.2 ≠ 0 := by omega
                simp [h1, hnz]
              · have heq : c₁.2 = u.length + 1 := by omega
                simp [heq]
            · by_cases h1 : c₁.2 < u.length + 1
              · have hlt : c₁.2 - 1 + 1 < u.length + 1 := by omega
                simp [h1, hlt]; omega
              · have heq : c₁.2 = u.length + 1 := by omega
                have hn : ¬ (c₁.2 - 1 + 1 < u.length + 1) := by omega
                simp [h1, hn]
            · have hnz : c₁.2 - 1 ≠ 0 := by omega
              simp [hnz]
    simp [hc2, hhead, PebOp.applyFin]

/-- `toZeroPT T` simulates every well-formed `TwoWayTrans` run (`Lemma A.2` forward). -/
theorem toZeroPT_rel_of_rel {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    (hWF : T.IsWellFormed) {u : List α} {v : List Γ} (hr : (u, v) ∈ T.rel) :
    (u, v) ∈ (toZeroPT T).rel := by
  have hgen : ∀ (c₁ c₂ : Q × ℕ) (w : List Γ), T.ValidCfg u c₁ → T.Run u c₁ c₂ w →
      (toZeroPT T).Run u ⟨c₁.1, [], toCircHead T u c₁⟩ ⟨c₂.1, [], toCircHead T u c₂⟩ w := by
    intro c₁ c₂ w hv hrun
    induction hrun with
    | nil c => exact PebTransducer.Run.nil _
    | step hs _ ih =>
        have hst := toZeroPT_step_forward hWF hv hs
        exact PebTransducer.Run.step hst (ih (hs.validCfg hWF hv))
  have hr' := hgen (T.start, 0) (T.accept, u.length + 2) v (T.validCfg_start u) hr
  have h1 : (⟨T.start, [], toCircHead T u (T.start, 0)⟩ :
      PebTransducer.Cfg Q 0 u.length) = (toZeroPT T).initCfg u := by
    rw [toCircHead_start]; rfl
  have h2 : (⟨T.accept, [], toCircHead T u (T.accept, u.length + 2)⟩ :
      PebTransducer.Cfg Q 0 u.length) = (toZeroPT T).acceptCfg u := by
    rw [toCircHead_accept]; rfl
  rw [h1, h2] at hr'
  exact hr'

private theorem toZeroPT_step_backward {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    (hWF : T.IsWellFormed) {u : List α} {c₁ : Q × ℕ} (hv : T.ValidCfg u c₁)
    {t : PebTrans Q α Γ 0} {c₂' : PebTransducer.Cfg Q 0 u.length}
    (hs : (toZeroPT T).Step u ⟨c₁.1, [], toCircHead T u c₁⟩ t c₂') :
    ∃ (e : TwoWayEdge Q α Γ) (c₂ : Q × ℕ),
      T.Step u c₁ e c₂ ∧ e.out = t.out ∧
      c₂' = ⟨c₂.1, [], toCircHead T u c₂⟩ := by
  rcases hs with ⟨ht, hsrc, hread, hen, hc2'⟩
  simp only [toZeroPT, List.mem_map] at ht
  rcases ht with ⟨e, he, rfl⟩
  dsimp only at hsrc hread
  have hlen : (tape u).length = u.length + 2 := TwoWayDFA.fullTape_length u
  have hread_tw : readBetween u (T.pol e.src) c₁.2 = some e.sym := by
    rcases hv with ⟨hcs, hch⟩ | ⟨hca, _⟩ | ⟨hcns, hcna, hcge, hcle⟩
    · have hes : e.src = T.start := hsrc.symm.trans hcs
      have hsym_l : e.sym = .leftEnd := hWF.2.2.2.2.1 e he hes
      have hpol : T.pol e.src = .fwd := by rw [hes]; exact hWF.1
      simp [readBetween, hpol, hch, hsym_l, tape, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
    · exact ((hWF.2.2.2.1 e he).2 (hsrc.symm.trans hca)).elim
    · cases hp : T.pol e.src with
      | fwd =>
          have hp_c1 : T.pol c₁.1 = .fwd := by rw [hsrc]; exact hp
          rw [readBetween_fwd_eq u hcge hcle]
          have hno_l : e.sym = .leftEnd → False := fun hse => by
            rcases (hWF.2.2.2.2.2.2.1 e he hse).1 with hb | hs_eq
            · rw [hp] at hb; cases hb
            · exact hcns (hsrc.trans hs_eq)
          by_cases hlt1 : c₁.2 < u.length + 1
          · rw [toCircHead_fwd hcns hcna hp_c1 hlt1,
              show (⟨c₁.2, hlt1⟩ : Fin (u.length + 1)) = ⟨(c₁.2 - 1) + 1, by omega⟩ from
                Fin.ext (by dsimp only; omega),
              readCirc_succ u (c₁.2 - 1) (by omega)] at hread
            cases hse : e.sym with
            | leftEnd => exact (hno_l hse).elim
            | sym a => simp only [hse, Option.some.injEq] at hread; simp [show c₁.2 ≠ u.length + 1 by omega, hread]
            | rightEnd => simp [hse] at hread
          · rw [toCircHead_fwd_last hcns hcna hp_c1 hlt1, readCirc_zero] at hread
            cases hse : e.sym with
            | leftEnd => exact (hno_l hse).elim
            | sym a => simp [hse] at hread
            | rightEnd => simp [show c₁.2 = u.length + 1 by omega]
      | bwd =>
          have hp_c1 : T.pol c₁.1 = .bwd := by rw [hsrc]; exact hp
          rw [readBetween_bwd_eq u hcge hcle]
          rw [toCircHead_bwd hcns hcna hp_c1 (by omega)] at hread
          have hno_r : e.sym = .rightEnd → False := fun hse => by
            have := (hWF.2.2.2.2.2.2.2 e he hse).1; rw [hp] at this; cases this
          by_cases hz : c₁.2 = 1
          · rw [show (⟨c₁.2 - 1, by omega⟩ : Fin (u.length + 1)) = ⟨0, Nat.zero_lt_succ u.length⟩ from
                Fin.ext (by dsimp only; omega), readCirc_zero] at hread
            cases hse : e.sym with
            | leftEnd => simp [hz]
            | sym a => simp [hse] at hread
            | rightEnd => exact (hno_r hse).elim
          · rw [show (⟨c₁.2 - 1, by omega⟩ : Fin (u.length + 1)) = ⟨(c₁.2 - 2) + 1, by omega⟩ from
                Fin.ext (by dsimp only; omega), readCirc_succ u (c₁.2 - 2) (by omega)] at hread
            cases hse : e.sym with
            | leftEnd => simp [hse] at hread
            | sym a => simp only [hse, Option.some.injEq] at hread; simp [hz, hread]
            | rightEnd => exact (hno_r hse).elim
  have hpos : T.pol e.src = .bwd → 0 < c₁.2 := by
    intro hb
    rcases hv with ⟨hcs, _⟩ | ⟨hca, _⟩ | ⟨_, _, hcge, _⟩
    · rw [← hsrc, hcs, hWF.1] at hb; cases hb
    · rw [← hsrc, hca, hWF.2.1] at hb; cases hb
    · exact hcge
  let c₂ : Q × ℕ := (e.dst, stepBetween (T.pol e.src) (T.pol e.dst) c₁.2)
  have hs_tw : T.Step u c₁ e c₂ := ⟨he, hsrc, hread_tw, hpos, rfl⟩
  have hfwd := toZeroPT_step_forward hWF hv hs_tw
  rcases hfwd with ⟨_, _, _, _, h_eq⟩
  refine ⟨e, c₂, hs_tw, rfl, ?_⟩
  rw [hc2', ← h_eq]

/-- Exact relation equivalence for `twoWayToZeroPT` (`Appendix A, Lemma A.2`). -/
theorem toZeroPT_rel {Q α Γ : Type} [DecidableEq Q] {T : TwoWayTrans Q α Γ}
    (hWF : T.IsWellFormed) : (toZeroPT T).rel = T.rel := by
  ext ⟨u, v⟩
  constructor
  · intro hr
    have hgen : ∀ (c₁' c₂' : PebTransducer.Cfg Q 0 u.length) (w : List Γ),
        (toZeroPT T).Run u c₁' c₂' w →
        ∀ c₁ : Q × ℕ, T.ValidCfg u c₁ →
          c₁' = ⟨c₁.1, [], toCircHead T u c₁⟩ →
          c₂' = (toZeroPT T).acceptCfg u →
          T.Run u c₁ (T.accept, u.length + 2) w := by
      intro c₁' c₂' w hrun
      induction hrun with
      | nil c =>
          intro c₁ hv h1 h2
          rw [h1] at h2
          have hacc : c₁.1 = T.accept := congrArg PebTransducer.Cfg.state h2
          rcases hv with ⟨hcs, _⟩ | ⟨_, hch⟩ | ⟨_, hcna, _⟩
          · exact (hWF.2.2.1 (hcs.symm.trans hacc)).elim
          · rcases c₁ with ⟨q₁, p₁⟩
            dsimp only at hacc hch
            subst hacc; subst hch; exact Run.nil _
          · exact (hcna hacc).elim
      | step hs_z _ ih =>
          intro c₁ hv h1 h2
          subst h1
          obtain ⟨e, c₂, hs_tw, hout, hc_mid⟩ := toZeroPT_step_backward hWF hv hs_z
          have htail := ih c₂ (hs_tw.validCfg hWF hv) hc_mid h2
          rw [← hout]
          exact Run.step hs_tw htail
    have hinit : (toZeroPT T).initCfg u = ⟨T.start, [], toCircHead T u (T.start, 0)⟩ := by
      rw [toCircHead_start]; rfl
    exact hgen _ _ v hr (T.start, 0) (T.validCfg_start u) hinit rfl
  · exact toZeroPT_rel_of_rel hWF

/-- State space for translating a `0`-PT (`Q`) into a `TwoWayTrans` (`Appendix A, Lemma A.1`). -/
inductive ZeroToTwoState (Q : Type) where
  -- Dedicated initial state `s_i ∈ S⁺`.
  | init
  -- Dedicated accepting state `s_f ∈ S⁺`.
  | accept
  -- Right-reading copy `q_r ∈ S⁺` simulating position `h` of `P`.
  | rightCopy (q : Q)
  -- Auxiliary backward copy (`q_0` for `stay`, `q_-` for `right`, `q_1` for `left`).
  | mid1 (q : Q)
  -- Second left-stepping backward copy `q_2 ∈ S⁻` for `q ∈ Q_{-1}`.
  | left2 (q : Q)
  -- Forward wrap-around copy `q_+ ∈ S⁺` for `q ∈ Q_{-1}`.
  | plusCopy (q : Q)
  deriving DecidableEq, Repr

/-- Exact cardinality of `ZeroToTwoState Q`: `4 * |Q| + 2` (`O(|Q|)`). -/
def zeroToTwoStateEquiv (Q : Type) :
    ZeroToTwoState Q ≃ (Unit ⊕ Unit) ⊕ (Fin 4 × Q) where
  toFun
    | .init => .inl (.inl ())
    | .accept => .inl (.inr ())
    | .rightCopy q => .inr (⟨0, by decide⟩, q)
    | .mid1 q => .inr (⟨1, by decide⟩, q)
    | .left2 q => .inr (⟨2, by decide⟩, q)
    | .plusCopy q => .inr (⟨3, by decide⟩, q)
  invFun
    | .inl (.inl ()) => .init
    | .inl (.inr ()) => .accept
    | .inr (⟨0, _⟩, q) => .rightCopy q
    | .inr (⟨1, _⟩, q) => .mid1 q
    | .inr (⟨2, _⟩, q) => .left2 q
    | .inr (_, q) => .plusCopy q
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (⟨⟩ | ⟨⟩) | ⟨⟨i, hi⟩, q⟩
    · rfl
    · rfl
    · rcases i with _ | _ | _ | _ | _
      · rfl
      · rfl
      · rfl
      · rfl
      · omega

/-- `Fintype` instance for `ZeroToTwoState Q`. -/
instance instFintypeZeroToTwoState {Q : Type} [Fintype Q] : Fintype (ZeroToTwoState Q) :=
  Fintype.ofEquiv _ (zeroToTwoStateEquiv Q).symm

/-- `Fintype.card (ZeroToTwoState Q) = 4 * Fintype.card Q + 2`. -/
theorem card_zeroToTwoState {Q : Type} [Fintype Q] :
    Fintype.card (ZeroToTwoState Q) = 4 * Fintype.card Q + 2 := by
  rw [Fintype.card_congr (zeroToTwoStateEquiv Q)]
  simp [Fintype.card_sum, Fintype.card_prod]
  omega

/-- Collects all control states referenced by `P` (including `start` and `accept`). -/
def usedPTStates {Q α Γ : Type} [DecidableEq Q] {k : ℕ} (P : PebTransducer Q α Γ k) : List Q :=
  (P.start :: P.accept :: P.trans.flatMap (fun t => [t.src, t.dst])).dedup

/-- Translates a `0`-pebble transducer `P` into an equivalent between-letter `TwoWayTrans` with
`4 * |Q| + 2` states using an explicit alphabet enumeration `alphaList` (`Appendix A, Lemma A.1`). -/
def zeroPTToTwoWay {Q α Γ : Type} [DecidableEq Q]
    (alphaList : List α) (P : PebTransducer Q α Γ 0) :
    TwoWayTrans (ZeroToTwoState Q) α Γ where
  pol
    | .init => .fwd
    | .accept => .fwd
    | .rightCopy _ => .fwd
    | .mid1 _ => .bwd
    | .left2 _ => .bwd
    | .plusCopy _ => .fwd
  start := .init
  accept := .accept
  trans :=
    let initEdges : List (TwoWayEdge (ZeroToTwoState Q) α Γ) :=
      { src := .init, sym := .leftEnd, out := [], dst := .rightCopy P.start } ::
      alphaList.map (fun a =>
        { src := .rightCopy P.start, sym := .sym a, out := [], dst := .rightCopy P.start })
    let pebEdges : List (TwoWayEdge (ZeroToTwoState Q) α Γ) :=
      P.trans.filterMap fun t =>
        if (t.src == P.start && t.sym.isSome) || !t.test.sat [] 0 then none
        else
          match t.sym with
          | some a =>
              let dst' : ZeroToTwoState Q :=
                match P.dir t.dst with
                | .right => .rightCopy t.dst
                | .stay => .mid1 t.dst
                | .left => .mid1 t.dst
              some { src := .rightCopy t.src, sym := .sym a, out := t.out, dst := dst' }
          | none =>
              let dst' : ZeroToTwoState Q :=
                if t.dst = P.accept then .accept
                else .mid1 t.dst
              some { src := .rightCopy t.src, sym := .rightEnd, out := t.out, dst := dst' }
    let gadgetEdges : List (TwoWayEdge (ZeroToTwoState Q) α Γ) :=
      ((usedPTStates P).filter (fun q => q != P.start && q != P.accept)).flatMap fun q =>
        match P.dir q with
        | .right =>
            { src := .mid1 q, sym := .leftEnd, out := [], dst := .rightCopy q } ::
            alphaList.map (fun b =>
              { src := .mid1 q, sym := .sym b, out := [], dst := .mid1 q })
        | .stay =>
            { src := .mid1 q, sym := .leftEnd, out := [], dst := .rightCopy q } ::
            alphaList.map (fun b =>
              { src := .mid1 q, sym := .sym b, out := [], dst := .rightCopy q })
        | .left =>
            [ { src := .mid1 q, sym := .leftEnd, out := [], dst := .plusCopy q },
              { src := .plusCopy q, sym := .rightEnd, out := [], dst := .left2 q },
              { src := .left2 q, sym := .leftEnd, out := [], dst := .rightCopy q } ] ++
            alphaList.flatMap (fun b =>
              [ { src := .mid1 q, sym := .sym b, out := [], dst := .left2 q },
                { src := .plusCopy q, sym := .sym b, out := [], dst := .plusCopy q },
                { src := .left2 q, sym := .sym b, out := [], dst := .rightCopy q } ])
    initEdges ++ pebEdges ++ gadgetEdges

private theorem mem_usedPTStates_src {Q α Γ : Type} [DecidableEq Q] {k : ℕ}
    {P : PebTransducer Q α Γ k} {t : PebTrans Q α Γ k} (ht : t ∈ P.trans) :
    t.src ∈ usedPTStates P := by
  simp only [usedPTStates, List.mem_dedup, List.mem_cons, List.mem_flatMap]
  right; right; exact ⟨t, ht, by simp⟩

private theorem mem_usedPTStates_dst {Q α Γ : Type} [DecidableEq Q] {k : ℕ}
    {P : PebTransducer Q α Γ k} {t : PebTrans Q α Γ k} (ht : t ∈ P.trans) :
    t.dst ∈ usedPTStates P := by
  simp only [usedPTStates, List.mem_dedup, List.mem_cons, List.mem_flatMap]
  right; right; exact ⟨t, ht, by simp⟩

private abbrev IsGadgetEdge {Q α Γ : Type} (P : PebTransducer Q α Γ 0)
    (alphaList : List α) (q : Q) (e : TwoWayEdge (ZeroToTwoState Q) α Γ) : Prop :=
  (P.dir q = .right ∧ (e = ⟨.mid1 q, .leftEnd, [], .rightCopy q⟩ ∨
    ∃ b ∈ alphaList, e = ⟨.mid1 q, .sym b, [], .mid1 q⟩)) ∨
  (P.dir q = .stay ∧ (e = ⟨.mid1 q, .leftEnd, [], .rightCopy q⟩ ∨
    ∃ b ∈ alphaList, e = ⟨.mid1 q, .sym b, [], .rightCopy q⟩)) ∨
  (P.dir q = .left ∧ (e = ⟨.mid1 q, .leftEnd, [], .plusCopy q⟩ ∨
    e = ⟨.plusCopy q, .rightEnd, [], .left2 q⟩ ∨
    e = ⟨.left2 q, .leftEnd, [], .rightCopy q⟩ ∨
    ∃ b ∈ alphaList, e = ⟨.mid1 q, .sym b, [], .left2 q⟩ ∨
      e = ⟨.plusCopy q, .sym b, [], .plusCopy q⟩ ∨
      e = ⟨.left2 q, .sym b, [], .rightCopy q⟩))

private theorem mem_zeroPTToTwoWay_trans {Q α Γ : Type} [DecidableEq Q]
    (alphaList : List α) (P : PebTransducer Q α Γ 0)
    (e : TwoWayEdge (ZeroToTwoState Q) α Γ)
    (he : e ∈ (zeroPTToTwoWay alphaList P).trans) :
    (e = ⟨.init, .leftEnd, [], .rightCopy P.start⟩) ∨
    (∃ a ∈ alphaList, e = ⟨.rightCopy P.start, .sym a, [], .rightCopy P.start⟩) ∨
    (∃ t ∈ P.trans, !(t.src == P.start && t.sym.isSome) = true ∧ t.test.sat [] 0 = true ∧
      ((∃ a, t.sym = some a ∧ e = ⟨.rightCopy t.src, .sym a, t.out,
        match P.dir t.dst with | .right => .rightCopy t.dst | _ => .mid1 t.dst⟩) ∨
       (t.sym = none ∧ e = ⟨.rightCopy t.src, .rightEnd, t.out,
        if t.dst = P.accept then .accept else .mid1 t.dst⟩))) ∨
    (∃ q ∈ usedPTStates P, q ≠ P.start ∧ q ≠ P.accept ∧ IsGadgetEdge P alphaList q e) := by
  simp only [zeroPTToTwoWay, List.mem_append, List.mem_cons, List.mem_map, List.mem_filterMap,
    List.mem_flatMap, List.mem_filter] at he
  rcases he with ((rfl | ⟨a, ha, rfl⟩) | ⟨t, ht, hfm⟩) | ⟨q, ⟨hq, hne⟩, hge⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
  · right; right; left
    by_cases hcond : (t.src == P.start && t.sym.isSome) || !t.test.sat [] 0
    · simp [hcond] at hfm
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hfm
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcond
      have hcond1 : !(t.src == P.start && t.sym.isSome) = true := by
        cases h : (t.src == P.start && t.sym.isSome) <;> simp_all
      have hcond2 : t.test.sat [] 0 = true := by
        cases h : t.test.sat [] 0 <;> simp_all
      refine ⟨t, ht, hcond1, hcond2, ?_⟩
      cases hts : t.sym with
      | some a =>
          simp only [hts] at hfm; cases hfm
          left; exact ⟨a, rfl, by cases P.dir t.dst <;> rfl⟩
      | none =>
          simp only [hts] at hfm; cases hfm
          right; exact ⟨rfl, rfl⟩
  · right; right; right
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
    refine ⟨q, hq, hne.1, hne.2, ?_⟩
    cases hdir : P.dir q <;> simp only [hdir, List.mem_cons, List.mem_map, List.mem_append,
      List.mem_flatMap] at hge
    · right; left; rcases hge with rfl | ⟨b, hb, rfl⟩
      · exact ⟨hdir, Or.inl rfl⟩
      · exact ⟨hdir, Or.inr ⟨b, hb, rfl⟩⟩
    · left; rcases hge with rfl | ⟨b, hb, rfl⟩
      · exact ⟨hdir, Or.inl rfl⟩
      · exact ⟨hdir, Or.inr ⟨b, hb, rfl⟩⟩
    · right; right
      rcases hge with (rfl | rfl | rfl | hnil) | ⟨b, hb, rfl | rfl | rfl | hnil⟩
      · exact ⟨hdir, Or.inl rfl⟩
      · exact ⟨hdir, Or.inr (Or.inl rfl)⟩
      · exact ⟨hdir, Or.inr (Or.inr (Or.inl rfl))⟩
      · cases hnil
      · exact ⟨hdir, Or.inr (Or.inr (Or.inr ⟨b, hb, Or.inl rfl⟩))⟩
      · exact ⟨hdir, Or.inr (Or.inr (Or.inr ⟨b, hb, Or.inr (Or.inl rfl)⟩))⟩
      · exact ⟨hdir, Or.inr (Or.inr (Or.inr ⟨b, hb, Or.inr (Or.inr rfl)⟩))⟩
      · cases hnil

private theorem zeroPTToTwoWay_gadget_src_ne {Q α Γ : Type}
    {P : PebTransducer Q α Γ 0} {alphaList : List α} {q : Q}
    {e : TwoWayEdge (ZeroToTwoState Q) α Γ} (hg : IsGadgetEdge P alphaList q e) :
    e.src ≠ .init ∧ ∀ q', e.src ≠ .rightCopy q' := by
  rcases hg with ⟨_, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, rfl | ⟨_, _, rfl⟩⟩ |
      ⟨_, rfl | rfl | rfl | ⟨_, _, rfl | rfl | rfl⟩⟩ <;>
    exact ⟨by simp, by intro _ h; cases h⟩

private theorem zeroPTToTwoWay_gadget_uniq {Q α Γ : Type}
    {P : PebTransducer Q α Γ 0} {alphaList : List α}
    {q₁ q₂ : Q} {e₁ e₂ : TwoWayEdge (ZeroToTwoState Q) α Γ}
    (hg₁ : IsGadgetEdge P alphaList q₁ e₁) (hg₂ : IsGadgetEdge P alphaList q₂ e₂)
    (hsrc : e₁.src = e₂.src) (hsym : e₁.sym = e₂.sym) :
    e₁ = e₂ := by
  rcases hg₁ with ⟨hd₁, rfl | ⟨b₁, _, rfl⟩⟩ | ⟨hd₁, rfl | ⟨b₁, _, rfl⟩⟩ |
      ⟨hd₁, rfl | rfl | rfl | ⟨b₁, _, rfl | rfl | rfl⟩⟩ <;>
    rcases hg₂ with ⟨hd₂, rfl | ⟨b₂, _, rfl⟩⟩ | ⟨hd₂, rfl | ⟨b₂, _, rfl⟩⟩ |
      ⟨hd₂, rfl | rfl | rfl | ⟨b₂, _, rfl | rfl | rfl⟩⟩ <;>
    (dsimp only at hsrc hsym;
     first | (cases hsrc; done) | (cases hsym; done) |
       (injection hsrc with hq; subst hq; try (injection hsym with hb; subst hb);
        first | rfl | exact HeadDir.noConfusion (hd₁.symm.trans hd₂)))

/-- `zeroPTToTwoWay` preserves determinism (`Appendix A, Lemma A.1`). -/
theorem zeroPTToTwoWay_isDet {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    (alphaList : List α) {P : PebTransducer Q α Γ 0}
    (hCan : P.IsCanonicalEndpoints) (hDet : P.IsDet) :
    (zeroPTToTwoWay alphaList P).IsDet := by
  intro e₁ he₁ e₂ he₂ hsrc hsym
  have _ := hCan
  rcases mem_zeroPTToTwoWay_trans alphaList P e₁ he₁ with
    rfl | ⟨a₁, _, rfl⟩ | ⟨t₁, ht₁, hf₁, hs₁, hbody₁⟩ | ⟨q₁, _, _, _, hg₁⟩ <;>
  rcases mem_zeroPTToTwoWay_trans alphaList P e₂ he₂ with
    rfl | ⟨a₂, _, rfl⟩ | ⟨t₂, ht₂, hf₂, hs₂, hbody₂⟩ | ⟨q₂, _, _, _, hg₂⟩
  · rfl
  · simp at hsrc
  · rcases hbody₂ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hsrc
  · exact ((zeroPTToTwoWay_gadget_src_ne hg₂).1 hsrc.symm).elim
  · simp at hsrc
  · simp at hsym; subst hsym; rfl
  · rcases hbody₂ with ⟨a, hts₂, rfl⟩ | ⟨hts₂, rfl⟩
    · simp only [ZeroToTwoState.rightCopy.injEq, TapeSym.sym.injEq] at hsrc hsym
      simp [← hsrc, hts₂] at hf₂
    · simp at hsym
  · exact ((zeroPTToTwoWay_gadget_src_ne hg₂).2 _ hsrc.symm).elim
  · rcases hbody₁ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hsrc
  · rcases hbody₁ with ⟨a, hts₁, rfl⟩ | ⟨hts₁, rfl⟩
    · simp only [ZeroToTwoState.rightCopy.injEq, TapeSym.sym.injEq] at hsrc hsym
      simp [hsrc, hts₁] at hf₁
    · simp at hsym
  · have hteq : t₁ = t₂ := by
      rcases hbody₁ with ⟨a₁, ha₁, rfl⟩ | ⟨ha₁, rfl⟩ <;>
        rcases hbody₂ with ⟨a₂, ha₂, rfl⟩ | ⟨ha₂, rfl⟩
      · simp only [ZeroToTwoState.rightCopy.injEq, TapeSym.sym.injEq] at hsrc hsym
        subst hsym
        refine hDet t₁ ht₁ t₂ ht₂ hsrc (ha₁.trans ha₂.symm) ⟨[], 0, ?_, ?_⟩
        · simp [PebTransducer.enabledAt, PebOp.eq_nop_zero, hs₁, PebOp.enabled]
        · simp [PebTransducer.enabledAt, PebOp.eq_nop_zero, hs₂, PebOp.enabled]
      · simp at hsym
      · simp at hsym
      · simp only [ZeroToTwoState.rightCopy.injEq] at hsrc
        refine hDet t₁ ht₁ t₂ ht₂ hsrc (ha₁.trans ha₂.symm) ⟨[], 0, ?_, ?_⟩
        · simp [PebTransducer.enabledAt, PebOp.eq_nop_zero, hs₁, PebOp.enabled]
        · simp [PebTransducer.enabledAt, PebOp.eq_nop_zero, hs₂, PebOp.enabled]
    subst hteq
    rcases hbody₁ with ⟨a₁, ha₁, rfl⟩ | ⟨ha₁, rfl⟩ <;>
      rcases hbody₂ with ⟨a₂, ha₂, rfl⟩ | ⟨ha₂, rfl⟩ <;> simp_all
  · exfalso; rcases hbody₁ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
      exact (zeroPTToTwoWay_gadget_src_ne hg₂).2 _ hsrc.symm
  · exact ((zeroPTToTwoWay_gadget_src_ne hg₁).1 hsrc).elim
  · exact ((zeroPTToTwoWay_gadget_src_ne hg₁).2 _ hsrc).elim
  · exfalso; rcases hbody₂ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
      exact (zeroPTToTwoWay_gadget_src_ne hg₁).2 _ hsrc
  · exact zeroPTToTwoWay_gadget_uniq hg₁ hg₂ hsrc hsym

private theorem zeroPTToTwoWay_gadget_rev_aux {Q α Γ : Type} [DecidableEq Q]
    {P : PebTransducer Q α Γ 0} {alphaList : List α} {q : Q} (hns : q ≠ P.start)
    {e : TwoWayEdge (ZeroToTwoState Q) α Γ} (hg : IsGadgetEdge P alphaList q e) :
    e.dst ≠ .rightCopy P.start ∧
    ∀ {t : PebTrans Q α Γ 0},
      ((∃ a, t.sym = some a ∧ e.sym = .sym a ∧
          e.dst = match P.dir t.dst with | .right => .rightCopy t.dst | _ => .mid1 t.dst) ∨
       (t.sym = none ∧ e.sym = .rightEnd ∧
          e.dst = if t.dst = P.accept then ZeroToTwoState.accept else .mid1 t.dst)) → False := by
  refine ⟨?_, ?_⟩
  · rcases hg with ⟨_, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, rfl | ⟨_, _, rfl⟩⟩ |
        ⟨_, rfl | rfl | rfl | ⟨_, _, rfl | rfl | rfl⟩⟩ <;>
      (intro h; cases h <;> exact hns rfl)
  · intro t hmatch
    rcases hmatch with ⟨a, _, hsym, hdst⟩ | ⟨_, hsym, hdst⟩
    · cases hd : P.dir t.dst <;>
        (rcases hg with ⟨hd', rfl | ⟨b, _, rfl⟩⟩ | ⟨hd', rfl | ⟨b, _, rfl⟩⟩ |
            ⟨hd', rfl | rfl | rfl | ⟨b, _, rfl | rfl | rfl⟩⟩ <;>
          simp only [hd] at hdst hsym <;>
          first | (cases hdst; done) | (cases hsym; done) |
            (injection hdst with hq; subst hq; exact HeadDir.noConfusion (hd.symm.trans hd')))
    · split_ifs at hdst
      · rcases hg with ⟨_, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, rfl | ⟨_, _, rfl⟩⟩ |
            ⟨_, rfl | rfl | rfl | ⟨_, _, rfl | rfl | rfl⟩⟩ <;> cases hdst
      · rcases hg with ⟨_, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, rfl | ⟨_, _, rfl⟩⟩ |
            ⟨_, rfl | rfl | rfl | ⟨_, _, rfl | rfl | rfl⟩⟩ <;>
          first | (cases hdst; done) | cases hsym

private theorem zeroPTToTwoWay_gadget_revUniq {Q α Γ : Type}
    {P : PebTransducer Q α Γ 0} {alphaList : List α}
    {q₁ q₂ : Q} {e₁ e₂ : TwoWayEdge (ZeroToTwoState Q) α Γ}
    (hg₁ : IsGadgetEdge P alphaList q₁ e₁) (hg₂ : IsGadgetEdge P alphaList q₂ e₂)
    (hdst : e₁.dst = e₂.dst) (hsym : e₁.sym = e₂.sym) :
    e₁ = e₂ := by
  rcases hg₁ with ⟨hd₁, rfl | ⟨b₁, _, rfl⟩⟩ | ⟨hd₁, rfl | ⟨b₁, _, rfl⟩⟩ |
      ⟨hd₁, rfl | rfl | rfl | ⟨b₁, _, rfl | rfl | rfl⟩⟩ <;>
    rcases hg₂ with ⟨hd₂, rfl | ⟨b₂, _, rfl⟩⟩ | ⟨hd₂, rfl | ⟨b₂, _, rfl⟩⟩ |
      ⟨hd₂, rfl | rfl | rfl | ⟨b₂, _, rfl | rfl | rfl⟩⟩ <;>
    (dsimp only at hdst hsym;
     first | (cases hdst; done) | (cases hsym; done) |
       (injection hdst with hq; subst hq; try (injection hsym with hb; subst hb);
        first | rfl | exact HeadDir.noConfusion (hd₁.symm.trans hd₂)))

/-- `zeroPTToTwoWay` preserves reverse-determinism (`Appendix A, Lemma A.1`). -/
theorem zeroPTToTwoWay_isRevDet {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    (alphaList : List α) {P : PebTransducer Q α Γ 0}
    (hCan : P.IsCanonicalEndpoints) (hRev : P.IsRevDet) :
    (zeroPTToTwoWay alphaList P).IsRevDet := by
  intro e₁ he₁ e₂ he₂ hdst hsym
  have hpeb_eq : ∀ t₁ t₂ : PebTrans Q α Γ 0,
      t₁ ∈ P.trans → t₂ ∈ P.trans → t₁.test.sat [] 0 = true → t₂.test.sat [] 0 = true →
      (∀ a, t₁.sym = some a → t₂.sym = some a →
        (match P.dir t₁.dst with | .right => ZeroToTwoState.rightCopy t₁.dst | _ => .mid1 t₁.dst) =
        (match P.dir t₂.dst with | .right => ZeroToTwoState.rightCopy t₂.dst | _ => .mid1 t₂.dst) →
        t₁ = t₂) ∧
      (t₁.sym = none → t₂.sym = none →
        (if t₁.dst = P.accept then ZeroToTwoState.accept else .mid1 t₁.dst) =
        (if t₂.dst = P.accept then ZeroToTwoState.accept else .mid1 t₂.dst) →
        t₁ = t₂) := by
    intro t₁ t₂ ht₁ ht₂ hs₁ hs₂
    have hrun_rev : ∀ hdst_q, t₁.sym = t₂.sym → t₁ = t₂ := fun hdst_q hsym_t =>
      hRev t₁ ht₁ t₂ ht₂ hdst_q hsym_t ⟨[], 0,
        by simp [PebTransducer.revEnabledAt, PebOp.eq_nop_zero, PebOp.rev, PebOp.enabled,
          PebOp.apply, hs₁],
        by simp [PebTransducer.revEnabledAt, PebOp.eq_nop_zero, PebOp.rev, PebOp.enabled,
          PebOp.apply, hs₂]⟩
    refine ⟨?_, ?_⟩
    · intro a ha₁ ha₂ hd_eq
      refine hrun_rev ?_ (ha₁.trans ha₂.symm)
      cases h1 : P.dir t₁.dst <;> cases h2 : P.dir t₂.dst <;>
        simp [h1, h2] at hd_eq <;> exact hd_eq
    · intro ha₁ ha₂ hd_eq
      exact hrun_rev (by split_ifs at hd_eq with h1 h2 <;> simp_all) (ha₁.trans ha₂.symm)
  have hpeb_init : ∀ {e : TwoWayEdge (ZeroToTwoState Q) α Γ} {t : PebTrans Q α Γ 0},
      t ∈ P.trans →
      ((∃ a, t.sym = some a ∧ e = ⟨.rightCopy t.src, .sym a, t.out,
          match P.dir t.dst with | .right => .rightCopy t.dst | _ => .mid1 t.dst⟩) ∨
       (t.sym = none ∧ e = ⟨.rightCopy t.src, .rightEnd, t.out,
          if t.dst = P.accept then .accept else .mid1 t.dst⟩)) →
      e.dst = .rightCopy P.start → False := by
    rintro e t ht (⟨a, _, rfl⟩ | ⟨_, rfl⟩) hd
    · cases hdt : P.dir t.dst <;> simp [hdt] at hd
      exact (hCan.2.2.2 t ht).1 hd
    · simp only at hd; split_ifs at hd
  rcases mem_zeroPTToTwoWay_trans alphaList P e₁ he₁ with
    rfl | ⟨a₁, _, rfl⟩ | ⟨t₁, ht₁, _, hs₁, hb₁⟩ | ⟨q₁, _, hqs₁, _, hg₁⟩ <;>
  rcases mem_zeroPTToTwoWay_trans alphaList P e₂ he₂ with
    rfl | ⟨a₂, _, rfl⟩ | ⟨t₂, ht₂, _, hs₂, hb₂⟩ | ⟨q₂, _, hqs₂, _, hg₂⟩
  · rfl
  · simp at hsym
  · exfalso; rcases hb₂ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hsym
  · exact ((zeroPTToTwoWay_gadget_rev_aux hqs₂ hg₂).1 hdst.symm).elim
  · simp at hsym
  · simp at hsym; subst hsym; rfl
  · exact (hpeb_init ht₂ hb₂ hdst.symm).elim
  · exact ((zeroPTToTwoWay_gadget_rev_aux hqs₂ hg₂).1 hdst.symm).elim
  · exfalso; rcases hb₁ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hsym
  · exact (hpeb_init ht₁ hb₁ hdst).elim
  · rcases hb₁ with ⟨a₁, ha₁, rfl⟩ | ⟨ha₁, rfl⟩ <;> rcases hb₂ with ⟨a₂, ha₂, rfl⟩ | ⟨ha₂, rfl⟩
    · simp only [TapeSym.sym.injEq] at hsym; subst hsym
      have heq := (hpeb_eq t₁ t₂ ht₁ ht₂ hs₁ hs₂).1 a₁ ha₁ ha₂ hdst
      subst heq; simp_all
    · simp at hsym
    · simp at hsym
    · have heq := (hpeb_eq t₁ t₂ ht₁ ht₂ hs₁ hs₂).2 ha₁ ha₂ hdst
      subst heq; simp_all
  · exfalso
    rcases hb₁ with ⟨a, hts, rfl⟩ | ⟨hts, rfl⟩
    · exact (zeroPTToTwoWay_gadget_rev_aux hqs₂ hg₂).2 (Or.inl ⟨a, hts, hsym.symm, hdst.symm⟩)
    · exact (zeroPTToTwoWay_gadget_rev_aux hqs₂ hg₂).2 (Or.inr ⟨hts, hsym.symm, hdst.symm⟩)
  · exact ((zeroPTToTwoWay_gadget_rev_aux hqs₁ hg₁).1 hdst).elim
  · exact ((zeroPTToTwoWay_gadget_rev_aux hqs₁ hg₁).1 hdst).elim
  · exfalso
    rcases hb₂ with ⟨a, hts, rfl⟩ | ⟨hts, rfl⟩
    · exact (zeroPTToTwoWay_gadget_rev_aux hqs₁ hg₁).2 (Or.inl ⟨a, hts, hsym, hdst⟩)
    · exact (zeroPTToTwoWay_gadget_rev_aux hqs₁ hg₁).2 (Or.inr ⟨hts, hsym, hdst⟩)
  · exact zeroPTToTwoWay_gadget_revUniq hg₁ hg₂ hdst hsym

/-- `zeroPTToTwoWay` preserves reversibility (`Appendix A, Lemma A.1`). -/
theorem zeroPTToTwoWay_isReversible {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    (alphaList : List α) {P : PebTransducer Q α Γ 0}
    (hCan : P.IsCanonicalEndpoints) (hRev : P.IsReversible) :
    (zeroPTToTwoWay alphaList P).IsReversible :=
  ⟨zeroPTToTwoWay_isDet alphaList hCan hRev.1, zeroPTToTwoWay_isRevDet alphaList hCan hRev.2⟩

private inductive RunLen {Q α Γ : Type} (T : TwoWayTrans Q α Γ) (u : List α) :
    ℕ → Q × ℕ → Q × ℕ → List Γ → Prop where
  | zero (c : Q × ℕ) : RunLen T u 0 c c []
  | step {n : ℕ} {c₁ c₂ c₃ : Q × ℕ} {e : TwoWayEdge Q α Γ} {v : List Γ}
      (hs : T.Step u c₁ e c₂) (hr : RunLen T u n c₂ c₃ v) :
      RunLen T u (n + 1) c₁ c₃ (e.out ++ v)

private theorem RunLen.toRun {Q α Γ : Type} {T : TwoWayTrans Q α Γ} {u : List α}
    {n : ℕ} {c₁ c₂ : Q × ℕ} {v : List Γ} (h : RunLen T u n c₁ c₂ v) :
    T.Run u c₁ c₂ v := by
  induction h with
  | zero _ => exact Run.nil _
  | step hs _ ih => exact Run.step hs ih

private theorem run_iff_exists_runLen {Q α Γ : Type} (T : TwoWayTrans Q α Γ) (u : List α)
    (c₁ c₂ : Q × ℕ) (v : List Γ) :
    T.Run u c₁ c₂ v ↔ ∃ n, RunLen T u n c₁ c₂ v := by
  constructor
  · intro hr
    induction hr with
    | nil _ => exact ⟨0, RunLen.zero _⟩
    | step hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, RunLen.step hs hn⟩
  · rintro ⟨_, hn⟩; exact hn.toRun

private inductive DetRun {Q α Γ : Type} (T : TwoWayTrans Q α Γ) (u : List α)
    (P : Q × ℕ → Prop) : ℕ → Q × ℕ → Q × ℕ → List Γ → Prop where
  | zero (c : Q × ℕ) : DetRun T u P 0 c c []
  | step {n : ℕ} {c₁ c₂ c₃ : Q × ℕ} {e : TwoWayEdge Q α Γ} {v : List Γ}
      (hp : P c₁) (hs : T.Step u c₁ e c₂) (hr : DetRun T u P n c₂ c₃ v) :
      DetRun T u P (n + 1) c₁ c₃ (e.out ++ v)

private theorem DetRun.toRun {Q α Γ : Type} {T : TwoWayTrans Q α Γ} {u : List α}
    {P : Q × ℕ → Prop} {n : ℕ} {c₁ c₂ : Q × ℕ} {v : List Γ} (h : DetRun T u P n c₁ c₂ v) :
    T.Run u c₁ c₂ v := by
  induction h with
  | zero _ => exact Run.nil _
  | step _ hs _ ih => exact Run.step hs ih

private theorem DetRun.append {Q α Γ : Type} {T : TwoWayTrans Q α Γ} {u : List α}
    {P : Q × ℕ → Prop} {m n : ℕ} {c₁ c₂ c₃ : Q × ℕ} {v₁ v₂ : List Γ}
    (h₁ : DetRun T u P m c₁ c₂ v₁) (h₂ : DetRun T u P n c₂ c₃ v₂) :
    DetRun T u P (m + n) c₁ c₃ (v₁ ++ v₂) := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hp hs _ ih => simpa [Nat.succ_add, List.append_assoc] using DetRun.step hp hs (ih h₂)

private theorem DetRun.prefix_of_runLen {Q α Γ : Type} {T : TwoWayTrans Q α Γ} {u : List α}
    {P : Q × ℕ → Prop}
    (huniq : ∀ c e₁ c₁ e₂ c₂, P c → T.Step u c e₁ c₁ → T.Step u c e₂ c₂ → e₁ = e₂ ∧ c₁ = c₂)
    {c_end : Q × ℕ} (hno : ∀ e c', ¬T.Step u c_end e c')
    {m n : ℕ} {c₁ c₂ : Q × ℕ} {v₁ v₂ : List Γ}
    (hd : DetRun T u P m c₁ c₂ v₁) (hr : RunLen T u n c₁ c_end v₂) :
    ∃ r, m + r = n ∧ ∃ v', v₂ = v₁ ++ v' ∧ RunLen T u r c₂ c_end v' := by
  induction hd generalizing n v₂ with
  | zero _ => exact ⟨n, Nat.zero_add n, v₂, rfl, hr⟩
  | step hp hs _ ih =>
      cases hr with
      | zero => exact (hno _ _ hs).elim
      | step hs' htail =>
          obtain ⟨he, hc⟩ := huniq _ _ _ _ _ hp hs hs'
          rw [← hc] at htail
          obtain ⟨r, hmr, v', hv', htr⟩ := ih htail
          exact ⟨r, by omega, v', by simp [he, hv', List.append_assoc], htr⟩

private def rightPos {α : Type} (u : List α) (h : Fin (u.length + 1)) : ℕ :=
  if h.val = 0 then u.length + 1 else h.val

private theorem rightPos_ge {α : Type} (u : List α) (h : Fin (u.length + 1)) :
    1 ≤ rightPos u h := by
  unfold rightPos; split_ifs <;> omega

private theorem rightPos_le {α : Type} (u : List α) (h : Fin (u.length + 1)) :
    rightPos u h ≤ u.length + 1 := by
  unfold rightPos; split_ifs <;> omega

private theorem readBetween_fwd_rightPos {α : Type} (u : List α) (h : Fin (u.length + 1)) :
    readBetween u .fwd (rightPos u h) =
      some (match readCirc u h with | none => .rightEnd | some a => .sym a) := by
  rw [readBetween_fwd_eq u (rightPos_ge u h) (rightPos_le u h)]
  rcases h with ⟨v, hv⟩
  cases v with
  | zero =>
      have hn : readCirc u (0 : Fin (u.length + 1)) = none :=
        (readCirc_eq_none_iff u 0).mpr rfl
      simp [rightPos, hn]
  | succ i =>
      have hi : i < u.length := by omega
      have hi_ne : i ≠ u.length := by omega
      simp [rightPos, readCirc_succ u i hi, hi_ne]

private theorem rightPos_moveHead_right {α : Type} (u : List α) (h : Fin (u.length + 1)) :
    rightPos u (moveHead .right h) = if h.val = 0 then 1 else h.val + 1 := by
  rcases h with ⟨v, hv⟩
  cases v with
  | zero =>
      by_cases h0 : 1 < u.length + 1
      · simp [rightPos, moveHead, h0]
      · have hu : u.length = 0 := by omega
        simp [rightPos, moveHead, hu]
  | succ i =>
      by_cases hlt : i + 2 < u.length + 1
      · simp [rightPos, moveHead, hlt]
      · have heq : i + 1 = u.length := by omega
        simp [rightPos, moveHead, heq]

private theorem rightPos_moveHead_left {α : Type} (u : List α) (h : Fin (u.length + 1)) :
    rightPos u (moveHead .left h) =
      if h.val = 0 then (if u.length = 0 then 1 else u.length)
      else if h.val = 1 then u.length + 1
      else h.val - 1 := by
  rcases h with ⟨v, hv⟩
  cases v with
  | zero =>
      simp only [moveHead, ↓reduceDIte, rightPos]
      by_cases hu : u.length = 0 <;> simp [hu]
  | succ i =>
      cases i <;> simp [moveHead, rightPos]

private def IsAuxAt {Q α Γ : Type} (P : PebTransducer Q α Γ 0) (u : List α) :
    ZeroToTwoState Q × ℕ → Prop
  | (.rightCopy q, pos) => q = P.start ∧ 1 ≤ pos ∧ pos ≤ u.length
  | _ => True

private theorem zeroPTToTwoWay_dead_state {Q α Γ : Type} [DecidableEq Q]
    (alphaList : List α) (P : PebTransducer Q α Γ 0) {e : TwoWayEdge (ZeroToTwoState Q) α Γ}
    (he : e ∈ (zeroPTToTwoWay alphaList P).trans) :
    e.src ≠ .accept ∧ e.src ≠ .mid1 P.accept := by
  rcases mem_zeroPTToTwoWay_trans alphaList P e he with
    rfl | ⟨a, _, rfl⟩ | ⟨t, _, _, _, ⟨a, _, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨q', _, _, hqa, hg⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · rcases hg with ⟨_, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, rfl | ⟨_, _, rfl⟩⟩ |
        ⟨_, rfl | rfl | rfl | ⟨_, _, rfl | rfl | rfl⟩⟩ <;>
      exact ⟨by simp, by intro h; cases h <;> exact hqa rfl⟩

private theorem zeroPTToTwoWay_aux_uniq {Q α Γ : Type} [DecidableEq Q]
    (alphaList : List α) (P : PebTransducer Q α Γ 0) {u : List α}
    (c : ZeroToTwoState Q × ℕ) (e₁ : TwoWayEdge (ZeroToTwoState Q) α Γ)
    (c₁ : ZeroToTwoState Q × ℕ) (e₂ : TwoWayEdge (ZeroToTwoState Q) α Γ)
    (c₂ : ZeroToTwoState Q × ℕ) (haux : IsAuxAt P u c)
    (h1 : (zeroPTToTwoWay alphaList P).Step u c e₁ c₁)
    (h2 : (zeroPTToTwoWay alphaList P).Step u c e₂ c₂) :
    e₁ = e₂ ∧ c₁ = c₂ := by
  rcases c with ⟨cs, pos⟩
  rcases h1 with ⟨he₁, hsrc₁, hread₁, _, rfl⟩
  rcases h2 with ⟨he₂, hsrc₂, hread₂, _, rfl⟩
  dsimp only at hsrc₁ hsrc₂
  have hse : e₁.src = e₂.src := hsrc₁.symm.trans hsrc₂
  have hrc : ∀ q, cs = .rightCopy q → q = P.start ∧ 1 ≤ pos ∧ pos ≤ u.length := by
    intro q hq; simpa [hq, IsAuxAt] using haux
  have hsym_eq : e₁.sym = e₂.sym := by
    rw [← hsrc₁] at hread₁; rw [← hsrc₂] at hread₂
    exact Option.some.inj (hread₁.symm.trans hread₂)
  have no_peb : ∀ e ∈ (zeroPTToTwoWay alphaList P).trans,
      cs = e.src → readBetween u ((zeroPTToTwoWay alphaList P).pol e.src) pos = some e.sym →
      (∃ t ∈ P.trans, !(t.src == P.start && t.sym.isSome) = true ∧ t.test.sat [] 0 = true ∧
        ((∃ a, t.sym = some a ∧ e = ⟨.rightCopy t.src, .sym a, t.out,
          match P.dir t.dst with | .right => .rightCopy t.dst | _ => .mid1 t.dst⟩) ∨
         (t.sym = none ∧ e = ⟨.rightCopy t.src, .rightEnd, t.out,
          if t.dst = P.accept then .accept else .mid1 t.dst⟩))) → False := by
    intro e _ hsrc hread ⟨t, _, hf, _, body⟩
    rcases body with ⟨a, hts, rfl⟩ | ⟨hts, rfl⟩
    · have ⟨hqs, _, _⟩ := hrc t.src hsrc
      have : (t.src == P.start && t.sym.isSome) = true := by simp [hqs, hts]
      simp [this] at hf
    · have ⟨_, hp1, hpl⟩ := hrc t.src hsrc
      simp only [zeroPTToTwoWay] at hread
      rw [readBetween_fwd_eq u hp1 (by omega)] at hread
      have hne : pos ≠ u.length + 1 := by omega
      simp [hne] at hread
  have heq : e₁ = e₂ := by
    rcases mem_zeroPTToTwoWay_trans alphaList P e₁ he₁ with
      rfl | ⟨a₁, _, rfl⟩ | hp₁ | ⟨q₁, _, _, _, hg₁⟩
    · rcases mem_zeroPTToTwoWay_trans alphaList P e₂ he₂ with
        rfl | ⟨a₂, _, rfl⟩ | hp₂ | ⟨q₂, _, _, _, hg₂⟩
      · rfl
      · cases hse
      · exact (no_peb e₂ he₂ hsrc₂ hread₂ hp₂).elim
      · exact ((zeroPTToTwoWay_gadget_src_ne hg₂).1 hse.symm).elim
    · rcases mem_zeroPTToTwoWay_trans alphaList P e₂ he₂ with
        rfl | ⟨a₂, _, rfl⟩ | hp₂ | ⟨q₂, _, _, _, hg₂⟩
      · cases hse
      · cases hsym_eq; rfl
      · exact (no_peb e₂ he₂ hsrc₂ hread₂ hp₂).elim
      · exact ((zeroPTToTwoWay_gadget_src_ne hg₂).2 _ hse.symm).elim
    · exact (no_peb e₁ he₁ hsrc₁ hread₁ hp₁).elim
    · rcases mem_zeroPTToTwoWay_trans alphaList P e₂ he₂ with
        rfl | ⟨a₂, _, rfl⟩ | hp₂ | ⟨q₂, _, _, _, hg₂⟩
      · exact ((zeroPTToTwoWay_gadget_src_ne hg₁).1 hse).elim
      · exact ((zeroPTToTwoWay_gadget_src_ne hg₁).2 _ hse).elim
      · exact (no_peb e₂ he₂ hsrc₂ hread₂ hp₂).elim
      · exact zeroPTToTwoWay_gadget_uniq hg₁ hg₂ hse hsym_eq
  cases heq; exact ⟨rfl, rfl⟩

private theorem zeroPTToTwoWay_init_det {Q α Γ : Type} [DecidableEq Q]
    (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList) (P : PebTransducer Q α Γ 0)
    (u : List α) :
    DetRun (zeroPTToTwoWay alphaList P) u (IsAuxAt P u) (1 + u.length)
      (.init, 0) (.rightCopy P.start, u.length + 1) [] := by
  have hsweep : ∀ k ≤ u.length,
      DetRun (zeroPTToTwoWay alphaList P) u (IsAuxAt P u) k
        (.rightCopy P.start, u.length + 1 - k) (.rightCopy P.start, u.length + 1) [] := by
    intro k
    induction k with
    | zero => intro _; simp; exact DetRun.zero _
    | succ k ih =>
        intro hk
        have he : TwoWayEdge.mk (.rightCopy P.start) (.sym (u[u.length - (k + 1)]'(by omega))) []
            (.rightCopy P.start) ∈ (zeroPTToTwoWay alphaList P).trans := by
          simp only [zeroPTToTwoWay, List.mem_append, List.mem_cons, List.mem_map]
          left; left; right; exact ⟨_, hAlpha _, rfl⟩
        have hread : readBetween u ((zeroPTToTwoWay alphaList P).pol (.rightCopy P.start))
            (u.length + 1 - (k + 1)) = some (.sym (u[u.length - (k + 1)]'(by omega))) := by
          simp only [zeroPTToTwoWay]
          rw [readBetween_fwd_eq u (by omega) (by omega)]
          have hne : u.length + 1 - (k + 1) ≠ u.length + 1 := by omega
          simp only [hne, ↓reduceDIte]; congr 3; omega
        have hstep : (zeroPTToTwoWay alphaList P).Step u
            (.rightCopy P.start, u.length + 1 - (k + 1))
            ⟨.rightCopy P.start, .sym (u[u.length - (k + 1)]'(by omega)), [], .rightCopy P.start⟩
            (.rightCopy P.start, u.length + 1 - k) :=
          ⟨he, rfl, hread, by intro hb; simp [zeroPTToTwoWay] at hb,
            by simp only [zeroPTToTwoWay, stepBetween]; exact Prod.ext rfl (by omega)⟩
        simpa using DetRun.step (by simp [IsAuxAt]; omega) hstep (ih (by omega))
  have he_i : TwoWayEdge.mk .init .leftEnd [] (.rightCopy P.start) ∈
      (zeroPTToTwoWay alphaList P).trans := by simp [zeroPTToTwoWay]
  have hs_i : (zeroPTToTwoWay alphaList P).Step u (.init, 0)
      ⟨.init, .leftEnd, [], .rightCopy P.start⟩ (.rightCopy P.start, 1) :=
    ⟨he_i, rfl, by simp [zeroPTToTwoWay, readBetween_fwd_zero],
      by intro hb; simp [zeroPTToTwoWay] at hb, by simp [zeroPTToTwoWay, stepBetween]⟩
  simpa [Nat.add_comm] using DetRun.step (by simp [IsAuxAt]) hs_i
    (by simpa [Nat.add_sub_cancel] using hsweep u.length (le_refl _))

private theorem zeroPTToTwoWay_mid1_det {Q α Γ : Type} [DecidableEq Q]
    (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList) (P : PebTransducer Q α Γ 0)
    {q : Q} (hq : q ∈ usedPTStates P) (hns : q ≠ P.start) (hna : q ≠ P.accept)
    (u : List α) (h : Fin (u.length + 1)) (hdirR : P.dir q = .right → h.val = 0) :
    ∃ m, 0 < m ∧ DetRun (zeroPTToTwoWay alphaList P) u (IsAuxAt P u) m
      (.mid1 q, rightPos u h) (.rightCopy q, rightPos u (moveHead (P.dir q) h)) [] := by
  have hg : ∀ {e}, IsGadgetEdge P alphaList q e → e ∈ (zeroPTToTwoWay alphaList P).trans := by
    intro e hc
    simp only [zeroPTToTwoWay, List.mem_append, List.mem_flatMap, List.mem_filter]
    right; refine ⟨q, ⟨hq, by simp [hns, hna]⟩, ?_⟩
    rcases hc with ⟨hd, rfl | ⟨b, hb, rfl⟩⟩ | ⟨hd, rfl | ⟨b, hb, rfl⟩⟩ |
      ⟨hd, rfl | rfl | rfl | ⟨b, hb, rfl | rfl | rfl⟩⟩ <;> simp [*]
  have hge := rightPos_ge u h
  have hle := rightPos_le u h
  cases hdir : P.dir q with
  | right =>
      have hsweep : ∀ k ≤ u.length,
          DetRun (zeroPTToTwoWay alphaList P) u (IsAuxAt P u) (k + 1)
            (.mid1 q, k + 1) (.rightCopy q, 1) [] := by
        intro k
        induction k with
        | zero =>
            intro _
            have hs : (zeroPTToTwoWay alphaList P).Step u (.mid1 q, 1)
                ⟨.mid1 q, .leftEnd, [], .rightCopy q⟩ (.rightCopy q, 1) :=
              ⟨hg (Or.inl ⟨hdir, Or.inl rfl⟩), rfl,
                by simp [zeroPTToTwoWay, readBetween_bwd_eq u (pos := 1) (by omega) (by omega)],
                by omega, by simp [zeroPTToTwoWay, stepBetween]⟩
            exact DetRun.step trivial hs (DetRun.zero _)
        | succ k ih =>
            intro hk
            have hread : readBetween u ((zeroPTToTwoWay alphaList P).pol (.mid1 q)) (k + 2) =
                some (.sym (u[k]'(by omega))) := by
              simp only [zeroPTToTwoWay]
              rw [readBetween_bwd_eq u (by omega) (by omega)]
              have hne : k + 2 ≠ 1 := by omega
              simp [hne]
            have hs : (zeroPTToTwoWay alphaList P).Step u (.mid1 q, k + 2)
                ⟨.mid1 q, .sym (u[k]'(by omega)), [], .mid1 q⟩ (.mid1 q, k + 1) :=
              ⟨hg (Or.inl ⟨hdir, Or.inr ⟨_, hAlpha _, rfl⟩⟩), rfl, hread,
                by omega, by simp [zeroPTToTwoWay, stepBetween]⟩
            simpa using DetRun.step trivial hs (ih (by omega))
      have h0 := hdirR hdir
      have hr1 : rightPos u h = u.length + 1 := by simp [rightPos, h0]
      have hr2 : rightPos u (moveHead .right h) = 1 := by rw [rightPos_moveHead_right]; simp [h0]
      rw [hr1, hr2]
      exact ⟨u.length + 1, by omega, hsweep u.length (le_refl _)⟩
  | stay =>
      let symS : TapeSym α :=
        if h1 : rightPos u h = 1 then .leftEnd else .sym (u[rightPos u h - 2]'(by omega))
      have he_s : TwoWayEdge.mk (.mid1 q) symS [] (.rightCopy q) ∈
          (zeroPTToTwoWay alphaList P).trans := by
        apply hg; right; left; refine ⟨hdir, ?_⟩
        by_cases h1 : rightPos u h = 1
        · left; simp [symS, h1]
        · right; refine ⟨u[rightPos u h - 2]'(by omega), hAlpha _, by simp [symS, h1]⟩
      have hread : readBetween u ((zeroPTToTwoWay alphaList P).pol (.mid1 q)) (rightPos u h) =
          some symS := by simp only [zeroPTToTwoWay]; rw [readBetween_bwd_eq u hge hle]
      have hs : (zeroPTToTwoWay alphaList P).Step u (.mid1 q, rightPos u h)
          ⟨.mid1 q, symS, [], .rightCopy q⟩ (.rightCopy q, rightPos u (moveHead .stay h)) :=
        ⟨he_s, rfl, hread, by omega, by simp [zeroPTToTwoWay, stepBetween, moveHead]⟩
      exact ⟨1, Nat.zero_lt_one, DetRun.step trivial hs (DetRun.zero _)⟩
  | left =>
      have hl2 : ∀ pos (hp1 : 1 ≤ pos) (hp2 : pos ≤ u.length + 1),
          DetRun (zeroPTToTwoWay alphaList P) u (IsAuxAt P u) 1
            (.left2 q, pos) (.rightCopy q, pos) [] := by
        intro pos hp1 hp2
        let symL : TapeSym α := if h1 : pos = 1 then .leftEnd else .sym (u[pos - 2]'(by omega))
        have he_l : TwoWayEdge.mk (.left2 q) symL [] (.rightCopy q) ∈
            (zeroPTToTwoWay alphaList P).trans := by
          apply hg; right; right; refine ⟨hdir, ?_⟩
          by_cases h1 : pos = 1
          · right; right; left; simp [symL, h1]
          · right; right; right
            refine ⟨u[pos - 2]'(by omega), hAlpha _, Or.inr (Or.inr (by simp [symL, h1]))⟩
        have hread : readBetween u ((zeroPTToTwoWay alphaList P).pol (.left2 q)) pos = some symL := by
          simp only [zeroPTToTwoWay]; rw [readBetween_bwd_eq u hp1 hp2]
        exact DetRun.step trivial
          ⟨he_l, rfl, hread, by omega, by simp [zeroPTToTwoWay, stepBetween]⟩ (DetRun.zero _)
      by_cases h1 : rightPos u h = 1
      · have hwrap : rightPos u (moveHead .left h) = u.length + 1 := by
          rw [rightPos_moveHead_left]; unfold rightPos at h1; split_ifs at h1 ⊢ <;> omega
        have hsweep : ∀ k ≤ u.length,
            DetRun (zeroPTToTwoWay alphaList P) u (IsAuxAt P u) k
              (.plusCopy q, u.length + 1 - k) (.plusCopy q, u.length + 1) [] := by
          intro k
          induction k with
          | zero => intro _; simp; exact DetRun.zero _
          | succ k ih =>
              intro hk
              have hread : readBetween u ((zeroPTToTwoWay alphaList P).pol (.plusCopy q))
                  (u.length + 1 - (k + 1)) = some (.sym (u[u.length - (k + 1)]'(by omega))) := by
                simp only [zeroPTToTwoWay]
                rw [readBetween_fwd_eq u (by omega) (by omega)]
                have hne : u.length + 1 - (k + 1) ≠ u.length + 1 := by omega
                simp only [hne, ↓reduceDIte]; congr 3; omega
              have hs : (zeroPTToTwoWay alphaList P).Step u (.plusCopy q, u.length + 1 - (k + 1))
                  ⟨.plusCopy q, .sym (u[u.length - (k + 1)]'(by omega)), [], .plusCopy q⟩
                  (.plusCopy q, u.length + 1 - k) :=
                ⟨hg (Or.inr (Or.inr ⟨hdir, Or.inr (Or.inr (Or.inr ⟨_, hAlpha _, Or.inr (Or.inl rfl)⟩))⟩)),
                  rfl, hread, by intro hb; simp [zeroPTToTwoWay] at hb,
                  by simp only [zeroPTToTwoWay, stepBetween]; exact Prod.ext rfl (by omega)⟩
              simpa using DetRun.step trivial hs (ih (by omega))
        have hs1 : (zeroPTToTwoWay alphaList P).Step u (.mid1 q, 1)
            ⟨.mid1 q, .leftEnd, [], .plusCopy q⟩ (.plusCopy q, 1) :=
          ⟨hg (Or.inr (Or.inr ⟨hdir, Or.inl rfl⟩)), rfl,
            by simp [zeroPTToTwoWay, readBetween_bwd_eq u (pos := 1) (by omega) (by omega)],
            by omega, by simp [zeroPTToTwoWay, stepBetween]⟩
        have hs2 : (zeroPTToTwoWay alphaList P).Step u (.plusCopy q, u.length + 1)
            ⟨.plusCopy q, .rightEnd, [], .left2 q⟩ (.left2 q, u.length + 1) :=
          ⟨hg (Or.inr (Or.inr ⟨hdir, Or.inr (Or.inl rfl)⟩)), rfl,
            by simp [zeroPTToTwoWay, readBetween_fwd_eq u (pos := u.length + 1) (by omega) (by omega)],
            by intro hb; simp [zeroPTToTwoWay] at hb, by simp [zeroPTToTwoWay, stepBetween]⟩
        have hrun := (DetRun.step trivial hs1
          (by simpa [Nat.add_sub_cancel] using hsweep u.length (le_refl _))).append
          (DetRun.step trivial hs2 (hl2 (u.length + 1) (by omega) (le_refl _)))
        rw [h1, hwrap]
        exact ⟨u.length + 1 + 2, by omega, by simpa using hrun⟩
      · have hpos_eq : rightPos u (moveHead .left h) = rightPos u h - 1 := by
          rw [rightPos_moveHead_left]; unfold rightPos at h1 ⊢; split_ifs at h1 ⊢ <;> omega
        have hs1 : (zeroPTToTwoWay alphaList P).Step u (.mid1 q, rightPos u h)
            ⟨.mid1 q, .sym (u[rightPos u h - 2]'(by omega)), [], .left2 q⟩
            (.left2 q, rightPos u h - 1) := by
          refine ⟨hg (Or.inr (Or.inr ⟨hdir, Or.inr (Or.inr (Or.inr ⟨_, hAlpha _, Or.inl rfl⟩))⟩)),
            rfl, ?_, by omega, by simp [zeroPTToTwoWay, stepBetween]⟩
          simp only [zeroPTToTwoWay]; rw [readBetween_bwd_eq u hge hle]; simp [h1]
        rw [hpos_eq]
        exact ⟨2, by omega, DetRun.step trivial hs1 (hl2 (rightPos u h - 1) (by omega) (by omega))⟩

private theorem zeroPTToTwoWay_sim_step {Q α Γ : Type} [DecidableEq Q]
    (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList) {P : PebTransducer Q α Γ 0}
    (hCan : P.IsCanonicalEndpoints) {u : List α} {c₁ c₂ : PebTransducer.Cfg Q 0 u.length}
    {t : PebTrans Q α Γ 0} (hs : P.Step u c₁ t c₂)
    (_ : c₁.peb = []) (hc1_s : c₁.state = P.start → c₁.head.val = 0)
    (hne_acc : t.dst ≠ P.accept) :
    (zeroPTToTwoWay alphaList P).Run u
      (.rightCopy c₁.state, rightPos u c₁.head)
      (.rightCopy c₂.state, rightPos u c₂.head) t.out := by
  rcases hs with ⟨ht, hsrc, hsym, hen, rfl⟩
  have htsat : t.test.sat [] 0 = true := by
    simp only [PebTransducer.enabledAt, Bool.and_eq_true, PebTest.sat_zero] at hen; exact hen.1.2
  have hf : !(t.src == P.start && t.sym.isSome) = true := by
    by_cases hst : t.src = P.start
    · have hn := (readCirc_eq_none_iff u c₁.head).mpr (hc1_s (hsrc.trans hst)); rw [hsym] at hn; simp [hst, hn]
    · simp [hst]
  have hq_mem : t.dst ∈ usedPTStates P := mem_usedPTStates_dst ht
  have hq_ns : t.dst ≠ P.start := (hCan.2.2.2 t ht).1
  have hread_sym : readBetween u ((zeroPTToTwoWay alphaList P).pol (.rightCopy c₁.state))
      (rightPos u c₁.head) = some (match t.sym with | none => .rightEnd | some a => .sym a) := by
    simp only [zeroPTToTwoWay]; rw [readBetween_fwd_rightPos u c₁.head, hsym]
  cases hsym_eq : t.sym with
  | none =>
      have hstep1 : (zeroPTToTwoWay alphaList P).Step u (.rightCopy c₁.state, rightPos u c₁.head)
          ⟨.rightCopy c₁.state, .rightEnd, t.out, .mid1 t.dst⟩ (.mid1 t.dst, rightPos u c₁.head) :=
        ⟨by simp only [zeroPTToTwoWay, List.mem_append, List.mem_filterMap]
            exact Or.inl (Or.inr ⟨t, ht, by simp [htsat, hsym_eq, hne_acc, hsrc]⟩),
          rfl, by simpa [hsym_eq] using hread_sym,
          by intro hb; simp [zeroPTToTwoWay] at hb, by simp [zeroPTToTwoWay, stepBetween]⟩
      obtain ⟨_, _, hmid⟩ := zeroPTToTwoWay_mid1_det alphaList hAlpha P hq_mem hq_ns hne_acc
        u c₁.head (fun _ => (readCirc_eq_none_iff u c₁.head).mp (hsym.trans hsym_eq))
      simpa [PebOp.eq_nop_zero t.op, PebOp.applyFin] using Run.step hstep1 hmid.toRun
  | some a =>
      have hf' : (t.src == P.start) = false := by simp [show t.src ≠ P.start by intro h; simp [h, hsym_eq] at hf]
      have hmem : ∀ d', d' = (match P.dir t.dst with
            | .right => ZeroToTwoState.rightCopy t.dst | .stay => .mid1 t.dst | .left => .mid1 t.dst) →
          TwoWayEdge.mk (.rightCopy c₁.state) (.sym a) t.out d' ∈ (zeroPTToTwoWay alphaList P).trans :=
        fun d' hd => by simp only [zeroPTToTwoWay, List.mem_append, List.mem_filterMap]
                        exact Or.inl (Or.inr ⟨t, ht, by simp [hf', htsat, hsym_eq, hd, hsrc]⟩)
      have hr : readBetween u ((zeroPTToTwoWay alphaList P).pol (.rightCopy c₁.state))
          (rightPos u c₁.head) = some (.sym a) := by simpa [hsym_eq] using hread_sym
      cases hdir : P.dir t.dst with
      | right =>
          have hne0 : c₁.head.val ≠ 0 := fun hz => by
            have := (readCirc_eq_none_iff u c₁.head).mpr hz; rw [hsym, hsym_eq] at this; cases this
          have hstep1 : (zeroPTToTwoWay alphaList P).Step u (.rightCopy c₁.state, rightPos u c₁.head)
              ⟨.rightCopy c₁.state, .sym a, t.out, .rightCopy t.dst⟩
              (.rightCopy t.dst, rightPos u (moveHead .right c₁.head)) :=
            ⟨hmem (.rightCopy t.dst) (by simp [hdir]), rfl, hr, by intro hb; simp [zeroPTToTwoWay] at hb,
              by simp only [zeroPTToTwoWay, stepBetween]; rw [rightPos_moveHead_right]; simp [rightPos, hne0]⟩
          simpa [hdir, PebOp.eq_nop_zero t.op, PebOp.applyFin] using Run.single hstep1
      | _ =>
          have hstep1 : (zeroPTToTwoWay alphaList P).Step u (.rightCopy c₁.state, rightPos u c₁.head)
              ⟨.rightCopy c₁.state, .sym a, t.out, .mid1 t.dst⟩ (.mid1 t.dst, rightPos u c₁.head) :=
            ⟨hmem (.mid1 t.dst) (by simp [hdir]), rfl, hr, by intro hb; simp [zeroPTToTwoWay] at hb,
              by simp [zeroPTToTwoWay, stepBetween]⟩
          obtain ⟨_, _, hmid⟩ := zeroPTToTwoWay_mid1_det alphaList hAlpha P hq_mem hq_ns hne_acc
            u c₁.head (fun hd => HeadDir.noConfusion (hdir.symm.trans hd))
          simpa [hdir, PebOp.eq_nop_zero t.op, PebOp.applyFin] using Run.step hstep1 hmid.toRun

/-- Exact relation equivalence for `zeroPTToTwoWay` (`Appendix A, Lemma A.1`). -/
theorem zeroPTToTwoWay_rel {Q α Γ : Type} [DecidableEq Q]
    (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList) {P : PebTransducer Q α Γ 0}
    (hCan : P.IsCanonicalEndpoints) :
    (zeroPTToTwoWay alphaList P).rel = P.rel := by
  ext ⟨u, v⟩
  constructor
  · intro hr
    change (zeroPTToTwoWay alphaList P).Run u (.init, 0) (.accept, u.length + 2) v at hr
    rw [run_iff_exists_runLen] at hr
    obtain ⟨n, hrn⟩ := hr
    have huniq := zeroPTToTwoWay_aux_uniq alphaList P (u := u)
    have hno_acc : ∀ e c', ¬(zeroPTToTwoWay alphaList P).Step u (.accept, u.length + 2) e c' := by
      rintro e c' ⟨he, hsrc, _⟩; exact (zeroPTToTwoWay_dead_state alphaList P he).1 hsrc.symm
    obtain ⟨m, _, v', hv', hrm⟩ := DetRun.prefix_of_runLen huniq hno_acc
      (zeroPTToTwoWay_init_det alphaList hAlpha P u) hrn
    simp only [List.nil_append] at hv'; subst hv'
    have hstrong : ∀ n0 (c₁ : PebTransducer.Cfg Q 0 u.length) (w : List Γ),
        c₁.peb = [] → c₁.state ∈ usedPTStates P → c₁.state ≠ P.accept →
        (c₁.state = P.start → c₁.head.val = 0) →
        RunLen (zeroPTToTwoWay alphaList P) u n0 (.rightCopy c₁.state, rightPos u c₁.head)
          (.accept, u.length + 2) w →
        P.Run u c₁ (P.acceptCfg u) w := by
      intro n0
      refine Nat.strongRecOn n0 ?_
      intro n0 ih c₁ w hc1p _ hqa hcs hr0
      cases hr0 with
      | step hs hrest =>
          rcases hs with ⟨he, hsrc, hread, _, hc2⟩
          dsimp only at hsrc
          rw [← hsrc] at hread
          rw [zeroPTToTwoWay] at hread; dsimp only at hread
          rw [readBetween_fwd_rightPos u c₁.head] at hread
          rcases mem_zeroPTToTwoWay_trans alphaList P _ he with
            rfl | ⟨a, _, rfl⟩ | ⟨t, ht, hf, hsat, ⟨a, hts, rfl⟩ | ⟨hts, rfl⟩⟩ | ⟨q', _, _, _, hg⟩
          · simp at hsrc
          · simp only [ZeroToTwoState.rightCopy.injEq] at hsrc
            have hn := (readCirc_eq_none_iff u c₁.head).mpr (hcs hsrc)
            simp [hn] at hread
          · simp only [ZeroToTwoState.rightCopy.injEq] at hsrc
            have hrc : readCirc u c₁.head = some a := by
              cases hrc' : readCirc u c₁.head <;> simp [hrc'] at hread
              exact congrArg some hread
            have hstep_p : P.Step u c₁ t ⟨t.dst, [], moveHead (P.dir t.dst) c₁.head⟩ :=
              ⟨ht, hsrc, hrc.trans hts.symm,
                by simp [PebTransducer.enabledAt, PebOp.eq_nop_zero t.op, PebOp.enabled,
                  PebTest.sat_zero, hsat, hc1p],
                by simp [PebOp.eq_nop_zero t.op, PebOp.applyFin, hc1p]⟩
            by_cases hda : t.dst = P.accept
            · have hdir_a : P.dir P.accept = .stay := hCan.2.1
              simp only [hda, hdir_a, zeroPTToTwoWay, stepBetween] at hc2
              rw [hc2] at hrest
              cases hrest with
              | step hs2 _ => exact ((zeroPTToTwoWay_dead_state alphaList P hs2.1).2 hs2.2.1.symm).elim
            · have hq_ns : t.dst ≠ P.start := (hCan.2.2.2 t ht).1
              have hq_mem : t.dst ∈ usedPTStates P := mem_usedPTStates_dst ht
              cases hdir : P.dir t.dst with
              | right =>
                  simp only [hdir, zeroPTToTwoWay, stepBetween] at hc2
                  have hne0 : c₁.head.val ≠ 0 := fun hz => by
                    have := (readCirc_eq_none_iff u c₁.head).mpr hz; rw [hrc] at this; cases this
                  rw [hc2, show rightPos u c₁.head + 1 = rightPos u (moveHead .right c₁.head) from by
                    rw [rightPos_moveHead_right]; simp [rightPos, hne0]] at hrest
                  rw [hdir] at hstep_p
                  exact PebTransducer.Run.step hstep_p (ih _ (Nat.lt_succ_self _)
                    ⟨t.dst, [], moveHead .right c₁.head⟩ _ rfl hq_mem hda (fun h => (hq_ns h).elim) hrest)
              | _ =>
                  simp only [hdir, zeroPTToTwoWay, stepBetween] at hc2; rw [hc2] at hrest
                  obtain ⟨_, _, hdet⟩ := zeroPTToTwoWay_mid1_det alphaList hAlpha P hq_mem hq_ns hda
                    u c₁.head (fun hd => HeadDir.noConfusion (hdir.symm.trans hd))
                  obtain ⟨r, _, v', hv', htr⟩ := DetRun.prefix_of_runLen huniq hno_acc hdet hrest
                  simp only [List.nil_append] at hv'; subst hv'
                  exact PebTransducer.Run.step hstep_p (ih r (by omega)
                    ⟨t.dst, [], moveHead (P.dir t.dst) c₁.head⟩ _ rfl hq_mem hda (fun h => (hq_ns h).elim) htr)
          · simp only [ZeroToTwoState.rightCopy.injEq] at hsrc
            have hrc : readCirc u c₁.head = none := by
              cases hrc' : readCirc u c₁.head <;> simp [hrc'] at hread; rfl
            have h0 : c₁.head.val = 0 := (readCirc_eq_none_iff u c₁.head).mp hrc
            have hstep_p : P.Step u c₁ t ⟨t.dst, [], moveHead (P.dir t.dst) c₁.head⟩ :=
              ⟨ht, hsrc, hrc.trans hts.symm, by simp [PebTransducer.enabledAt, PebOp.eq_nop_zero t.op,
                PebOp.enabled, PebTest.sat_zero, hsat, hc1p], by simp [PebOp.eq_nop_zero t.op, PebOp.applyFin, hc1p]⟩
            by_cases hda : t.dst = P.accept
            · simp only [hda, ↓reduceIte, zeroPTToTwoWay, stepBetween,
                show rightPos u c₁.head = u.length + 1 from by simp [rightPos, h0]] at hc2
              rw [hc2] at hrest
              cases hrest with
              | zero =>
                  have hhd : c₁.head = 0 := Fin.ext h0
                  have hacc_cfg : (⟨t.dst, [], moveHead (P.dir t.dst) c₁.head⟩ :
                      PebTransducer.Cfg Q 0 u.length) = P.acceptCfg u := by
                    simp [PebTransducer.acceptCfg, hda, hCan.2.1, moveHead, hhd]
                  rw [hacc_cfg] at hstep_p; simpa using PebTransducer.Run.single hstep_p
              | step hs2 _ => exact ((zeroPTToTwoWay_dead_state alphaList P hs2.1).1 hs2.2.1.symm).elim
            · have hq_ns : t.dst ≠ P.start := (hCan.2.2.2 t ht).1
              have hq_mem : t.dst ∈ usedPTStates P := mem_usedPTStates_dst ht
              simp only [hda, ↓reduceIte, zeroPTToTwoWay, stepBetween] at hc2; rw [hc2] at hrest
              obtain ⟨_, _, hdet⟩ := zeroPTToTwoWay_mid1_det alphaList hAlpha P hq_mem hq_ns hda
                u c₁.head (fun _ => h0)
              obtain ⟨r, _, v', hv', htr⟩ := DetRun.prefix_of_runLen huniq hno_acc hdet hrest
              simp only [List.nil_append] at hv'; subst hv'
              exact PebTransducer.Run.step hstep_p (ih r (by omega)
                ⟨t.dst, [], moveHead (P.dir t.dst) c₁.head⟩ _ rfl hq_mem hda (fun h => (hq_ns h).elim) htr)
          · rcases hg with ⟨_, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, rfl | ⟨_, _, rfl⟩⟩ |
                ⟨_, rfl | rfl | rfl | ⟨_, _, rfl | rfl | rfl⟩⟩ <;> simp at hsrc
    rw [← show rightPos u (P.initCfg u).head = u.length + 1 from
      by simp [PebTransducer.initCfg, rightPos]] at hrm
    exact hstrong m (P.initCfg u) v rfl (by simp [PebTransducer.initCfg, usedPTStates])
      hCan.2.2.1 (fun _ => rfl) hrm
  · intro hr
    have hgen : ∀ (c₁ c₃ : PebTransducer.Cfg Q 0 u.length) w, P.Run u c₁ c₃ w → c₃ = P.acceptCfg u →
        c₁.peb = [] → c₁.state ∈ usedPTStates P → c₁.state ≠ P.accept →
        (c₁.state = P.start → c₁.head.val = 0) →
        (zeroPTToTwoWay alphaList P).Run u (.rightCopy c₁.state, rightPos u c₁.head)
          (.accept, u.length + 2) w := by
      intro c₁ c₃ w hrun
      induction hrun with
      | nil c => intro hc3 _ _ hna _; exact (hna (by simp [hc3, PebTransducer.acceptCfg])).elim
      | @step c₁ c₂ c₃ t w' hs hrest ih =>
          intro hc3 hc1p _ _ hcs
          have hq_mem : c₂.state ∈ usedPTStates P := by rw [hs.2.2.2.2]; exact mem_usedPTStates_dst hs.1
          have hq_ns : c₂.state ≠ P.start := by rw [hs.2.2.2.2]; exact (hCan.2.2.2 t hs.1).1
          by_cases hda : t.dst = P.accept
          · have hdir_a : P.dir t.dst = .stay := by rw [hda]; exact hCan.2.1
            have hc2_a : c₂.state = P.accept := by rw [hs.2.2.2.2]; exact hda
            have hc2_nil : w' = [] ∧ c₂ = c₃ := by
              cases hrest with
              | nil _ => exact ⟨rfl, rfl⟩
              | @step _ _ _ t2 _ hs2 _ =>
                  have hs2' := hs2.2.1; rw [hc2_a] at hs2'; exact ((hCan.2.2.2 t2 hs2.1).2 hs2'.symm).elim
            rcases hc2_nil with ⟨rfl, rfl⟩
            have hc1_h : c₁.head.val = 0 := by
              simpa [hdir_a, moveHead, PebTransducer.acceptCfg] using
                congrArg PebTransducer.Cfg.head (hs.2.2.2.2.symm.trans hc3)
            have hsym_n : t.sym = none := by
              rw [← hs.2.2.1]; exact (readCirc_eq_none_iff u c₁.head).mpr hc1_h
            have htsat : t.test.sat [] 0 = true := by
              have hen := hs.2.2.2.1
              simp only [PebTransducer.enabledAt, Bool.and_eq_true, PebTest.sat_zero] at hen
              exact hen.1.2
            have he_mem : TwoWayEdge.mk (.rightCopy c₁.state) .rightEnd t.out .accept ∈
                (zeroPTToTwoWay alphaList P).trans := by
              simp only [zeroPTToTwoWay, List.mem_append, List.mem_filterMap]
              left; right; exact ⟨t, hs.1, by simp [hsym_n, htsat, hda, hs.2.1]⟩
            have hrp : rightPos u c₁.head = u.length + 1 := by simp [rightPos, hc1_h]
            simpa using Run.single (⟨he_mem, rfl,
              by rw [hrp]; simp [zeroPTToTwoWay, readBetween_fwd_eq u (by omega) (le_refl _)],
              by intro hb; simp [zeroPTToTwoWay] at hb, by simp [zeroPTToTwoWay, stepBetween, hrp]⟩ :
              (zeroPTToTwoWay alphaList P).Step u (.rightCopy c₁.state, rightPos u c₁.head)
                ⟨.rightCopy c₁.state, .rightEnd, t.out, .accept⟩ (.accept, u.length + 2))
          · have hc2p : c₂.peb = [] := by rw [hs.2.2.2.2, PebOp.eq_nop_zero t.op]; exact hc1p
            exact (zeroPTToTwoWay_sim_step alphaList hAlpha hCan hs hc1p hcs hda).append
              (ih hc3 hc2p hq_mem (by rw [hs.2.2.2.2]; exact hda) (fun h => (hq_ns h).elim))
    have hbody := hgen (P.initCfg u) (P.acceptCfg u) v hr rfl rfl
      (by simp [PebTransducer.initCfg, usedPTStates]) hCan.2.2.1 (fun _ => rfl)
    simp only [PebTransducer.initCfg, rightPos, ↓reduceIte] at hbody
    change (zeroPTToTwoWay alphaList P).Run u (.init, 0) (.accept, u.length + 2) v
    simpa using (zeroPTToTwoWay_init_det alphaList hAlpha P u).toRun.append hbody

end TwoWayTrans

/-! ## Section 6: Clean Anchor Bridges (`EM65`, `RS59`) -/

/-- Embeds a deterministic one-way `RS59DFA Q α` as a deterministic `0`-pebble transducer
accepting `{ (w, []) | A.accepts w }` (`RS59` bridge). -/
def dfaToZeroPT {Q α : Type} (qList : List Q) (alphaList : List α)
    (A : RS59DFA Q α) :
    PebTransducer (Option (Option Q)) α Empty 0 where
  dir
    | none => .stay
    | some none => .stay
    | some (some _) => .right
  start := none
  accept := some none
  trans :=
    { src := none, sym := none, test := .tt, op := .nop, out := [], dst := some (some A.start) } ::
    (qList.flatMap fun q =>
      (if A.accept q then
        [{ src := some (some q), sym := none, test := .tt, op := .nop, out := [], dst := some none }]
       else []) ++
      alphaList.map (fun a =>
        { src := some (some q), sym := some a, test := .tt, op := .nop, out := [],
          dst := some (some (A.step q a)) }))

/-- `dfaToZeroPT` has canonical endpoints. -/
theorem dfaToZeroPT_isCanonical {Q α : Type} (qList : List Q)
    (alphaList : List α) (A : RS59DFA Q α) :
    (dfaToZeroPT qList alphaList A).IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by simp [dfaToZeroPT], ?_⟩
  intro t ht
  simp only [dfaToZeroPT, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at ht
  rcases ht with rfl | ⟨q, _, hq⟩
  · exact ⟨by simp [dfaToZeroPT], by simp [dfaToZeroPT]⟩
  · rcases hq with hacc | ⟨a, _, rfl⟩
    · split_ifs at hacc
      · simp only [List.mem_singleton] at hacc; subst hacc
        exact ⟨by simp [dfaToZeroPT], by simp [dfaToZeroPT]⟩
      · cases hacc
    · exact ⟨by simp [dfaToZeroPT], by simp [dfaToZeroPT]⟩

/-- `dfaToZeroPT` is deterministic (`IsDet`) whenever `qList` and `alphaList` are duplicate-free
(or in general since transitions only depend on `(src, sym)`). -/
theorem dfaToZeroPT_isDet {Q α : Type} (qList : List Q)
    (alphaList : List α) (A : RS59DFA Q α) :
    (dfaToZeroPT qList alphaList A).IsDet := by
  intro t₁ ht₁ t₂ ht₂ hsrc hsym _
  simp only [dfaToZeroPT, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at ht₁ ht₂
  rcases ht₁ with rfl | ⟨q₁, _, hq₁⟩ <;> rcases ht₂ with rfl | ⟨q₂, _, hq₂⟩
  · rfl
  · rcases hq₂ with hacc | ⟨a, _, rfl⟩
    · split_ifs at hacc <;> [simp at hacc; cases hacc]; subst hacc; simp at hsrc
    · simp at hsrc
  · rcases hq₁ with hacc | ⟨a, _, rfl⟩
    · split_ifs at hacc <;> [simp at hacc; cases hacc]; subst hacc; simp at hsrc
    · simp at hsrc
  · rcases hq₁ with hacc₁ | ⟨a₁, _, rfl⟩ <;> rcases hq₂ with hacc₂ | ⟨a₂, _, rfl⟩
    · split_ifs at hacc₁ <;> [simp at hacc₁; cases hacc₁]
      split_ifs at hacc₂ <;> [simp at hacc₂; cases hacc₂]
      subst hacc₁; subst hacc₂
      simp only [Option.some.injEq] at hsrc; subst hsrc; rfl
    · split_ifs at hacc₁ <;> [simp at hacc₁; cases hacc₁]; subst hacc₁; simp at hsym
    · split_ifs at hacc₂ <;> [simp at hacc₂; cases hacc₂]; subst hacc₂; simp at hsym
    · simp only [Option.some.injEq] at hsrc hsym; subst hsrc; subst hsym; rfl

-- Circular tape head corresponding to having consumed `u1` of `u = u1 ++ u2`.
private def headAt {α : Type} (u : List α) (i : ℕ) : Fin (u.length + 1) :=
  if hi : i < u.length then ⟨i + 1, by omega⟩ else ⟨0, Nat.zero_lt_succ u.length⟩

private theorem readCirc_headAt_cons {α : Type} (u₁ : List α) (a : α) (u₂ : List α) :
    readCirc (u₁ ++ a :: u₂) (headAt (u₁ ++ a :: u₂) u₁.length) = some a := by
  have hlt : u₁.length < (u₁ ++ a :: u₂).length := by simp
  simp only [headAt, hlt, ↓reduceDIte, readCirc_succ]
  congr 2; simp

private theorem readCirc_headAt_end {α : Type} (u : List α) :
    readCirc u (headAt u u.length) = none := by
  simp only [headAt, lt_irrefl, ↓reduceDIte, readCirc_zero]

private theorem headAt_end_of_eq {α : Type} {u : List α} {i : ℕ} (hi : i = u.length) :
    headAt u i = 0 := by
  subst hi; simp [headAt]

private theorem readCirc_headAt_end_of_eq {α : Type} {u : List α} {i : ℕ} (hi : i = u.length) :
    readCirc u (headAt u i) = none := by
  subst hi; exact readCirc_headAt_end u

private theorem moveHead_right_zero_headAt {α : Type} (u : List α) :
    moveHead .right (0 : Fin (u.length + 1)) = headAt u 0 := by
  cases u with
  | nil => apply Fin.ext; simp [moveHead, headAt]
  | cons a rest => apply Fin.ext; simp [moveHead, headAt]

private theorem moveHead_right_headAt_cons {α : Type} (u₁ : List α) (a : α) (u₂ : List α) :
    moveHead .right (headAt (u₁ ++ a :: u₂) u₁.length) =
      headAt (u₁ ++ a :: u₂) (u₁ ++ [a]).length := by
  apply Fin.ext
  have hlt : u₁.length < (u₁ ++ a :: u₂).length := by simp
  simp only [headAt, hlt, ↓reduceDIte, moveHead]
  by_cases h2 : u₁.length + 1 < (u₁ ++ a :: u₂).length
  · have h4 : (u₁ ++ [a]).length < (u₁ ++ a :: u₂).length := by simp at h2 ⊢; omega
    split_ifs <;> simp_all
  · have h4 : ¬ ((u₁ ++ [a]).length < (u₁ ++ a :: u₂).length) := by simp at h2 ⊢; omega
    split_ifs <;> simp_all

private theorem list_empty_eq_nil (v : List Empty) : v = [] := by
  cases v with
  | nil => rfl
  | cons e _ => exact nomatch e

/-- Exact language correspondence for `dfaToZeroPT` (`RS59` bridge). -/
theorem dfaToZeroPT_rel {Q α : Type} (qList : List Q)
    (hQ : ∀ q : Q, q ∈ qList) (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList)
    (A : RS59DFA Q α) (u : List α) (v : List Empty) :
    (u, v) ∈ (dfaToZeroPT qList alphaList A).rel ↔ A.accepts u ∧ v = [] := by
  let P := dfaToZeroPT qList alphaList A
  constructor
  · intro hr
    have hv : v = [] := list_empty_eq_nil v
    subst hv
    have hgen : ∀ (c₁ c₂ : PebTransducer.Cfg (Option (Option Q)) 0 u.length) w,
        P.Run u c₁ c₂ w → c₂ = P.acceptCfg u → c₁.peb = [] →
        (c₁.state = none → c₁.head.val = 0 → A.accepts u) ∧
        (∀ q u₁ u₂, u = u₁ ++ u₂ → c₁.state = some (some q) → c₁.head = headAt u u₁.length →
          A.accept (A.evalFrom q u₂) = true) := by
      intro c₁ c₂ w hrun
      induction hrun with
      | nil c =>
          intro hc2 _; refine ⟨fun hs _ => by simp [P, dfaToZeroPT, PebTransducer.acceptCfg, hc2] at hs,
            fun _ _ _ _ hs _ => by simp [P, dfaToZeroPT, PebTransducer.acceptCfg, hc2] at hs⟩
      | @step c₁ c₂ c₃ t w' hs hrest ih =>
          intro hc3 hc1p; rcases hs with ⟨ht, hsrc, hsym, _, rfl⟩
          obtain ⟨ih0, ihq⟩ := ih hc3 (by rw [PebOp.eq_nop_zero t.op, PebOp.applyFin]; exact hc1p)
          simp only [P, dfaToZeroPT, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at ht
          refine ⟨fun hs hh0 => ?_, fun q u₁ u₂ hu hs hh => ?_⟩
          · rcases ht with rfl | ⟨q', _, hq'⟩
            · have hm : moveHead (P.dir (some (some A.start))) c₁.head = headAt u 0 := by
                rw [show c₁.head = (0 : Fin (u.length + 1)) from Fin.ext hh0]; exact moveHead_right_zero_headAt u
              exact ihq A.start [] u rfl rfl hm
            · rcases hq' with hacc | ⟨a, _, rfl⟩
              · split_ifs at hacc <;> [simp at hacc; cases hacc]; subst hacc; simp [hs] at hsrc
              · simp [hs] at hsrc
          · rcases ht with rfl | ⟨q', _, hq'⟩
            · simp [hs] at hsrc
            · rcases hq' with hacc | ⟨a, _, rfl⟩
              · split_ifs at hacc with ha <;> [simp at hacc; cases hacc]; subst hacc; dsimp only at hsrc hsym
                simp only [hs, Option.some.injEq] at hsrc; subst hsrc
                have h0 : c₁.head.val = 0 := (readCirc_eq_none_iff u c₁.head).mp hsym
                cases u₂ with
                | nil => simpa [RS59DFA.evalFrom_nil] using ha
                | cons b rest => subst hu; simp [hh, headAt] at h0
              · dsimp only at hsrc hsym; simp only [hs, Option.some.injEq] at hsrc; subst hsrc
                cases u₂ with
                | nil => subst hu; rw [hh, readCirc_headAt_end_of_eq (by simp)] at hsym; cases hsym
                | cons b rest =>
                    subst hu; rw [hh, readCirc_headAt_cons] at hsym; injection hsym with hba; subst hba
                    simpa [RS59DFA.evalFrom_cons] using ihq (A.step q b) (u₁ ++ [b]) rest (by simp) rfl
                      (by rw [hh]; exact moveHead_right_headAt_cons u₁ b rest)
    exact ⟨(hgen (P.initCfg u) (P.acceptCfg u) [] hr rfl rfl).1 rfl rfl, rfl⟩
  · rintro ⟨hacc, rfl⟩
    have hstep_from : ∀ u₂ u₁ (q : Q), u = u₁ ++ u₂ → A.accept (A.evalFrom q u₂) = true →
        P.Run u ⟨some (some q), [], headAt u u₁.length⟩ (P.acceptCfg u) [] := by
      intro u₂
      induction u₂ with
      | nil =>
          intro u₁ q hu hq; subst hu; simp only [RS59DFA.evalFrom_nil] at hq
          have he : PebTrans.mk (some (some q)) none .tt .nop [] (some none) ∈ P.trans := by
            simp only [P, dfaToZeroPT, List.mem_cons, List.mem_append, List.mem_flatMap]
            exact Or.inr ⟨q, hQ q, Or.inl (by simp [hq])⟩
          exact PebTransducer.Run.single ⟨he, rfl, by rw [List.append_nil]; exact readCirc_headAt_end u₁,
            by simp [PebTransducer.enabledAt, PebTest.sat, PebOp.enabled],
            by simp [P, dfaToZeroPT, PebTransducer.acceptCfg, PebOp.applyFin, moveHead,
              headAt_end_of_eq (u := u₁ ++ []) (i := u₁.length) (by simp)]⟩
      | cons a rest ih =>
          intro u₁ q hu hq; subst hu
          have he : PebTrans.mk (some (some q)) (some a) .tt .nop [] (some (some (A.step q a))) ∈ P.trans := by
            simp only [P, dfaToZeroPT, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map]
            exact Or.inr ⟨q, hQ q, Or.inr ⟨a, hAlpha a, rfl⟩⟩
          exact PebTransducer.Run.step ⟨he, rfl, readCirc_headAt_cons u₁ a rest,
            by simp [PebTransducer.enabledAt, PebTest.sat, PebOp.enabled],
            by simp only [P, dfaToZeroPT, PebOp.applyFin, moveHead_right_headAt_cons]⟩
            (ih (u₁ ++ [a]) (A.step q a) (by simp) (by simpa [RS59DFA.evalFrom_cons] using hq))
    have h0 : P.Step u (P.initCfg u)
        ⟨none, none, .tt, .nop, [], some (some A.start)⟩ ⟨some (some A.start), [], headAt u 0⟩ :=
      ⟨by simp [P, dfaToZeroPT], rfl, (readCirc_eq_none_iff u (P.initCfg u).head).mpr rfl,
        by simp [P, dfaToZeroPT, PebTransducer.initCfg, PebTransducer.enabledAt, PebTest.sat, PebOp.enabled],
        by simp [P, dfaToZeroPT, PebTransducer.initCfg, PebOp.applyFin, moveHead_right_zero_headAt]⟩
    exact PebTransducer.Run.step h0 (hstep_from u ([] : List α) A.start rfl hacc)

/-- Embeds any two-way DFA `M : TwoWayDFA Q α` as an equivalent deterministic `0`-PT via the
Shepherdson–Rabin–Scott crossing-table determinization (`shepherdsonDFA`). -/
def shepherdsonZeroPT {Q α : Type} [Fintype Q] [DecidableEq Q] (qList : List (CrossingTable Q))
    (alphaList : List α) (M : TwoWayDFA Q α) :
    PebTransducer (Option (Option (CrossingTable Q))) α Empty 0 :=
  dfaToZeroPT qList alphaList (shepherdsonDFA M)

/-- `shepherdsonZeroPT` has canonical endpoints (`RS59` two-way bridge). -/
theorem shepherdsonZeroPT_isCanonical {Q α : Type} [Fintype Q] [DecidableEq Q]
    (qList : List (CrossingTable Q)) (alphaList : List α) (M : TwoWayDFA Q α) :
    (shepherdsonZeroPT qList alphaList M).IsCanonicalEndpoints :=
  dfaToZeroPT_isCanonical qList alphaList (shepherdsonDFA M)

/-- `shepherdsonZeroPT` is deterministic (`RS59` two-way bridge). -/
theorem shepherdsonZeroPT_isDet {Q α : Type} [Fintype Q] [DecidableEq Q]
    (qList : List (CrossingTable Q)) (alphaList : List α) (M : TwoWayDFA Q α) :
    (shepherdsonZeroPT qList alphaList M).IsDet :=
  dfaToZeroPT_isDet qList alphaList (shepherdsonDFA M)

/-- Exact language equivalence for `shepherdsonZeroPT` (`RS59` two-way bridge). -/
theorem shepherdsonZeroPT_rel {Q α : Type} [Fintype Q] [DecidableEq Q]
    (qList : List (CrossingTable Q)) (hQ : ∀ τ, τ ∈ qList)
    (alphaList : List α) (hAlpha : ∀ a, a ∈ alphaList)
    (M : TwoWayDFA Q α) (u : List α) (v : List Empty) :
    (u, v) ∈ (shepherdsonZeroPT qList alphaList M).rel ↔ M.accepts u ∧ v = [] := by
  simpa [shepherdsonZeroPT, shepherdson_2dfa_to_1dfa] using
    dfaToZeroPT_rel qList hQ alphaList hAlpha (shepherdsonDFA M) u v

/-- Exact state count `(Fintype.card Q + 1) ^ (Fintype.card Q + 1) + 2` for `shepherdsonZeroPT`. -/
theorem shepherdsonZeroPT_card_eq {Q : Type} [DecidableEq Q] [Fintype Q] :
    Fintype.card (Option (Option (CrossingTable Q))) =
      (Fintype.card Q + 1) ^ (Fintype.card Q + 1) + 2 := by
  rw [Fintype.card_option, Fintype.card_option, shepherdsonDFA_card_eq]

/-- State space for embedding a normalized finite transducer `NormFST Q α Γ` as a `0`-PT. -/
inductive NormZeroState (Q : Type) where
  -- Initial state reading `#` at `0`.
  | init
  -- Accepting state at `0`.
  | accept
  -- Simulation state after an `ε`-transition (head stays at current unread position).
  | hold (q : Q)
  -- Simulation state after a symbol-consuming transition (head advances by `+1`).
  | adv (q : Q)
  deriving DecidableEq, Repr

/-- Embeds a `NormFST Q α Γ` (`EM65FiniteTransducerCore`) as a `0`-pebble transducer (`EM65` bridge). -/
def normFSTToZeroPT {Q α Γ : Type} (alphaList : List α) (T : NormFST Q α Γ) :
    PebTransducer (NormZeroState Q) α Γ 0 where
  dir
    | .adv _ => .right
    | _ => .stay
  start := .init
  accept := .accept
  trans :=
    (T.init.map fun q₀ =>
      { src := .init, sym := none, test := .tt, op := .nop, out := [], dst := .adv q₀ }) ++
    (T.trans.flatMap fun e =>
      [NormZeroState.hold e.src, .adv e.src].flatMap fun s =>
        match e.inp with
        | some a =>
            [{ src := s, sym := some a, test := .tt, op := .nop,
               out := optToList e.out, dst := .adv e.dst }]
        | none =>
            (none :: alphaList.map some).map fun sym =>
              { src := s, sym := sym, test := .tt, op := .nop,
                out := optToList e.out, dst := .hold e.dst }) ++
    (T.accept.flatMap fun qf =>
      [ { src := .hold qf, sym := none, test := .tt, op := .nop, out := [], dst := .accept },
        { src := .adv qf, sym := none, test := .tt, op := .nop, out := [], dst := .accept } ])

/-- `normFSTToZeroPT` has canonical endpoints (`EM65` bridge). -/
theorem normFSTToZeroPT_isCanonical {Q α Γ : Type} (alphaList : List α) (T : NormFST Q α Γ) :
    (normFSTToZeroPT alphaList T).IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by simp [normFSTToZeroPT], ?_⟩
  intro t ht
  simp only [normFSTToZeroPT, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (⟨_, _, rfl⟩ | ⟨e, _, s, hsm, hs⟩) | ⟨_, _, rfl | rfl⟩
  · exact ⟨by simp [normFSTToZeroPT], by simp [normFSTToZeroPT]⟩
  · cases hi : e.inp <;> simp only [hi, List.mem_map, List.mem_singleton] at hs
    · rcases hs with ⟨_, _, rfl⟩
      rcases hsm with rfl | rfl <;> exact ⟨by simp [normFSTToZeroPT], by simp [normFSTToZeroPT]⟩
    · subst hs; rcases hsm with rfl | rfl <;>
        exact ⟨by simp [normFSTToZeroPT], by simp [normFSTToZeroPT]⟩
  · exact ⟨by simp [normFSTToZeroPT], by simp [normFSTToZeroPT]⟩
  · exact ⟨by simp [normFSTToZeroPT], by simp [normFSTToZeroPT]⟩

-- No transition leaves `NormZeroState.accept` in `normFSTToZeroPT`.
private theorem normFSTToZeroPT_accept_dead {Q α Γ : Type} (alphaList : List α)
    (T : NormFST Q α Γ) {u : List α} {c₁ c₂ : PebTransducer.Cfg (NormZeroState Q) 0 u.length}
    {t : PebTrans (NormZeroState Q) α Γ 0}
    (hs : (normFSTToZeroPT alphaList T).Step u c₁ t c₂) (ha : c₁.state = .accept) : False := by
  rcases hs with ⟨ht, hsrc, _⟩
  simp only [normFSTToZeroPT, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (⟨_, _, rfl⟩ | ⟨e, _, s, hsm, hsm2⟩) | ⟨_, _, rfl | rfl⟩
  · simp [ha] at hsrc
  · cases hi : e.inp <;> simp only [hi] at hsm2
    · rcases List.mem_map.mp hsm2 with ⟨_, _, rfl⟩; rcases hsm with rfl | rfl <;> simp [ha] at hsrc
    · simp only [List.mem_singleton] at hsm2; subst hsm2; rcases hsm with rfl | rfl <;> simp [ha] at hsrc
  · simp [ha] at hsrc
  · simp [ha] at hsrc

/-- Exact relation equivalence `(normFSTToZeroPT alphaList T).rel = T.rel` (`EM65` bridge). -/
theorem normFSTToZeroPT_rel {Q α Γ : Type} (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList)
    (T : NormFST Q α Γ) :
    (normFSTToZeroPT alphaList T).rel = T.rel := by
  let P := normFSTToZeroPT alphaList T
  ext ⟨u, v⟩
  constructor
  · intro hr
    have hgen : ∀ (c₁ c₂ : PebTransducer.Cfg (NormZeroState Q) 0 u.length) w,
        P.Run u c₁ c₂ w → c₂ = P.acceptCfg u → c₁.peb = [] →
        (c₁.state = .init → c₁.head.val = 0 → (u, w) ∈ T.rel) ∧
        (∀ q u₁ u₂, u = u₁ ++ u₂ → (c₁.state = .hold q ∨ c₁.state = .adv q) →
          c₁.head = headAt u u₁.length → ∃ qf ∈ T.accept, T.Run q qf u₂ w) := by
      intro c₁ c₂ w hrun
      induction hrun with
      | nil c =>
          intro hc2 _; refine ⟨fun hs _ => by simp [P, normFSTToZeroPT, PebTransducer.acceptCfg, hc2] at hs,
            fun _ _ _ _ hs _ => by simp [P, normFSTToZeroPT, PebTransducer.acceptCfg, hc2] at hs⟩
      | @step c₁ c₂ c₃ t w' hs hrest ih =>
          intro hc3 hc1p
          rcases hs with ⟨ht, hsrc, hsym, _, rfl⟩
          obtain ⟨ih0, ihq⟩ := ih hc3 (by rw [PebOp.eq_nop_zero t.op, PebOp.applyFin]; exact hc1p)
          simp only [P, normFSTToZeroPT, List.mem_append, List.mem_map, List.mem_flatMap,
            List.mem_cons, List.not_mem_nil, or_false] at ht
          refine ⟨fun hs hh0 => ?_, fun q u₁ u₂ hu hst hh => ?_⟩
          · rcases ht with (⟨q₀, hq₀, rfl⟩ | ⟨e, _, s, hs_mem, hsm⟩) | ⟨_, _, rfl | rfl⟩
            · have hm : moveHead (P.dir (.adv q₀)) c₁.head = headAt u 0 := by
                rw [show c₁.head = (0 : Fin (u.length + 1)) from Fin.ext hh0]
                exact moveHead_right_zero_headAt u
              obtain ⟨qf, hqf, htr⟩ := ihq q₀ [] u rfl (Or.inr rfl) hm
              exact ⟨q₀, hq₀, qf, hqf, htr⟩
            · cases hi : e.inp <;> simp only [hi] at hsm
              · rcases List.mem_map.mp hsm with ⟨_, _, rfl⟩; rcases hs_mem with rfl | rfl <;> simp [hs] at hsrc
              · simp only [List.mem_singleton] at hsm; subst hsm; rcases hs_mem with rfl | rfl <;> simp [hs] at hsrc
            · simp [hs] at hsrc
            · simp [hs] at hsrc
          · have hsrc_eq : ∀ {q'} (s : NormZeroState Q),
                c₁.state = s → s = .hold q' ∨ s = .adv q' → q' = q := by
              intro q' s hcs hss
              rcases hst with h1 | h1 <;> rcases hss with h2 | h2 <;> rw [h1, h2] at hcs <;> cases hcs <;> rfl
            have hacc_nil : ∀ {qf : Q}, qf ∈ T.accept → qf = q → t.sym = none →
                t.dst = .accept → ∃ qf' ∈ T.accept, T.Run q qf' u₂ w' := by
              intro qf hqf hqfeq hsym_n htd; subst hqfeq
              have h0 : c₁.head.val = 0 := (readCirc_eq_none_iff u c₁.head).mp (hsym.trans hsym_n)
              cases u₂ with
              | nil =>
                  have hnil : w' = [] := by
                    cases hrest with
                    | nil _ => rfl
                    | step hs2 _ => exact (normFSTToZeroPT_accept_dead alphaList T hs2 htd).elim
                  subst hnil; exact ⟨qf, hqf, NormFST.Run.nil qf⟩
              | cons b rest => subst hu; simp [hh, headAt] at h0
            rcases ht with (⟨_, _, rfl⟩ | ⟨e, he, s, hs_mem, hsm⟩) | ⟨qf, hqf, rfl | rfl⟩
            · rcases hst with h1 | h1 <;> rw [h1] at hsrc <;> cases hsrc
            · cases hi : e.inp with
              | none =>
                  simp only [hi, List.mem_map] at hsm; rcases hsm with ⟨_, _, rfl⟩; dsimp only at *
                  have hqq : e.src = q := hsrc_eq s hsrc hs_mem; subst hqq
                  obtain ⟨qf, hqf, htr⟩ := ihq e.dst u₁ u₂ hu (Or.inl rfl)
                    (by simpa [show P.dir (.hold e.dst) = .stay from rfl, moveHead] using hh)
                  exact ⟨qf, hqf, by simpa [optToList, hi] using NormFST.Run.step he htr⟩
              | some a =>
                  simp only [hi, List.mem_singleton] at hsm; subst hsm; dsimp only at *
                  have hqq : e.src = q := hsrc_eq s hsrc hs_mem; subst hqq
                  cases u₂ with
                  | nil => subst hu; rw [hh, readCirc_headAt_end_of_eq (by simp)] at hsym; cases hsym
                  | cons b rest =>
                      subst hu; rw [hh, readCirc_headAt_cons] at hsym; injection hsym with hba; subst hba
                      obtain ⟨qf, hqf, htr⟩ := ihq e.dst (u₁ ++ [b]) rest (by simp) (Or.inr rfl)
                        (by rw [hh]; exact moveHead_right_headAt_cons u₁ b rest)
                      exact ⟨qf, hqf, by simpa [optToList, hi] using NormFST.Run.step he htr⟩
            · exact hacc_nil hqf (hsrc_eq (.hold qf) hsrc (Or.inl rfl)) rfl rfl
            · exact hacc_nil hqf (hsrc_eq (.adv qf) hsrc (Or.inr rfl)) rfl rfl
    exact (hgen (P.initCfg u) (P.acceptCfg u) v hr rfl rfl).1 rfl rfl
  · rintro ⟨q₀, hq₀, qf, hqf, htr⟩
    have hrun : ∀ {q₁ q₃ u₂ v'}, T.Run q₁ q₃ u₂ v' → q₃ = qf →
        ∀ (u₁ : List α), u = u₁ ++ u₂ → ∀ (s : NormZeroState Q), (s = .hold q₁ ∨ s = .adv q₁) →
        P.Run u ⟨s, [], headAt u u₁.length⟩ (P.acceptCfg u) v' := by
      intro q₁ q₃ u₂ v' hr_t
      induction hr_t with
      | nil q =>
          intro hqf_eq u₁ hu s hs_st; subst hqf_eq; subst hu
          have he : PebTrans.mk s none .tt .nop [] .accept ∈ P.trans := by
            simp only [P, normFSTToZeroPT, List.mem_append, List.mem_flatMap]
            right; exact ⟨q, hqf, by rcases hs_st with rfl | rfl <;> simp⟩
          exact PebTransducer.Run.single ⟨he, rfl, readCirc_headAt_end_of_eq (by simp),
            by simp [PebTransducer.enabledAt, PebTest.sat, PebOp.enabled],
            by simp [P, normFSTToZeroPT, PebTransducer.acceptCfg, PebOp.applyFin, moveHead,
              headAt_end_of_eq (u := u₁ ++ []) (i := u₁.length) (by simp)]⟩
      | @step q₁ q₂ q₃ a b w₁ w₂ he_t _ ih =>
          intro hqf_eq u₁ hu s hs_st
          have hs_mem : s ∈ [NormZeroState.hold q₁, .adv q₁] := by rcases hs_st with rfl | rfl <;> simp
          cases a with
          | none =>
              simp only [optToList, List.nil_append] at hu ⊢
              let sym := readCirc u (headAt u u₁.length)
              have hsym_mem : sym ∈ none :: alphaList.map some := by
                cases hsym : sym with
                | none => simp
                | some x => simp only [List.mem_cons, List.mem_map]; right; exact ⟨x, hAlpha x, rfl⟩
              have he : PebTrans.mk s sym .tt .nop (optToList b) (.hold q₂) ∈ P.trans := by
                simp only [P, normFSTToZeroPT, List.mem_append, List.mem_flatMap]
                left; right; exact ⟨⟨q₁, none, b, q₂⟩, he_t, s, hs_mem, List.mem_map.mpr ⟨sym, hsym_mem, rfl⟩⟩
              exact PebTransducer.Run.step ⟨he, rfl, rfl,
                by simp [PebTransducer.enabledAt, PebTest.sat, PebOp.enabled],
                by simp [P, normFSTToZeroPT, PebOp.applyFin, moveHead]⟩ (ih hqf_eq u₁ hu (.hold q₂) (Or.inl rfl))
          | some x =>
              simp only [optToList, List.cons_append] at hu; subst hu
              have he : PebTrans.mk s (some x) .tt .nop (optToList b) (.adv q₂) ∈ P.trans := by
                simp only [P, normFSTToZeroPT, List.mem_append, List.mem_flatMap]
                left; right; exact ⟨⟨q₁, some x, b, q₂⟩, he_t, s, hs_mem, List.mem_singleton.mpr rfl⟩
              exact PebTransducer.Run.step ⟨he, rfl, readCirc_headAt_cons u₁ x w₁,
                by simp [PebTransducer.enabledAt, PebTest.sat, PebOp.enabled],
                by simp [P, normFSTToZeroPT, PebOp.applyFin, moveHead_right_headAt_cons]⟩
                (ih hqf_eq (u₁ ++ [x]) (by simp) (.adv q₂) (Or.inr rfl))
    have h0 : P.Step u (P.initCfg u) ⟨.init, none, .tt, .nop, [], .adv q₀⟩ ⟨.adv q₀, [], headAt u 0⟩ :=
      ⟨by simp only [P, normFSTToZeroPT, List.mem_append, List.mem_map]; left; left; exact ⟨q₀, hq₀, rfl⟩,
        rfl, (readCirc_eq_none_iff u (P.initCfg u).head).mpr rfl,
        by simp [P, normFSTToZeroPT, PebTransducer.initCfg, PebTransducer.enabledAt, PebTest.sat, PebOp.enabled],
        by simp [P, normFSTToZeroPT, PebTransducer.initCfg, PebOp.applyFin, moveHead_right_zero_headAt]⟩
    exact PebTransducer.Run.step h0 (hrun htr rfl ([] : List α) rfl (.adv q₀) (Or.inr rfl))

end PNP.ReversiblePebbleTransducerCore


