/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

/-!
# Sipser (1980) Configuration Trees, Normalized Accepting Halting, and In-Place Predecessor Search

This module develops the foundational deterministic space-bounded machine model and configuration-tree
infrastructure for Michael Sipser, *Halting space-bounded computations*, *Theoretical Computer Science*
10(3):335–338 (1980), `doi:10.1016/0304-3975(80)90053-5` (preliminary version FOCS 1978, pp. 73–74,
`doi:10.1109/sfcs.1978.18`):

1. **Computable Finite Enumerations (`FinEnum`, `Section 1`):**
   Computable bijections `α ≃ Fin card` (`0 < card`) supporting decidable equality, mixed-radix
   ranking, and in-place odometer enumeration without `Classical.choice`.
2. **Deterministic Space-Bounded Machines (`SpaceTM`, `FullCfg`, `Section 2`):**
   Two-way read-only input tape with left/right endmarkers (`leftEnd`, `bit`, `rightEnd`), finite
   work-tape alphabet `Γ`, finite control set `Q`, halting predicate `halt : Q → Option Bool`,
   and full unbounded small-step semantics (`fullStep`, `fullRun`, `Accepts`, `Halts`, `SpaceBounded`).
3. **Normalized Accepting Halting Configuration (`normalizeSpaceTM`, `Section 3`):**
   An explicit `SpaceTM` compiler that inserts a work-tape left-endmarker and visited-cell flags,
   and upon acceptance rewinds the input head to `0`, scans to the rightmost visited work cell,
   erases the entire work tape back to blank, and halts in a unique normalized configuration `c_acc`
   with at most `+ 2` extra work cells (`normalizeSpaceTM_accepts_iff`, `normalizeSpaceTM_spaceBounded`).
4. **Fixed-Space Configuration Graphs & Odometer Predecessor Search (`Cfg`, `cfgRank`, `nextCfg`,
   `firstPred`, `nextSibling`, `Section 4`):**
   Fixed-width configurations `Cfg Q Γ n s`, mixed-radix rank bijection `Cfg ≃ Fin (cfgCard)`,
   in-place `O(s)`-space lexicographic odometer `nextCfg`, tail-recursive search `findFrom`, and
   local predecessor/sibling enumeration `firstPred` / `nextSibling` storing no stack or visited set.
5. **Exact Backward Reachability Tree Structure (`ReachTree`, `AccTree`, `Section 5`):**
   For any finite deterministic partial transition map `step : C → Option C` and sink `root`
   (`step root = none`), proves unconditionally that `ReachTree step root` is acyclic, every node
   has a unique path length `distToRoot` to `root`, and `distToRoot` decreases strictly along `step`.
-/

set_option autoImplicit false

namespace PNP.Sipser80ConfigTreeCore

/-! ## Section 1: Computable Finite Enumerations -/

/-- Computable finite enumeration witnessing a bijection `α ≃ Fin card` with `0 < card`. -/
class FinEnum (α : Type) where
  -- Cardinality of `α`.
  card : Nat
  -- Witness that `α` is nonempty.
  card_pos : 0 < card
  -- Computable encoding into `Fin card`.
  toFin : α → Fin card
  -- Computable decoding from `Fin card`.
  ofFin : Fin card → α
  -- Left inverse law.
  left_inv : ∀ a, ofFin (toFin a) = a
  -- Right inverse law.
  right_inv : ∀ i, toFin (ofFin i) = i

namespace FinEnum

/-- `toFin` is injective. -/
theorem toFin_inj {α : Type} [FinEnum α] {a b : α} (h : toFin a = toFin b) : a = b := by
  have h' := congrArg ofFin h
  simpa only [left_inv] using h'

/-- `ofFin` is injective. -/
theorem ofFin_inj {α : Type} [FinEnum α] {i j : Fin (card α)} (h : ofFin i = ofFin j) : i = j := by
  have h' := congrArg toFin h
  simpa only [right_inv] using h'

/-- Minimum element in `FinEnum` order. -/
def minElem (α : Type) [FinEnum α] : α :=
  ofFin ⟨0, card_pos⟩

/-- `toFin (minElem α)` has value `0`. -/
@[simp] theorem toFin_minElem (α : Type) [FinEnum α] : (toFin (minElem α)).val = 0 := by
  simp [minElem, right_inv]

/-- Next element in `FinEnum` order, or `none` if `a` is maximal. -/
def nextElem {α : Type} [FinEnum α] (a : α) : Option α :=
  if h : (toFin a).val + 1 < card α then some (ofFin ⟨(toFin a).val + 1, h⟩) else none

/-- When `nextElem a = some b`, `(toFin b).val = (toFin a).val + 1`. -/
theorem toFin_nextElem_some {α : Type} [FinEnum α] {a b : α} (h : nextElem a = some b) :
    (toFin b).val = (toFin a).val + 1 := by
  unfold nextElem at h
  split at h
  · cases h
    simp [right_inv]
  · cases h

/-- `nextElem a = none` iff `(toFin a).val + 1 = card α`. -/
theorem nextElem_none_iff {α : Type} [FinEnum α] (a : α) :
    nextElem a = none ↔ (toFin a).val + 1 = card α := by
  unfold nextElem
  have hlt := (toFin a).isLt
  split <;> rename_i h
  · constructor
    · intro hc; cases hc
    · intro heq; omega
  · constructor
    · intro _; omega
    · intro _; rfl

/-- `FinEnum` instance for nonempty `Fin (n + 1)`. -/
instance instFinSucc (n : Nat) : FinEnum (Fin (n + 1)) where
  card := n + 1
  card_pos := Nat.succ_pos n
  toFin := id
  ofFin := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- `FinEnum` instance for `Bool`. -/
instance instBool : FinEnum Bool where
  card := 2
  card_pos := by decide
  toFin b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  ofFin i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    rcases v with _ | _ | k
    · rfl
    · rfl
    · omega

/-- Construct a `Fintype` instance from `FinEnum`. -/
@[instance_reducible] def toFintype (α : Type) [FinEnum α] [DecidableEq α] : Fintype α :=
  Fintype.ofBijective (ofFin (α := α))
    ⟨fun _ _ h => ofFin_inj h, fun a => ⟨toFin a, left_inv a⟩⟩

/-- Cardinality under `FinEnum.toFintype` equals `FinEnum.card`. -/
theorem card_toFintype (α : Type) [FinEnum α] [DecidableEq α] :
    @Fintype.card α (toFintype α) = card α := by
  let _ := toFintype α
  have h : Fintype.card (Fin (card α)) = Fintype.card α :=
    Fintype.card_of_bijective
      ⟨fun _ _ h => ofFin_inj (α := α) h, fun a => ⟨toFin (α := α) a, left_inv (α := α) a⟩⟩
  rw [← h, Fintype.card_fin]

end FinEnum

/-! ## Section 2: Concrete Deterministic Space-Bounded Machines -/

/-- Head movement directions on input and work tapes. -/
inductive Dir where
  -- Move one cell left (saturating at cell `0`).
  | left
  -- Stay on the current cell.
  | stay
  -- Move one cell right.
  | right
  deriving DecidableEq, Repr

/-- Symbols read from the read-only input tape (with explicit left/right endmarkers). -/
inductive InSym where
  -- Left input-tape endmarker at index `0`.
  | leftEnd
  -- Input bit `b` at index `1 ≤ i ≤ |x|`.
  | bit (b : Bool)
  -- Right input-tape endmarker at index `|x| + 1`.
  | rightEnd
  deriving DecidableEq, Repr

/-- Read the input tape of `x` at head position `i : Fin (x.length + 2)`. -/
def readInput (x : List Bool) (i : Fin (x.length + 2)) : InSym :=
  if h0 : i.val = 0 then .leftEnd
  else if h1 : i.val ≤ x.length then .bit (x[i.val - 1]'(by omega))
  else .rightEnd

/-- Move the input head across `Fin (n + 2)` (clamped at `0` and `n + 1`). -/
def moveInput (n : Nat) (d : Dir) (i : Fin (n + 2)) : Fin (n + 2) :=
  match d with
  | .left => ⟨i.val - 1, by omega⟩
  | .stay => i
  | .right => if h : i.val + 1 < n + 2 then ⟨i.val + 1, h⟩ else i

/-- Deterministic space-bounded Turing machine with a two-way read-only input tape and one
semi-infinite read/write work tape over `Γ`. -/
structure SpaceTM (Q Γ : Type) where
  -- Initial control state.
  start : Q
  -- Halting status: `some true` accepts, `some false` rejects, `none` continues running.
  halt : Q → Option Bool
  -- Blank symbol filling unvisited work-tape cells.
  blank : Γ
  -- Deterministic transition function `(state, inputSym, workSym) ↦ (q', writeSym, di, dw)`.
  δ : Q → InSym → Γ → Q × Γ × Dir × Dir

/-- Write `a` at cell `i` of a work tape, padding omitted trailing blanks with `blank`. -/
def writeAt {Γ : Type} (blank : Γ) (l : List Γ) (i : Nat) (a : Γ) : List Γ :=
  (l ++ List.replicate (i + 1 - l.length) blank).set i a

/-- Length invariant for `writeAt`. -/
theorem writeAt_length {Γ : Type} (blank : Γ) (l : List Γ) (i : Nat) (a : Γ) :
    (writeAt blank l i a).length = max l.length (i + 1) := by
  simp only [writeAt, List.length_set, List.length_append, List.length_replicate]
  omega

/-- Cell lookup invariant for `writeAt`. -/
theorem writeAt_getD {Γ : Type} (blank : Γ) (l : List Γ) (i j : Nat) (a : Γ) :
    (writeAt blank l i a).getD j blank = if j = i then a else l.getD j blank := by
  unfold writeAt
  have hlen : (l ++ List.replicate (i + 1 - l.length) blank).length = max l.length (i + 1) := by
    simp [List.length_append, List.length_replicate]; omega
  simp only [List.getD_eq_getElem?_getD]
  by_cases hj : j = i
  · subst hj
    have hjlt : j < (l ++ List.replicate (j + 1 - l.length) blank).length := by omega
    simp only [↓reduceIte, List.getElem?_set_self hjlt, Option.getD_some]
  · simp only [hj, ↓reduceIte, List.getElem?_set_ne (Ne.symm hj)]
    by_cases hjl : j < l.length
    · rw [List.getElem?_append_left hjl]
    · have h1 : l[j]? = none := List.getElem?_eq_none (by omega)
      rw [h1, Option.getD_none]
      by_cases hji : j < (l ++ List.replicate (i + 1 - l.length) blank).length
      · rw [List.getElem?_append_right (by omega)]
        simp only [List.getElem?_replicate]
        split <;> rfl
      · rw [List.getElem?_eq_none (by omega)]; rfl

/-- Unbounded full configuration of a `SpaceTM` on an input of length `n`. -/
structure FullCfg (Q Γ : Type) (n : Nat) where
  -- Current control state.
  state : Q
  -- Current input-head position (`0` = left endmarker, `n + 1` = right endmarker).
  ihead : Fin (n + 2)
  -- Current work-head position.
  whead : Nat
  -- Prefix of explicitly written work-tape cells (all cells beyond it are `blank`).
  tape : List Γ
  deriving DecidableEq

/-- Initial full configuration of `M` on an input of length `n`. -/
def FullCfg.init {Q Γ : Type} (M : SpaceTM Q Γ) (n : Nat) : FullCfg Q Γ n :=
  ⟨M.start, ⟨0, Nat.succ_pos _⟩, 0, []⟩

/-- Number of work-tape cells touched or scanned by `c` (at least `1`). -/
def FullCfg.spaceUsed {Q Γ : Type} {n : Nat} (c : FullCfg Q Γ n) : Nat :=
  max c.tape.length (c.whead + 1)

/-- `FullCfg.init` uses `1` work-tape cell. -/
@[simp] theorem FullCfg.init_spaceUsed {Q Γ : Type} (M : SpaceTM Q Γ) (n : Nat) :
    (FullCfg.init M n).spaceUsed = 1 := by
  simp [FullCfg.init, FullCfg.spaceUsed]

/-- Single small step of `M` on `x` using unbounded tape; `none` iff halted. -/
def SpaceTM.fullStep {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    (c : FullCfg Q Γ x.length) : Option (FullCfg Q Γ x.length) :=
  match M.halt c.state with
  | some _ => none
  | none =>
      let tr := M.δ c.state (readInput x c.ihead) (c.tape.getD c.whead M.blank)
      let w' := match tr.2.2.2 with
        | .left => c.whead - 1
        | .stay => c.whead
        | .right => c.whead + 1
      some ⟨tr.1, moveInput x.length tr.2.2.1 c.ihead, w',
        writeAt M.blank c.tape c.whead tr.2.1⟩

/-- Padded small step keeping halted configurations fixed. -/
def SpaceTM.fullStepPad {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    (c : FullCfg Q Γ x.length) : FullCfg Q Γ x.length :=
  (M.fullStep x c).getD c

/-- Closed-form unfolding of `fullStepPad` on a non-halted configuration. -/
theorem SpaceTM.fullStepPad_none {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    {c : FullCfg Q Γ x.length} (h : M.halt c.state = none) :
    M.fullStepPad x c =
      let tr := M.δ c.state (readInput x c.ihead) (c.tape.getD c.whead M.blank)
      let w' := match tr.2.2.2 with
        | .left => c.whead - 1
        | .stay => c.whead
        | .right => c.whead + 1
      ⟨tr.1, moveInput x.length tr.2.2.1 c.ihead, w',
        writeAt M.blank c.tape c.whead tr.2.1⟩ := by
  simp [SpaceTM.fullStepPad, SpaceTM.fullStep, h]

/-- Closed-form unfolding of `fullStepPad` on a halted configuration. -/
theorem SpaceTM.fullStepPad_some {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    {c : FullCfg Q Γ x.length} {b : Bool} (h : M.halt c.state = some b) :
    M.fullStepPad x c = c := by
  simp [SpaceTM.fullStepPad, SpaceTM.fullStep, h]

/-- Configuration reached after `t` steps of `M` on `x` (halted configurations remain fixed). -/
def SpaceTM.fullRun {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) :
    Nat → FullCfg Q Γ x.length
  | 0 => FullCfg.init M x.length
  | t + 1 => M.fullStepPad x (M.fullRun x t)

/-- `M` accepts `x` if its run reaches an accepting halting state. -/
def SpaceTM.Accepts {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) : Prop :=
  ∃ t : Nat, M.halt (M.fullRun x t).state = some true

/-- `M` halts on `x` if its run reaches some halting state. -/
def SpaceTM.Halts {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) : Prop :=
  ∃ t : Nat, M.halt (M.fullRun x t).state ≠ none

/-- `M` is space-`s` bounded on `x` (`s + 1` work cells `0..s`) if every reachable
configuration uses at most `s + 1` work cells. -/
def SpaceTM.SpaceBounded {Q Γ : Type} (M : SpaceTM Q Γ) (s : Nat) (x : List Bool) : Prop :=
  ∀ t : Nat, (M.fullRun x t).spaceUsed ≤ s + 1

/-- Once `M.fullRun x t` reaches a halting state, all later configurations are identical. -/
theorem SpaceTM.fullRun_halt_stable {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    {t : Nat} {b : Bool} (hh : M.halt (M.fullRun x t).state = some b) :
    ∀ k : Nat, M.fullRun x (t + k) = M.fullRun x t := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ, SpaceTM.fullRun, ih, SpaceTM.fullStepPad_some M x hh]

/-- Additivity of iterating `fullStepPad` over `M.fullRun`. -/
theorem SpaceTM.fullRun_add {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (t k : Nat) :
    M.fullRun x (t + k) = Nat.iterate (M.fullStepPad x) k (M.fullRun x t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ, SpaceTM.fullRun, ih, Function.iterate_succ_apply']

/-- A machine cannot both accept and reject the same input. -/
theorem SpaceTM.accepts_not_reject {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    (hacc : M.Accepts x) : ¬ ∃ t : Nat, M.halt (M.fullRun x t).state = some false := by
  rintro ⟨t, ht⟩
  obtain ⟨u, hu⟩ := hacc
  rcases le_or_gt t u with hle | hgt
  · have hst := M.fullRun_halt_stable x ht (u - t)
    rw [Nat.add_sub_of_le hle] at hst
    rw [hst, ht] at hu
    cases hu
  · have hst := M.fullRun_halt_stable x hu (t - u)
    rw [Nat.add_sub_of_le hgt.le] at hst
    rw [hst, hu] at ht
    cases ht

/-! ## Section 3: Normalization of Accepting Halting Configurations -/

/-- Extended state set for `normalizeSpaceTM`, adding work-tape initialization, input-head
rewinding, work-tape right-scan, work-tape erasure, and unique accepting/rejecting states. -/
inductive NormQ (Q : Type) where
  -- Initial step writing the work-tape left endmarker at cell `0`.
  | init
  -- Simulation of original state `q`.
  | sim (q : Q)
  -- Rewind input head left to `0` (`leftEnd`) upon acceptance.
  | cleanInput
  -- Scan work tape right to the first `.unvisited` cell (`R + 1`), then step left to `R`.
  | seekWorkEnd
  -- Erase visited work cells from right to left back to `.unvisited`.
  | eraseWork
  -- Unique normalized accepting halting state.
  | acc
  -- Halting rejecting state.
  | rej
  deriving DecidableEq, Repr

/-- Extended work-tape alphabet for `normalizeSpaceTM`. -/
inductive NormΓ (Γ : Type) where
  -- Unvisited (blank) cell.
  | unvisited
  -- Left work-tape endmarker placed at cell `0`.
  | leftEnd
  -- Visited cell holding original tape symbol `g`.
  | visited (g : Γ)
  deriving DecidableEq, Repr

-- `FinEnum` instance for `NormQ Q`.
instance instFinEnumNormQ (Q : Type) [FinEnum Q] : FinEnum (NormQ Q) where
  card := FinEnum.card Q + 6
  card_pos := by omega
  toFin q := match q with
    | .init => ⟨0, by omega⟩
    | .cleanInput => ⟨1, by omega⟩
    | .seekWorkEnd => ⟨2, by omega⟩
    | .eraseWork => ⟨3, by omega⟩
    | .acc => ⟨4, by omega⟩
    | .rej => ⟨5, by omega⟩
    | .sim q => ⟨(FinEnum.toFin q).val + 6, by have := (FinEnum.toFin q).isLt; omega⟩
  ofFin i :=
    match h : i.val with
    | 0 => .init
    | 1 => .cleanInput
    | 2 => .seekWorkEnd
    | 3 => .eraseWork
    | 4 => .acc
    | 5 => .rej
    | k + 6 => .sim (FinEnum.ofFin ⟨k, by have := i.isLt; omega⟩)
  left_inv q := by
    cases q with
    | init => rfl
    | cleanInput => rfl
    | seekWorkEnd => rfl
    | eraseWork => rfl
    | acc => rfl
    | rej => rfl
    | sim q =>
        dsimp only
        rw [Fin.eta, FinEnum.left_inv]
  right_inv i := by
    rcases i with ⟨v, hv⟩
    match hv0 : v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | k + 6 =>
        dsimp only
        apply Fin.ext
        show (FinEnum.toFin (FinEnum.ofFin ⟨k, _⟩)).val + 6 = k + 6
        rw [FinEnum.right_inv]

-- `FinEnum` instance for `NormΓ Γ`.
instance instFinEnumNormΓ (Γ : Type) [FinEnum Γ] : FinEnum (NormΓ Γ) where
  card := FinEnum.card Γ + 2
  card_pos := by omega
  toFin g := match g with
    | .unvisited => ⟨0, by omega⟩
    | .leftEnd => ⟨1, by omega⟩
    | .visited g => ⟨(FinEnum.toFin g).val + 2, by have := (FinEnum.toFin g).isLt; omega⟩
  ofFin i :=
    match h : i.val with
    | 0 => .unvisited
    | 1 => .leftEnd
    | k + 2 => .visited (FinEnum.ofFin ⟨k, by have := i.isLt; omega⟩)
  left_inv g := by
    cases g with
    | unvisited => rfl
    | leftEnd => rfl
    | visited g =>
        dsimp only
        rw [Fin.eta, FinEnum.left_inv]
  right_inv i := by
    rcases i with ⟨v, hv⟩
    match hv0 : v with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
        dsimp only
        apply Fin.ext
        show (FinEnum.toFin (FinEnum.ofFin ⟨k, _⟩)).val + 2 = k + 2
        rw [FinEnum.right_inv]

/-- Normalized version of `M` that erases its entire work tape and returns both heads to `0`
before entering `.acc`. -/
def normalizeSpaceTM {Q Γ : Type} (M : SpaceTM Q Γ) : SpaceTM (NormQ Q) (NormΓ Γ) where
  start := .init
  halt
    | .acc => some true
    | .rej => some false
    | _ => none
  blank := .unvisited
  δ q inSym wSym :=
    match q with
    | .init => (.sim M.start, .leftEnd, .stay, .right)
    | .sim q₀ =>
        match wSym with
        | .leftEnd => (.sim q₀, .leftEnd, .stay, .right)
        | _ =>
            match M.halt q₀ with
            | some true => (.cleanInput, wSym, .stay, .stay)
            | some false => (.rej, wSym, .stay, .stay)
            | none =>
                let g := match wSym with
                  | .visited x => x
                  | _ => M.blank
                let tr := M.δ q₀ inSym g
                (.sim tr.1, .visited tr.2.1, tr.2.2.1, tr.2.2.2)
    | .cleanInput =>
        match inSym with
        | .leftEnd => (.seekWorkEnd, wSym, .stay, .stay)
        | _ => (.cleanInput, wSym, .left, .stay)
    | .seekWorkEnd =>
        match wSym with
        | .unvisited => (.eraseWork, .unvisited, .stay, .left)
        | _ => (.seekWorkEnd, wSym, .stay, .right)
    | .eraseWork =>
        match wSym with
        | .leftEnd => (.acc, .unvisited, .stay, .stay)
        | _ => (.eraseWork, .unvisited, .stay, .left)
    | .acc => (.acc, wSym, .stay, .stay)
    | .rej => (.rej, wSym, .stay, .stay)

/-- Simulation invariant linking a `FullCfg` of `M` to the corresponding normalized `FullCfg` of
`normalizeSpaceTM M` with work tape shifted right by `1` beyond `.leftEnd` at cell `0`. -/
private def NormSimInvR {Q Γ : Type} (M : SpaceTM Q Γ) {n : Nat} (R : Nat)
    (fc : FullCfg Q Γ n) (nc : FullCfg (NormQ Q) (NormΓ Γ) n) : Prop :=
  nc.state = .sim fc.state ∧
  nc.ihead = fc.ihead ∧
  (nc.whead = fc.whead + 1 ∨ (fc.whead = 0 ∧ nc.whead = 0)) ∧
  nc.tape.length ≤ R + 1 ∧
  fc.tape.length ≤ R ∧
  fc.whead ≤ R ∧
  nc.tape.getD 0 .unvisited = .leftEnd ∧
  (∀ i, 1 ≤ i → i ≤ R →
    ∃ g : Γ, nc.tape.getD i .unvisited = .visited g ∧ g = fc.tape.getD (i - 1) M.blank) ∧
  (∀ i, R < i → nc.tape.getD i .unvisited = .unvisited)

private theorem normSimInvR_spaceUsed {Q Γ : Type} {M : SpaceTM Q Γ} {n R : Nat}
    {fc : FullCfg Q Γ n} {nc : FullCfg (NormQ Q) (NormΓ Γ) n}
    (h : NormSimInvR M R fc nc) : nc.spaceUsed ≤ R + 2 := by
  obtain ⟨_, _, hwh, hlen, _, hfw, _⟩ := h
  simp only [FullCfg.spaceUsed]
  rcases hwh with h1 | ⟨_, h2⟩ <;> omega

private theorem norm_after_init {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) :
    NormSimInvR M 0 (FullCfg.init M x.length) ((normalizeSpaceTM M).fullRun x 1) := by
  have h1 : (normalizeSpaceTM M).fullRun x 1 =
      ⟨.sim M.start, ⟨0, Nat.succ_pos _⟩, 1, [.leftEnd]⟩ := by
    rw [SpaceTM.fullRun, SpaceTM.fullRun, SpaceTM.fullStepPad_none _ _ rfl]
    rfl
  rw [h1]
  refine ⟨rfl, rfl, Or.inl rfl, le_rfl, Nat.le_refl 0, Nat.le_refl 0, rfl,
    fun i hi1 hi0 => by omega, fun i hi => ?_⟩
  rcases i with _ | i
  · omega
  · rfl

private theorem norm_step_nz {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) {R : Nat}
    {fc : FullCfg Q Γ x.length} {nc : FullCfg (NormQ Q) (NormΓ Γ) x.length}
    (hst : nc.state = .sim fc.state) (hih : nc.ihead = fc.ihead)
    (hwh : nc.whead = fc.whead + 1) (hlen : nc.tape.length ≤ R + 1)
    (hfl : fc.tape.length ≤ R) (hfw : fc.whead ≤ R)
    (hc0 : nc.tape.getD 0 .unvisited = .leftEnd)
    (hvis : ∀ i, 1 ≤ i → i ≤ R →
      ∃ g : Γ, nc.tape.getD i .unvisited = .visited g ∧ g = fc.tape.getD (i - 1) M.blank)
    (htail : ∀ i, R < i → nc.tape.getD i .unvisited = .unvisited)
    (hrun : M.halt fc.state = none) :
    NormSimInvR M (max R (fc.whead + 1)) (M.fullStepPad x fc)
      ((normalizeSpaceTM M).fullStepPad x nc) := by
  have hw_sym : ∃ g : Γ,
      (nc.tape.getD nc.whead .unvisited = .visited g ∨
        (nc.tape.getD nc.whead .unvisited = .unvisited ∧ g = M.blank)) ∧
      g = fc.tape.getD fc.whead M.blank := by
    rw [hwh]
    by_cases hle : fc.whead + 1 ≤ R
    · obtain ⟨g, hg1, hg2⟩ := hvis (fc.whead + 1) (by omega) hle
      exact ⟨g, Or.inl hg1, by simpa using hg2⟩
    · have hgt : R < fc.whead + 1 := by omega
      have hnone : fc.tape.length ≤ fc.whead := by omega
      have hf : fc.tape.getD fc.whead M.blank = M.blank := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hnone]
      exact ⟨M.blank, Or.inr ⟨htail (fc.whead + 1) hgt, rfl⟩, hf.symm⟩
  obtain ⟨g, hgsym, hgval⟩ := hw_sym
  have hδ_eq : (normalizeSpaceTM M).δ nc.state (readInput x nc.ihead)
      (nc.tape.getD nc.whead .unvisited) =
      let tr := M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)
      (.sim tr.1, .visited tr.2.1, tr.2.2.1, tr.2.2.2) := by
    rw [hst, hih]
    dsimp only [normalizeSpaceTM]
    rcases hgsym with h1 | ⟨h1, h2⟩
    · rw [h1, hrun, hgval]
    · rw [h1, hrun, ← hgval, h2]
  have hh_nc : (normalizeSpaceTM M).halt nc.state = none := by rw [hst]; rfl
  have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
  have hstep_nc := SpaceTM.fullStepPad_none (normalizeSpaceTM M) x hh_nc
  simp only [hbl] at hstep_nc
  rw [hδ_eq] at hstep_nc
  have hstep_fc := SpaceTM.fullStepPad_none M x hrun
  rw [hstep_nc, hstep_fc]
  dsimp only
  set tr := M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)
  refine ⟨rfl, by rw [hih], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases tr.2.2.2 <;> simp only
    · cases hw0 : fc.whead with
      | zero => exact Or.inr ⟨rfl, by simp only [hwh, hw0]⟩
      | succ k => exact Or.inl (by simp only [Nat.add_sub_cancel, hwh, hw0])
    · exact Or.inl (by rw [hwh])
    · exact Or.inl (by rw [hwh])
  · rw [writeAt_length, hwh]; omega
  · rw [writeAt_length]; omega
  · cases tr.2.2.2
    · exact le_trans (Nat.sub_le _ _) (le_trans hfw (le_max_left _ _))
    · exact le_trans hfw (le_max_left _ _)
    · exact le_max_right _ _
  · have h0ne : (0 : Nat) ≠ nc.whead := by omega
    rw [writeAt_getD]; simp only [h0ne, ↓reduceIte, hc0]
  · intro i hi1 hiR
    rw [writeAt_getD, writeAt_getD]
    by_cases hiw : i = nc.whead
    · have hfi : i - 1 = fc.whead := by omega
      exact ⟨tr.2.1, by simp only [hiw, ↓reduceIte], by simp only [hfi, ↓reduceIte]⟩
    · have hfi : i - 1 ≠ fc.whead := by omega
      have hiR0 : i ≤ R := by omega
      obtain ⟨g0, hg0, hg1⟩ := hvis i hi1 hiR0
      exact ⟨g0, by simp only [hiw, ↓reduceIte, hg0], by simp only [hfi, ↓reduceIte, hg1]⟩
  · intro i hiR
    rw [writeAt_getD]
    have hne : i ≠ nc.whead := by omega
    have hiR0 : R < i := by omega
    simp only [hne, ↓reduceIte, htail i hiR0]

private theorem norm_step_bounce {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) {R : Nat}
    {fc : FullCfg Q Γ x.length} {nc : FullCfg (NormQ Q) (NormΓ Γ) x.length}
    (hst : nc.state = .sim fc.state) (hih : nc.ihead = fc.ihead)
    (hfw0 : fc.whead = 0) (hwh0 : nc.whead = 0)
    (hlen : nc.tape.length ≤ R + 1) (hfl : fc.tape.length ≤ R) (hfw : fc.whead ≤ R)
    (hc0 : nc.tape.getD 0 .unvisited = .leftEnd)
    (hvis : ∀ i, 1 ≤ i → i ≤ R →
      ∃ g : Γ, nc.tape.getD i .unvisited = .visited g ∧ g = fc.tape.getD (i - 1) M.blank)
    (htail : ∀ i, R < i → nc.tape.getD i .unvisited = .unvisited) :
    NormSimInvR M R fc ((normalizeSpaceTM M).fullStepPad x nc) ∧
      ((normalizeSpaceTM M).fullStepPad x nc).whead = fc.whead + 1 := by
  have hh_nc : (normalizeSpaceTM M).halt nc.state = none := by rw [hst]; rfl
  have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
  have hbounce : (normalizeSpaceTM M).fullStepPad x nc =
      ⟨.sim fc.state, nc.ihead, 1, writeAt .unvisited nc.tape 0 .leftEnd⟩ := by
    rw [SpaceTM.fullStepPad_none (normalizeSpaceTM M) x hh_nc]
    simp only [hbl]
    rw [hst, hwh0, hc0]
    rfl
  rw [hbounce]
  refine ⟨⟨rfl, hih, Or.inl (by simp [hfw0]), by rw [writeAt_length]; omega, hfl, hfw,
    by rw [writeAt_getD]; simp only [↓reduceIte], fun i hi1 hiR => ?_, fun i hiR => ?_⟩,
    by simp [hfw0]⟩
  · have hne : i ≠ 0 := by omega
    obtain ⟨g, hg1, hg2⟩ := hvis i hi1 hiR
    exact ⟨g, by rw [writeAt_getD]; simp only [hne, ↓reduceIte, hg1], hg2⟩
  · have hne : i ≠ 0 := by omega
    rw [writeAt_getD]; simp only [hne, ↓reduceIte, htail i hiR]

private theorem norm_cleanInput_to_seek {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (R : Nat) :
    ∀ (k : Nat) (nc : FullCfg (NormQ Q) (NormΓ Γ) x.length),
      nc.ihead.val = k →
      nc.state = .cleanInput →
      1 ≤ nc.whead → nc.whead ≤ R + 1 → nc.tape.length ≤ R + 2 →
      nc.tape.getD 0 .unvisited = .leftEnd →
      (∀ i, 1 ≤ i → i ≤ R → ∃ g, nc.tape.getD i .unvisited = .visited g) →
      (∀ i, R < i → nc.tape.getD i .unvisited = .unvisited) →
      ∃ nc', nc' = Nat.iterate ((normalizeSpaceTM M).fullStepPad x) (k + 1) nc ∧
        nc'.state = .seekWorkEnd ∧ nc'.ihead = ⟨0, Nat.succ_pos _⟩ ∧
        1 ≤ nc'.whead ∧ nc'.whead ≤ R + 1 ∧ nc'.tape.length ≤ R + 2 ∧
        nc'.tape.getD 0 .unvisited = .leftEnd ∧
        (∀ i, 1 ≤ i → i ≤ R → ∃ g, nc'.tape.getD i .unvisited = .visited g) ∧
        (∀ i, R < i → nc'.tape.getD i .unvisited = .unvisited) ∧
        (∀ j ≤ k + 1, (Nat.iterate ((normalizeSpaceTM M).fullStepPad x) j nc).spaceUsed ≤ R + 2) := by
  intro k
  induction k with
  | zero =>
      intro nc hih hst hw1 hwr hl hc0 hv ht
      have hih0 : nc.ihead = ⟨0, Nat.succ_pos _⟩ := Fin.ext hih
      have hh : (normalizeSpaceTM M).halt nc.state = none := by rw [hst]; rfl
      have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
      have hstep : (normalizeSpaceTM M).fullStepPad x nc =
          ⟨.seekWorkEnd, ⟨0, Nat.succ_pos _⟩, nc.whead,
            writeAt .unvisited nc.tape nc.whead (nc.tape.getD nc.whead .unvisited)⟩ := by
        rw [SpaceTM.fullStepPad_none _ _ hh]
        simp only [hbl]
        rw [hst, hih0]
        rfl
      refine ⟨(normalizeSpaceTM M).fullStepPad x nc, rfl, by rw [hstep], by rw [hstep],
        by rw [hstep]; exact hw1, by rw [hstep]; exact hwr,
        by rw [hstep, writeAt_length]; omega,
        by
          have h0ne : (0 : Nat) ≠ nc.whead := by omega
          rw [hstep, writeAt_getD]; simp only [h0ne, ↓reduceIte, hc0],
        fun i hi1 hiR => by
          obtain ⟨g, hg⟩ := hv i hi1 hiR
          refine ⟨g, ?_⟩
          rw [hstep, writeAt_getD]
          by_cases hiw : i = nc.whead
          · simp only [hiw, ↓reduceIte]; rw [← hiw, hg]
          · simp only [hiw, ↓reduceIte, hg],
        fun i hiR => by
          rw [hstep, writeAt_getD]
          by_cases hiw : i = nc.whead
          · simp only [hiw, ↓reduceIte]; rw [← hiw]; exact ht i hiR
          · simp only [hiw, ↓reduceIte]; exact ht i hiR,
        fun j hj => ?_⟩
      rcases j with _ | _ | j
      · simp [FullCfg.spaceUsed]; omega
      · rw [Function.iterate_one, hstep]; simp [FullCfg.spaceUsed, writeAt_length]; omega
      · omega
  | succ k ih =>
      intro nc hih hst hw1 hwr hl hc0 hv ht
      have hin : readInput x nc.ihead ≠ .leftEnd := by
        intro h
        unfold readInput at h
        simp only [show nc.ihead.val ≠ 0 by omega, ↓reduceDIte] at h
        split at h <;> cases h
      have hh : (normalizeSpaceTM M).halt nc.state = none := by rw [hst]; rfl
      have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
      have hstep : (normalizeSpaceTM M).fullStepPad x nc =
          ⟨.cleanInput, ⟨k, by have := nc.ihead.isLt; omega⟩, nc.whead,
            writeAt .unvisited nc.tape nc.whead (nc.tape.getD nc.whead .unvisited)⟩ := by
        rw [SpaceTM.fullStepPad_none _ _ hh]
        simp only [hbl]
        rw [hst]
        dsimp only [normalizeSpaceTM]
        cases hri : readInput x nc.ihead with
        | leftEnd => exact absurd hri hin
        | bit _ => simp [moveInput, hih]
        | rightEnd => simp [moveInput, hih]
      obtain ⟨nc', hnc', h1, h2, h3, h4, h5, h6, h7, h8, hsp⟩ :=
        ih ((normalizeSpaceTM M).fullStepPad x nc)
          (by rw [hstep]) (by rw [hstep]) (by rw [hstep]; exact hw1) (by rw [hstep]; exact hwr)
          (by rw [hstep, writeAt_length]; omega)
          (by
            have h0ne : (0 : Nat) ≠ nc.whead := by omega
            rw [hstep, writeAt_getD]; simp only [h0ne, ↓reduceIte, hc0])
          (fun i hi1 hiR => by
            obtain ⟨g, hg⟩ := hv i hi1 hiR
            refine ⟨g, ?_⟩
            rw [hstep, writeAt_getD]
            by_cases hiw : i = nc.whead
            · simp only [hiw, ↓reduceIte]; rw [← hiw, hg]
            · simp only [hiw, ↓reduceIte, hg])
          (fun i hiR => by
            rw [hstep, writeAt_getD]
            by_cases hiw : i = nc.whead
            · simp only [hiw, ↓reduceIte]; rw [← hiw]; exact ht i hiR
            · simp only [hiw, ↓reduceIte]; exact ht i hiR)
      refine ⟨nc', ?_, h1, h2, h3, h4, h5, h6, h7, h8, fun j hj => ?_⟩
      · rw [Nat.add_right_comm, Function.iterate_succ_apply, hnc']
      · rcases j with _ | j
        · simp [FullCfg.spaceUsed]; omega
        · rw [Function.iterate_succ_apply]
          exact hsp j (by omega)

private theorem norm_seekWorkEnd_to_erase {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (R : Nat) :
    ∀ (m : Nat) (nc : FullCfg (NormQ Q) (NormΓ Γ) x.length),
      m = R + 1 - nc.whead →
      nc.state = .seekWorkEnd → nc.ihead = ⟨0, Nat.succ_pos _⟩ →
      1 ≤ nc.whead → nc.whead ≤ R + 1 → nc.tape.length ≤ R + 2 →
      nc.tape.getD 0 .unvisited = .leftEnd →
      (∀ i, 1 ≤ i → i ≤ R → ∃ g, nc.tape.getD i .unvisited = .visited g) →
      (∀ i, R < i → nc.tape.getD i .unvisited = .unvisited) →
      ∃ nc', nc' = Nat.iterate ((normalizeSpaceTM M).fullStepPad x) (m + 1) nc ∧
        nc'.state = .eraseWork ∧ nc'.ihead = ⟨0, Nat.succ_pos _⟩ ∧
        nc'.whead = R ∧ nc'.tape.length ≤ R + 2 ∧
        nc'.tape.getD 0 .unvisited = .leftEnd ∧
        (∀ i, 1 ≤ i → i ≤ R → ∃ g, nc'.tape.getD i .unvisited = .visited g) ∧
        (∀ i, R < i → nc'.tape.getD i .unvisited = .unvisited) ∧
        (∀ j ≤ m + 1, (Nat.iterate ((normalizeSpaceTM M).fullStepPad x) j nc).spaceUsed ≤ R + 2) := by
  intro m
  induction m with
  | zero =>
      intro nc hm hst hih hw1 hwr hl hc0 hv ht
      have hw_eq : nc.whead = R + 1 := by omega
      have hws : nc.tape.getD nc.whead .unvisited = .unvisited := ht _ (by omega)
      have hh : (normalizeSpaceTM M).halt nc.state = none := by rw [hst]; rfl
      have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
      have hstep : (normalizeSpaceTM M).fullStepPad x nc =
          ⟨.eraseWork, ⟨0, Nat.succ_pos _⟩, R,
            writeAt .unvisited nc.tape (R + 1) .unvisited⟩ := by
        rw [SpaceTM.fullStepPad_none _ _ hh]
        simp only [hbl]
        rw [hst, hih, hws, hw_eq]
        rfl
      refine ⟨(normalizeSpaceTM M).fullStepPad x nc, rfl, by rw [hstep], by rw [hstep],
        by rw [hstep], by rw [hstep, writeAt_length]; omega,
        by
          have h0ne : (0 : Nat) ≠ R + 1 := by omega
          rw [hstep, writeAt_getD]; simp only [h0ne, ↓reduceIte, hc0],
        fun i hi1 hiR => by
          obtain ⟨g, hg⟩ := hv i hi1 hiR
          have hne : i ≠ R + 1 := by omega
          exact ⟨g, by rw [hstep, writeAt_getD]; simp only [hne, ↓reduceIte, hg]⟩,
        fun i hiR => by
          rw [hstep, writeAt_getD]
          by_cases heq : i = R + 1
          · simp only [heq, ↓reduceIte]
          · simp only [heq, ↓reduceIte]; exact ht i hiR,
        fun j hj => ?_⟩
      rcases j with _ | _ | j
      · simp [FullCfg.spaceUsed]; omega
      · rw [Function.iterate_one, hstep]; simp [FullCfg.spaceUsed, writeAt_length]; omega
      · omega
  | succ m ih =>
      intro nc hm hst hih hw1 hwr hl hc0 hv ht
      have hwle : nc.whead ≤ R := by omega
      obtain ⟨g, hg⟩ := hv nc.whead hw1 hwle
      have hh : (normalizeSpaceTM M).halt nc.state = none := by rw [hst]; rfl
      have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
      have hstep : (normalizeSpaceTM M).fullStepPad x nc =
          ⟨.seekWorkEnd, ⟨0, Nat.succ_pos _⟩, nc.whead + 1,
            writeAt .unvisited nc.tape nc.whead (.visited g)⟩ := by
        rw [SpaceTM.fullStepPad_none _ _ hh]
        simp only [hbl]
        rw [hst, hih, hg]
        rfl
      obtain ⟨nc', hnc', h1, h2, h3, h4, h5, h6, h7, hsp⟩ :=
        ih ((normalizeSpaceTM M).fullStepPad x nc)
          (by rw [hstep]; dsimp only; omega) (by rw [hstep]) (by rw [hstep])
          (by rw [hstep]; dsimp only; omega)
          (by rw [hstep]; dsimp only; omega) (by rw [hstep, writeAt_length]; omega)
          (by
            have h0ne : (0 : Nat) ≠ nc.whead := by omega
            rw [hstep, writeAt_getD]; simp only [h0ne, ↓reduceIte, hc0])
          (fun i hi1 hiR => by
            rw [hstep, writeAt_getD]
            by_cases hiw : i = nc.whead
            · exact ⟨g, by simp only [hiw, ↓reduceIte]⟩
            · obtain ⟨g0, hg0⟩ := hv i hi1 hiR
              exact ⟨g0, by simp only [hiw, ↓reduceIte, hg0]⟩)
          (fun i hiR => by
            have hne : i ≠ nc.whead := by omega
            rw [hstep, writeAt_getD]
            simp only [hne, ↓reduceIte]; exact ht i hiR)
      refine ⟨nc', ?_, h1, h2, h3, h4, h5, h6, h7, fun j hj => ?_⟩
      · rw [Nat.add_right_comm, Function.iterate_succ_apply, hnc']
      · rcases j with _ | j
        · simp [FullCfg.spaceUsed]; omega
        · rw [Function.iterate_succ_apply]
          exact hsp j (by omega)

private theorem norm_eraseWork_to_acc {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (R : Nat) :
    ∀ (w : Nat) (nc : FullCfg (NormQ Q) (NormΓ Γ) x.length),
      nc.whead = w → w ≤ R →
      nc.state = .eraseWork → nc.ihead = ⟨0, Nat.succ_pos _⟩ →
      nc.tape.length ≤ R + 2 →
      nc.tape.getD 0 .unvisited = .leftEnd →
      (∀ i, 1 ≤ i → i ≤ w → ∃ g, nc.tape.getD i .unvisited = .visited g) →
      (∀ i, w < i → nc.tape.getD i .unvisited = .unvisited) →
      ∃ nc', nc' = Nat.iterate ((normalizeSpaceTM M).fullStepPad x) (w + 1) nc ∧
        nc'.state = .acc ∧ nc'.ihead = ⟨0, Nat.succ_pos _⟩ ∧ nc'.whead = 0 ∧
        nc'.tape.length ≤ R + 2 ∧ (∀ i, nc'.tape.getD i .unvisited = .unvisited) ∧
        (∀ j ≤ w + 1, (Nat.iterate ((normalizeSpaceTM M).fullStepPad x) j nc).spaceUsed ≤ R + 2) := by
  intro w
  induction w with
  | zero =>
      intro nc hw _ hst hih hl hc0 _ ht
      have hh : (normalizeSpaceTM M).halt nc.state = none := by rw [hst]; rfl
      have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
      have hstep : (normalizeSpaceTM M).fullStepPad x nc =
          ⟨.acc, ⟨0, Nat.succ_pos _⟩, 0, writeAt .unvisited nc.tape 0 .unvisited⟩ := by
        rw [SpaceTM.fullStepPad_none _ _ hh]
        simp only [hbl]
        rw [hst, hih, hw, hc0]
        rfl
      refine ⟨(normalizeSpaceTM M).fullStepPad x nc, rfl, by rw [hstep], by rw [hstep],
        by rw [hstep], by rw [hstep, writeAt_length]; omega, fun i => ?_, fun j hj => ?_⟩
      · rw [hstep, writeAt_getD]
        by_cases hi0 : i = 0
        · simp only [hi0, ↓reduceIte]
        · simp only [hi0, ↓reduceIte]; exact ht i (by omega)
      · rcases j with _ | _ | j
        · simp [FullCfg.spaceUsed]; omega
        · rw [Function.iterate_one, hstep]; simp [FullCfg.spaceUsed, writeAt_length]; omega
        · omega
  | succ w ih =>
      intro nc hw hwR hst hih hl hc0 hv ht
      obtain ⟨g, hg⟩ := hv (w + 1) (by omega) le_rfl
      have hh : (normalizeSpaceTM M).halt nc.state = none := by rw [hst]; rfl
      have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
      have hstep : (normalizeSpaceTM M).fullStepPad x nc =
          ⟨.eraseWork, ⟨0, Nat.succ_pos _⟩, w,
            writeAt .unvisited nc.tape (w + 1) .unvisited⟩ := by
        rw [SpaceTM.fullStepPad_none _ _ hh]
        simp only [hbl]
        rw [hst, hih, hw, hg]
        rfl
      obtain ⟨nc', hnc', h1, h2, h3, h4, h5, hsp⟩ :=
        ih ((normalizeSpaceTM M).fullStepPad x nc)
          (by rw [hstep]) (by omega) (by rw [hstep]) (by rw [hstep])
          (by rw [hstep, writeAt_length]; omega)
          (by
            have h0ne : (0 : Nat) ≠ w + 1 := by omega
            rw [hstep, writeAt_getD]; simp only [h0ne, ↓reduceIte, hc0])
          (fun i hi1 hiw => by
            obtain ⟨g0, hg0⟩ := hv i hi1 (by omega)
            have hne : i ≠ w + 1 := by omega
            exact ⟨g0, by rw [hstep, writeAt_getD]; simp only [hne, ↓reduceIte, hg0]⟩)
          (fun i hiw => by
            rw [hstep, writeAt_getD]
            by_cases heq : i = w + 1
            · simp only [heq, ↓reduceIte]
            · simp only [heq, ↓reduceIte]; exact ht i (by omega))
      refine ⟨nc', ?_, h1, h2, h3, h4, h5, fun j hj => ?_⟩
      · rw [Nat.add_right_comm, Function.iterate_succ_apply, hnc']
      · rcases j with _ | j
        · simp [FullCfg.spaceUsed]; omega
        · rw [Function.iterate_succ_apply]
          exact hsp j (by omega)

private theorem norm_cleanup_to_acc {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) {R : Nat}
    {fc : FullCfg Q Γ x.length} {nc : FullCfg (NormQ Q) (NormΓ Γ) x.length}
    (hinv : NormSimInvR M R fc nc) (hacc : M.halt fc.state = some true) :
    ∃ k : Nat,
      let fin := Nat.iterate ((normalizeSpaceTM M).fullStepPad x) k nc
      fin.state = .acc ∧ fin.ihead = ⟨0, Nat.succ_pos _⟩ ∧ fin.whead = 0 ∧
      fin.tape.length ≤ R + 2 ∧ (∀ i, fin.tape.getD i .unvisited = .unvisited) ∧
      (∀ j ≤ k, (Nat.iterate ((normalizeSpaceTM M).fullStepPad x) j nc).spaceUsed ≤ R + 2) := by
  obtain ⟨hst, hih, hwh, hlen, _, hfw, hc0, hvis, htail⟩ := hinv
  have hstep_clean : ∀ (nc' : FullCfg (NormQ Q) (NormΓ Γ) x.length),
      nc'.state = .sim fc.state → nc'.ihead = fc.ihead →
      1 ≤ nc'.whead → nc'.whead ≤ R + 1 → nc'.tape.length ≤ R + 1 →
      nc'.tape.getD 0 .unvisited = .leftEnd →
      (∀ i, 1 ≤ i → i ≤ R → ∃ g, nc'.tape.getD i .unvisited = .visited g) →
      (∀ i, R < i → nc'.tape.getD i .unvisited = .unvisited) →
      ∃ nc1, nc1 = (normalizeSpaceTM M).fullStepPad x nc' ∧
        nc1.state = .cleanInput ∧ nc1.ihead = fc.ihead ∧
        1 ≤ nc1.whead ∧ nc1.whead ≤ R + 1 ∧ nc1.tape.length ≤ R + 2 ∧
        nc1.tape.getD 0 .unvisited = .leftEnd ∧
        (∀ i, 1 ≤ i → i ≤ R → ∃ g, nc1.tape.getD i .unvisited = .visited g) ∧
        (∀ i, R < i → nc1.tape.getD i .unvisited = .unvisited) := by
    intro nc' hst' hih' hw1 hwr hl' hc0' hv' ht'
    have hws : nc'.tape.getD nc'.whead .unvisited ≠ .leftEnd := by
      by_cases hle : nc'.whead ≤ R
      · obtain ⟨g, hg⟩ := hv' nc'.whead hw1 hle; rw [hg]; simp
      · rw [ht' nc'.whead (by omega)]; simp
    have hh : (normalizeSpaceTM M).halt nc'.state = none := by rw [hst']; rfl
    have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
    have hpad : (normalizeSpaceTM M).fullStepPad x nc' =
        ⟨.cleanInput, nc'.ihead, nc'.whead,
          writeAt .unvisited nc'.tape nc'.whead (nc'.tape.getD nc'.whead .unvisited)⟩ := by
      rw [SpaceTM.fullStepPad_none _ _ hh]
      simp only [hbl]
      rw [hst']
      dsimp only [normalizeSpaceTM]
      cases hwsym : nc'.tape.getD nc'.whead .unvisited with
      | leftEnd => exact absurd hwsym hws
      | unvisited => rw [hacc]; rfl
      | visited g => rw [hacc]; rfl
    refine ⟨(normalizeSpaceTM M).fullStepPad x nc', rfl, by rw [hpad], by rw [hpad, hih'],
      by rw [hpad]; exact hw1, by rw [hpad]; exact hwr,
      by rw [hpad, writeAt_length]; omega,
      by
        have h0ne : (0 : Nat) ≠ nc'.whead := by omega
        rw [hpad, writeAt_getD]; simp only [h0ne, ↓reduceIte, hc0'],
      fun i hi1 hiR => by
        obtain ⟨g, hg⟩ := hv' i hi1 hiR
        refine ⟨g, ?_⟩
        rw [hpad, writeAt_getD]
        by_cases hiw : i = nc'.whead
        · simp only [hiw, ↓reduceIte]; rw [← hiw, hg]
        · simp only [hiw, ↓reduceIte, hg],
      fun i hiR => by
        rw [hpad, writeAt_getD]
        by_cases hiw : i = nc'.whead
        · simp only [hiw, ↓reduceIte]; rw [← hiw]; exact ht' i hiR
        · simp only [hiw, ↓reduceIte]; exact ht' i hiR⟩
  have h1 : ∃ d ≤ 2, ∃ nc1, nc1 = Nat.iterate ((normalizeSpaceTM M).fullStepPad x) d nc ∧
      nc1.state = .cleanInput ∧ nc1.ihead = fc.ihead ∧
      1 ≤ nc1.whead ∧ nc1.whead ≤ R + 1 ∧ nc1.tape.length ≤ R + 2 ∧
      nc1.tape.getD 0 .unvisited = .leftEnd ∧
      (∀ i, 1 ≤ i → i ≤ R → ∃ g, nc1.tape.getD i .unvisited = .visited g) ∧
      (∀ i, R < i → nc1.tape.getD i .unvisited = .unvisited) ∧
      (∀ j ≤ d, (Nat.iterate ((normalizeSpaceTM M).fullStepPad x) j nc).spaceUsed ≤ R + 2) := by
    rcases hwh with hwh1 | ⟨hfw0, hwh0⟩
    · obtain ⟨nc1, hnc1, hs1, hi1, hw1, hwr1, hl1, hc01, hv1, ht1⟩ :=
        hstep_clean nc hst hih (by omega) (by omega) hlen hc0
          (fun i hi1 hiR => let ⟨g, hg, _⟩ := hvis i hi1 hiR; ⟨g, hg⟩) htail
      refine ⟨1, by decide, nc1, by simpa using hnc1, hs1, hi1, hw1, hwr1, hl1, hc01, hv1, ht1, ?_⟩
      intro j hj
      rcases j with _ | _ | j
      · simp [FullCfg.spaceUsed]; omega
      · rw [Function.iterate_one, ← hnc1]; simp [FullCfg.spaceUsed]; omega
      · omega
    · have ⟨hb_inv, hb_wh⟩ := norm_step_bounce M x hst hih hfw0 hwh0 hlen ‹_› hfw hc0 hvis htail
      set nc_b := (normalizeSpaceTM M).fullStepPad x nc
      have ⟨hst_b, hih_b, _, hlen_b, _, _, hc0_b, hvis_b, htail_b⟩ := hb_inv
      obtain ⟨nc1, hnc1, hs1, hi1, hw1, hwr1, hl1, hc01, hv1, ht1⟩ :=
        hstep_clean nc_b hst_b hih_b (by omega) (by omega) hlen_b hc0_b
          (fun i hi1 hiR => let ⟨g, hg, _⟩ := hvis_b i hi1 hiR; ⟨g, hg⟩) htail_b
      refine ⟨2, le_rfl, nc1, ?_, hs1, hi1, hw1, hwr1, hl1, hc01, hv1, ht1, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_one]; exact hnc1
      · intro j hj
        rcases j with _ | _ | _ | j
        · simp [FullCfg.spaceUsed]; omega
        · rw [Function.iterate_one]; exact normSimInvR_spaceUsed hb_inv
        · rw [Function.iterate_succ_apply', Function.iterate_one, ← hnc1]
          simp [FullCfg.spaceUsed]; omega
        · omega
  obtain ⟨d, _, nc1, hnc1, hs1, hi1, hw1, hwr1, hl1, hc01, hv1, ht1, hsp1⟩ := h1
  obtain ⟨nc2, hnc2, hs2, hi2, hw2, hwr2, hl2, hc02, hv2, ht2, hsp2⟩ :=
    norm_cleanInput_to_seek M x R nc1.ihead.val nc1 rfl hs1 hw1 hwr1 hl1 hc01 hv1 ht1
  obtain ⟨nc3, hnc3, hs3, hi3, hw3, hl3, hc03, hv3, ht3, hsp3⟩ :=
    norm_seekWorkEnd_to_erase M x R (R + 1 - nc2.whead) nc2 rfl hs2 hi2 hw2 hwr2 hl2 hc02 hv2 ht2
  obtain ⟨nc4, hnc4, hs4, hi4, hw4, hl4, ht4, hsp4⟩ :=
    norm_eraseWork_to_acc M x R R nc3 hw3 le_rfl hs3 hi3 hl3 hc03 hv3 ht3
  let k1 := d
  let k2 := nc1.ihead.val + 1
  let k3 := R + 1 - nc2.whead + 1
  let k4 := R + 1
  refine ⟨k1 + k2 + k3 + k4, ?_⟩
  have iter_add_rev : ∀ (f : FullCfg (NormQ Q) (NormΓ Γ) x.length →
      FullCfg (NormQ Q) (NormΓ Γ) x.length) (a b : Nat) (z),
      Nat.iterate f (a + b) z = Nat.iterate f b (Nat.iterate f a z) := fun f a b z => by
    rw [Nat.add_comm, Function.iterate_add_apply]
  have heq : Nat.iterate ((normalizeSpaceTM M).fullStepPad x) (k1 + k2 + k3 + k4) nc = nc4 := by
    rw [iter_add_rev _ (k1 + k2 + k3) k4, iter_add_rev _ (k1 + k2) k3,
      iter_add_rev _ k1 k2, ← hnc1, ← hnc2, ← hnc3, ← hnc4]
  rw [heq]
  refine ⟨hs4, hi4, hw4, hl4, ht4, fun j hj => ?_⟩
  by_cases hj1 : j ≤ k1
  · exact hsp1 j hj1
  · by_cases hj2 : j ≤ k1 + k2
    · have hsub : j = k1 + (j - k1) := by omega
      rw [hsub, iter_add_rev _ k1 (j - k1), ← hnc1]
      exact hsp2 (j - k1) (by omega)
    · by_cases hj3 : j ≤ k1 + k2 + k3
      · have hsub : j = (k1 + k2) + (j - (k1 + k2)) := by omega
        rw [hsub, iter_add_rev _ (k1 + k2) (j - (k1 + k2)), iter_add_rev _ k1 k2, ← hnc1, ← hnc2]
        exact hsp3 (j - (k1 + k2)) (by omega)
      · have hsub : j = (k1 + k2 + k3) + (j - (k1 + k2 + k3)) := by omega
        rw [hsub, iter_add_rev _ (k1 + k2 + k3) (j - (k1 + k2 + k3)),
          iter_add_rev _ (k1 + k2) k3, iter_add_rev _ k1 k2, ← hnc1, ← hnc2, ← hnc3]
        exact hsp4 (j - (k1 + k2 + k3)) (by omega)

/-- Forward simulation up to step `t` tracking `R ≤ S + 1` whenever `M` stays within `S + 1`
work cells. -/
private theorem norm_prefix_sim {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (S : Nat) :
    ∀ t : Nat,
      (∀ j ≤ t, (M.fullRun x j).spaceUsed ≤ S + 1) →
      (∀ j < t, M.halt (M.fullRun x j).state = none) →
      ∃ u R : Nat, R ≤ S + 1 ∧
        NormSimInvR M R (M.fullRun x t) ((normalizeSpaceTM M).fullRun x u) ∧
        (∀ j ≤ u, ((normalizeSpaceTM M).fullRun x j).spaceUsed ≤ S + 3) := by
  intro t
  induction t with
  | zero =>
      intro _ _
      refine ⟨1, 0, Nat.zero_le _, norm_after_init M x, fun j hj => ?_⟩
      rcases j with _ | _ | j
      · simp [SpaceTM.fullRun, FullCfg.init_spaceUsed]
      · have h1 : (normalizeSpaceTM M).fullRun x 1 =
            ⟨.sim M.start, ⟨0, Nat.succ_pos _⟩, 1, [.leftEnd]⟩ := by
          rw [SpaceTM.fullRun, SpaceTM.fullRun, SpaceTM.fullStepPad_none _ _ rfl]; rfl
        rw [h1]; simp [FullCfg.spaceUsed]
      · omega
  | succ t ih =>
      intro hsp hnh
      obtain ⟨u, R, hR, hinv, hsp_u⟩ :=
        ih (fun j hj => hsp j (by omega)) (fun j hj => hnh j (by omega))
      have hrun_t : M.halt (M.fullRun x t).state = none := hnh t (Nat.lt_succ_self t)
      have hsp_t : (M.fullRun x t).spaceUsed ≤ S + 1 := hsp t (Nat.le_succ t)
      have hw_t : (M.fullRun x t).whead ≤ S := by
        simp only [FullCfg.spaceUsed] at hsp_t; omega
      obtain ⟨hst, hih, hwh, hlen, hfl, hfw, hc0, hvis, htail⟩ := hinv
      rcases hwh with hwh1 | ⟨hfw0, hwh0⟩
      · have hinv' := norm_step_nz M x hst hih hwh1 hlen hfl hfw hc0 hvis htail hrun_t
        refine ⟨u + 1, max R ((M.fullRun x t).whead + 1), by omega, ?_, fun j hj => ?_⟩
        · rw [SpaceTM.fullRun, SpaceTM.fullRun]; exact hinv'
        · by_cases hju : j ≤ u
          · exact hsp_u j hju
          · have hje : j = u + 1 := by omega
            subst hje
            rw [SpaceTM.fullRun]
            exact le_trans (normSimInvR_spaceUsed hinv') (by omega)
      · have ⟨hb_inv, hb_wh⟩ := norm_step_bounce M x hst hih hfw0 hwh0 hlen hfl hfw hc0 hvis htail
        have ⟨hst_b, hih_b, _, hlen_b, hfl_b, hfw_b, hc0_b, hvis_b, htail_b⟩ := hb_inv
        have hinv' := norm_step_nz M x hst_b hih_b hb_wh hlen_b hfl_b hfw_b hc0_b hvis_b htail_b hrun_t
        refine ⟨u + 2, max R ((M.fullRun x t).whead + 1), by omega, ?_, fun j hj => ?_⟩
        · rw [SpaceTM.fullRun, SpaceTM.fullRun]; exact hinv'
        · by_cases hju : j ≤ u
          · exact hsp_u j hju
          · by_cases hju1 : j = u + 1
            · subst hju1
              exact le_trans (normSimInvR_spaceUsed hb_inv) (by omega)
            · have hje : j = u + 2 := by omega
              subst hje
              rw [SpaceTM.fullRun]
              exact le_trans (normSimInvR_spaceUsed hinv') (by omega)

/-- Global trace invariant covering every step of `normalizeSpaceTM M` on `x` (without a prior
space bound, used for the soundness direction `(normalizeSpaceTM M).Accepts x → M.Accepts x`). -/
private def NormTraceInv {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    (nc : FullCfg (NormQ Q) (NormΓ Γ) x.length) : Prop :=
  nc = FullCfg.init (normalizeSpaceTM M) x.length ∨
  (∃ t R, NormSimInvR M R (M.fullRun x t) nc) ∨
  M.Accepts x ∨
  (nc.state = .rej ∧ ¬ M.Accepts x)

private theorem norm_step_sim_rej {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    {fc : FullCfg Q Γ x.length} {nc : FullCfg (NormQ Q) (NormΓ Γ) x.length}
    (hst : nc.state = .sim fc.state) (hne : nc.tape.getD nc.whead .unvisited ≠ .leftEnd)
    (hm : M.halt fc.state = some false) :
    (normalizeSpaceTM M).fullStepPad x nc =
      ⟨.rej, nc.ihead, nc.whead,
        writeAt .unvisited nc.tape nc.whead (nc.tape.getD nc.whead .unvisited)⟩ := by
  have hh : (normalizeSpaceTM M).halt nc.state = none := by rw [hst]; rfl
  have hbl : (normalizeSpaceTM M).blank = .unvisited := rfl
  have hδ : (normalizeSpaceTM M).δ nc.state (readInput x nc.ihead)
      (nc.tape.getD nc.whead .unvisited) =
      (.rej, nc.tape.getD nc.whead .unvisited, .stay, .stay) := by
    rw [hst]
    dsimp only [normalizeSpaceTM]
    cases hws : nc.tape.getD nc.whead .unvisited with
    | leftEnd => exact absurd hws hne
    | unvisited => simp [hm]
    | visited _ => simp [hm]
  rw [SpaceTM.fullStepPad_none _ _ hh]
  simp only [hbl]
  rw [hδ]
  rfl

private theorem norm_trace_inv_all {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) :
    ∀ u : Nat, NormTraceInv M x ((normalizeSpaceTM M).fullRun x u) := by
  intro u
  induction u with
  | zero => exact Or.inl rfl
  | succ u ih =>
      rw [SpaceTM.fullRun]
      rcases ih with hinit | ⟨t, R, hinv⟩ | hacc | ⟨hrej, hna⟩
      · rw [hinit]
        exact Or.inr (Or.inl ⟨0, 0, by simpa [SpaceTM.fullRun] using norm_after_init M x⟩)
      · obtain ⟨hst, hih, hwh, hlen, hfl, hfw, hc0, hvis, htail⟩ := hinv
        rcases hwh with hwh1 | ⟨hfw0, hwh0⟩
        · have hne_left : ((normalizeSpaceTM M).fullRun x u).tape.getD
              ((normalizeSpaceTM M).fullRun x u).whead .unvisited ≠ .leftEnd := by
            rw [hwh1]
            by_cases hle : (M.fullRun x t).whead + 1 ≤ R
            · obtain ⟨g, hg, _⟩ := hvis ((M.fullRun x t).whead + 1) (by omega) hle
              rw [hg]; simp
            · rw [htail ((M.fullRun x t).whead + 1) (by omega)]; simp
          cases hm : M.halt (M.fullRun x t).state with
          | none =>
              have hinv' := norm_step_nz M x hst hih hwh1 hlen hfl hfw hc0 hvis htail hm
              exact Or.inr (Or.inl ⟨t + 1, max R ((M.fullRun x t).whead + 1), by
                rw [SpaceTM.fullRun]; exact hinv'⟩)
          | some b =>
              cases b
              · have hna : ¬ M.Accepts x := fun ha => M.accepts_not_reject x ha ⟨t, hm⟩
                have hstep_rej := norm_step_sim_rej M x hst hne_left hm
                exact Or.inr (Or.inr (Or.inr ⟨by rw [hstep_rej], hna⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨t, hm⟩))
        · obtain ⟨hb_inv, _⟩ := norm_step_bounce M x hst hih hfw0 hwh0 hlen hfl hfw hc0 hvis htail
          exact Or.inr (Or.inl ⟨t, R, hb_inv⟩)
      · exact Or.inr (Or.inr (Or.inl hacc))
      · refine Or.inr (Or.inr (Or.inr ⟨?_, hna⟩))
        have hh : (normalizeSpaceTM M).halt ((normalizeSpaceTM M).fullRun x u).state = some false := by
          rw [hrej]; rfl
        rw [SpaceTM.fullStepPad_some _ _ hh]
        exact hrej

private def maxSpacePrefix {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) : Nat → Nat
  | 0 => (M.fullRun x 0).spaceUsed
  | k + 1 => max (maxSpacePrefix M x k) (M.fullRun x (k + 1)).spaceUsed

private theorem le_maxSpacePrefix {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) :
    ∀ k j : Nat, j ≤ k → (M.fullRun x j).spaceUsed ≤ maxSpacePrefix M x k
  | 0, j, hj => by
      have h0 : j = 0 := by omega
      subst h0
      exact le_rfl
  | k + 1, j, hj => by
      by_cases hjk : j ≤ k
      · exact le_trans (le_maxSpacePrefix M x k j hjk) (le_max_left _ _)
      · have h1 : j = k + 1 := by omega
        subst h1
        exact le_max_right _ _

/-- Accepting simulation theorem for `normalizeSpaceTM`: when `M` accepts `x` within space `S`
(every prefix configuration up to acceptance uses `≤ S + 1` work cells), `normalizeSpaceTM M`
reaches the unique erased-tape, zero-head accepting configuration in space `≤ (S + 2) + 1`. -/
theorem normalizeSpaceTM_accepts_bounded {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (S : Nat)
    (hacc : M.Accepts x)
    (hsp : ∀ t : Nat, (∀ j < t, M.halt (M.fullRun x j).state = none) →
      (M.fullRun x t).spaceUsed ≤ S + 1) :
    ∃ u : Nat,
      let fin := (normalizeSpaceTM M).fullRun x u
      fin.state = .acc ∧ fin.ihead = ⟨0, Nat.succ_pos _⟩ ∧ fin.whead = 0 ∧
      fin.tape.length ≤ S + 3 ∧ (∀ i, fin.tape.getD i .unvisited = .unvisited) ∧
      (∀ j ≤ u, ((normalizeSpaceTM M).fullRun x j).spaceUsed ≤ S + 3) := by
  classical
  let t₀ := Nat.find hacc
  have ht₀ : M.halt (M.fullRun x t₀).state = some true := Nat.find_spec hacc
  have hnh : ∀ j < t₀, M.halt (M.fullRun x j).state = none := by
    intro j hj
    cases hm : M.halt (M.fullRun x j).state with
    | none => rfl
    | some b =>
        cases b
        · exfalso; exact M.accepts_not_reject x hacc ⟨j, hm⟩
        · exfalso; exact Nat.find_min hacc hj hm
  have hsp' : ∀ j ≤ t₀, (M.fullRun x j).spaceUsed ≤ S + 1 := fun j hj =>
    hsp j fun k hk => hnh k (lt_of_lt_of_le hk hj)
  obtain ⟨u, R, hR, hinv, hsp_u⟩ := norm_prefix_sim M x S t₀ hsp' hnh
  obtain ⟨k, hs, hi, hw, hl, ht, hsp_k⟩ := norm_cleanup_to_acc M x hinv ht₀
  refine ⟨u + k, ?_⟩
  rw [SpaceTM.fullRun_add]
  refine ⟨hs, hi, hw, by omega, ht, fun j hj => ?_⟩
  by_cases hju : j ≤ u
  · exact hsp_u j hju
  · have hsub : j = u + (j - u) := by omega
    rw [hsub, SpaceTM.fullRun_add]
    exact le_trans (hsp_k (j - u) (by omega)) (by omega)

/-- Language equivalence: `normalizeSpaceTM M` accepts `x` iff `M` accepts `x`. -/
theorem normalizeSpaceTM_accepts_iff {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) :
    (normalizeSpaceTM M).Accepts x ↔ M.Accepts x := by
  constructor
  · rintro ⟨u, hu⟩
    rcases norm_trace_inv_all M x u with hinit | ⟨t, R, hinv⟩ | hacc | ⟨hrej, _⟩
    · rw [hinit] at hu; cases hu
    · obtain ⟨hst, _⟩ := hinv; rw [hst] at hu; cases hu
    · exact hacc
    · rw [hrej] at hu; cases hu
  · intro hacc
    classical
    let t₀ := Nat.find hacc
    have ht₀ : M.halt (M.fullRun x t₀).state = some true := Nat.find_spec hacc
    have hnh : ∀ j < t₀, M.halt (M.fullRun x j).state = none := by
      intro j hj
      cases hm : M.halt (M.fullRun x j).state with
      | none => rfl
      | some b =>
          cases b
          · exfalso; exact M.accepts_not_reject x hacc ⟨j, hm⟩
          · exfalso; exact Nat.find_min hacc hj hm
    let S := maxSpacePrefix M x t₀
    have hS : ∀ j : Nat, (∀ k < j, M.halt (M.fullRun x k).state = none) →
        (M.fullRun x j).spaceUsed ≤ S + 1 := by
      intro j hj
      have hjle : j ≤ t₀ := by
        by_contra hgt
        have hlt : t₀ < j := by omega
        have := hj t₀ hlt
        rw [ht₀] at this
        cases this
      have hsup := le_maxSpacePrefix M x t₀ j hjle
      omega
    obtain ⟨u, hst, _⟩ := normalizeSpaceTM_accepts_bounded M x S hacc hS
    exact ⟨u, by show (normalizeSpaceTM M).halt ((normalizeSpaceTM M).fullRun x u).state = some true; rw [hst]; rfl⟩

/-- Space-bound preservation: if `M` uses at most `s + 1` work cells on `x`, then
`normalizeSpaceTM M` uses at most `(s + 2) + 1` work cells on `x`. -/
theorem normalizeSpaceTM_spaceBounded {Q Γ : Type} (M : SpaceTM Q Γ) (s : Nat) (x : List Bool)
    (hs : M.SpaceBounded s x) : (normalizeSpaceTM M).SpaceBounded (s + 2) x := by
  intro u
  by_cases hacc : M.Accepts x
  · obtain ⟨u₀, hst, _, _, _, _, hsp⟩ :=
      normalizeSpaceTM_accepts_bounded M x s hacc fun t _ => hs t
    by_cases hu : u ≤ u₀
    · exact hsp u hu
    · have hsub : u = u₀ + (u - u₀) := by omega
      have hhalt : (normalizeSpaceTM M).halt ((normalizeSpaceTM M).fullRun x u₀).state = some true := by
        rw [hst]; rfl
      rw [hsub, (normalizeSpaceTM M).fullRun_halt_stable x hhalt (u - u₀)]
      exact hsp u₀ le_rfl
  · have hall : ∀ v : Nat,
        ((normalizeSpaceTM M).fullRun x v = FullCfg.init (normalizeSpaceTM M) x.length ∨
          (∃ t R, R ≤ s + 1 ∧
            NormSimInvR M R (M.fullRun x t) ((normalizeSpaceTM M).fullRun x v)) ∨
          ((normalizeSpaceTM M).fullRun x v).state = .rej) ∧
        ((normalizeSpaceTM M).fullRun x v).spaceUsed ≤ s + 3 := by
      intro v
      induction v with
      | zero =>
          refine ⟨Or.inl rfl, ?_⟩
          simp [SpaceTM.fullRun, FullCfg.init_spaceUsed]
      | succ v ih =>
          obtain ⟨hinv, hv_sp⟩ := ih
          rw [SpaceTM.fullRun]
          rcases hinv with hinit | ⟨t, R, hR, hsim⟩ | hrej
          · rw [hinit]
            have ha := norm_after_init M x
            refine ⟨Or.inr (Or.inl ⟨0, 0, Nat.zero_le _,
              by simpa [SpaceTM.fullRun] using ha⟩), ?_⟩
            simpa [SpaceTM.fullRun] using le_trans (normSimInvR_spaceUsed ha) (by omega)
          · obtain ⟨hst, hih, hwh, hlen, hfl, hfw, hc0, hvis, htail⟩ := hsim
            rcases hwh with hwh1 | ⟨hfw0, hwh0⟩
            · have hne_left : ((normalizeSpaceTM M).fullRun x v).tape.getD
                  ((normalizeSpaceTM M).fullRun x v).whead .unvisited ≠ .leftEnd := by
                rw [hwh1]
                by_cases hle : (M.fullRun x t).whead + 1 ≤ R
                · obtain ⟨g, hg, _⟩ := hvis ((M.fullRun x t).whead + 1) (by omega) hle
                  rw [hg]; simp
                · rw [htail ((M.fullRun x t).whead + 1) (by omega)]; simp
              cases hm : M.halt (M.fullRun x t).state with
              | none =>
                  have hsp_t := hs t
                  have hw_t : (M.fullRun x t).whead ≤ s := by
                    simp only [FullCfg.spaceUsed] at hsp_t; omega
                  have hsim' := norm_step_nz M x hst hih hwh1 hlen hfl hfw hc0 hvis htail hm
                  refine ⟨Or.inr (Or.inl ⟨t + 1, max R ((M.fullRun x t).whead + 1), by omega, by
                    rw [SpaceTM.fullRun]; exact hsim'⟩), ?_⟩
                  exact le_trans (normSimInvR_spaceUsed hsim') (by omega)
              | some b =>
                  cases b
                  · have hstep_rej := norm_step_sim_rej M x hst hne_left hm
                    refine ⟨Or.inr (Or.inr (by rw [hstep_rej])), ?_⟩
                    rw [hstep_rej]
                    simp only [FullCfg.spaceUsed, writeAt_length]
                    omega
                  · exact absurd ⟨t, hm⟩ hacc
            · obtain ⟨hb_inv, _⟩ :=
                norm_step_bounce M x hst hih hfw0 hwh0 hlen hfl hfw hc0 hvis htail
              refine ⟨Or.inr (Or.inl ⟨t, R, hR, hb_inv⟩),
                le_trans (normSimInvR_spaceUsed hb_inv) (by omega)⟩
          · have hh : (normalizeSpaceTM M).halt
                ((normalizeSpaceTM M).fullRun x v).state = some false := by
              rw [hrej]; rfl
            rw [SpaceTM.fullStepPad_some _ _ hh]
            exact ⟨Or.inr (Or.inr hrej), hv_sp⟩
    exact (hall u).2

/-! ## Section 4: Fixed-Space Configurations, Ordering, Odometer, and Local Predecessor Search -/

/-- Configuration of `SpaceTM` using at most `s + 1` work-tape cells (`0..s`) on an input of
length `n`. -/
structure Cfg (Q Γ : Type) (n s : Nat) where
  -- Current control state.
  state : Q
  -- Current input-head position (`0..n + 1`).
  ihead : Fin (n + 2)
  -- Current work-head position (`0..s`).
  whead : Fin (s + 1)
  -- Fixed-width work-tape contents of length `s + 1`.
  tape : List Γ
  -- Exact tape-length proof invariant.
  tape_len : tape.length = s + 1
  deriving DecidableEq

/-- Extensionality for fixed-width configurations `Cfg`. -/
@[ext] theorem Cfg.ext {Q Γ : Type} {n s : Nat} {c₁ c₂ : Cfg Q Γ n s}
    (h1 : c₁.state = c₂.state) (h2 : c₁.ihead = c₂.ihead)
    (h3 : c₁.whead = c₂.whead) (h4 : c₁.tape = c₂.tape) : c₁ = c₂ := by
  cases c₁; cases c₂
  simp only [Cfg.mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

/-- Initial fixed-width configuration of `M` on an input of length `n` in space `s + 1`. -/
def Cfg.init {Q Γ : Type} (M : SpaceTM Q Γ) (n s : Nat) : Cfg Q Γ n s :=
  ⟨M.start, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, List.replicate (s + 1) M.blank,
    List.length_replicate⟩

/-- Unique normalized accepting halting configuration in `Cfg (NormQ Q) (NormΓ Γ) n s`,
with input and work heads at `0` and all `s + 1` work cells erased to `.unvisited`. -/
def c_acc (Q Γ : Type) (n s : Nat) : Cfg (NormQ Q) (NormΓ Γ) n s :=
  ⟨.acc, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, List.replicate (s + 1) .unvisited,
    List.length_replicate⟩

/-- Embed a fixed-width configuration `Cfg` into an unbounded `FullCfg`. -/
def Cfg.toFullCfg {Q Γ : Type} {n s : Nat} (c : Cfg Q Γ n s) : FullCfg Q Γ n :=
  ⟨c.state, c.ihead, c.whead.val, c.tape⟩

/-- Least-significant-first mixed-radix rank of a tape list over `Γ`. -/
def tapeRank {Γ : Type} [FinEnum Γ] : List Γ → Nat
  | [] => 0
  | a :: as => (FinEnum.toFin a).val + FinEnum.card Γ * tapeRank as

private theorem mixed_radix_lt {a A c B : Nat} (ha : a < A) (hc : c < B) :
    a * B + c < A * B := by
  calc a * B + c < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right B ha

/-- `tapeRank l < (FinEnum.card Γ) ^ l.length`. -/
theorem tapeRank_lt {Γ : Type} [FinEnum Γ] :
    ∀ l : List Γ, tapeRank l < (FinEnum.card Γ) ^ l.length
  | [] => by simp [tapeRank]
  | a :: as => by
      have h1 : (FinEnum.toFin a).val < FinEnum.card Γ := (FinEnum.toFin a).isLt
      have h2 := tapeRank_lt as
      rw [tapeRank, List.length_cons, Nat.pow_succ,
        Nat.mul_comm (FinEnum.card Γ) (tapeRank as), Nat.add_comm]
      exact mixed_radix_lt h2 h1

/-- Decode a tape of length `len` from its mixed-radix rank `r`. -/
def unrankTape (Γ : Type) [FinEnum Γ] : (len : Nat) → Nat → List Γ
  | 0, _ => []
  | len + 1, r =>
      let g := FinEnum.card Γ
      FinEnum.ofFin ⟨r % g, Nat.mod_lt _ FinEnum.card_pos⟩ :: unrankTape Γ len (r / g)

/-- `unrankTape Γ len r` always has length `len`. -/
@[simp] theorem unrankTape_length (Γ : Type) [FinEnum Γ] :
    ∀ (len r : Nat), (unrankTape Γ len r).length = len
  | 0, _ => rfl
  | len + 1, r => by simp [unrankTape, unrankTape_length Γ len]

/-- `unrankTape` inverts `tapeRank`. -/
theorem unrankTape_tapeRank {Γ : Type} [FinEnum Γ] :
    ∀ l : List Γ, unrankTape Γ l.length (tapeRank l) = l
  | [] => rfl
  | a :: as => by
      have ha : (FinEnum.toFin a).val < FinEnum.card Γ := (FinEnum.toFin a).isLt
      have hmod : tapeRank (a :: as) % FinEnum.card Γ = (FinEnum.toFin a).val := by
        simp [tapeRank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      have hdiv : tapeRank (a :: as) / FinEnum.card Γ = tapeRank as := by
        simp [tapeRank, Nat.add_mul_div_left _ _ FinEnum.card_pos, Nat.div_eq_of_lt ha]
      simp only [List.length_cons, unrankTape, hmod, hdiv]
      rw [Fin.eta, FinEnum.left_inv, unrankTape_tapeRank as]

/-- `tapeRank` inverts `unrankTape` on ranks `< (FinEnum.card Γ) ^ len`. -/
theorem tapeRank_unrankTape (Γ : Type) [FinEnum Γ] :
    ∀ (len r : Nat), r < (FinEnum.card Γ) ^ len → tapeRank (unrankTape Γ len r) = r
  | 0, r, hr => by simp at hr; subst hr; rfl
  | len + 1, r, hr => by
      have hg : 0 < FinEnum.card Γ := FinEnum.card_pos
      have hr' : r / FinEnum.card Γ < (FinEnum.card Γ) ^ len := by
        rw [Nat.pow_succ, Nat.mul_comm] at hr
        exact Nat.div_lt_of_lt_mul hr
      have ih := tapeRank_unrankTape Γ len (r / FinEnum.card Γ) hr'
      simp only [unrankTape, tapeRank, FinEnum.right_inv, ih]
      exact Nat.mod_add_div r (FinEnum.card Γ)

/-- In-place odometer increment on a tape list (least-significant cell first). -/
def incTape {Γ : Type} [FinEnum Γ] : List Γ → Option (List Γ)
  | [] => none
  | a :: as =>
      match FinEnum.nextElem a with
      | some a' => some (a' :: as)
      | none => (incTape as).map (FinEnum.minElem Γ :: ·)

/-- `incTape` preserves list length. -/
theorem incTape_len {Γ : Type} [FinEnum Γ] :
    ∀ {l l' : List Γ}, incTape l = some l' → l'.length = l.length
  | [], _, h => by cases h
  | a :: as, l', h => by
      dsimp only [incTape] at h
      cases hne : FinEnum.nextElem a with
      | some a' => rw [hne] at h; cases h; rfl
      | none =>
          rw [hne] at h
          cases hi : incTape as with
          | none => rw [hi] at h; cases h
          | some as' => rw [hi] at h; cases h; simp [incTape_len hi]

/-- `incTape` increases `tapeRank` by exactly `1`. -/
theorem incTape_rank_some {Γ : Type} [FinEnum Γ] :
    ∀ {l l' : List Γ}, incTape l = some l' → tapeRank l' = tapeRank l + 1
  | [], _, h => by cases h
  | a :: as, l', h => by
      dsimp only [incTape] at h
      cases hne : FinEnum.nextElem a with
      | some a' =>
          rw [hne] at h; cases h
          have ha := FinEnum.toFin_nextElem_some hne
          simp [tapeRank, ha]; omega
      | none =>
          rw [hne] at h
          have ha := (FinEnum.nextElem_none_iff a).mp hne
          cases hi : incTape as with
          | none => rw [hi] at h; cases h
          | some as' =>
              rw [hi] at h; cases h
              have ih := incTape_rank_some hi
              simp only [tapeRank, FinEnum.toFin_minElem, Nat.zero_add, ih]
              ring_nf
              omega

/-- `incTape l = none` iff `l` holds the maximum rank `(FinEnum.card Γ) ^ l.length - 1`. -/
theorem incTape_none_iff {Γ : Type} [FinEnum Γ] :
    ∀ l : List Γ, incTape l = none ↔ tapeRank l + 1 = (FinEnum.card Γ) ^ l.length
  | [] => by simp [incTape, tapeRank]
  | a :: as => by
      cases hne : FinEnum.nextElem a with
      | some a' =>
          have h1 := FinEnum.toFin_nextElem_some hne
          have h2 : (FinEnum.toFin a').val < FinEnum.card Γ := (FinEnum.toFin a').isLt
          have h3 := tapeRank_lt as
          have hg : 0 < FinEnum.card Γ := FinEnum.card_pos
          simp only [incTape, hne, reduceCtorEq, false_iff]
          intro heq
          rw [tapeRank, List.length_cons, Nat.pow_succ] at heq
          have hlt1 : (FinEnum.toFin a).val + FinEnum.card Γ * tapeRank as + 1 <
              FinEnum.card Γ + FinEnum.card Γ * tapeRank as := by omega
          have hle2 : FinEnum.card Γ + FinEnum.card Γ * tapeRank as ≤
              (FinEnum.card Γ) ^ as.length * FinEnum.card Γ := by
            calc FinEnum.card Γ + FinEnum.card Γ * tapeRank as
                = FinEnum.card Γ * (tapeRank as + 1) := by ring
              _ ≤ FinEnum.card Γ * (FinEnum.card Γ) ^ as.length := Nat.mul_le_mul_left _ h3
              _ = (FinEnum.card Γ) ^ as.length * FinEnum.card Γ := Nat.mul_comm _ _
          omega
      | none =>
          have ha := (FinEnum.nextElem_none_iff a).mp hne
          have ih := incTape_none_iff as
          cases hi : incTape as with
          | none =>
              have hr := ih.mp hi
              simp only [incTape, hne, hi, Option.map_none, true_iff,
                tapeRank, List.length_cons, Nat.pow_succ]
              calc (FinEnum.toFin a).val + FinEnum.card Γ * tapeRank as + 1
                  = FinEnum.card Γ * (tapeRank as + 1) := by rw [Nat.mul_succ]; omega
                _ = FinEnum.card Γ * (FinEnum.card Γ) ^ as.length := by rw [hr]
                _ = (FinEnum.card Γ) ^ as.length * FinEnum.card Γ := Nat.mul_comm _ _
          | some as' =>
              simp only [incTape, hne, hi, Option.map_some, reduceCtorEq, false_iff,
                tapeRank, List.length_cons, Nat.pow_succ]
              intro heq
              have hr : tapeRank as + 1 = (FinEnum.card Γ) ^ as.length := by
                have hmul : FinEnum.card Γ * (tapeRank as + 1) =
                    FinEnum.card Γ * (FinEnum.card Γ) ^ as.length := by
                  calc FinEnum.card Γ * (tapeRank as + 1)
                      = FinEnum.card Γ * tapeRank as + FinEnum.card Γ := Nat.mul_succ _ _
                    _ = (FinEnum.toFin a).val + FinEnum.card Γ * tapeRank as + 1 := by omega
                    _ = (FinEnum.card Γ) ^ as.length * FinEnum.card Γ := heq
                    _ = FinEnum.card Γ * (FinEnum.card Γ) ^ as.length := Nat.mul_comm _ _
                exact Nat.eq_of_mul_eq_mul_left FinEnum.card_pos hmul
              have := ih.mpr hr
              rw [this] at hi
              cases hi

/-- Exact number of configurations in `Cfg Q Γ n s`. -/
def cfgCard (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) : Nat :=
  FinEnum.card Q * (n + 2) * (s + 1) * (FinEnum.card Γ) ^ (s + 1)

/-- `cfgCard Q Γ n s > 0` for all `n, s`. -/
theorem cfgCard_pos (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) :
    0 < cfgCard Q Γ n s := by
  unfold cfgCard
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos FinEnum.card_pos (by omega)) (by omega))
    (Nat.pow_pos FinEnum.card_pos)

/-- Mixed-radix rank of a configuration `c : Cfg Q Γ n s` in `0 .. cfgCard Q Γ n s - 1`. -/
def cfgRank {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat} (c : Cfg Q Γ n s) : Nat :=
  (((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) * (s + 1) + c.whead.val) *
    (FinEnum.card Γ) ^ (s + 1) + tapeRank c.tape

/-- `cfgRank c < cfgCard Q Γ n s`. -/
theorem cfgRank_lt {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat} (c : Cfg Q Γ n s) :
    cfgRank c < cfgCard Q Γ n s := by
  unfold cfgRank cfgCard
  have ht : tapeRank c.tape < (FinEnum.card Γ) ^ (s + 1) := by
    rw [← c.tape_len]; exact tapeRank_lt c.tape
  have h1 := mixed_radix_lt (FinEnum.toFin c.state).isLt c.ihead.isLt
  have h2 := mixed_radix_lt h1 c.whead.isLt
  exact mixed_radix_lt h2 ht

/-- Decode a configuration `Cfg Q Γ n s` from a rank `r < cfgCard Q Γ n s`. -/
def cfgUnrank (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s r : Nat) : Cfg Q Γ n s :=
  let G := (FinEnum.card Γ) ^ (s + 1)
  let rem1 := r / G
  let rem2 := rem1 / (s + 1)
  let qIdx := (rem2 / (n + 2)) % FinEnum.card Q
  ⟨FinEnum.ofFin ⟨qIdx, Nat.mod_lt _ FinEnum.card_pos⟩,
   ⟨rem2 % (n + 2), Nat.mod_lt _ (by omega)⟩,
   ⟨rem1 % (s + 1), Nat.mod_lt _ (by omega)⟩,
   unrankTape Γ (s + 1) (r % G),
   unrankTape_length Γ (s + 1) (r % G)⟩

/-- `cfgUnrank` is a left inverse to `cfgRank`. -/
theorem cfgUnrank_cfgRank {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (c : Cfg Q Γ n s) : cfgUnrank Q Γ n s (cfgRank c) = c := by
  have ht : tapeRank c.tape < (FinEnum.card Γ) ^ (s + 1) := by
    rw [← c.tape_len]; exact tapeRank_lt c.tape
  have hG : 0 < (FinEnum.card Γ) ^ (s + 1) := Nat.pow_pos FinEnum.card_pos
  have hw := c.whead.isLt
  have hi := c.ihead.isLt
  have hq := (FinEnum.toFin c.state).isLt
  let k := ((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) * (s + 1) + c.whead.val
  have hrank : cfgRank c = tapeRank c.tape + (FinEnum.card Γ) ^ (s + 1) * k := by
    unfold cfgRank; dsimp only [k]; ring
  have hmodG : cfgRank c % (FinEnum.card Γ) ^ (s + 1) = tapeRank c.tape := by
    rw [hrank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hdivG : cfgRank c / (FinEnum.card Γ) ^ (s + 1) = k := by
    rw [hrank, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hk : k = c.whead.val + (s + 1) * ((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) := by
    dsimp only [k]; ring
  have hmodS : k % (s + 1) = c.whead.val := by
    rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
  have hdivS : k / (s + 1) = (FinEnum.toFin c.state).val * (n + 2) + c.ihead.val := by
    rw [hk, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hw, Nat.zero_add]
  have hmodN : ((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) % (n + 2) = c.ihead.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hdivN : ((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) / (n + 2) =
      (FinEnum.toFin c.state).val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  refine Cfg.ext ?_ (Fin.ext ?_) (Fin.ext ?_) ?_
  · dsimp only [cfgUnrank]
    have hqfin : (⟨cfgRank c / (FinEnum.card Γ) ^ (s + 1) / (s + 1) / (n + 2) % FinEnum.card Q,
        Nat.mod_lt _ FinEnum.card_pos⟩ : Fin (FinEnum.card Q)) = FinEnum.toFin c.state := by
      apply Fin.ext
      show cfgRank c / (FinEnum.card Γ) ^ (s + 1) / (s + 1) / (n + 2) % FinEnum.card Q =
        (FinEnum.toFin c.state).val
      rw [hdivG, hdivS, hdivN, Nat.mod_eq_of_lt hq]
    rw [hqfin, FinEnum.left_inv]
  · dsimp only [cfgUnrank]; rw [hdivG, hdivS, hmodN]
  · dsimp only [cfgUnrank]; rw [hdivG, hmodS]
  · dsimp only [cfgUnrank]; rw [hmodG, ← c.tape_len]; exact unrankTape_tapeRank c.tape

/-- `cfgRank` is injective. -/
theorem cfgRank_inj {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat} :
    Function.Injective (cfgRank (Q := Q) (Γ := Γ) (n := n) (s := s)) := by
  intro c₁ c₂ h
  have := congrArg (cfgUnrank Q Γ n s) h
  simpa only [cfgUnrank_cfgRank] using this

/-- `cfgRank` inverts `cfgUnrank` on `< cfgCard Q Γ n s`. -/
theorem cfgRank_cfgUnrank {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s r : Nat}
    (hr : r < cfgCard Q Γ n s) : cfgRank (cfgUnrank Q Γ n s r) = r := by
  have hG : 0 < (FinEnum.card Γ) ^ (s + 1) := Nat.pow_pos FinEnum.card_pos
  have hrem2 : r / (FinEnum.card Γ) ^ (s + 1) / (s + 1) / (n + 2) < FinEnum.card Q := by
    unfold cfgCard at hr
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul (by
      calc r < FinEnum.card Q * (n + 2) * (s + 1) * (FinEnum.card Γ) ^ (s + 1) := hr
        _ = (FinEnum.card Γ) ^ (s + 1) * ((s + 1) * (n + 2)) * FinEnum.card Q := by ring)
  unfold cfgRank cfgUnrank
  simp only [FinEnum.right_inv, Nat.mod_eq_of_lt hrem2]
  rw [tapeRank_unrankTape Γ (s + 1) (r % (FinEnum.card Γ) ^ (s + 1)) (Nat.mod_lt _ hG)]
  set G := (FinEnum.card Γ) ^ (s + 1)
  have h1 : (r / G / (s + 1) / (n + 2)) * (n + 2) + r / G / (s + 1) % (n + 2) = r / G / (s + 1) := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (r / G / (s + 1)) (n + 2)
  have h2 : (r / G / (s + 1)) * (s + 1) + r / G % (s + 1) = r / G := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (r / G) (s + 1)
  have h3 : (r / G) * G + r % G = r := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod r G
  rw [h1, h2, h3]

-- `FinEnum` instance for fixed-width configurations `Cfg Q Γ n s`.
instance instFinEnumCfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) :
    FinEnum (Cfg Q Γ n s) where
  card := cfgCard Q Γ n s
  card_pos := cfgCard_pos Q Γ n s
  toFin c := ⟨cfgRank c, cfgRank_lt c⟩
  ofFin i := cfgUnrank Q Γ n s i.val
  left_inv := cfgUnrank_cfgRank
  right_inv i := Fin.ext (cfgRank_cfgUnrank i.isLt)

-- `Fintype` instance for `Cfg Q Γ n s`.
instance instFintypeCfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (n s : Nat) : Fintype (Cfg Q Γ n s) :=
  FinEnum.toFintype (Cfg Q Γ n s)

-- Linear ordering `cfgOrder` on `Cfg Q Γ n s` induced by the mixed-radix rank.
noncomputable instance instLinearOrderCfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) :
    LinearOrder (Cfg Q Γ n s) :=
  LinearOrder.lift' cfgRank cfgRank_inj

-- Decidable `<` on `Cfg Q Γ n s` via computable `cfgRank`.
instance instDecidableLtCfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) :
    DecidableRel (α := Cfg Q Γ n s) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (cfgRank a < cfgRank b))

-- Decidable `≤` on `Cfg Q Γ n s` via computable `cfgRank`.
instance instDecidableLeCfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) :
    DecidableRel (α := Cfg Q Γ n s) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (cfgRank a ≤ cfgRank b))

/-- Exact cardinality of `Cfg Q Γ n s`. -/
theorem card_cfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (n s : Nat) : Fintype.card (Cfg Q Γ n s) = cfgCard Q Γ n s :=
  FinEnum.card_toFintype (Cfg Q Γ n s)

/-- Minimum configuration in `cfgOrder` (`cfgRank = 0`). -/
def minCfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) : Cfg Q Γ n s :=
  ⟨FinEnum.minElem Q, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩,
    List.replicate (s + 1) (FinEnum.minElem Γ), List.length_replicate⟩

/-- `cfgRank (minCfg Q Γ n s) = 0`. -/
@[simp] theorem cfgRank_minCfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) :
    cfgRank (minCfg Q Γ n s) = 0 := by
  have hrep : ∀ k : Nat, tapeRank (List.replicate k (FinEnum.minElem Γ)) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, tapeRank, FinEnum.toFin_minElem, ih]
  simp [cfgRank, minCfg, FinEnum.toFin_minElem, hrep]

/-- Every configuration `c` satisfies `minCfg ≤ c`. -/
theorem minCfg_le {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat} (c : Cfg Q Γ n s) :
    minCfg Q Γ n s ≤ c := by
  show cfgRank (minCfg Q Γ n s) ≤ cfgRank c
  rw [cfgRank_minCfg]
  exact Nat.zero_le _

/-- In-place `O(s)`-space odometer successor on `Cfg Q Γ n s` in `cfgOrder`. -/
def nextCfg {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (c : Cfg Q Γ n s) : Option (Cfg Q Γ n s) :=
  match h : incTape c.tape with
  | some t' => some ⟨c.state, c.ihead, c.whead, t', (incTape_len h).trans c.tape_len⟩
  | none =>
      let t0 := List.replicate (s + 1) (FinEnum.minElem Γ)
      if hw : c.whead.val + 1 < s + 1 then
        some ⟨c.state, c.ihead, ⟨c.whead.val + 1, hw⟩, t0, List.length_replicate⟩
      else if hi : c.ihead.val + 1 < n + 2 then
        some ⟨c.state, ⟨c.ihead.val + 1, hi⟩, ⟨0, Nat.succ_pos _⟩, t0, List.length_replicate⟩
      else
        (FinEnum.nextElem c.state).map fun q' =>
          ⟨q', ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, t0, List.length_replicate⟩

private theorem tapeRank_replicate_min (Γ : Type) [FinEnum Γ] :
    ∀ k : Nat, tapeRank (List.replicate k (FinEnum.minElem Γ)) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, tapeRank, FinEnum.toFin_minElem, tapeRank_replicate_min Γ k]

/-- `nextCfg c = some c'` implies `cfgRank c' = cfgRank c + 1`. -/
theorem nextCfg_rank_some {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    {c c' : Cfg Q Γ n s} (h : nextCfg c = some c') : cfgRank c' = cfgRank c + 1 := by
  unfold nextCfg at h
  split at h
  · rename_i t' ht
    simp only [Option.some.injEq] at h
    subst h
    have hr := incTape_rank_some ht
    unfold cfgRank; dsimp only; omega
  · rename_i ht
    have htr := (incTape_none_iff c.tape).mp ht
    rw [c.tape_len] at htr
    dsimp only at h
    split at h
    · rename_i hw
      simp only [Option.some.injEq] at h
      subst h
      unfold cfgRank
      simp only [tapeRank_replicate_min, Nat.add_zero]
      rw [Nat.add_assoc, htr]
      ring
    · rename_i hw
      have hweq : c.whead.val + 1 = s + 1 := by have := c.whead.isLt; omega
      split at h
      · rename_i hi
        simp only [Option.some.injEq] at h
        subst h
        unfold cfgRank
        simp only [tapeRank_replicate_min, Nat.add_zero]
        rw [Nat.add_assoc, htr]
        calc (((FinEnum.toFin c.state).val * (n + 2) + (c.ihead.val + 1)) * (s + 1) + 0) *
              (FinEnum.card Γ) ^ (s + 1)
            = (((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) * (s + 1) +
                (c.whead.val + 1)) * (FinEnum.card Γ) ^ (s + 1) := by rw [Nat.add_zero, hweq]; ring
          _ = (((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) * (s + 1) + c.whead.val) *
                (FinEnum.card Γ) ^ (s + 1) + (FinEnum.card Γ) ^ (s + 1) := by ring
      · rename_i hi
        have hieq : c.ihead.val + 1 = n + 2 := by have := c.ihead.isLt; omega
        cases hq : FinEnum.nextElem c.state with
        | none => rw [hq] at h; cases h
        | some q' =>
            rw [hq, Option.map_some, Option.some.injEq] at h
            subst h
            have hqr := FinEnum.toFin_nextElem_some hq
            unfold cfgRank
            simp only [tapeRank_replicate_min, Nat.add_zero]
            rw [Nat.add_assoc, htr, hqr]
            calc (((FinEnum.toFin c.state).val + 1) * (n + 2) + 0) * (s + 1) *
                  (FinEnum.card Γ) ^ (s + 1)
                = (((FinEnum.toFin c.state).val * (n + 2) + (c.ihead.val + 1)) * (s + 1)) *
                    (FinEnum.card Γ) ^ (s + 1) := by rw [Nat.add_zero, hieq]; ring
              _ = (((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) * (s + 1) +
                    (c.whead.val + 1)) * (FinEnum.card Γ) ^ (s + 1) := by rw [hweq]; ring
              _ = (((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) * (s + 1) +
                    c.whead.val) * (FinEnum.card Γ) ^ (s + 1) + (FinEnum.card Γ) ^ (s + 1) := by ring

/-- `nextCfg c = none` iff `c` is the maximal configuration (`cfgRank c + 1 = cfgCard Q Γ n s`). -/
theorem nextCfg_none_iff {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (c : Cfg Q Γ n s) : nextCfg c = none ↔ cfgRank c + 1 = cfgCard Q Γ n s := by
  constructor
  · intro h
    unfold nextCfg at h
    split at h
    · cases h
    · rename_i ht
      have htr := (incTape_none_iff c.tape).mp ht
      rw [c.tape_len] at htr
      dsimp only at h
      split at h
      · cases h
      · rename_i hw
        have hweq : c.whead.val + 1 = s + 1 := by have := c.whead.isLt; omega
        split at h
        · cases h
        · rename_i hi
          have hieq : c.ihead.val + 1 = n + 2 := by have := c.ihead.isLt; omega
          cases hq : FinEnum.nextElem c.state with
          | some _ => rw [hq] at h; cases h
          | none =>
              have hqr := (FinEnum.nextElem_none_iff c.state).mp hq
              unfold cfgRank cfgCard
              rw [Nat.add_assoc, htr]
              calc (((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) * (s + 1) +
                    c.whead.val) * (FinEnum.card Γ) ^ (s + 1) + (FinEnum.card Γ) ^ (s + 1)
                  = (((FinEnum.toFin c.state).val * (n + 2) + c.ihead.val) * (s + 1) +
                      (c.whead.val + 1)) * (FinEnum.card Γ) ^ (s + 1) := by ring
                _ = (((FinEnum.toFin c.state).val * (n + 2) + (c.ihead.val + 1)) * (s + 1)) *
                      (FinEnum.card Γ) ^ (s + 1) := by rw [hweq]; ring
                _ = ((FinEnum.toFin c.state).val + 1) * (n + 2) * (s + 1) *
                      (FinEnum.card Γ) ^ (s + 1) := by rw [hieq]; ring
                _ = FinEnum.card Q * (n + 2) * (s + 1) * (FinEnum.card Γ) ^ (s + 1) := by rw [hqr]
  · intro heq
    cases hn : nextCfg c with
    | none => rfl
    | some c' =>
        have hr := nextCfg_rank_some hn
        have hlt := cfgRank_lt c'
        omega

private def findFromAux {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (P : Cfg Q Γ n s → Bool) : Nat → Cfg Q Γ n s → Option (Cfg Q Γ n s)
  | 0, c => if P c then some c else none
  | m + 1, c =>
      if P c then some c
      else match nextCfg c with
        | none => none
        | some c' => findFromAux P m c'

/-- Tail-recursive lexicographic search from `c` using `nextCfg` in `O(s)` space (no stack or
visited set). -/
def findFrom {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (P : Cfg Q Γ n s → Bool) (c : Cfg Q Γ n s) : Option (Cfg Q Γ n s) :=
  findFromAux P (cfgCard Q Γ n s - cfgRank c) c

/-- Complete specification of `findFrom`: either finds the least `d ≥ c` satisfying `P`, or
returns `none` when no `e ≥ c` satisfies `P`. -/
private theorem findFrom_spec_aux {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (P : Cfg Q Γ n s → Bool) :
    ∀ (m : Nat) (c : Cfg Q Γ n s), cfgCard Q Γ n s - cfgRank c = m →
      (match findFromAux P m c with
       | some d => c ≤ d ∧ P d = true ∧ ∀ e, c ≤ e → P e = true → d ≤ e
       | none => ∀ e, c ≤ e → P e = false) := by
  intro m
  induction m with
  | zero =>
      intro c hm
      have hlt := cfgRank_lt c
      omega
  | succ m ih =>
      intro c hm
      dsimp only [findFromAux]
      by_cases hpc : P c = true
      · simp only [hpc, ↓reduceIte]
        exact ⟨le_rfl, trivial, fun _ hce _ => hce⟩
      · have hpc' : P c = false := Bool.eq_false_iff.mpr hpc
        simp only [hpc', Bool.false_eq_true, ↓reduceIte]
        cases hn : nextCfg c with
        | none =>
            have hmax := (nextCfg_none_iff c).mp hn
            dsimp only
            intro e hce
            have hlt := cfgRank_lt e
            have hle : cfgRank c ≤ cfgRank e := hce
            have hce_eq : c = e := cfgRank_inj (by omega)
            subst hce_eq; exact hpc'
        | some c' =>
            have hr := nextCfg_rank_some hn
            have hlt := cfgRank_lt c'
            have hm' : cfgCard Q Γ n s - cfgRank c' = m := by omega
            have ihc := ih c' hm'
            dsimp only
            cases hf : findFromAux P m c' with
            | none =>
                rw [hf] at ihc
                dsimp only at ihc ⊢
                intro e hce
                by_cases hec : e = c
                · subst hec; exact hpc'
                · have hgt : cfgRank c < cfgRank e :=
                    Nat.lt_of_le_of_ne hce (fun h => hec (cfgRank_inj h).symm)
                  exact ihc e (show cfgRank c' ≤ cfgRank e by omega)
            | some d =>
                rw [hf] at ihc
                dsimp only at ihc ⊢
                obtain ⟨hc'd, hpd, hmin⟩ := ihc
                refine ⟨le_trans (show cfgRank c ≤ cfgRank c' by omega) hc'd, hpd,
                  fun e hce hpe => ?_⟩
                have hne : e ≠ c := fun heq => by subst heq; simp [hpc'] at hpe
                have hgt : cfgRank c < cfgRank e :=
                  Nat.lt_of_le_of_ne hce (fun h => hne (cfgRank_inj h).symm)
                exact hmin e (show cfgRank c' ≤ cfgRank e by omega) hpe

/-- Specification of `findFrom`: returns the least `d ≥ c` in `cfgOrder` satisfying `P d = true`. -/
theorem findFrom_some_iff {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (P : Cfg Q Γ n s → Bool) (c d : Cfg Q Γ n s) :
    findFrom P c = some d ↔ c ≤ d ∧ P d = true ∧ ∀ e, c ≤ e → P e = true → d ≤ e := by
  have h := findFrom_spec_aux P (cfgCard Q Γ n s - cfgRank c) c rfl
  change (match findFrom P c with
    | some d => c ≤ d ∧ P d = true ∧ ∀ e, c ≤ e → P e = true → d ≤ e
    | none => ∀ e, c ≤ e → P e = false) at h
  cases hf : findFrom P c with
  | none =>
      rw [hf] at h
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hcd, hpd, _⟩
      have := h d hcd
      rw [this] at hpd
      cases hpd
  | some d' =>
      rw [hf] at h
      simp only [Option.some.injEq]
      constructor
      · intro heq; subst heq; exact h
      · rintro ⟨hcd, hpd, hmin⟩
        exact le_antisymm (h.2.2 d hcd hpd) (hmin d' h.1 h.2.1)

/-- `findFrom P c = none` iff no configuration `e ≥ c` satisfies `P e = true`. -/
theorem findFrom_none_iff {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (P : Cfg Q Γ n s → Bool) (c : Cfg Q Γ n s) :
    findFrom P c = none ↔ ∀ e, c ≤ e → P e = false := by
  have h := findFrom_spec_aux P (cfgCard Q Γ n s - cfgRank c) c rfl
  change (match findFrom P c with
    | some d => c ≤ d ∧ P d = true ∧ ∀ e, c ≤ e → P e = true → d ≤ e
    | none => ∀ e, c ≤ e → P e = false) at h
  cases hf : findFrom P c with
  | none =>
      rw [hf] at h
      simp only [true_iff]
      exact h
  | some d =>
      rw [hf] at h
      simp only [reduceCtorEq, false_iff]
      intro hall
      have := hall d h.1
      dsimp only at h
      rw [this] at h
      exact Bool.noConfusion h.2.1

/-- Outcome of one space-bounded step given the single input symbol `sym`. -/
inductive StepOutcome (α : Type) where
  -- Machine halted with output `b`.
  | halt (b : Bool)
  -- Transition stayed within the work-space bound `s + 1`, reaching `c'`.
  | within (c' : α)
  -- Transition attempted to move the work head right past cell `s`.
  | exceedSpace
  deriving DecidableEq, Repr

/-- Local single-step transition of `M` on configuration `c` given only the scanned input symbol
`sym`. -/
def stepOutcomeOfSym {Q Γ : Type} (M : SpaceTM Q Γ) (sym : InSym) {n s : Nat}
    (c : Cfg Q Γ n s) : StepOutcome (Cfg Q Γ n s) :=
  match M.halt c.state with
  | some b => .halt b
  | none =>
      let g := c.tape.getD c.whead.val M.blank
      let tr := M.δ c.state sym g
      let tape' := c.tape.set c.whead.val tr.2.1
      have hlen' : tape'.length = s + 1 := by simp [tape', c.tape_len]
      let i' := moveInput n tr.2.2.1 c.ihead
      match tr.2.2.2 with
      | .left => .within ⟨tr.1, i', ⟨c.whead.val - 1, by omega⟩, tape', hlen'⟩
      | .stay => .within ⟨tr.1, i', c.whead, tape', hlen'⟩
      | .right =>
          if hw : c.whead.val + 1 ≤ s then
            .within ⟨tr.1, i', ⟨c.whead.val + 1, by omega⟩, tape', hlen'⟩
          else .exceedSpace

/-- Space-`s` bounded deterministic transition map `stepWithin : Cfg → Option Cfg` on input `x`. -/
def stepWithin {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (c : Cfg Q Γ x.length s) : Option (Cfg Q Γ x.length s) :=
  match stepOutcomeOfSym M (readInput x c.ihead) c with
  | .within c' => some c'
  | _ => none

/-- Boundary check: `true` iff configuration `c` attempts to step beyond cell `s` on input `x`. -/
def exceedsAt {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (c : Cfg Q Γ x.length s) : Bool :=
  match stepOutcomeOfSym M (readInput x c.ihead) c with
  | .exceedSpace => true
  | _ => false

/-- `exceedsAt M x s c = true` implies `stepWithin M x s c = none`. -/
theorem stepWithin_none_of_exceedsAt {Q Γ : Type} {M : SpaceTM Q Γ} {x : List Bool} {s : Nat}
    {c : Cfg Q Γ x.length s} (h : exceedsAt M x s c = true) : stepWithin M x s c = none := by
  dsimp only [exceedsAt] at h
  dsimp only [stepWithin]
  cases ho : stepOutcomeOfSym M (readInput x c.ihead) c with
  | within _ => rw [ho] at h; cases h
  | halt _ => rfl
  | exceedSpace => rfl

/-- At `c_acc`, `stepWithin (normalizeSpaceTM M) x s (c_acc ...) = none`. -/
@[simp] theorem stepWithin_c_acc {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) :
    stepWithin (normalizeSpaceTM M) x s (c_acc Q Γ x.length s) = none := by
  rfl

/-- Least predecessor of `c` in `cfgOrder` under `stepWithin M x s`, computed in `O(s)` space
without storing a stack or visited table. -/
def firstPred {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (c : Cfg Q Γ x.length s) : Option (Cfg Q Γ x.length s) :=
  findFrom (fun p => stepWithin M x s p == some c) (minCfg Q Γ x.length s)

/-- Next sibling `c' > c` in `cfgOrder` sharing the same parent `stepWithin M x s c' = stepWithin M x s c`,
computed in `O(s)` space purely from `c`. -/
def nextSibling {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (c : Cfg Q Γ x.length s) : Option (Cfg Q Γ x.length s) :=
  match stepWithin M x s c with
  | none => none
  | some par => (nextCfg c).bind (findFrom (fun p => stepWithin M x s p == some par))

/-- Exact characterization of `firstPred`. -/
theorem firstPred_eq_some_iff {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) (c p : Cfg Q Γ x.length s) :
    firstPred M x s c = some p ↔
      stepWithin M x s p = some c ∧ ∀ q, stepWithin M x s q = some c → p ≤ q := by
  unfold firstPred
  rw [findFrom_some_iff]
  simp only [beq_iff_eq, minCfg_le, true_and]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun q hq => h2 q trivial hq⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun q _ hq => h2 q hq⟩⟩

/-- Exact characterization of `firstPred = none`. -/
theorem firstPred_eq_none_iff {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) (c : Cfg Q Γ x.length s) :
    firstPred M x s c = none ↔ ∀ q, stepWithin M x s q ≠ some c := by
  unfold firstPred
  rw [findFrom_none_iff]
  simp only [beq_eq_false_iff_ne, ne_eq]
  exact ⟨fun h q => h q (minCfg_le q), fun h q _ => h q⟩

/-- Exact characterization of `nextSibling`. -/
theorem nextSibling_eq_some_iff {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) (c sib : Cfg Q Γ x.length s) :
    nextSibling M x s c = some sib ↔
      ∃ par, stepWithin M x s c = some par ∧ stepWithin M x s sib = some par ∧
        c < sib ∧ ∀ q, stepWithin M x s q = some par → c < q → sib ≤ q := by
  unfold nextSibling
  cases hs : stepWithin M x s c with
  | none => simp
  | some par =>
      simp only [Option.some.injEq, exists_eq_left']
      cases hn : nextCfg c with
      | none =>
          simp only [Option.bind_none]
          constructor
          · intro h; cases h
          · rintro ⟨_, hlt, _⟩
            have hmax := (nextCfg_none_iff c).mp hn
            have hlt2 := cfgRank_lt sib
            have hlt3 : cfgRank c < cfgRank sib := hlt
            omega
      | some c' =>
          simp only [Option.bind_some]
          rw [findFrom_some_iff]
          have hr := nextCfg_rank_some hn
          simp only [beq_iff_eq]
          constructor
          · rintro ⟨hc's, hpar, hmin⟩
            refine ⟨hpar, show cfgRank c < cfgRank sib by
              have : cfgRank c' ≤ cfgRank sib := hc's; omega, fun q hq hcq => ?_⟩
            have hltq : cfgRank c < cfgRank q := hcq
            exact hmin q (show cfgRank c' ≤ cfgRank q by omega) hq
          · rintro ⟨hpar, hcs, hmin⟩
            have hlt1 : cfgRank c < cfgRank sib := hcs
            refine ⟨by show cfgRank c' ≤ cfgRank sib; omega, hpar, fun e hc'e he => ?_⟩
            have hce : c < e := by
              show cfgRank c < cfgRank e
              have : cfgRank c' ≤ cfgRank e := hc'e; omega
            exact hmin e he hce

/-- Exact characterization of `nextSibling = none`. -/
theorem nextSibling_eq_none_iff {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) (c : Cfg Q Γ x.length s) :
    nextSibling M x s c = none ↔
      stepWithin M x s c = none ∨
        ∃ par, stepWithin M x s c = some par ∧ ∀ q, c < q → stepWithin M x s q ≠ some par := by
  unfold nextSibling
  cases hs : stepWithin M x s c with
  | none => simp
  | some par =>
      simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_or]
      cases hn : nextCfg c with
      | none =>
          simp only [Option.bind_none, true_iff]
          have hmax := (nextCfg_none_iff c).mp hn
          intro q hcq
          have hlt := cfgRank_lt q
          have hlt2 : cfgRank c < cfgRank q := hcq
          omega
      | some c' =>
          simp only [Option.bind_some]
          rw [findFrom_none_iff]
          have hr := nextCfg_rank_some hn
          simp only [beq_eq_false_iff_ne, ne_eq]
          constructor
          · intro h q hcq
            have hlt : cfgRank c < cfgRank q := hcq
            exact h q (show cfgRank c' ≤ cfgRank q by omega)
          · intro h e hc'e
            exact h e (show cfgRank c < cfgRank e by
              have : cfgRank c' ≤ cfgRank e := hc'e; omega)

/-! ## Section 5: Exact Backward Reachability Trees & `FullCfg`/`Cfg` Correspondence -/

/-- Exact `k`-step reachability relation along partial deterministic transition `step`. -/
inductive ReachesIn {C : Type} (step : C → Option C) : Nat → C → C → Prop where
  -- Zero-step reflexive reachability.
  | refl (c : C) : ReachesIn step 0 c c
  -- One step from `c` to `c'`, followed by `k` steps to `d`.
  | step {k : Nat} {c c' d : C} :
      step c = some c' → ReachesIn step k c' d → ReachesIn step (k + 1) c d

/-- Arbitrary-length reachability along `step`. -/
def Reaches {C : Type} (step : C → Option C) (c d : C) : Prop :=
  ∃ k : Nat, ReachesIn step k c d

/-- Composition of `ReachesIn` paths. -/
theorem reachesIn_trans {C : Type} {step : C → Option C} {k₁ k₂ : Nat} {a b c : C}
    (h1 : ReachesIn step k₁ a b) (h2 : ReachesIn step k₂ b c) :
    ReachesIn step (k₁ + k₂) a c := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
      rw [Nat.succ_add]
      exact ReachesIn.step hs (ih h2)

/-- Deterministic endpoint uniqueness for `ReachesIn` of a given length. -/
theorem reachesIn_det {C : Type} {step : C → Option C} :
    ∀ {k : Nat} {c d₁ d₂ : C}, ReachesIn step k c d₁ → ReachesIn step k c d₂ → d₁ = d₂
  | 0, _, _, _, .refl _, .refl _ => rfl
  | k + 1, _, _, _, .step h1 r1, .step h2 r2 => by
      rw [h1] at h2
      cases h2
      exact reachesIn_det r1 r2

/-- Splitting a `ReachesIn (k₁ + k₂)` path at step `k₁`. -/
theorem reachesIn_split {C : Type} {step : C → Option C} :
    ∀ (k₁ k₂ : Nat) {a c : C}, ReachesIn step (k₁ + k₂) a c →
      ∃ b : C, ReachesIn step k₁ a b ∧ ReachesIn step k₂ b c
  | 0, k₂, a, c, h => ⟨a, .refl a, by simpa using h⟩
  | k₁ + 1, k₂, a, c, h => by
      rw [Nat.succ_add] at h
      cases h with
      | step hs hr =>
          obtain ⟨b, h1, h2⟩ := reachesIn_split k₁ k₂ hr
          exact ⟨b, .step hs h1, h2⟩

/-- When `step root = none`, path lengths from `c` to `root` are unique. -/
theorem reachesIn_unique_to_root {C : Type} {step : C → Option C} {root : C}
    (hroot : step root = none) {k₁ k₂ : Nat} {c : C}
    (h1 : ReachesIn step k₁ c root) (h2 : ReachesIn step k₂ c root) : k₁ = k₂ := by
  suffices hle : ∀ {a b : Nat}, a ≤ b → ReachesIn step a c root → ReachesIn step b c root → a = b by
    rcases le_or_gt k₁ k₂ with h | h
    · exact hle h h1 h2
    · exact (hle h.le h2 h1).symm
  intro a b hab ha hb
  by_contra hne
  have hpos : 0 < b - a := by omega
  obtain ⟨m, hm⟩ : ∃ m, b = a + (m + 1) := ⟨b - a - 1, by omega⟩
  rw [hm] at hb
  obtain ⟨mid, hmid1, hmid2⟩ := reachesIn_split a (m + 1) hb
  have hrmid : mid = root := reachesIn_det hmid1 ha
  subst hrmid
  cases hmid2 with
  | step hs _ => rw [hroot] at hs; cases hs

/-- Acyclicity: no node reaching a sink `root` (`step root = none`) can lie on a nonempty cycle. -/
theorem reaches_acyclic {C : Type} {step : C → Option C} {root : C}
    (hroot : step root = none) {c : C} (hr : Reaches step c root) :
    ¬ ∃ k : Nat, 1 ≤ k ∧ ReachesIn step k c c := by
  rintro ⟨k, hk, hcyc⟩
  obtain ⟨m, hm⟩ := hr
  have hpow : ∀ n : Nat, ReachesIn step (n * k) c c := by
    intro n
    induction n with
    | zero => simpa using ReachesIn.refl c
    | succ n ih => rw [Nat.succ_mul]; exact reachesIn_trans ih hcyc
  have hbig : m + 1 ≤ (m + 1) * k := Nat.le_mul_of_pos_right (m + 1) hk
  have hcyc_big := hpow (m + 1)
  have hadd : (m + 1) * k = m + ((m + 1) * k - m) := by omega
  rw [hadd] at hcyc_big
  obtain ⟨mid, hmid1, hmid2⟩ := reachesIn_split m ((m + 1) * k - m) hcyc_big
  have heq : mid = root := reachesIn_det hmid1 hm
  subst heq
  obtain ⟨d, hd⟩ : ∃ d, (m + 1) * k - m = d + 1 := ⟨(m + 1) * k - m - 1, by omega⟩
  rw [hd] at hmid2
  cases hmid2 with
  | step hs _ => rw [hroot] at hs; cases hs

/-- Iterate partial deterministic transition `step` for `k` steps. -/
def iterStep {C : Type} (step : C → Option C) : Nat → C → Option C
  | 0, c => some c
  | k + 1, c => (step c).bind (iterStep step k)

/-- `ReachesIn step k c d ↔ iterStep step k c = some d`. -/
theorem reachesIn_iff_iterStep {C : Type} (step : C → Option C) :
    ∀ (k : Nat) (c d : C), ReachesIn step k c d ↔ iterStep step k c = some d
  | 0, c, d => by
      constructor
      · intro h; cases h; rfl
      · intro h; simp [iterStep] at h; subst h; exact .refl _
  | k + 1, c, d => by
      constructor
      · intro h
        cases h with
        | step hs hr =>
            simp only [iterStep, hs, Option.bind_some]
            exact (reachesIn_iff_iterStep step k _ d).mp hr
      · intro h
        simp only [iterStep] at h
        cases hs : step c with
        | none => simp [hs] at h
        | some c' =>
            simp [hs] at h
            exact .step hs ((reachesIn_iff_iterStep step k c' d).mpr h)

/-- Shortening theorem: any `ReachesIn` path on a finite type `C` contracts to length `< |C|`. -/
theorem reaches_short_path {C : Type} [Fintype C] (step : C → Option C) :
    ∀ (k : Nat) {c d : C}, ReachesIn step k c d → ∃ m < Fintype.card C, ReachesIn step m c d
  | k, c, d, h => by
      induction k using Nat.strong_induction_on generalizing c with
      | _ k ih =>
          by_cases hk : k < Fintype.card C
          · exact ⟨k, hk, h⟩
          · have hkge : Fintype.card C ≤ k := by omega
            have hprefix : ∀ i : Nat, i ≤ k →
                ∃ v : C, ReachesIn step i c v ∧ ReachesIn step (k - i) v d := by
              intro i hi
              have hsp : k = i + (k - i) := by omega
              rw [hsp] at h
              exact reachesIn_split i (k - i) h
            let f : Fin (k + 1) → C := fun i =>
              Classical.choose (hprefix i.val (Nat.lt_succ_iff.mp i.isLt))
            have hf_spec : ∀ i : Fin (k + 1),
                ReachesIn step i.val c (f i) ∧ ReachesIn step (k - i.val) (f i) d :=
              fun i => Classical.choose_spec (hprefix i.val (Nat.lt_succ_iff.mp i.isLt))
            have hcard : Fintype.card C < Fintype.card (Fin (k + 1)) := by
              rw [Fintype.card_fin]; omega
            obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
            have hij : i.val < j.val ∨ j.val < i.val :=
              Nat.lt_or_gt_of_ne (fun hval => hne (Fin.ext hval))
            rcases hij with hlt | hlt
            · have h2 := (hf_spec j).2
              rw [← heq] at h2
              have hshort : ReachesIn step (i.val + (k - j.val)) c d :=
                reachesIn_trans (hf_spec i).1 h2
              exact ih (i.val + (k - j.val)) (by have := j.isLt; omega) c hshort
            · have h2 := (hf_spec i).2
              rw [heq] at h2
              have hshort : ReachesIn step (j.val + (k - i.val)) c d :=
                reachesIn_trans (hf_spec j).1 h2
              exact ih (j.val + (k - i.val)) (by have := i.isLt; omega) c hshort

/-- Computable reachability check on a finite type `C` by iterating up to `Fintype.card C - 1`. -/
def reachesBool {C : Type} [Fintype C] [DecidableEq C] (step : C → Option C) (c d : C) : Bool :=
  (List.range (Fintype.card C)).any (fun k => iterStep step k c == some d)

/-- `reachesBool step c d = true ↔ Reaches step c d`. -/
theorem reachesBool_iff {C : Type} [Fintype C] [DecidableEq C] (step : C → Option C) (c d : C) :
    reachesBool step c d = true ↔ Reaches step c d := by
  unfold reachesBool Reaches
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq, ← reachesIn_iff_iterStep]
  constructor
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm, hr⟩ := reaches_short_path step k hk
    exact ⟨m, hm, hr⟩

/-- `Finset` of all configurations reaching `root` under `step` (`ReachTree step root`). -/
def ReachTree {C : Type} [Fintype C] [DecidableEq C] (step : C → Option C) (root : C) :
    Finset C :=
  Finset.univ.filter (fun c => reachesBool step c root)

/-- Membership in `ReachTree step root`. -/
theorem mem_reachTree_iff {C : Type} [Fintype C] [DecidableEq C]
    {step : C → Option C} {root c : C} :
    c ∈ ReachTree step root ↔ Reaches step c root := by
  simp [ReachTree, reachesBool_iff]

/-- `root ∈ ReachTree step root`. -/
@[simp] theorem root_mem_reachTree {C : Type} [Fintype C] [DecidableEq C]
    (step : C → Option C) (root : C) : root ∈ ReachTree step root :=
  mem_reachTree_iff.mpr ⟨0, .refl root⟩

/-- Exact distance from `c` to `root` along `step` (or `0` if `c ∉ ReachTree step root`). -/
noncomputable def distToRoot {C : Type} (step : C → Option C) (root c : C) : Nat :=
  letI := Classical.propDecidable
  if h : Reaches step c root then Nat.find h else 0

/-- `distToRoot step root root = 0` when `step root = none`. -/
theorem distToRoot_root {C : Type} {step : C → Option C} {root : C}
    (hroot : step root = none) : distToRoot step root root = 0 := by
  classical
  unfold distToRoot
  have hr : Reaches step root root := ⟨0, .refl root⟩
  simp only [hr, ↓reduceDIte]
  exact reachesIn_unique_to_root hroot (Nat.find_spec hr) (.refl root)

/-- Strictly decreasing distance along every edge `step c = some c'` inside `ReachTree`. -/
theorem distToRoot_step {C : Type} {step : C → Option C} {root c c' : C}
    (hroot : step root = none) (hrc : Reaches step c root) (hs : step c = some c') :
    Reaches step c' root ∧ distToRoot step root c = distToRoot step root c' + 1 := by
  classical
  obtain ⟨k, hk⟩ := hrc
  cases hk with
  | refl => rw [hroot] at hs; cases hs
  | step hs1 hr1 =>
      rw [hs] at hs1; cases hs1
      have hrc' : Reaches step c' root := ⟨_, hr1⟩
      refine ⟨hrc', ?_⟩
      unfold distToRoot
      simp only [show Reaches step c root from ⟨_ + 1, .step hs hr1⟩, ↓reduceDIte, hrc']
      have h1 := Nat.find_spec (show Reaches step c root from ⟨_ + 1, .step hs hr1⟩)
      have h2 := Nat.find_spec hrc'
      exact reachesIn_unique_to_root hroot h1 (.step hs h2)

/-- Backward reachability tree `AccTree M x s` of configurations of `normalizeSpaceTM M` using
at most `s + 1` work cells from which the unique normalized accepting configuration `c_acc` is
reachable. -/
def AccTree {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) :
    Finset (Cfg (NormQ Q) (NormΓ Γ) x.length s) :=
  ReachTree (stepWithin (normalizeSpaceTM M) x s) (c_acc Q Γ x.length s)

/-- `AccTree M x s` is a finite rooted tree: zero cycles, unique path length to `c_acc`, and
strictly decreasing distance along `stepWithin`. -/
theorem accTree_rooted_tree_structure {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) :
    c_acc Q Γ x.length s ∈ AccTree M x s ∧
    (∀ c ∈ AccTree M x s, ¬ ∃ k ≥ 1,
      ReachesIn (stepWithin (normalizeSpaceTM M) x s) k c c) ∧
    (∀ c ∈ AccTree M x s, ∀ k₁ k₂,
      ReachesIn (stepWithin (normalizeSpaceTM M) x s) k₁ c (c_acc Q Γ x.length s) →
      ReachesIn (stepWithin (normalizeSpaceTM M) x s) k₂ c (c_acc Q Γ x.length s) → k₁ = k₂) ∧
    (∀ c ∈ AccTree M x s, ∀ c',
      stepWithin (normalizeSpaceTM M) x s c = some c' →
      c' ∈ AccTree M x s ∧
        distToRoot (stepWithin (normalizeSpaceTM M) x s) (c_acc Q Γ x.length s) c' <
        distToRoot (stepWithin (normalizeSpaceTM M) x s) (c_acc Q Γ x.length s) c) := by
  refine ⟨root_mem_reachTree _ _, ?_, ?_, ?_⟩
  · intro c hc
    exact reaches_acyclic (stepWithin_c_acc M x s) (mem_reachTree_iff.mp hc)
  · intro _ _ k₁ k₂ h1 h2
    exact reachesIn_unique_to_root (stepWithin_c_acc M x s) h1 h2
  · intro c hc c' hs
    obtain ⟨hrc', hdist⟩ :=
      distToRoot_step (stepWithin_c_acc M x s) (mem_reachTree_iff.mp hc) hs
    exact ⟨mem_reachTree_iff.mpr hrc', by omega⟩

/-- Correspondence relation between an unbounded `FullCfg` and a fixed-width `Cfg`. -/
def CfgRel {Q Γ : Type} (blank : Γ) {n s : Nat}
    (fc : FullCfg Q Γ n) (c : Cfg Q Γ n s) : Prop :=
  fc.state = c.state ∧ fc.ihead = c.ihead ∧ fc.whead = c.whead.val ∧
    ∀ i : Nat, fc.tape.getD i blank = c.tape.getD i blank

/-- Initial configurations correspond under `CfgRel`. -/
theorem cfgRel_init {Q Γ : Type} (M : SpaceTM Q Γ) (n s : Nat) :
    CfgRel M.blank (FullCfg.init M n) (Cfg.init M n s) := by
  refine ⟨rfl, rfl, rfl, fun i => ?_⟩
  simp only [FullCfg.init, Cfg.init, List.getD_eq_getElem?_getD, List.getElem?_nil,
    Option.getD_none, List.getElem?_replicate]
  split <;> rfl

/-- Single-step correspondence between `fullStep` and `stepOutcomeOfSym`. -/
theorem cfgRel_step {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) {s : Nat}
    {fc : FullCfg Q Γ x.length} {c : Cfg Q Γ x.length s}
    (hrel : CfgRel M.blank fc c) :
    (∀ c', stepOutcomeOfSym M (readInput x c.ihead) c = .within c' →
      M.fullStep x fc = some (M.fullStepPad x fc) ∧
      CfgRel M.blank (M.fullStepPad x fc) c') ∧
    (∀ b, stepOutcomeOfSym M (readInput x c.ihead) c = .halt b →
      M.halt fc.state = some b ∧ M.fullStep x fc = none) ∧
    (stepOutcomeOfSym M (readInput x c.ihead) c = .exceedSpace →
      s + 2 ≤ (M.fullStepPad x fc).spaceUsed) := by
  obtain ⟨hst, hih, hwh, htape⟩ := hrel
  have hcw : c.whead.val < c.tape.length := by rw [c.tape_len]; exact c.whead.isLt
  have hget : fc.tape.getD fc.whead M.blank = c.tape.getD c.whead.val M.blank := by
    rw [hwh, htape c.whead.val]
  refine ⟨?_, ?_, ?_⟩
  · intro c' hstep
    unfold stepOutcomeOfSym at hstep
    cases hh : M.halt c.state with
    | some _ => simp [hh] at hstep
    | none =>
        simp only [hh] at hstep
        have hh_fc : M.halt fc.state = none := hst ▸ hh
        have hfull : M.fullStep x fc =
            some ⟨(M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)).1,
              moveInput x.length
                (M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)).2.2.1 fc.ihead,
              match (M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)).2.2.2 with
                | .left => fc.whead - 1
                | .stay => fc.whead
                | .right => fc.whead + 1,
              writeAt M.blank fc.tape fc.whead
                (M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)).2.1⟩ := by
          unfold SpaceTM.fullStep; rw [hh_fc]
        have hpad : M.fullStepPad x fc =
            ⟨(M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)).1,
              moveInput x.length
                (M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)).2.2.1 fc.ihead,
              match (M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)).2.2.2 with
                | .left => fc.whead - 1
                | .stay => fc.whead
                | .right => fc.whead + 1,
              writeAt M.blank fc.tape fc.whead
                (M.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M.blank)).2.1⟩ := by
          unfold SpaceTM.fullStepPad; rw [hfull]; rfl
        refine ⟨by unfold SpaceTM.fullStepPad; rw [hfull]; rfl, ?_⟩
        rw [hpad, hst, hih, hget]
        set tr := M.δ c.state (readInput x c.ihead) (c.tape.getD c.whead.val M.blank)
        have htr_tape : ∀ i : Nat,
            (writeAt M.blank fc.tape fc.whead tr.2.1).getD i M.blank =
            (c.tape.set c.whead.val tr.2.1).getD i M.blank := by
          intro i
          rw [writeAt_getD]
          by_cases hiw : i = fc.whead
          · subst hiw
            rw [hwh]
            simp only [↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_set_self hcw, Option.getD_some]
          · have hne : i ≠ c.whead.val := by omega
            simp only [hiw, ↓reduceIte, htape i, List.getD_eq_getElem?_getD,
              List.getElem?_set_ne (Ne.symm hne)]
        cases hdw : (M.δ c.state (readInput x c.ihead) (c.tape.getD c.whead.val M.blank)).2.2.2 with
        | left =>
            simp only [hdw] at hstep
            cases hstep
            exact ⟨rfl, rfl, by simp [hwh], htr_tape⟩
        | stay =>
            simp only [hdw] at hstep
            cases hstep
            exact ⟨rfl, rfl, by simp [hwh], htr_tape⟩
        | right =>
            simp only [hdw] at hstep
            split at hstep
            · cases hstep
              exact ⟨rfl, rfl, by simp [hwh], htr_tape⟩
            · cases hstep
  · intro b hstep
    unfold stepOutcomeOfSym at hstep
    cases hh : M.halt c.state with
    | none =>
        simp only [hh] at hstep
        split at hstep
        · cases hstep
        · cases hstep
        · split at hstep <;> cases hstep
    | some b' =>
        simp only [hh, StepOutcome.halt.injEq] at hstep
        subst hstep
        have hh_fc : M.halt fc.state = some b' := hst ▸ hh
        exact ⟨hh_fc, by unfold SpaceTM.fullStep; rw [hh_fc]⟩
  · intro hstep
    unfold stepOutcomeOfSym at hstep
    cases hh : M.halt c.state with
    | some _ => simp [hh] at hstep
    | none =>
        simp only [hh] at hstep
        have hh_fc : M.halt fc.state = none := hst ▸ hh
        cases hdw : (M.δ c.state (readInput x c.ihead) (c.tape.getD c.whead.val M.blank)).2.2.2 with
        | left => simp only [hdw] at hstep; cases hstep
        | stay => simp only [hdw] at hstep; cases hstep
        | right =>
            simp only [hdw] at hstep
            split at hstep
            · cases hstep
            · rename_i hge
              have hw_eq : c.whead.val = s := by have := c.whead.isLt; omega
              set tr := M.δ c.state (readInput x c.ihead) (c.tape.getD c.whead.val M.blank)
              have hfull : M.fullStepPad x fc =
                  ⟨tr.1, moveInput x.length tr.2.2.1 fc.ihead, fc.whead + 1,
                    writeAt M.blank fc.tape fc.whead tr.2.1⟩ := by
                rw [SpaceTM.fullStepPad_none _ _ hh_fc, hst, hih, hget]
                have hdw' : (M.δ c.state (readInput x c.ihead)
                    (c.tape.getD c.whead.val M.blank)).2.2.2 = .right := hdw
                dsimp only
                rw [hdw']
              rw [hfull]
              simp only [FullCfg.spaceUsed, hwh, hw_eq]
              omega

/-- Reaching `c` from `Cfg.init` via `stepWithin` matches `M.fullRun` via `CfgRel`. -/
theorem reaches_stepWithin_implies_fullRun {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    (s : Nat) {k : Nat} {c : Cfg Q Γ x.length s}
    (hr : ReachesIn (stepWithin M x s) k (Cfg.init M x.length s) c) :
    CfgRel M.blank (M.fullRun x k) c := by
  have hgen : ∀ (k : Nat) (c₀ c₁ : Cfg Q Γ x.length s) (fc₀ : FullCfg Q Γ x.length),
      CfgRel M.blank fc₀ c₀ → ReachesIn (stepWithin M x s) k c₀ c₁ →
      CfgRel M.blank (Nat.iterate (M.fullStepPad x) k fc₀) c₁ := by
    intro k
    induction k with
    | zero =>
        intro c₀ c₁ fc₀ hrel h
        cases h; exact hrel
    | succ k ih =>
        intro c₀ c₁ fc₀ hrel h
        cases h with
        | step hs hr' =>
            unfold stepWithin at hs
            cases ho : stepOutcomeOfSym M (readInput x c₀.ihead) c₀ with
            | halt _ => simp [ho] at hs
            | exceedSpace => simp [ho] at hs
            | within c' =>
                simp only [ho, Option.some.injEq] at hs
                subst hs
                have hrel' := ((cfgRel_step M x hrel).1 c' ho).2
                rw [Function.iterate_succ_apply]
                exact ih c' c₁ (M.fullStepPad x fc₀) hrel' hr'
  have hres := hgen k (Cfg.init M x.length s) c (FullCfg.init M x.length) (cfgRel_init M x.length s) hr
  have hrun : Nat.iterate (M.fullStepPad x) k (FullCfg.init M x.length) = M.fullRun x k := by
    simpa [SpaceTM.fullRun] using (SpaceTM.fullRun_add M x 0 k).symm
  rwa [hrun] at hres

/-- If `c_init` reaches `c_acc` within `stepWithin (normalizeSpaceTM M) x s`, then `M.Accepts x`. -/
theorem reaches_c_acc_implies_accepts {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (hr : Reaches (stepWithin (normalizeSpaceTM M) x s)
      (Cfg.init (normalizeSpaceTM M) x.length s) (c_acc Q Γ x.length s)) :
    M.Accepts x := by
  obtain ⟨k, hk⟩ := hr
  have hrel := reaches_stepWithin_implies_fullRun (normalizeSpaceTM M) x s hk
  have hnorm : (normalizeSpaceTM M).Accepts x := ⟨k, by rw [hrel.1]; rfl⟩
  exact (normalizeSpaceTM_accepts_iff M x).mp hnorm

/-- If a boundary-exceeding configuration `b` (`exceedsAt M x s b = true`) is reachable from
`Cfg.init` via `stepWithin`, then `M` exceeds `s + 1` work cells on `x` (`¬ M.SpaceBounded s x`). -/
theorem reaches_exceedsAt_implies_not_spaceBounded {Q Γ : Type} (M : SpaceTM Q Γ)
    (x : List Bool) (s : Nat) {b : Cfg Q Γ x.length s}
    (hr : Reaches (stepWithin M x s) (Cfg.init M x.length s) b)
    (hex : exceedsAt M x s b = true) : ¬ M.SpaceBounded s x := by
  intro hsb
  obtain ⟨k, hk⟩ := hr
  have hrel := reaches_stepWithin_implies_fullRun M x s hk
  dsimp only [exceedsAt] at hex
  cases ho : stepOutcomeOfSym M (readInput x b.ihead) b with
  | halt _ => rw [ho] at hex; cases hex
  | within _ => rw [ho] at hex; cases hex
  | exceedSpace =>
      have hsp := (cfgRel_step M x hrel).2.2 ho
      have hbd := hsb (k + 1)
      rw [SpaceTM.fullRun] at hbd
      omega

/-- Exact equivalence for bounded runs: if `M` uses `≤ s + 1` work cells along its run on `x`
(no `exceedSpace`), then every step of `M.fullRun x t` matches `stepWithin` from `Cfg.init`. -/
theorem fullRun_matches_stepWithin {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (hsb : M.SpaceBounded s x) :
    ∀ t : Nat,
      ∃ c : Cfg Q Γ x.length s,
        Reaches (stepWithin M x s) (Cfg.init M x.length s) c ∧
        CfgRel M.blank (M.fullRun x t) c := by
  intro t
  induction t with
  | zero => exact ⟨Cfg.init M x.length s, ⟨0, .refl _⟩, cfgRel_init M x.length s⟩
  | succ t ih =>
      obtain ⟨c, ⟨k, hk⟩, hrel⟩ := ih
      cases ho : stepOutcomeOfSym M (readInput x c.ihead) c with
      | within c' =>
          have hst := (cfgRel_step M x hrel).1 c' ho
          have hsw : stepWithin M x s c = some c' := by unfold stepWithin; rw [ho]
          exact ⟨c', ⟨k + 1, reachesIn_trans hk (.step hsw (.refl c'))⟩, hst.2⟩
      | halt b =>
          have ⟨hh, hf⟩ := (cfgRel_step M x hrel).2.1 b ho
          have hpad : M.fullStepPad x (M.fullRun x t) = M.fullRun x t := by
            unfold SpaceTM.fullStepPad; rw [hf]; rfl
          refine ⟨c, ⟨k, hk⟩, ?_⟩
          rw [SpaceTM.fullRun, hpad]
          exact hrel
      | exceedSpace =>
          exfalso
          have hsp := (cfgRel_step M x hrel).2.2 ho
          have hbd := hsb (t + 1)
          rw [SpaceTM.fullRun] at hbd
          omega

/-- Completeness for bounded normalized machines: if `M.Accepts x` and `M.SpaceBounded s x`,
then `c_init` reaches `c_acc` in `AccTree M x (s + 2)`. -/
theorem accepts_and_spaceBounded_implies_mem_accTree {Q Γ : Type}
    [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (hacc : M.Accepts x) (hsb : M.SpaceBounded s x) :
    Cfg.init (normalizeSpaceTM M) x.length (s + 2) ∈ AccTree M x (s + 2) := by
  obtain ⟨u, hst, hi, hw, hl, ht, _⟩ :=
    normalizeSpaceTM_accepts_bounded M x s hacc fun t _ => hsb t
  have hnsb := normalizeSpaceTM_spaceBounded M s x hsb
  obtain ⟨c, hrc, hrel⟩ := fullRun_matches_stepWithin (normalizeSpaceTM M) x (s + 2) hnsb u
  have hc_eq : c = c_acc Q Γ x.length (s + 2) := by
    have hbl : (normalizeSpaceTM M).blank = NormΓ.unvisited := rfl
    refine Cfg.ext ?_ (Fin.ext ?_) (Fin.ext ?_) ?_
    · rw [← hrel.1, hst]; rfl
    · show c.ihead.val = 0; rw [← hrel.2.1, hi]
    · show c.whead.val = 0; rw [← hrel.2.2.1, hw]
    · refine List.ext_getElem (by rw [c.tape_len]; exact (c_acc Q Γ x.length (s + 2)).tape_len.symm)
        fun i hi1 hi2 => ?_
      have h1 : c.tape.getD i .unvisited = c.tape[i]'hi1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      have h2 : (c_acc Q Γ x.length (s + 2)).tape.getD i .unvisited =
          (c_acc Q Γ x.length (s + 2)).tape[i]'hi2 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
      have hrep : (c_acc Q Γ x.length (s + 2)).tape.getD i .unvisited = .unvisited := by
        dsimp only [c_acc]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      have hrel_t := hrel.2.2.2 i
      rw [hbl] at hrel_t
      rw [← h1, ← hrel_t, ht i, ← hrep, h2]
  rw [hc_eq] at hrc
  exact mem_reachTree_iff.mpr hrc

end PNP.Sipser80ConfigTreeCore
