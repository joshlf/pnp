/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic

/-!
# Concurrent Labeled Transition Systems, Action Independence, and Stuttering-Invariant `LTL₋ₓ`

This module lays the semantic foundations for Doron Peled, *"All from one, one for all: on model
checking using representatives"*, *Computer Aided Verification (CAV '93)*, LNCS 697, pp. 409–423
(1993, `doi:10.1007/3-540-56922-7_34`), together with its journal presentation (*Formal Methods in
System Design* 9(1–2):77–106, 1996) and the textbook exposition of Clarke, Grumberg, and Peled
(*Model Checking*, MIT Press, 1999, Chapter 10).

## Contents

1. **Deterministic-Action Labeled Transition Systems (`DetLTS`):**
   A transition system `(S, s₀, Act, enabled, exec, label)` with finite enabled action sets
   `enabled : S → Finset Act`, deterministic execution `exec : S → Act → S`, and atomic-proposition
   labeling `label : S → AP → Bool`. Both finite action executions (`ValidActSeq`, `execSeq`,
   `Reachable`) and maximal infinite/deadlock-extended paths (`MaximalPath`) are defined.
2. **Action Independence and Invisibility (`Indep`, `Dep`, `Invisible`, `Visible`):**
   An action pair `(α, β)` is independent (`Indep ts α β`) when `α ≠ β`, enabledness of either
   action is preserved across execution of the other, and their executions commute:
   `exec (exec s α) β = exec (exec s β) α`. An action `α` is invisible (`Invisible ts α`) when
   executing it from any enabled state leaves the atomic labeling `label` unchanged.
3. **Stuttering Equivalence of Finite and Infinite Traces (`FinStutterEquiv`, `StutterEquiv`):**
   Finite traces are compared by collapsing adjacent duplicates (`compressFin`). Infinite traces
   `σ τ : ℕ → α` are compared both via canonical maximal-block compression (`compressedTrace`) and
   via Clarke–Grumberg–Peled strictly monotone block alignments (`StutterAlign`), and the two
   characterizations are proved equivalent (`stutterEquiv_iff_stutterAlign`).
4. **Next-Free Linear Temporal Logic (`LTLx`) and Stuttering Invariance:**
   Formalizes next-free LTL (`ap`, `not`, `and`, `until`, plus derived `tt`, `ff`, `or`, `imp`,
   `eventually` (`F`), `always` (`G`)) and proves Peled's/Lamport's stuttering-invariance theorem:
   `StutterEquiv σ τ → (LTLx.Sat σ φ ↔ LTLx.Sat τ φ)` (`peled93_ltlx_stutter_invariant`).

## Prior-Art Credit

Partial-order reduction builds on Valmari's stubborn sets (1990), Peled's ample sets (1993, 1994,
1996), Godefroid's persistent and sleep sets (1996), and Clarke–Grumberg–Peled (1999). Prior
mechanizations of partial-order reduction include Brunner and Lammich's Isabelle/HOL AFP entry
`Partial_Order_Reduction` and Coq/Lean developments of stuttering-invariant temporal logic.
-/

namespace PNP.Peled93ConcurrentActionIndepCore

/-! ## Section 1: Deterministic-Action Labeled Transition Systems -/

/-- A deterministic-action labeled transition system `TS := (S, s₀, Act, enabled, exec, L)` with
finite enabled action sets `enabled : S → Finset Act` and Boolean atomic-proposition labeling
`label : S → AP → Bool`. -/
structure DetLTS (S Act AP : Type) where
  -- Initial state `s₀`.
  init : S
  -- Finite set of actions enabled at each state `s`.
  enabled : S → Finset Act
  -- Deterministic successor state `exec s α` after firing action `α` at state `s`.
  exec : S → Act → S
  -- Atomic-proposition valuation `label s p` at state `s`.
  label : S → AP → Bool

namespace DetLTS

variable {S Act AP : Type}

/-- Predicate stating that action `α` is enabled at state `s`. -/
def IsEnabled (ts : DetLTS S Act AP) (s : S) (α : Act) : Prop :=
  α ∈ ts.enabled s

/-- Predicate stating that state `s` is a deadlock (no enabled actions). -/
def IsDeadlock (ts : DetLTS S Act AP) (s : S) : Prop :=
  ts.enabled s = ∅

/-- Executes a finite list of actions sequentially from state `s`. -/
def execSeq (ts : DetLTS S Act AP) : S → List Act → S
  | s, [] => s
  | s, α :: w => ts.execSeq (ts.exec s α) w

/-- Executing the empty sequence leaves the state unchanged. -/
@[simp] theorem execSeq_nil (ts : DetLTS S Act AP) (s : S) :
    ts.execSeq s [] = s := rfl

/-- Executing a cons sequence steps by the head action and recurses on the tail. -/
@[simp] theorem execSeq_cons (ts : DetLTS S Act AP) (s : S) (α : Act) (w : List Act) :
    ts.execSeq s (α :: w) = ts.execSeq (ts.exec s α) w := rfl

/-- Executing a concatenated action sequence equals executing the first part then the second. -/
theorem execSeq_append (ts : DetLTS S Act AP) (s : S) (u v : List Act) :
    ts.execSeq s (u ++ v) = ts.execSeq (ts.execSeq s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons α u ih => exact ih (ts.exec s α)

/-- A finite action list `w` is valid from `s` when each action is enabled at its intermediate
state. -/
def ValidActSeq (ts : DetLTS S Act AP) : S → List Act → Prop
  | _, [] => True
  | s, α :: w => α ∈ ts.enabled s ∧ ts.ValidActSeq (ts.exec s α) w

/-- The empty action sequence is always valid. -/
@[simp] theorem validActSeq_nil (ts : DetLTS S Act AP) (s : S) :
    ts.ValidActSeq s [] := trivial

/-- Unfolding `ValidActSeq` on a cons list. -/
@[simp] theorem validActSeq_cons (ts : DetLTS S Act AP) (s : S) (α : Act) (w : List Act) :
    ts.ValidActSeq s (α :: w) ↔ α ∈ ts.enabled s ∧ ts.ValidActSeq (ts.exec s α) w := Iff.rfl

/-- Validity of a concatenated action sequence splits into validity of the prefix and suffix. -/
theorem validActSeq_append (ts : DetLTS S Act AP) (s : S) (u v : List Act) :
    ts.ValidActSeq s (u ++ v) ↔
      ts.ValidActSeq s u ∧ ts.ValidActSeq (ts.execSeq s u) v := by
  induction u generalizing s with
  | nil => simp
  | cons α u ih =>
      simp only [List.cons_append, validActSeq_cons, execSeq_cons, ih, and_assoc]

/-- Any prefix `w.take i` of a valid action sequence is valid. -/
theorem validActSeq_take (ts : DetLTS S Act AP) {s : S} {w : List Act}
    (hw : ts.ValidActSeq s w) (i : ℕ) :
    ts.ValidActSeq s (w.take i) := by
  have h : w.take i ++ w.drop i = w := List.take_append_drop i w
  rw [← h, validActSeq_append] at hw
  exact hw.1

/-- Any suffix `w.drop i` of a valid action sequence is valid from the intermediate state
`ts.execSeq s (w.take i)`. -/
theorem validActSeq_drop (ts : DetLTS S Act AP) {s : S} {w : List Act}
    (hw : ts.ValidActSeq s w) (i : ℕ) :
    ts.ValidActSeq (ts.execSeq s (w.take i)) (w.drop i) := by
  have h : w.take i ++ w.drop i = w := List.take_append_drop i w
  rw [← h, validActSeq_append] at hw
  exact hw.2

/-- Reachability from state `s` to state `t` via some finite valid action sequence. -/
def Reachable (ts : DetLTS S Act AP) (s t : S) : Prop :=
  ∃ w : List Act, ts.ValidActSeq s w ∧ ts.execSeq s w = t

/-- Every state is reachable from itself. -/
theorem reachable_refl (ts : DetLTS S Act AP) (s : S) : ts.Reachable s s :=
  ⟨[], trivial, rfl⟩

/-- Reachability is transitive. -/
theorem reachable_trans (ts : DetLTS S Act AP) {s t u : S}
    (h1 : ts.Reachable s t) (h2 : ts.Reachable t u) : ts.Reachable s u := by
  rcases h1 with ⟨w1, hv1, rfl⟩
  rcases h2 with ⟨w2, hv2, rfl⟩
  exact ⟨w1 ++ w2, (ts.validActSeq_append s w1 w2).mpr ⟨hv1, hv2⟩, ts.execSeq_append s w1 w2⟩

/-- One enabled step yields reachability. -/
theorem reachable_step (ts : DetLTS S Act AP) {s : S} {α : Act} (h : α ∈ ts.enabled s) :
    ts.Reachable s (ts.exec s α) :=
  ⟨[α], ⟨h, trivial⟩, rfl⟩

/-- Finite label trace collected along a finite action sequence from `s`, starting with `label s`. -/
def traceOfSeq (ts : DetLTS S Act AP) : S → List Act → List (AP → Bool)
  | s, [] => [ts.label s]
  | s, α :: w => ts.label s :: ts.traceOfSeq (ts.exec s α) w

/-- Length of `traceOfSeq s w` is `w.length + 1`. -/
theorem traceOfSeq_length (ts : DetLTS S Act AP) (s : S) (w : List Act) :
    (ts.traceOfSeq s w).length = w.length + 1 := by
  induction w generalizing s with
  | nil => rfl
  | cons α w ih => simp [traceOfSeq, ih]

/-- A maximal execution path in `ts`: at every step `i`, either some enabled action `α` is fired
to move to `ts.exec (state i) α`, or `state i` is a deadlock and the path stutters at `state i`
(matching the standard Clarke–Grumberg–Peled deadlock-stuttering convention for LTL). -/
structure MaximalPath (ts : DetLTS S Act AP) where
  -- State visited at discrete time step `i`.
  state : ℕ → S
  -- Validity of each transition step (either an enabled action or a deadlock self-stutter).
  step : ∀ i : ℕ,
    (∃ α ∈ ts.enabled (state i), state (i + 1) = ts.exec (state i) α) ∨
    (ts.enabled (state i) = ∅ ∧ state (i + 1) = state i)

/-- The infinite atomic-proposition label trace induced by a maximal path `π`. -/
def MaximalPath.labelTrace {ts : DetLTS S Act AP} (π : MaximalPath ts) : ℕ → AP → Bool :=
  fun i => ts.label (π.state i)

/-- Shifts a maximal path forward by `k` steps. -/
def MaximalPath.shift {ts : DetLTS S Act AP} (π : MaximalPath ts) (k : ℕ) : MaximalPath ts where
  state i := π.state (k + i)
  step i := by
    have hs := π.step (k + i)
    rwa [show k + (i + 1) = k + i + 1 by omega]

/-- Shifting a maximal path shifts its label trace identically. -/
@[simp] theorem MaximalPath.labelTrace_shift {ts : DetLTS S Act AP} (π : MaximalPath ts) (k i : ℕ) :
    (π.shift k).labelTrace i = π.labelTrace (k + i) := rfl

/-- Shifting twice adds the offsets. -/
theorem MaximalPath.shift_shift {ts : DetLTS S Act AP} (π : MaximalPath ts) (j k : ℕ) :
    (π.shift j).shift k = π.shift (j + k) := by
  cases π
  simp only [MaximalPath.shift, MaximalPath.mk.injEq]
  funext i
  congr 1
  omega

/-- Constant maximal path stuck at a deadlock state `d`. -/
def MaximalPath.ofDeadlock {ts : DetLTS S Act AP} (d : S) (hd : ts.IsDeadlock d) :
    MaximalPath ts where
  state _ := d
  step _ := Or.inr ⟨hd, rfl⟩

/-- Prepends a single valid transition `s --α--> π.state 0` onto a maximal path `π`. -/
def MaximalPath.consStep {ts : DetLTS S Act AP} {s : S} {α : Act}
    (hα : α ∈ ts.enabled s) (π : MaximalPath ts) (h0 : ts.exec s α = π.state 0) :
    MaximalPath ts where
  state
    | 0 => s
    | i + 1 => π.state i
  step
    | 0 => Or.inl ⟨α, hα, h0.symm⟩
    | i + 1 => π.step i

/-- Helper constructing `prependSeq` together with its initial-state proof. -/
private def MaximalPath.prependSeqAux {ts : DetLTS S Act AP} :
    ∀ {s : S} (w : List Act), ts.ValidActSeq s w →
      (π : MaximalPath ts) → ts.execSeq s w = π.state 0 →
      { p : MaximalPath ts // p.state 0 = s }
  | _, [], _, π, h0 => ⟨π, h0.symm⟩
  | _, _ :: w, hw, π, h0 =>
      let tail := MaximalPath.prependSeqAux w hw.2 π h0
      ⟨MaximalPath.consStep hw.1 tail.1 tail.2.symm, rfl⟩

/-- Prepends a finite valid action sequence `w` from `s` onto a maximal path `π` starting at
`ts.execSeq s w`. -/
def MaximalPath.prependSeq {ts : DetLTS S Act AP}
    {s : S} (w : List Act) (hw : ts.ValidActSeq s w)
    (π : MaximalPath ts) (h0 : ts.execSeq s w = π.state 0) : MaximalPath ts :=
  (MaximalPath.prependSeqAux w hw π h0).1

/-- The initial state of `prependSeq w hw π h0` is `s`. -/
@[simp] theorem MaximalPath.prependSeq_state_zero {ts : DetLTS S Act AP}
    {s : S} (w : List Act) (hw : ts.ValidActSeq s w) (π : MaximalPath ts)
    (h0 : ts.execSeq s w = π.state 0) :
    (MaximalPath.prependSeq w hw π h0).state 0 = s :=
  (MaximalPath.prependSeqAux w hw π h0).2

/-- For `i ≤ w.length`, state `i` of `prependSeq` equals `ts.execSeq s (w.take i)`. -/
theorem MaximalPath.prependSeq_state_le {ts : DetLTS S Act AP}
    {s : S} (w : List Act) (hw : ts.ValidActSeq s w) (π : MaximalPath ts)
    (h0 : ts.execSeq s w = π.state 0) :
    ∀ {i : ℕ}, i ≤ w.length →
      (MaximalPath.prependSeq w hw π h0).state i = ts.execSeq s (w.take i) := by
  induction w generalizing s with
  | nil =>
      intro i hi
      have : i = 0 := Nat.le_zero.mp hi
      subst this
      exact h0.symm
  | cons α w ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact ih hw.2 h0 (Nat.le_of_succ_le_succ hi)

/-- Shifting `prependSeq w hw π h0` by `w.length` recovers `π`. -/
theorem MaximalPath.prependSeq_state_add {ts : DetLTS S Act AP}
    {s : S} (w : List Act) (hw : ts.ValidActSeq s w) (π : MaximalPath ts)
    (h0 : ts.execSeq s w = π.state 0) (j : ℕ) :
    (MaximalPath.prependSeq w hw π h0).state (w.length + j) = π.state j := by
  induction w generalizing s with
  | nil => simp [MaximalPath.prependSeq, MaximalPath.prependSeqAux]
  | cons α w ih =>
      simp only [List.length_cons, Nat.succ_add]
      exact ih hw.2 h0

/-- Every state visited along a maximal path `π` is reachable from `π.state 0`. -/
theorem MaximalPath.reachable_state {ts : DetLTS S Act AP} (π : MaximalPath ts) (k : ℕ) :
    ts.Reachable (π.state 0) (π.state k) := by
  induction k with
  | zero => exact ts.reachable_refl (π.state 0)
  | succ k ih =>
      rcases π.step k with ⟨α, hα, hstep⟩ | ⟨_, hstep⟩
      · rw [hstep]
        exact ts.reachable_trans ih (ts.reachable_step hα)
      · rw [hstep]
        exact ih

/-- Every reachable state `t` from `s` extends to a maximal path starting at `s` that visits `t`
at some time index `k`. -/
theorem exists_maximalPath_visiting (ts : DetLTS S Act AP) {s t : S} (hr : ts.Reachable s t) :
    ∃ (π : MaximalPath ts) (k : ℕ), π.state 0 = s ∧ π.state k = t := by
  classical
  -- First construct an arbitrary maximal path from `t` by choosing an enabled action whenever one exists.
  let nextOf (u : S) : S :=
    if h : (ts.enabled u).Nonempty then ts.exec u h.choose else u
  let πt : MaximalPath ts :=
    { state := fun i => Nat.iterate nextOf i t
      step := fun i => by
        simp only [Function.iterate_succ_apply']
        by_cases h : (ts.enabled (nextOf^[i] t)).Nonempty
        · left
          exact ⟨h.choose, h.choose_spec, by simp [nextOf, h]⟩
        · right
          refine ⟨Finset.not_nonempty_iff_eq_empty.mp h, by simp [nextOf, h]⟩ }
  rcases hr with ⟨w, hw, rfl⟩
  refine ⟨MaximalPath.prependSeq w hw πt rfl, w.length, ?_, ?_⟩
  · exact MaximalPath.prependSeq_state_zero w hw πt rfl
  · have h := MaximalPath.prependSeq_state_add w hw πt rfl 0
    simpa [πt] using h

end DetLTS

/-! ## Section 2: Action Independence and Invisibility -/

/-- Peled (1993) / Clarke–Grumberg–Peled Def. 10.1 action independence relation on a `DetLTS`:
actions `α` and `β` are independent when `α ≠ β`, firing either preserves enabledness of the other,
and their executions commute from every jointly-enabled state. -/
structure Indep {S Act AP : Type} (ts : DetLTS S Act AP) (α β : Act) : Prop where
  -- Independent actions are distinct (irreflexivity).
  ne : α ≠ β
  -- Firing `α` keeps `β` enabled whenever both are enabled at `s`.
  en_left : ∀ s, α ∈ ts.enabled s → β ∈ ts.enabled s → β ∈ ts.enabled (ts.exec s α)
  -- Firing `β` keeps `α` enabled whenever both are enabled at `s`.
  en_right : ∀ s, α ∈ ts.enabled s → β ∈ ts.enabled s → α ∈ ts.enabled (ts.exec s β)
  -- Executing `α` then `β` reaches the exact same state as `β` then `α`.
  comm : ∀ s, α ∈ ts.enabled s → β ∈ ts.enabled s →
    ts.exec (ts.exec s α) β = ts.exec (ts.exec s β) α

/-- Action dependence is the negation of independence. -/
def Dep {S Act AP : Type} (ts : DetLTS S Act AP) (α β : Act) : Prop :=
  ¬ Indep ts α β

/-- Independence is irreflexive. -/
theorem indep_irrefl {S Act AP : Type} (ts : DetLTS S Act AP) (α : Act) :
    ¬ Indep ts α α :=
  fun h => h.ne rfl

/-- Independence is symmetric. -/
theorem indep_symm {S Act AP : Type} {ts : DetLTS S Act AP} {α β : Act}
    (h : Indep ts α β) : Indep ts β α where
  ne := h.ne.symm
  en_left s hβ hα := h.en_right s hα hβ
  en_right s hβ hα := h.en_left s hα hβ
  comm s hβ hα := (h.comm s hα hβ).symm

/-- Dependence is reflexive. -/
theorem dep_refl {S Act AP : Type} (ts : DetLTS S Act AP) (α : Act) :
    Dep ts α α :=
  indep_irrefl ts α

/-- Dependence is symmetric. -/
theorem dep_symm {S Act AP : Type} {ts : DetLTS S Act AP} {α β : Act}
    (h : Dep ts α β) : Dep ts β α :=
  fun hi => h (indep_symm hi)

/-- An action `α` is invisible in `ts` when executing it from any enabled state leaves the
atomic-proposition labeling `ts.label` unchanged. -/
def Invisible {S Act AP : Type} (ts : DetLTS S Act AP) (α : Act) : Prop :=
  ∀ s, α ∈ ts.enabled s → ts.label (ts.exec s α) = ts.label s

/-- An action is visible when it is not invisible (some enabled execution changes `ts.label`). -/
def Visible {S Act AP : Type} (ts : DetLTS S Act AP) (α : Act) : Prop :=
  ¬ Invisible ts α

/-- Sequence commutation for an action `α` independent of every action in a valid sequence `w`:
`α` remains enabled after `w`, `w` remains valid after `α`, and `execSeq (exec s α) w =
exec (execSeq s w) α`. -/
theorem indep_execSeq_comm {S Act AP : Type} (ts : DetLTS S Act AP)
    {s : S} {α : Act} {w : List Act}
    (hα : α ∈ ts.enabled s) (hw : ts.ValidActSeq s w)
    (hind : ∀ β ∈ w, Indep ts α β) :
    α ∈ ts.enabled (ts.execSeq s w) ∧
    ts.ValidActSeq (ts.exec s α) w ∧
    ts.execSeq (ts.exec s α) w = ts.exec (ts.execSeq s w) α := by
  induction w generalizing s with
  | nil => exact ⟨hα, trivial, rfl⟩
  | cons β w ih =>
      rcases hw with ⟨hβ, hw'⟩
      have hαβ : Indep ts α β := hind β (List.mem_cons_self ..)
      have hα_after_β : α ∈ ts.enabled (ts.exec s β) := hαβ.en_right s hα hβ
      have hβ_after_α : β ∈ ts.enabled (ts.exec s α) := hαβ.en_left s hα hβ
      have hcomm : ts.exec (ts.exec s α) β = ts.exec (ts.exec s β) α := hαβ.comm s hα hβ
      have ⟨h1, h2, h3⟩ := ih hα_after_β hw' (fun γ hγ => hind γ (List.mem_cons_of_mem _ hγ))
      refine ⟨h1, ⟨hβ_after_α, ?_⟩, ?_⟩
      · rwa [hcomm]
      · simp only [DetLTS.execSeq_cons, hcomm]
        exact h3

/-- If `α` is invisible and independent of every action in a valid sequence `w`, then executing `α`
first leaves every intermediate state label along `w` unchanged. -/
theorem invisible_indep_execSeq_label {S Act AP : Type} (ts : DetLTS S Act AP)
    {s : S} {α : Act} {w : List Act}
    (hα : α ∈ ts.enabled s) (hinv : Invisible ts α) (hw : ts.ValidActSeq s w)
    (hind : ∀ β ∈ w, Indep ts α β) (i : ℕ) :
    ts.label (ts.execSeq (ts.exec s α) (w.take i)) = ts.label (ts.execSeq s (w.take i)) := by
  have hwt : ts.ValidActSeq s (w.take i) := ts.validActSeq_take hw i
  have hindt : ∀ β ∈ w.take i, Indep ts α β := fun β hβ => hind β (List.mem_of_mem_take hβ)
  obtain ⟨hα', _, hcomm⟩ := indep_execSeq_comm ts hα hwt hindt
  rw [hcomm]
  exact hinv _ hα'

/-! ## Section 3: Stuttering Equivalence of Finite and Infinite Traces -/

/-- Collapses consecutive identical elements of a finite list (canonical stutter-free trace). -/
def compressFin {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if x = y then compressFin (y :: rest) else x :: compressFin (y :: rest)

/-- Compressing the empty list returns `[]`. -/
@[simp] theorem compressFin_nil {α : Type} [DecidableEq α] :
    compressFin ([] : List α) = [] := rfl

/-- Compressing a singleton returns the singleton. -/
@[simp] theorem compressFin_singleton {α : Type} [DecidableEq α] (x : α) :
    compressFin [x] = [x] := rfl

/-- Prepending a duplicate of the head element does not change `compressFin`. -/
@[simp] theorem compressFin_dup {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    compressFin (x :: x :: xs) = compressFin (x :: xs) := by
  simp [compressFin]

/-- Prepending a distinct head element preserves it at the head of `compressFin`. -/
theorem compressFin_cons_ne {α : Type} [DecidableEq α] {x y : α} (h : x ≠ y) (xs : List α) :
    compressFin (x :: y :: xs) = x :: compressFin (y :: xs) := by
  simp [compressFin, h]

/-- The head of `compressFin (x :: xs)` is always `x`. -/
theorem compressFin_cons_head {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    ∃ rest, compressFin (x :: xs) = x :: rest := by
  induction xs generalizing x with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
      by_cases h : x = y
      · subst h
        simpa [compressFin] using ih x
      · exact ⟨compressFin (y :: ys), compressFin_cons_ne h ys⟩

/-- `compressFin` is idempotent. -/
theorem compressFin_idem {α : Type} [DecidableEq α] (xs : List α) :
    compressFin (compressFin xs) = compressFin xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          by_cases h : x = y
          · subst h
            simpa [compressFin] using ih
          · rw [compressFin_cons_ne h ys]
            obtain ⟨rest, hrest⟩ := compressFin_cons_head y ys
            rw [hrest, compressFin_cons_ne h rest]
            rw [hrest] at ih
            rw [ih]

/-- Finite stuttering equivalence: two finite label lists collapse to the same stutter-free list. -/
def FinStutterEquiv {α : Type} [DecidableEq α] (l₁ l₂ : List α) : Prop :=
  compressFin l₁ = compressFin l₂

/-- Finite stuttering equivalence is reflexive. -/
theorem finStutterEquiv_refl {α : Type} [DecidableEq α] (l : List α) :
    FinStutterEquiv l l := rfl

/-- Finite stuttering equivalence is symmetric. -/
theorem finStutterEquiv_symm {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h : FinStutterEquiv l₁ l₂) : FinStutterEquiv l₂ l₁ := h.symm

/-- Finite stuttering equivalence is transitive. -/
theorem finStutterEquiv_trans {α : Type} [DecidableEq α] {l₁ l₂ l₃ : List α}
    (h1 : FinStutterEquiv l₁ l₂) (h2 : FinStutterEquiv l₂ l₃) : FinStutterEquiv l₁ l₃ :=
  h1.trans h2

/-- Returns `some (t + d)` where `d` is the least positive offset at which `σ (t + d) ≠ σ t`,
or `none` if `σ` is constant from time `t` onward. -/
noncomputable def nextChange {α : Type} (σ : ℕ → α) (t : ℕ) : Option ℕ :=
  open Classical in
  if h : ∃ d : ℕ, σ (t + d) ≠ σ t then some (t + Nat.find h) else none

/-- Start index of the `k`-th maximal constant stuttering block of an infinite trace `σ`, or
`none` if `σ` has fewer than `k + 1` maximal blocks (i.e., became permanently constant earlier). -/
noncomputable def blockStart {α : Type} (σ : ℕ → α) : ℕ → Option ℕ
  | 0 => some 0
  | k + 1 => (blockStart σ k).bind (nextChange σ)

/-- The canonical stutter-free compressed infinite trace: maps block index `k` to `some c` if
a `k`-th maximal constant block exists (with value `c`), and `none` once `σ` stabilizes. -/
noncomputable def compressedTrace {α : Type} (σ : ℕ → α) (k : ℕ) : Option α :=
  (blockStart σ k).map σ

/-- Infinite stuttering equivalence (`StutterEquiv σ τ`): the canonical stutter-free compressed
label sequences of `σ` and `τ` coincide at every block index. -/
def StutterEquiv {α : Type} (σ τ : ℕ → α) : Prop :=
  compressedTrace σ = compressedTrace τ

/-- Clarke–Grumberg–Peled (Def. 10.6) block-alignment characterization of stuttering equivalence:
there exist strictly increasing block boundary functions `a, b : ℕ → ℕ` starting at `0` such that
every position in block `[a k, a (k + 1))` of `σ` agrees with every position in block
`[b k, b (k + 1))` of `τ`. -/
def StutterAlign {α : Type} (σ τ : ℕ → α) : Prop :=
  ∃ (a b : ℕ → ℕ),
    a 0 = 0 ∧ b 0 = 0 ∧ StrictMono a ∧ StrictMono b ∧
    ∀ k i j, a k ≤ i → i < a (k + 1) → b k ≤ j → j < b (k + 1) → σ i = τ j

/-- Infinite stuttering equivalence is reflexive. -/
theorem stutterEquiv_refl {α : Type} (σ : ℕ → α) : StutterEquiv σ σ := rfl

/-- Infinite stuttering equivalence is symmetric. -/
theorem stutterEquiv_symm {α : Type} {σ τ : ℕ → α} (h : StutterEquiv σ τ) :
    StutterEquiv τ σ := h.symm

/-- Infinite stuttering equivalence is transitive. -/
theorem stutterEquiv_trans {α : Type} {σ τ ρ : ℕ → α}
    (h1 : StutterEquiv σ τ) (h2 : StutterEquiv τ ρ) : StutterEquiv σ ρ := h1.trans h2

/-- Stuttering-equivalent infinite traces agree at index `0`. -/
theorem stutterEquiv_zero {α : Type} {σ τ : ℕ → α} (h : StutterEquiv σ τ) :
    σ 0 = τ 0 := by
  have h0 := congrFun h 0
  simpa [compressedTrace, blockStart] using h0

/-- Characterizes `nextChange σ t = none` as `σ` being constant from `t` onward. -/
theorem nextChange_eq_none_iff {α : Type} (σ : ℕ → α) (t : ℕ) :
    nextChange σ t = none ↔ ∀ i, t ≤ i → σ i = σ t := by
  classical
  simp only [nextChange]
  split_ifs with h
  · simp only [false_iff, not_forall]
    rcases h with ⟨d, hd⟩
    exact ⟨t + d, Nat.le_add_right t d, hd⟩
  · simp only [true_iff]
    intro i hi
    by_contra hne
    exact h ⟨i - t, by rwa [Nat.add_sub_of_le hi]⟩

/-- Characterizes `nextChange σ t = some t'` as `t'` being the least index `> t` with `σ t' ≠ σ t`. -/
theorem nextChange_eq_some_iff {α : Type} (σ : ℕ → α) (t t' : ℕ) :
    nextChange σ t = some t' ↔
      t < t' ∧ σ t' ≠ σ t ∧ ∀ i, t ≤ i → i < t' → σ i = σ t := by
  classical
  simp only [nextChange]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hspec : σ (t + Nat.find h) ≠ σ t := Nat.find_spec h
      have hpos : 0 < Nat.find h := by
        by_contra h0
        have hz : Nat.find h = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, Nat.add_zero] at hspec
        exact hspec rfl
      refine ⟨by omega, hspec, fun i hti hit => ?_⟩
      by_contra hne
      have hle := Nat.find_min' h (m := i - t) (by rwa [Nat.add_sub_of_le hti])
      omega
    · rintro ⟨hlt, hne, hmin⟩
      have hle : Nat.find h ≤ t' - t :=
        Nat.find_min' h (m := t' - t) (by rwa [Nat.add_sub_of_le (Nat.le_of_lt hlt)])
      have hge : t' - t ≤ Nat.find h := by
        by_contra hlt2
        have := hmin (t + Nat.find h) (Nat.le_add_right t _) (by omega)
        exact Nat.find_spec h this
      omega
  · simp only [false_iff]
    rintro ⟨hlt, hne, _⟩
    exact h ⟨t' - t, by rwa [Nat.add_sub_of_le (Nat.le_of_lt hlt)]⟩

/-- If `σ` is constant on `[t, t']` (with `t ≤ t'`), then `nextChange σ t = nextChange σ t'`. -/
theorem nextChange_eq_of_const_interval {α : Type} (σ : ℕ → α) {t t' : ℕ}
    (hle : t ≤ t') (hconst : ∀ i, t ≤ i → i ≤ t' → σ i = σ t) :
    nextChange σ t = nextChange σ t' := by
  have heq : σ t' = σ t := hconst t' hle (le_refl t')
  cases h : nextChange σ t' with
  | none =>
      rw [nextChange_eq_none_iff] at h ⊢
      intro i hi
      by_cases hit : i ≤ t'
      · exact hconst i hi hit
      · exact (h i (by omega)).trans heq
  | some u =>
      rw [nextChange_eq_some_iff] at h ⊢
      rcases h with ⟨hlt, hne, hmin⟩
      refine ⟨by omega, by rwa [heq] at hne, fun i hti hiu => ?_⟩
      by_cases hit : i ≤ t'
      · exact hconst i hti hit
      · exact (hmin i (by omega) hiu).trans heq

/-- Any strictly increasing sequence `a : ℕ → ℕ` with `a 0 = 0` partitions `ℕ` into half-open
blocks `[a k, a (k + 1))`. -/
theorem exists_block_of_strictMono {a : ℕ → ℕ} (ha0 : a 0 = 0) (hmono : StrictMono a) (i : ℕ) :
    ∃ k : ℕ, a k ≤ i ∧ i < a (k + 1) := by
  classical
  have hid : ∀ n, n ≤ a n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
        have hlt : a n < a (n + 1) := hmono (Nat.lt_succ_self n)
        omega
  have hgt : ∃ m, i < a m := ⟨i + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hid (i + 1))⟩
  let m := Nat.find hgt
  have hm_lt : i < a m := Nat.find_spec hgt
  have hm_pos : 0 < m := by
    by_contra h0
    have hz : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, ha0] at hm_lt
    exact Nat.not_lt_zero i hm_lt
  refine ⟨m - 1, ?_, by rwa [Nat.sub_add_cancel hm_pos]⟩
  by_contra hlt
  have hle := Nat.find_min' hgt (m := m - 1) (Nat.lt_of_not_ge hlt)
  omega

/-- The block index of `i` in a strictly increasing partition `a` is unique. -/
theorem block_unique_of_strictMono {a : ℕ → ℕ} (hmono : StrictMono a) {k₁ k₂ i : ℕ}
    (h1l : a k₁ ≤ i) (h1u : i < a (k₁ + 1)) (h2l : a k₂ ≤ i) (h2u : i < a (k₂ + 1)) :
    k₁ = k₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : a (k₁ + 1) ≤ a k₂ := hmono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have : a (k₂ + 1) ≤ a k₁ := hmono.monotone (Nat.succ_le_of_lt hgt)
    omega

/-- Monotonicity of `blockStart σ k = none`: once `blockStart` becomes `none`, all later entries
are `none`. -/
theorem blockStart_none_mono {α : Type} (σ : ℕ → α) {k : ℕ} (h : blockStart σ k = none) :
    ∀ m, k ≤ m → blockStart σ m = none := by
  intro m hm
  induction hm with
  | refl => exact h
  | step _ ih => simp [blockStart, ih]

/-- For every `k` where `blockStart σ (k + 1) = some s₁`, `blockStart σ k = some s₀` with
`s₀ < s₁`, `σ s₁ ≠ σ s₀`, and `σ` constant on `[s₀, s₁)`. -/
theorem blockStart_succ_some {α : Type} (σ : ℕ → α) {k s₁ : ℕ}
    (h : blockStart σ (k + 1) = some s₁) :
    ∃ s₀, blockStart σ k = some s₀ ∧ s₀ < s₁ ∧ σ s₁ ≠ σ s₀ ∧
      ∀ i, s₀ ≤ i → i < s₁ → σ i = σ s₀ := by
  simp only [blockStart] at h
  cases hk : blockStart σ k with
  | none => rw [hk] at h; simp at h
  | some s₀ =>
      rw [hk] at h
      simp only [Option.bind_some] at h
      obtain ⟨hlt, hne, hconst⟩ := (nextChange_eq_some_iff σ s₀ s₁).mp h
      exact ⟨s₀, rfl, hlt, hne, hconst⟩

/-- Auxiliary helper: builds the canonical strictly increasing boundary sequence `canonBound σ`
from `blockStart σ`: uses the exact block starts while they exist, and increments by 1 per step
once `σ` stabilizes to its final constant tail. -/
noncomputable def canonBound {α : Type} (σ : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      match blockStart σ (k + 1) with
      | some s => s
      | none => canonBound σ k + 1

/-- `canonBound σ 0 = 0`. -/
@[simp] theorem canonBound_zero {α : Type} (σ : ℕ → α) : canonBound σ 0 = 0 := rfl

/-- When `blockStart σ k = some s`, `canonBound σ k = s`. -/
theorem canonBound_eq_of_some {α : Type} (σ : ℕ → α) {k s : ℕ}
    (h : blockStart σ k = some s) : canonBound σ k = s := by
  cases k with
  | zero =>
      simp only [blockStart, Option.some.injEq] at h
      exact h
  | succ k =>
      simp [canonBound, h]

/-- `canonBound σ` is strictly monotone. -/
theorem canonBound_strictMono {α : Type} (σ : ℕ → α) : StrictMono (canonBound σ) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [canonBound]
  cases hk1 : blockStart σ (k + 1) with
  | none => exact Nat.lt_succ_self _
  | some s₁ =>
      obtain ⟨s₀, hk0, hlt, _, _⟩ := blockStart_succ_some σ hk1
      rw [canonBound_eq_of_some σ hk0]
      exact hlt

/-- Every index in `[canonBound σ k, canonBound σ (k + 1))` has the same value `σ (canonBound σ k)`,
and when `blockStart σ k = none`, `σ (canonBound σ k)` equals the ultimate stabilized value. -/
theorem canonBound_block_val {α : Type} (σ : ℕ → α) (k : ℕ) :
    ∀ i, canonBound σ k ≤ i → i < canonBound σ (k + 1) → σ i = σ (canonBound σ k) := by
  cases hk1 : blockStart σ (k + 1) with
  | some s₁ =>
      obtain ⟨s₀, hk0, _, _, hconst⟩ := blockStart_succ_some σ hk1
      intro i hil hiu
      rw [canonBound_eq_of_some σ hk0] at hil ⊢
      have h1 : canonBound σ (k + 1) = s₁ := canonBound_eq_of_some σ hk1
      rw [h1] at hiu
      exact hconst i hil hiu
  | none =>
      intro i hil hiu
      have h1 : canonBound σ (k + 1) = canonBound σ k + 1 := by simp [canonBound, hk1]
      rw [h1] at hiu
      have : i = canonBound σ k := by omega
      subst this
      rfl

/-- If `blockStart σ (k + 1) = none`, then `σ` is constant from `canonBound σ k` onward. -/
theorem canonBound_const_of_none {α : Type} (σ : ℕ → α) :
    ∀ k, blockStart σ (k + 1) = none → ∀ i, canonBound σ k ≤ i → σ i = σ (canonBound σ k)
  | k, hnone => by
      cases hk : blockStart σ k with
      | some s₀ =>
          rw [canonBound_eq_of_some σ hk]
          have hnc : nextChange σ s₀ = none := by simpa [blockStart, hk] using hnone
          exact (nextChange_eq_none_iff σ s₀).mp hnc
      | none =>
          cases k with
          | zero => simp [blockStart] at hk
          | succ k' =>
              have hprev := canonBound_const_of_none σ k' hk
              intro i hi
              have hlt : canonBound σ k' ≤ canonBound σ (k' + 1) :=
                Nat.le_of_lt ((canonBound_strictMono σ) (Nat.lt_succ_self k'))
              have h1 := hprev i (le_trans hlt hi)
              have h2 := hprev (canonBound σ (k' + 1)) hlt
              exact h1.trans h2.symm

/-- **Characterization Theorem (`stutterEquiv_iff_stutterAlign`):**
Infinite stuttering equivalence via canonical compressed traces (`compressedTrace σ = compressedTrace τ`)
is equivalent to the Clarke–Grumberg–Peled block-alignment definition (`StutterAlign σ τ`). -/
theorem stutterEquiv_iff_stutterAlign {α : Type} (σ τ : ℕ → α) :
    StutterEquiv σ τ ↔ StutterAlign σ τ := by
  constructor
  · intro heq
    refine ⟨canonBound σ, canonBound τ, rfl, rfl,
      canonBound_strictMono σ, canonBound_strictMono τ, ?_⟩
    -- Prove by induction on `k` that `σ (canonBound σ k) = τ (canonBound τ k)`.
    have hval : ∀ k, σ (canonBound σ k) = τ (canonBound τ k) := by
      intro k
      induction k with
      | zero => exact stutterEquiv_zero heq
      | succ k ih =>
          have hck := congrFun heq (k + 1)
          simp only [compressedTrace] at hck
          cases hs : blockStart σ (k + 1) with
          | some s₁ =>
              rw [hs] at hck
              cases ht : blockStart τ (k + 1) with
              | none => rw [ht] at hck; simp at hck
              | some t₁ =>
                  rw [ht] at hck
                  simp only [Option.map_some, Option.some.injEq] at hck
                  rw [canonBound_eq_of_some σ hs, canonBound_eq_of_some τ ht]
                  exact hck
          | none =>
              rw [hs] at hck
              cases ht : blockStart τ (k + 1) with
              | some t₁ => rw [ht] at hck; simp at hck
              | none =>
                  have hs_const := canonBound_const_of_none σ k hs (canonBound σ (k + 1))
                    (Nat.le_of_lt ((canonBound_strictMono σ) (Nat.lt_succ_self k)))
                  have ht_const := canonBound_const_of_none τ k ht (canonBound τ (k + 1))
                    (Nat.le_of_lt ((canonBound_strictMono τ) (Nat.lt_succ_self k)))
                  exact hs_const.trans (ih.trans ht_const.symm)
    intro k i j hil hiu hjl hju
    rw [canonBound_block_val σ k i hil hiu, canonBound_block_val τ k j hjl hju]
    exact hval k
  · rintro ⟨a, b, ha0, hb0, haMono, hbMono, hblock⟩
    -- Show by induction on `n` that `blockStart σ n` and `blockStart τ n` are either both `none`
    -- or `some (a q)` and `some (b q)` for the exact same alignment block index `q`.
    have hstep : ∀ q,
        (nextChange σ (a q) = none ∧ nextChange τ (b q) = none) ∨
        ∃ q', nextChange σ (a q) = some (a q') ∧ nextChange τ (b q) = some (b q') := by
      intro q
      classical
      by_cases hdiff : ∃ r, q < r ∧ σ (a r) ≠ σ (a q)
      · right
        let q' := Nat.find hdiff
        have hq'_spec : q < q' ∧ σ (a q') ≠ σ (a q) := Nat.find_spec hdiff
        refine ⟨q', ?_, ?_⟩
        · rw [nextChange_eq_some_iff]
          refine ⟨haMono hq'_spec.1, hq'_spec.2, fun i hli hui => ?_⟩
          obtain ⟨r, hrl, hru⟩ := exists_block_of_strictMono ha0 haMono i
          have hqr : q ≤ r := by
            by_contra hlt
            have : a (r + 1) ≤ a q := haMono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
            omega
          have hrq' : r < q' := by
            by_contra hge
            have : a q' ≤ a r := haMono.monotone (Nat.le_of_not_lt hge)
            omega
          have hσi : σ i = σ (a r) := by
            have h1 := hblock r i (b r) hrl hru (le_refl _) (hbMono (Nat.lt_succ_self r))
            have h2 := hblock r (a r) (b r) (le_refl _) (haMono (Nat.lt_succ_self r))
              (le_refl _) (hbMono (Nat.lt_succ_self r))
            exact h1.trans h2.symm
          rw [hσi]
          rcases Nat.eq_or_lt_of_le hqr with rfl | hqlt
          · rfl
          · by_contra hne
            exact Nat.not_lt_of_ge (Nat.find_min' hdiff ⟨hqlt, hne⟩) hrq'
        · rw [nextChange_eq_some_iff]
          have hq_eq : σ (a q) = τ (b q) :=
            hblock q (a q) (b q) (le_refl _) (haMono (Nat.lt_succ_self q))
              (le_refl _) (hbMono (Nat.lt_succ_self q))
          have hq'_eq : σ (a q') = τ (b q') :=
            hblock q' (a q') (b q') (le_refl _) (haMono (Nat.lt_succ_self q'))
              (le_refl _) (hbMono (Nat.lt_succ_self q'))
          refine ⟨hbMono hq'_spec.1, by rw [← hq'_eq, ← hq_eq]; exact hq'_spec.2,
            fun j hlj huj => ?_⟩
          obtain ⟨r, hrl, hru⟩ := exists_block_of_strictMono hb0 hbMono j
          have hqr : q ≤ r := by
            by_contra hlt
            have : b (r + 1) ≤ b q := hbMono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
            omega
          have hrq' : r < q' := by
            by_contra hge
            have : b q' ≤ b r := hbMono.monotone (Nat.le_of_not_lt hge)
            omega
          have hτj : τ j = σ (a r) :=
            (hblock r (a r) j (le_refl _) (haMono (Nat.lt_succ_self r)) hrl hru).symm
          rw [hτj, ← hq_eq]
          rcases Nat.eq_or_lt_of_le hqr with rfl | hqlt
          · rfl
          · by_contra hne
            exact Nat.not_lt_of_ge (Nat.find_min' hdiff ⟨hqlt, hne⟩) hrq'
      · left
        have hall : ∀ r, q ≤ r → σ (a r) = σ (a q) := by
          intro r hr
          rcases Nat.eq_or_lt_of_le hr with rfl | hlt
          · rfl
          · by_contra hne
            exact hdiff ⟨r, hlt, hne⟩
        constructor
        · rw [nextChange_eq_none_iff]
          intro i hi
          obtain ⟨r, hrl, hru⟩ := exists_block_of_strictMono ha0 haMono i
          have hqr : q ≤ r := by
            by_contra hlt
            have : a (r + 1) ≤ a q := haMono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
            omega
          have hσi : σ i = σ (a r) := by
            have h1 := hblock r i (b r) hrl hru (le_refl _) (hbMono (Nat.lt_succ_self r))
            have h2 := hblock r (a r) (b r) (le_refl _) (haMono (Nat.lt_succ_self r))
              (le_refl _) (hbMono (Nat.lt_succ_self r))
            exact h1.trans h2.symm
          exact hσi.trans (hall r hqr)
        · rw [nextChange_eq_none_iff]
          intro j hj
          obtain ⟨r, hrl, hru⟩ := exists_block_of_strictMono hb0 hbMono j
          have hqr : q ≤ r := by
            by_contra hlt
            have : b (r + 1) ≤ b q := hbMono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
            omega
          have hτj : τ j = σ (a r) :=
            (hblock r (a r) j (le_refl _) (haMono (Nat.lt_succ_self r)) hrl hru).symm
          have hq_eq : σ (a q) = τ (b q) :=
            hblock q (a q) (b q) (le_refl _) (haMono (Nat.lt_succ_self q))
              (le_refl _) (hbMono (Nat.lt_succ_self q))
          exact hτj.trans ((hall r hqr).trans hq_eq)
    have hsync : ∀ n,
        (blockStart σ n = none ∧ blockStart τ n = none) ∨
        ∃ q, blockStart σ n = some (a q) ∧ blockStart τ n = some (b q) := by
      intro n
      induction n with
      | zero => right; exact ⟨0, by simp [blockStart, ha0], by simp [blockStart, hb0]⟩
      | succ n ih =>
          rcases ih with ⟨h1, h2⟩ | ⟨q, h1, h2⟩
          · left; simp [blockStart, h1, h2]
          · rcases hstep q with ⟨hn1, hn2⟩ | ⟨q', hs1, hs2⟩
            · left; simp [blockStart, h1, h2, hn1, hn2]
            · right; exact ⟨q', by simp [blockStart, h1, hs1], by simp [blockStart, h2, hs2]⟩
    funext n
    simp only [compressedTrace]
    rcases hsync n with ⟨h1, h2⟩ | ⟨q, h1, h2⟩
    · simp [h1, h2]
    · simp only [h1, h2, Option.map_some, Option.some.injEq]
      exact hblock q (a q) (b q) (le_refl _) (haMono (Nat.lt_succ_self q))
        (le_refl _) (hbMono (Nat.lt_succ_self q))

/-- Two constantly-labeled traces with the same value are stuttering equivalent. -/
theorem stutterEquiv_of_const {α : Type} {σ τ : ℕ → α} {c : α}
    (hσ : ∀ i, σ i = c) (hτ : ∀ i, τ i = c) : StutterEquiv σ τ := by
  rw [stutterEquiv_iff_stutterAlign]
  refine ⟨id, id, rfl, rfl, strictMono_id, strictMono_id, fun k i j _ _ _ _ => ?_⟩
  rw [hσ i, hτ j]

/-- Deleting a single redundant adjacent duplicate at index `m` (where `σ (m + 1) = σ m`)
produces a stuttering-equivalent trace. -/
theorem stutterEquiv_delete_dup {α : Type} (σ : ℕ → α) (m : ℕ) (hdup : σ (m + 1) = σ m) :
    StutterEquiv σ (fun j => if j ≤ m then σ j else σ (j + 1)) := by
  rw [stutterEquiv_iff_stutterAlign]
  let a : ℕ → ℕ := fun k => if k ≤ m then k else k + 1
  let b : ℕ → ℕ := id
  refine ⟨a, b, by simp [a], rfl, ?_, strictMono_id, ?_⟩
  · refine strictMono_nat_of_lt_succ fun k => ?_
    simp only [a]
    split_ifs <;> omega
  · intro k i j hil hiu hjl hju
    have hjk : j = k := by simp only [b, id_eq] at hjl hju; omega
    rcases hjk with rfl
    simp only [a] at hil hiu
    by_cases hkm : j < m
    · have hk1 : j + 1 ≤ m := hkm
      have hk0 : j ≤ m := Nat.le_of_lt hkm
      simp only [hk0, hk1, ↓reduceIte] at hil hiu ⊢
      have hik : i = j := by omega
      subst hik; rfl
    · by_cases hkeq : j = m
      · rcases hkeq with rfl
        have hlt1 : ¬ (j + 1 ≤ j) := by omega
        simp only [le_refl, ↓reduceIte, hlt1] at hil hiu ⊢
        have : i = j ∨ i = j + 1 := by omega
        rcases this with rfl | rfl
        · rfl
        · exact hdup
      · have hnot0 : ¬ (j ≤ m) := by omega
        have hnot1 : ¬ (j + 1 ≤ m) := by omega
        simp only [hnot0, hnot1, ↓reduceIte] at hil hiu ⊢
        have hik : i = j + 1 := by omega
        subst hik; rfl

/-- If a trace `σ` is constant `c` on `[0, B)` and changes at `B` (`σ B ≠ c`), then shifting
by `B` drops exactly the first block of `compressedTrace σ`. -/
theorem compressedTrace_shift_first_block {α : Type} (σ : ℕ → α) {B : ℕ}
    (hBpos : 0 < B) (hconst : ∀ i, i < B → σ i = σ 0) (hne : σ B ≠ σ 0) :
    ∀ k : ℕ, compressedTrace σ (k + 1) = compressedTrace (fun i => σ (B + i)) k := by
  have hnc0 : nextChange σ 0 = some B := by
    rw [nextChange_eq_some_iff]
    exact ⟨hBpos, hne, fun i _ hi => hconst i hi⟩
  have hnc_shift : ∀ t, nextChange (fun i => σ (B + i)) t =
      (nextChange σ (B + t)).map (· - B) := by
    intro t
    cases h : nextChange σ (B + t) with
    | none =>
        rw [Option.map_none, nextChange_eq_none_iff]
        rw [nextChange_eq_none_iff] at h
        intro i hi
        exact h (B + i) (by omega)
    | some u =>
        rw [Option.map_some, nextChange_eq_some_iff]
        rw [nextChange_eq_some_iff] at h
        rcases h with ⟨hlt, hne', hmin⟩
        have hBu : B + (u - B) = u := by omega
        refine ⟨by omega, by rwa [hBu], fun i hti hiu => ?_⟩
        exact hmin (B + i) (by omega) (by omega)
  have hbs : ∀ k, blockStart σ (k + 1) = (blockStart (fun i => σ (B + i)) k).map (B + ·) := by
    intro k
    induction k with
    | zero =>
        simp [blockStart, hnc0]
    | succ k ih =>
        change (blockStart σ (k + 1)).bind (nextChange σ) =
          ((blockStart (fun i => σ (B + i)) k).bind (nextChange (fun i => σ (B + i)))).map (B + ·)
        rw [ih]
        cases hbk : blockStart (fun i => σ (B + i)) k with
        | none => simp
        | some t =>
            simp only [Option.map_some, Option.bind_some, hnc_shift t]
            cases hnc : nextChange σ (B + t) with
            | none => simp
            | some u =>
                obtain ⟨hlt, _, _⟩ := (nextChange_eq_some_iff σ (B + t) u).mp hnc
                simp only [Option.map_some, Option.some.injEq]
                omega
  intro k
  simp only [compressedTrace, hbs k]
  cases blockStart (fun i => σ (B + i)) k <;> simp

/-- If `σ` and `τ` both start with nonempty finite blocks of the same label `c`, change at `B₁`
and `B₂` respectively, and their shifted tails after `B₁` and `B₂` are stuttering equivalent, then
`σ` and `τ` are stuttering equivalent. -/
theorem stutterEquiv_of_first_block {α : Type} (σ τ : ℕ → α) {B₁ B₂ : ℕ}
    (h1pos : 0 < B₁) (h2pos : 0 < B₂)
    (h0 : σ 0 = τ 0)
    (h1c : ∀ i, i < B₁ → σ i = σ 0) (h1ne : σ B₁ ≠ σ 0)
    (h2c : ∀ i, i < B₂ → τ i = τ 0) (h2ne : τ B₂ ≠ τ 0)
    (htail : StutterEquiv (fun i => σ (B₁ + i)) (fun i => τ (B₂ + i))) :
    StutterEquiv σ τ := by
  funext k
  cases k with
  | zero =>
      simp [compressedTrace, blockStart, h0]
  | succ k =>
      rw [compressedTrace_shift_first_block σ h1pos h1c h1ne k,
          compressedTrace_shift_first_block τ h2pos h2c h2ne k]
      exact congrFun htail k

/-- Stuttering equivalence preserves whether a trace is constant. -/
theorem stutterEquiv_const_iff {α : Type} {σ τ : ℕ → α} (h : StutterEquiv σ τ) :
    (∀ i, σ i = σ 0) ↔ (∀ i, τ i = τ 0) := by
  have h1 := congrFun h 1
  simp only [compressedTrace, blockStart, Option.bind_some] at h1
  have hσ : (∀ i, σ i = σ 0) ↔ nextChange σ 0 = none := by
    rw [nextChange_eq_none_iff]
    exact ⟨fun ha i _ => ha i, fun ha i => ha i (Nat.zero_le i)⟩
  have hτ : (∀ i, τ i = τ 0) ↔ nextChange τ 0 = none := by
    rw [nextChange_eq_none_iff]
    exact ⟨fun ha i _ => ha i, fun ha i => ha i (Nat.zero_le i)⟩
  rw [hσ, hτ]
  cases hn1 : nextChange σ 0 <;> cases hn2 : nextChange τ 0 <;> simp [hn1, hn2] at h1 ⊢

/-! ## Section 4: Next-Free Linear Temporal Logic (`LTL₋ₓ`) and Stuttering Invariance -/

/-- Syntax of Next-Free Linear Temporal Logic (`LTL₋ₓ`), omitting the next-time operator `X`:
atomic propositions `ap`, Boolean negation `not` and conjunction `and`, and strong until `until`.
Derived operators `tt`, `ff`, `or`, `imp`, `eventually` (`F`), and `always` (`G`) are defined below. -/
inductive LTLx (AP : Type) where
  -- Atomic proposition `p`.
  | ap (p : AP)
  -- Classical negation `¬ φ`.
  | not (φ : LTLx AP)
  -- Conjunction `φ ∧ ψ`.
  | and (φ ψ : LTLx AP)
  -- Strong until `φ U ψ`.
  | until (φ ψ : LTLx AP)
  deriving DecidableEq

namespace LTLx

variable {AP : Type}

/-- Disjunction `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
def or (φ ψ : LTLx AP) : LTLx AP := .not (.and (.not φ) (.not ψ))

/-- Implication `φ → ψ := ¬ (φ ∧ ¬ ψ)`. -/
def imp (φ ψ : LTLx AP) : LTLx AP := .not (.and φ (.not ψ))

/-- Constant truth `⊤ := p ∨ ¬ p` (when `p : AP` is given) or parameterized via an atom;
here we also define `eventually` directly using `until` with a tautology when an atom exists,
or we provide an explicit `tt` constructor-free derived tautology when `AP` is nonempty.
To work uniformly for ALL types `AP` (even empty), we define `eventually` and `always` directly
on formulas using `φ ∨ ¬ φ` as tautology! -/
def taut (φ : LTLx AP) : LTLx AP := .or φ (.not φ)

/-- Eventually (`F φ := (φ ∨ ¬ φ) U φ`). -/
def eventually (φ : LTLx AP) : LTLx AP := .until (taut φ) φ

/-- Always (`G φ := ¬ F ¬ φ`). -/
def always (φ : LTLx AP) : LTLx AP := .not (eventually (.not φ))

/-- Trace suffix shift `shift σ k i := σ (k + i)`. -/
def traceShift {α : Type} (σ : ℕ → α) (k : ℕ) : ℕ → α :=
  fun i => σ (k + i)

/-- Shifting a trace twice adds the offsets. -/
@[simp] theorem traceShift_add {α : Type} (σ : ℕ → α) (k m : ℕ) :
    traceShift (traceShift σ k) m = traceShift σ (k + m) := by
  funext i
  simp [traceShift, Nat.add_assoc]

/-- Shifting by `0` is the identity. -/
@[simp] theorem traceShift_zero {α : Type} (σ : ℕ → α) :
    traceShift σ 0 = σ := by
  funext i
  simp [traceShift]

/-- Standard infinite-trace satisfaction semantics `σ ⊨ φ` for next-free `LTL₋ₓ`. -/
def Sat (σ : ℕ → AP → Bool) : LTLx AP → Prop
  | .ap p => σ 0 p = true
  | .not φ => ¬ Sat σ φ
  | .and φ ψ => Sat σ φ ∧ Sat σ ψ
  | .until φ ψ =>
      ∃ d : ℕ, Sat (traceShift σ d) ψ ∧ ∀ m : ℕ, m < d → Sat (traceShift σ m) φ

/-- Satisfaction of disjunction `φ ∨ ψ`. -/
@[simp] theorem sat_or (σ : ℕ → AP → Bool) (φ ψ : LTLx AP) :
    Sat σ (or φ ψ) ↔ Sat σ φ ∨ Sat σ ψ := by
  simp only [or, Sat]
  tauto

/-- Satisfaction of implication `φ → ψ`. -/
@[simp] theorem sat_imp (σ : ℕ → AP → Bool) (φ ψ : LTLx AP) :
    Sat σ (imp φ ψ) ↔ (Sat σ φ → Sat σ ψ) := by
  simp only [imp, Sat]
  tauto

/-- Satisfaction of `taut φ` is always `True`. -/
@[simp] theorem sat_taut (σ : ℕ → AP → Bool) (φ : LTLx AP) :
    Sat σ (taut φ) ↔ True := by
  simp only [taut, sat_or, Sat]
  tauto

/-- Satisfaction of `F φ` (`eventually φ`) is `∃ d, Sat (traceShift σ d) φ`. -/
@[simp] theorem sat_eventually (σ : ℕ → AP → Bool) (φ : LTLx AP) :
    Sat σ (eventually φ) ↔ ∃ d : ℕ, Sat (traceShift σ d) φ := by
  simp [eventually, Sat]

/-- Satisfaction of `G φ` (`always φ`) is `∀ d, Sat (traceShift σ d) φ`. -/
@[simp] theorem sat_always (σ : ℕ → AP → Bool) (φ : LTLx AP) :
    Sat σ (always φ) ↔ ∀ d : ℕ, Sat (traceShift σ d) φ := by
  simp [always, Sat]

/-- Core block-alignment invariance lemma for `LTL₋ₓ`: under any CGP block alignment `(a, b)`
between `σ` and `τ`, every formula `φ : LTLx AP` holds at position `i` of block `k` in `σ` iff
it holds at position `j` of block `k` in `τ`. -/
theorem sat_iff_of_stutterAlign {σ τ : ℕ → AP → Bool}
    {a b : ℕ → ℕ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (haMono : StrictMono a) (hbMono : StrictMono b)
    (hblock : ∀ k i j, a k ≤ i → i < a (k + 1) → b k ≤ j → j < b (k + 1) → σ i = τ j) :
    ∀ (φ : LTLx AP) (k i j : ℕ),
      a k ≤ i → i < a (k + 1) → b k ≤ j → j < b (k + 1) →
      (Sat (traceShift σ i) φ ↔ Sat (traceShift τ j) φ)
  | .ap p, k, i, j, hil, hiu, hjl, hju => by
      simp only [Sat, traceShift, Nat.add_zero]
      rw [hblock k i j hil hiu hjl hju]
  | .not φ, k, i, j, hil, hiu, hjl, hju =>
      not_congr (sat_iff_of_stutterAlign ha0 hb0 haMono hbMono hblock φ k i j hil hiu hjl hju)
  | .and φ ψ, k, i, j, hil, hiu, hjl, hju =>
      and_congr
        (sat_iff_of_stutterAlign ha0 hb0 haMono hbMono hblock φ k i j hil hiu hjl hju)
        (sat_iff_of_stutterAlign ha0 hb0 haMono hbMono hblock ψ k i j hil hiu hjl hju)
  | .until φ ψ, k, i, j, hil, hiu, hjl, hju => by
      have hdir :
          ∀ {σ' τ' : ℕ → AP → Bool} {a' b' : ℕ → ℕ},
            a' 0 = 0 → b' 0 = 0 → StrictMono a' → StrictMono b' →
            (∀ k i j, a' k ≤ i → i < a' (k + 1) → b' k ≤ j → j < b' (k + 1) → σ' i = τ' j) →
            (∀ k i j, a' k ≤ i → i < a' (k + 1) → b' k ≤ j → j < b' (k + 1) →
              (Sat (traceShift σ' i) φ ↔ Sat (traceShift τ' j) φ)) →
            (∀ k i j, a' k ≤ i → i < a' (k + 1) → b' k ≤ j → j < b' (k + 1) →
              (Sat (traceShift σ' i) ψ ↔ Sat (traceShift τ' j) ψ)) →
            ∀ k i j, a' k ≤ i → i < a' (k + 1) → b' k ≤ j → j < b' (k + 1) →
              Sat (traceShift σ' i) (.until φ ψ) → Sat (traceShift τ' j) (.until φ ψ) := by
        intro σ' τ' a' b' ha0' hb0' haM' hbM' _ ihφ ihψ k i j hil hiu hjl hju hsat
        rcases hsat with ⟨d, hdψ, hdφ⟩
        simp only [traceShift_add] at hdψ hdφ
        obtain ⟨k', hk'l, hk'u⟩ := exists_block_of_strictMono ha0' haM' (i + d)
        have hkk' : k ≤ k' := by
          by_contra hlt
          have : a' (k' + 1) ≤ a' k := haM'.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
          omega
        rcases Nat.eq_or_lt_of_le hkk' with rfl | hlt
        · refine ⟨0, ?_, fun m hm => (Nat.not_lt_zero m hm).elim⟩
          simp only [traceShift_add, Nat.add_zero]
          exact (ihψ k (i + d) j hk'l hk'u hjl hju).mp hdψ
        · have hjb : j < b' k' := lt_of_lt_of_le hju (hbM'.monotone (Nat.succ_le_of_lt hlt))
          refine ⟨b' k' - j, ?_, ?_⟩
          · simp only [traceShift_add, Nat.add_sub_of_le (Nat.le_of_lt hjb)]
            exact (ihψ k' (i + d) (b' k') hk'l hk'u (le_refl _) (hbM' (Nat.lt_succ_self k'))).mp hdψ
          · intro m hm
            simp only [traceShift_add]
            obtain ⟨q, hql, hqu⟩ := exists_block_of_strictMono hb0' hbM' (j + m)
            have hkq : k ≤ q := by
              by_contra hltq
              have : b' (q + 1) ≤ b' k := hbM'.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hltq))
              omega
            have hqk' : q < k' := by
              by_contra hgeq
              have : b' k' ≤ b' q := hbM'.monotone (Nat.le_of_not_lt hgeq)
              omega
            let iq := max i (a' q)
            have hiq_l : a' q ≤ iq := le_max_right i (a' q)
            have hiq_u : iq < a' (q + 1) := by
              refine max_lt ?_ (haM' (Nat.lt_succ_self q))
              exact lt_of_lt_of_le hiu (haM'.monotone (Nat.succ_le_succ hkq))
            have hiq_ge : i ≤ iq := le_max_left i (a' q)
            have hiq_lt : iq < i + d := by
              have haq1 : a' (q + 1) ≤ a' k' := haM'.monotone (Nat.succ_le_of_lt hqk')
              omega
            have hφ_iq : Sat (traceShift σ' iq) φ := by
              have h := hdφ (iq - i) (by omega)
              rwa [Nat.add_sub_of_le hiq_ge] at h
            exact (ihφ q iq (j + m) hiq_l hiq_u hql hqu).mp hφ_iq
      have ihφ := sat_iff_of_stutterAlign ha0 hb0 haMono hbMono hblock φ
      have ihψ := sat_iff_of_stutterAlign ha0 hb0 haMono hbMono hblock ψ
      constructor
      · exact hdir ha0 hb0 haMono hbMono hblock ihφ ihψ k i j hil hiu hjl hju
      · exact hdir hb0 ha0 hbMono haMono
          (fun k j i hjl hju hil hiu => (hblock k i j hil hiu hjl hju).symm)
          (fun k j i hjl hju hil hiu => (ihφ k i j hil hiu hjl hju).symm)
          (fun k j i hjl hju hil hiu => (ihψ k i j hil hiu hjl hju).symm)
          k j i hjl hju hil hiu

end LTLx

/-- **Peled (1993) / Lamport Stuttering-Invariance Theorem (`peled93_ltlx_stutter_invariant`):**
Any two stuttering-equivalent infinite label traces satisfy the exact same next-free LTL
(`LTL₋ₓ`) formulas. -/
theorem peled93_ltlx_stutter_invariant {AP : Type} {σ τ : ℕ → AP → Bool}
    (h : StutterEquiv σ τ) (φ : LTLx AP) :
    LTLx.Sat σ φ ↔ LTLx.Sat τ φ := by
  obtain ⟨a, b, ha0, hb0, haMono, hbMono, hblock⟩ := (stutterEquiv_iff_stutterAlign σ τ).mp h
  have hiff := LTLx.sat_iff_of_stutterAlign ha0 hb0 haMono hbMono hblock φ 0 0 0
    (by omega) (by simpa [ha0] using haMono Nat.zero_lt_one)
    (by omega) (by simpa [hb0] using hbMono Nat.zero_lt_one)
  simpa only [LTLx.traceShift_zero] using hiff

/-- Universal `LTL₋ₓ` model-checking satisfaction on a `DetLTS`: `ts.Satisfies φ` holds iff every
maximal path starting at `ts.init` satisfies `φ`. -/
def DetLTS.Satisfies {S Act AP : Type} (ts : DetLTS S Act AP) (φ : LTLx AP) : Prop :=
  ∀ π : DetLTS.MaximalPath ts, π.state 0 = ts.init → LTLx.Sat π.labelTrace φ

/-- Stuttering equivalence preserves `F p` (`eventually`) reachability of any atomic proposition. -/
theorem peled93_eventually_stutter_invariant {AP : Type} {σ τ : ℕ → AP → Bool}
    (h : StutterEquiv σ τ) (φ : LTLx AP) :
    (∃ d, LTLx.Sat (LTLx.traceShift σ d) φ) ↔ (∃ d, LTLx.Sat (LTLx.traceShift τ d) φ) := by
  simpa only [LTLx.sat_eventually] using peled93_ltlx_stutter_invariant h (LTLx.eventually φ)

/-- Stuttering equivalence preserves `G p` (`always`) invariance of any `LTL₋ₓ` formula. -/
theorem peled93_always_stutter_invariant {AP : Type} {σ τ : ℕ → AP → Bool}
    (h : StutterEquiv σ τ) (φ : LTLx AP) :
    (∀ d, LTLx.Sat (LTLx.traceShift σ d) φ) ↔ (∀ d, LTLx.Sat (LTLx.traceShift τ d) φ) := by
  simpa only [LTLx.sat_always] using peled93_ltlx_stutter_invariant h (LTLx.always φ)

end PNP.Peled93ConcurrentActionIndepCore
