/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.Moore56SequentialMachineCore
import PNP.GM07SuccinctCellProbeCore

/-!
# Signal Detection Core Model and Bitvector Protocol (Ellen–Gelashvili–Woelfel–Zhu, 2019/2021)

Core combinatorial model of the asynchronous shared-blackboard Signal Detection Problem from:
- Faith Ellen, Rati Gelashvili, Philipp Woelfel, and Leqi Zhu,
  *Space Lower Bounds for the Signal Detection Problem*,
  36th International Symposium on Theoretical Aspects of Computer Science (STACS 2019),
  LIPIcs Vol. 126, Art. 26, pp. 26:1–26:13, `doi:10.4230/LIPIcs.STACS.2019.26`
  (journal version: *Theory of Computing Systems* 65:791–804, 2021,
  `doi:10.1007/s00224-020-09993-6`).

## Contents

1. **Processes, Schedules, and Step Counts (`Proc`, `Schedule`, `OnlyFrom`, `AtMostStepsPerReader`):**
   - A system of `n + 1` processes: one signaller `s` (`Proc.sig`) and `n` readers
     `r_0, ..., r_{n-1}` (`Proc.reader i`).
   - Process-restricted schedules (`OnlyFrom`), step counting (`countSteps`), and last-occurrence
     list decomposition (`exists_last_mem_split`).
2. **Deterministic Asynchronous Blackboard Systems (`SignalDetectionSys`, `Config`, `exec`):**
   - Atomic read-modify-write steps over an `m`-value blackboard (`V`) with arbitrary local states
     `S_s` (signaller) and `S_r` (readers).
   - `P`-indistinguishability (`Indist`) and preservation under `P`-only executions (`Indist.exec`).
3. **Correctness Specifications (`SolvesSignalDetection`, `SolvesBoundedShot`, `SolvesOneShot`):**
   - Faithful formalization of Section 1.1: a reader may return either Boolean on its first step,
     and on every subsequent step must return `true` iff the signaller stepped since the reader's
     preceding step.
   - Exact equivalence (`solvesSignalDetection_iff_solvesOracle`) between the schedule-decomposition
     specification and an explicit step-by-step online oracle tracking `(seen, sigSince)`.
4. **Restricted Protocol Classes (`IsOblivious`, `HasIdenticalSignals`,
   `HasBlackboardIndependentSignaller`):**
   - Oblivious processes (Section 1.4 & Section 5): written blackboard value depends only on the
     blackboard value read, while reader return values may still depend on local state.
   - Identical signals (Section 1.4 & Section 4): the signaller always resets the blackboard to a
     fixed value `v₀`.
   - Blackboard-independent (write-first) signallers: signaller transitions do not depend on the
     blackboard value read.
5. **Simple `m = 2^n` Bitvector Protocol (`bitvectorProtocol`, Section 1.2):**
   - Explicit `2^n`-value protocol that is simultaneously oblivious, identical-signals, and
     blackboard-independent, together with a complete correctness proof.
6. **Sequential Machine and Cell-Probe Bridges (`Moore56SequentialMachineCore`,
   `GM07SuccinctCellProbeCore`):**
   - Exact embedding of any signal detection system into `MooreMach` and `MealyMach`, plus the
     `m`-state quotient `MooreMach` for oblivious protocols.
   - Static 1-cell `SuccinctDS` cardinality bridge and logarithmic bit-space bound via `GM07`.
-/

namespace PNP.EGWZ19SignalDetectionCore

open PNP.Moore56SequentialMachineCore
open PNP.GM07SuccinctCellProbeCore

/-! ## Section 1: Processes, Schedules, and Last-Occurrence Decomposition -/

/-- The `n + 1` processes in an `n`-reader signal detection system: one signaller `sig`
and `n` readers indexed by `Fin n`. -/
inductive Proc (n : Nat) where
  | sig : Proc n
  | reader (i : Fin n) : Proc n
  deriving DecidableEq, Repr

/-- A finite execution schedule is a list of process identifiers executed sequentially. -/
abbrev Schedule (n : Nat) := List (Proc n)

/-- Predicate stating that every process taking a step in schedule `α` satisfies `P`. -/
def OnlyFrom {n : Nat} (P : Proc n → Prop) (α : Schedule n) : Prop :=
  ∀ p ∈ α, P p

/-- Predicate stating that schedule `α` contains only reader steps (no signaller steps). -/
def ReaderOnly {n : Nat} (α : Schedule n) : Prop :=
  OnlyFrom (fun p => p ≠ Proc.sig) α

/-- Number of steps taken by process `p` in schedule `α`. -/
def countSteps {n : Nat} (p : Proc n) (α : Schedule n) : Nat :=
  α.count p

/-- Predicate stating that every reader takes at most `k` steps in schedule `α`. -/
def AtMostStepsPerReader {n : Nat} (k : Nat) (α : Schedule n) : Prop :=
  ∀ i : Fin n, countSteps (.reader i) α ≤ k

/-- The empty schedule satisfies `OnlyFrom P` for every predicate `P`. -/
@[simp]
theorem OnlyFrom_nil {n : Nat} (P : Proc n → Prop) : OnlyFrom P [] := by
  intro p hp
  cases hp

/-- `OnlyFrom P` on a cons schedule splits into `P p` and `OnlyFrom P α`. -/
@[simp]
theorem OnlyFrom_cons {n : Nat} (P : Proc n → Prop) (p : Proc n) (α : Schedule n) :
    OnlyFrom P (p :: α) ↔ P p ∧ OnlyFrom P α := by
  constructor
  · intro h
    exact ⟨h p (List.mem_cons_self), fun q hq => h q (List.mem_cons_of_mem p hq)⟩
  · rintro ⟨hp, hα⟩ q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact hα q hq

/-- `OnlyFrom P` on a concatenated schedule holds iff it holds on both parts. -/
@[simp]
theorem OnlyFrom_append {n : Nat} (P : Proc n → Prop) (α β : Schedule n) :
    OnlyFrom P (α ++ β) ↔ OnlyFrom P α ∧ OnlyFrom P β := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append_left β hp),
      fun p hp => h p (List.mem_append_right α hp)⟩
  · rintro ⟨hα, hβ⟩ p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hα p hp
    · exact hβ p hp

/-- `OnlyFrom` is monotone in the allowed process predicate. -/
theorem OnlyFrom_mono {n : Nat} {P Q : Proc n → Prop} {α : Schedule n}
    (hsub : ∀ p, P p → Q p) (h : OnlyFrom P α) : OnlyFrom Q α :=
  fun p hp => hsub p (h p hp)

/-- `ReaderOnly α` is equivalent to `Proc.sig ∉ α`. -/
theorem readerOnly_iff_sig_not_mem {n : Nat} (α : Schedule n) :
    ReaderOnly α ↔ Proc.sig ∉ α := by
  constructor
  · intro h hmem
    exact h Proc.sig hmem rfl
  · intro hnot p hp heq
    subst heq
    exact hnot hp

/-- `countSteps` on the empty schedule is zero. -/
@[simp]
theorem countSteps_nil {n : Nat} (p : Proc n) : countSteps p [] = 0 := rfl

/-- `countSteps` on `q :: α` increments iff `q = p`. -/
theorem countSteps_cons {n : Nat} (p q : Proc n) (α : Schedule n) :
    countSteps p (q :: α) = countSteps p α + if q = p then 1 else 0 := by
  simp only [countSteps, List.count_cons, beq_iff_eq]

/-- `countSteps` is additive over schedule concatenation. -/
@[simp]
theorem countSteps_append {n : Nat} (p : Proc n) (α β : Schedule n) :
    countSteps p (α ++ β) = countSteps p α + countSteps p β :=
  List.count_append

/-- A process has positive `countSteps` iff it occurs in the schedule. -/
theorem countSteps_pos_iff_mem {n : Nat} (p : Proc n) (α : Schedule n) :
    0 < countSteps p α ↔ p ∈ α :=
  List.count_pos_iff

/-- A process has `countSteps = 0` iff it does not occur in the schedule. -/
theorem countSteps_eq_zero_iff_not_mem {n : Nat} (p : Proc n) (α : Schedule n) :
    countSteps p α = 0 ↔ p ∉ α :=
  List.count_eq_zero

/-- The empty schedule satisfies `AtMostStepsPerReader k` for every `k`. -/
theorem AtMostStepsPerReader_nil {n : Nat} (k : Nat) : AtMostStepsPerReader k ([] : Schedule n) :=
  fun _ => Nat.zero_le k

/-- `AtMostStepsPerReader` is monotone in the step bound `k`. -/
theorem AtMostStepsPerReader_mono {n : Nat} {k₁ k₂ : Nat} {α : Schedule n}
    (hle : k₁ ≤ k₂) (h : AtMostStepsPerReader k₁ α) : AtMostStepsPerReader k₂ α :=
  fun i => Nat.le_trans (h i) hle

/-- If `α ++ β` satisfies `AtMostStepsPerReader k`, then its prefix `α` also does. -/
theorem AtMostStepsPerReader_prefix {n : Nat} {k : Nat} {α β : Schedule n}
    (h : AtMostStepsPerReader k (α ++ β)) : AtMostStepsPerReader k α := by
  intro i
  have hi := h i
  rw [countSteps_append] at hi
  omega

/-- Any element occurring in a list admits a decomposition around its last occurrence:
`l = l₁ ++ [x] ++ l₂` with `x ∉ l₂`. -/
theorem exists_last_mem_split {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    ∃ l₁ l₂ : List α, l = l₁ ++ [x] ++ l₂ ∧ x ∉ l₂ := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    by_cases hxt : x ∈ t
    · obtain ⟨l₁, l₂, hEq, hnot⟩ := ih hxt
      exact ⟨a :: l₁, l₂, by simp [hEq], hnot⟩
    · rcases List.mem_cons.1 hx with rfl | hmem
      · exact ⟨[], t, by simp, hxt⟩
      · exact False.elim (hxt hmem)

/-! ## Section 2: Signal Detection Systems, Executions, and Indistinguishability -/

/-- A deterministic asynchronous shared-blackboard system for `n`-reader signal detection
with blackboard value domain `V`, signaller local state `S_s`, and reader local state `S_r`. -/
structure SignalDetectionSys (n : Nat) (V S_s S_r : Type) where
  -- Initial blackboard value `v(C₀)`.
  initVal : V
  -- Initial local state of the signaller `s`.
  initSig : S_s
  -- Initial local state of each reader `r_i`.
  initReader : Fin n → S_r
  -- Atomic signaller step mapping `(sigState, bb)` to `(sigState', bb')`.
  sigStep : S_s → V → S_s × V
  -- Atomic reader step mapping `(readerId, readerState, bb)` to `(readerState', bb', output)`.
  readerStep : Fin n → S_r → V → S_r × V × Bool

/-- A global configuration consists of the shared blackboard value `bb`, the signaller's local
state `sigState`, and each reader's local state `readerState i`. -/
structure Config (n : Nat) (V S_s S_r : Type) where
  -- Current value `v(C)` stored on the shared blackboard.
  bb : V
  -- Current local state of the signaller `s`.
  sigState : S_s
  -- Current local state of each reader `r_i`.
  readerState : Fin n → S_r

namespace SignalDetectionSys

variable {n : Nat} {V S_s S_r : Type}

/-- Initial configuration `C₀` of the system. -/
def initConfig (sys : SignalDetectionSys n V S_s S_r) : Config n V S_s S_r :=
  ⟨sys.initVal, sys.initSig, sys.initReader⟩

/-- Execute a single atomic step by process `p` from configuration `C`. -/
def step (sys : SignalDetectionSys n V S_s S_r) (C : Config n V S_s S_r) :
    Proc n → Config n V S_s S_r
  | .sig =>
      let res := sys.sigStep C.sigState C.bb
      ⟨res.2, res.1, C.readerState⟩
  | .reader i =>
      let res := sys.readerStep i (C.readerState i) C.bb
      ⟨res.2.1, C.sigState, Function.update C.readerState i res.1⟩

/-- The Boolean response returned by reader `r_i` when scheduled in configuration `C`. -/
def readerOut (sys : SignalDetectionSys n V S_s S_r) (C : Config n V S_s S_r) (i : Fin n) : Bool :=
  (sys.readerStep i (C.readerState i) C.bb).2.2

/-- Execute a finite schedule `α` starting from configuration `C`, yielding `Cα`. -/
def exec (sys : SignalDetectionSys n V S_s S_r) (C : Config n V S_s S_r) :
    Schedule n → Config n V S_s S_r
  | [] => C
  | p :: α => exec sys (sys.step C p) α

/-- A configuration `C` is reachable if some finite schedule leads from `initConfig` to `C`. -/
def Reachable (sys : SignalDetectionSys n V S_s S_r) (C : Config n V S_s S_r) : Prop :=
  ∃ α : Schedule n, sys.exec sys.initConfig α = C

/-- Executing the empty schedule leaves the configuration unchanged. -/
@[simp]
theorem exec_nil (sys : SignalDetectionSys n V S_s S_r) (C : Config n V S_s S_r) :
    sys.exec C [] = C := rfl

/-- Executing `p :: α` performs `step C p` followed by `exec _ α`. -/
@[simp]
theorem exec_cons (sys : SignalDetectionSys n V S_s S_r) (C : Config n V S_s S_r)
    (p : Proc n) (α : Schedule n) :
    sys.exec C (p :: α) = sys.exec (sys.step C p) α := rfl

/-- Executing a singleton schedule `[p]` equals `step C p`. -/
@[simp]
theorem exec_singleton (sys : SignalDetectionSys n V S_s S_r) (C : Config n V S_s S_r)
    (p : Proc n) :
    sys.exec C [p] = sys.step C p := rfl

/-- Executing a concatenated schedule `α ++ β` composes `exec C α` with `exec _ β`. -/
theorem exec_append (sys : SignalDetectionSys n V S_s S_r) (C : Config n V S_s S_r)
    (α β : Schedule n) :
    sys.exec C (α ++ β) = sys.exec (sys.exec C α) β := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (sys.step C p)

/-- The initial configuration is reachable. -/
theorem Reachable.init (sys : SignalDetectionSys n V S_s S_r) :
    sys.Reachable sys.initConfig :=
  ⟨[], rfl⟩

/-- Stepping from a reachable configuration preserves reachability. -/
theorem Reachable.step {sys : SignalDetectionSys n V S_s S_r} {C : Config n V S_s S_r}
    (hC : sys.Reachable C) (p : Proc n) :
    sys.Reachable (sys.step C p) := by
  obtain ⟨α, rfl⟩ := hC
  exact ⟨α ++ [p], by rw [exec_append, exec_singleton]⟩

/-- Executing any finite schedule from a reachable configuration preserves reachability. -/
theorem Reachable.exec {sys : SignalDetectionSys n V S_s S_r} {C : Config n V S_s S_r}
    (hC : sys.Reachable C) (β : Schedule n) :
    sys.Reachable (sys.exec C β) := by
  obtain ⟨α, rfl⟩ := hC
  exact ⟨α ++ β, by rw [exec_append]⟩

/-- A reader step does not modify the signaller's local state. -/
@[simp]
theorem sigState_step_reader (sys : SignalDetectionSys n V S_s S_r)
    (C : Config n V S_s S_r) (i : Fin n) :
    (sys.step C (.reader i)).sigState = C.sigState := rfl

/-- A signaller step does not modify any reader's local state. -/
@[simp]
theorem readerState_step_sig (sys : SignalDetectionSys n V S_s S_r)
    (C : Config n V S_s S_r) (i : Fin n) :
    (sys.step C .sig).readerState i = C.readerState i := rfl

/-- A step by a process other than `r_i` does not modify `r_i`'s local state. -/
theorem readerState_step_of_ne (sys : SignalDetectionSys n V S_s S_r)
    (C : Config n V S_s S_r) {p : Proc n} {i : Fin n} (hne : p ≠ .reader i) :
    (sys.step C p).readerState i = C.readerState i := by
  cases p with
  | sig => rfl
  | reader j =>
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    simp [step, Function.update_of_ne hij]

/-- A schedule in which `s` never steps leaves the signaller's local state unchanged. -/
theorem sigState_exec_of_not_mem (sys : SignalDetectionSys n V S_s S_r)
    (C : Config n V S_s S_r) {α : Schedule n} (hnot : Proc.sig ∉ α) :
    (sys.exec C α).sigState = C.sigState := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih =>
    have hp : p ≠ Proc.sig := fun h => hnot (by subst h; exact List.mem_cons_self)
    have hα : Proc.sig ∉ α := fun h => hnot (List.mem_cons_of_mem p h)
    cases p with
    | sig => exact False.elim (hp rfl)
    | reader i =>
      rw [exec_cons, ih (sys.step C (.reader i)) hα, sigState_step_reader]

/-- A schedule in which `r_i` never steps leaves `r_i`'s local state unchanged. -/
theorem readerState_exec_of_not_mem (sys : SignalDetectionSys n V S_s S_r)
    (C : Config n V S_s S_r) {i : Fin n} {α : Schedule n} (hnot : Proc.reader i ∉ α) :
    (sys.exec C α).readerState i = C.readerState i := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih =>
    have hp : p ≠ .reader i := fun h => hnot (by subst h; exact List.mem_cons_self)
    have hα : Proc.reader i ∉ α := fun h => hnot (List.mem_cons_of_mem p h)
    rw [exec_cons, ih (sys.step C p) hα, readerState_step_of_ne sys C hp]

/-! ### `P`-Indistinguishability -/

/-- Two configurations `C₁` and `C₂` are indistinguishable to the process set `P` if they
have identical blackboard contents and every process in `P` has the same local state in both. -/
def Indist (P : Proc n → Prop) (C₁ C₂ : Config n V S_s S_r) : Prop :=
  C₁.bb = C₂.bb ∧
  (P .sig → C₁.sigState = C₂.sigState) ∧
  (∀ i : Fin n, P (.reader i) → C₁.readerState i = C₂.readerState i)

/-- `P`-indistinguishability is reflexive. -/
theorem Indist.refl (P : Proc n → Prop) (C : Config n V S_s S_r) : Indist P C C :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- `P`-indistinguishability is symmetric. -/
theorem Indist.symm {P : Proc n → Prop} {C₁ C₂ : Config n V S_s S_r}
    (h : Indist P C₁ C₂) : Indist P C₂ C₁ :=
  ⟨h.1.symm, fun hs => (h.2.1 hs).symm, fun i hi => (h.2.2 i hi).symm⟩

/-- `P`-indistinguishability is transitive. -/
theorem Indist.trans {P : Proc n → Prop} {C₁ C₂ C₃ : Config n V S_s S_r}
    (h₁ : Indist P C₁ C₂) (h₂ : Indist P C₂ C₃) : Indist P C₁ C₃ :=
  ⟨h₁.1.trans h₂.1,
    fun hs => (h₁.2.1 hs).trans (h₂.2.1 hs),
    fun i hi => (h₁.2.2 i hi).trans (h₂.2.2 i hi)⟩

/-- `P`-indistinguishability is antitone in the observer set `P`. -/
theorem Indist.mono {P Q : Proc n → Prop} {C₁ C₂ : Config n V S_s S_r}
    (hsub : ∀ p, Q p → P p) (h : Indist P C₁ C₂) : Indist Q C₁ C₂ :=
  ⟨h.1, fun hs => h.2.1 (hsub .sig hs), fun i hi => h.2.2 i (hsub (.reader i) hi)⟩

/-- A single step by a process `p ∈ P` preserves `P`-indistinguishability. -/
theorem Indist.step (sys : SignalDetectionSys n V S_s S_r) {P : Proc n → Prop}
    {C₁ C₂ : Config n V S_s S_r} (h : Indist P C₁ C₂) {p : Proc n} (hp : P p) :
    Indist P (sys.step C₁ p) (sys.step C₂ p) := by
  cases p with
  | sig =>
    have hs : C₁.sigState = C₂.sigState := h.2.1 hp
    refine ⟨?_, ?_, ?_⟩
    · simp only [SignalDetectionSys.step, h.1, hs]
    · intro _
      simp only [SignalDetectionSys.step, h.1, hs]
    · intro i hi
      exact h.2.2 i hi
  | reader j =>
    have hj : C₁.readerState j = C₂.readerState j := h.2.2 j hp
    refine ⟨?_, ?_, ?_⟩
    · simp only [SignalDetectionSys.step, h.1, hj]
    · intro hs
      exact h.2.1 hs
    · intro i hi
      by_cases hij : i = j
      · subst hij
        simp only [SignalDetectionSys.step, Function.update_self, h.1, hj]
      · simp only [SignalDetectionSys.step, Function.update_of_ne hij]
        exact h.2.2 i hi

/-- **Section 2 Indistinguishability Preservation:** If `C₁` and `C₂` are indistinguishable to `P`
and `α` is a `P`-only schedule, then `C₁α` and `C₂α` are also indistinguishable to `P`. -/
theorem Indist.exec (sys : SignalDetectionSys n V S_s S_r) {P : Proc n → Prop}
    {C₁ C₂ : Config n V S_s S_r} (h : Indist P C₁ C₂) {α : Schedule n} (hα : OnlyFrom P α) :
    Indist P (sys.exec C₁ α) (sys.exec C₂ α) := by
  induction α generalizing C₁ C₂ with
  | nil => exact h
  | cons p α ih =>
    rw [OnlyFrom_cons] at hα
    exact ih (h.step sys hα.1) hα.2

/-- If `C₁` and `C₂` agree on the blackboard and on `r_i`'s local state, then `r_i` produces the
same Boolean response in both configurations. -/
theorem readerOut_eq_of_eq_bb_state (sys : SignalDetectionSys n V S_s S_r)
    {C₁ C₂ : Config n V S_s S_r} {i : Fin n}
    (hbb : C₁.bb = C₂.bb) (hst : C₁.readerState i = C₂.readerState i) :
    sys.readerOut C₁ i = sys.readerOut C₂ i := by
  simp only [readerOut, hbb, hst]

/-- If `C₁` and `C₂` are indistinguishable to a set containing `r_i`, then `r_i` returns the same
Boolean value in both configurations. -/
theorem readerOut_eq_of_indist (sys : SignalDetectionSys n V S_s S_r) {P : Proc n → Prop}
    {C₁ C₂ : Config n V S_s S_r} {i : Fin n}
    (h : Indist P C₁ C₂) (hi : P (.reader i)) :
    sys.readerOut C₁ i = sys.readerOut C₂ i :=
  readerOut_eq_of_eq_bb_state sys h.1 (h.2.2 i hi)

/-- Contrapositive distinguishing principle: if `r_i` has the same local state in `C₁` and `C₂`
yet must return different Boolean outputs, then `C₁.bb ≠ C₂.bb`. -/
theorem bb_ne_of_readerOut_ne (sys : SignalDetectionSys n V S_s S_r)
    {C₁ C₂ : Config n V S_s S_r} {i : Fin n}
    (hst : C₁.readerState i = C₂.readerState i)
    (hout : sys.readerOut C₁ i ≠ sys.readerOut C₂ i) :
    C₁.bb ≠ C₂.bb :=
  fun hbb => hout (readerOut_eq_of_eq_bb_state sys hbb hst)

/-! ## Section 3: Signal Detection Correctness and Online Oracle Equivalence -/

/-- General correctness predicate restricted to schedules satisfying admissibility predicate `Adm`.
On every non-first step of reader `r_i` (split around its preceding step as `α₁ ++ [r_i] ++ α₂`
with `r_i ∉ α₂`), reader `r_i` must return `true` iff `s ∈ α₂`. On its first step, either Boolean
output is permitted (Section 1.1). -/
def SolvesOnPrefix (sys : SignalDetectionSys n V S_s S_r) (Adm : Schedule n → Prop) : Prop :=
  ∀ (α₁ α₂ : Schedule n) (i : Fin n),
    Proc.reader i ∉ α₂ →
    Adm (α₁ ++ [.reader i] ++ α₂ ++ [.reader i]) →
    sys.readerOut (sys.exec sys.initConfig (α₁ ++ [.reader i] ++ α₂)) i =
      decide (Proc.sig ∈ α₂)

/-- Unrestricted signal detection correctness (all finite schedules admissible). -/
def SolvesSignalDetection (sys : SignalDetectionSys n V S_s S_r) : Prop :=
  sys.SolvesOnPrefix (fun _ => True)

/-- `b`-shot signal detection correctness: every reader takes at most `b + 1` steps. -/
def SolvesBoundedShot (sys : SignalDetectionSys n V S_s S_r) (b : Nat) : Prop :=
  sys.SolvesOnPrefix (AtMostStepsPerReader (b + 1))

/-- One-shot signal detection correctness: every reader takes at most `2` steps (Section 3). -/
def SolvesOneShot (sys : SignalDetectionSys n V S_s S_r) : Prop :=
  sys.SolvesBoundedShot 1

/-- Any unrestricted signal detection protocol solves `b`-shot signal detection for every `b`. -/
theorem SolvesSignalDetection.toBoundedShot {sys : SignalDetectionSys n V S_s S_r}
    (h : sys.SolvesSignalDetection) (b : Nat) : sys.SolvesBoundedShot b :=
  fun α₁ α₂ i hnot _ => h α₁ α₂ i hnot trivial

/-- Any `b`-shot protocol with `1 ≤ b` solves one-shot signal detection. -/
theorem SolvesBoundedShot.toOneShot {sys : SignalDetectionSys n V S_s S_r} {b : Nat}
    (hb : 1 ≤ b) (h : sys.SolvesBoundedShot b) : sys.SolvesOneShot :=
  fun α₁ α₂ i hnot hadm => h α₁ α₂ i hnot (AtMostStepsPerReader_mono (by omega) hadm)

/-- Any unrestricted signal detection protocol solves one-shot signal detection. -/
theorem SolvesSignalDetection.toOneShot {sys : SignalDetectionSys n V S_s S_r}
    (h : sys.SolvesSignalDetection) : sys.SolvesOneShot :=
  h.toBoundedShot 1

/-- Online oracle state tracking, for each reader `r_i`, whether `r_i` has taken at least one
preceding step (`seen i`) and whether `s` has stepped since `r_i`'s preceding step (`sigSince i`). -/
structure OracleState (n : Nat) where
  -- Whether reader `r_i` has already taken at least one step.
  seen : Fin n → Bool
  -- Whether the signaller `s` has stepped since reader `r_i`'s preceding step.
  sigSince : Fin n → Bool

/-- Initial oracle state: no reader has stepped and no signal has occurred. -/
def initOracle (n : Nat) : OracleState n :=
  ⟨fun _ => false, fun _ => false⟩

/-- Update the online oracle state on a step by process `p`. -/
def stepOracle {n : Nat} (o : OracleState n) : Proc n → OracleState n
  | .sig => ⟨o.seen, fun _ => true⟩
  | .reader i => ⟨Function.update o.seen i true, Function.update o.sigSince i false⟩

/-- Run the online oracle along a schedule `α`. -/
def runOracle {n : Nat} (o : OracleState n) : Schedule n → OracleState n
  | [] => o
  | p :: α => runOracle (stepOracle o p) α

/-- `runOracle` respects schedule concatenation. -/
theorem runOracle_append {n : Nat} (o : OracleState n) (α β : Schedule n) :
    runOracle o (α ++ β) = runOracle (runOracle o α) β := by
  induction α generalizing o with
  | nil => rfl
  | cons p α ih => exact ih (stepOracle o p)

/-- Online oracle characterization of `seen i`: `true` iff `r_i` occurred in `α`. -/
theorem runOracle_seen_eq_true_iff {n : Nat} (o : OracleState n) (α : Schedule n) (i : Fin n) :
    (runOracle o α).seen i = true ↔ o.seen i = true ∨ Proc.reader i ∈ α := by
  induction α generalizing o with
  | nil => simp [runOracle]
  | cons p α ih =>
    simp only [runOracle, ih, List.mem_cons]
    cases p with
    | sig => simp [stepOracle]
    | reader j =>
      by_cases hij : i = j
      · subst hij
        simp [stepOracle, Function.update_self]
      · simp [stepOracle, hij]

/-- Online oracle characterization of `sigSince i` along a schedule `β` containing no `r_i`. -/
theorem runOracle_sigSince_of_not_mem {n : Nat} (o : OracleState n) {β : Schedule n} {i : Fin n}
    (hnot : Proc.reader i ∉ β) :
    (runOracle o β).sigSince i = (o.sigSince i || decide (Proc.sig ∈ β)) := by
  induction β generalizing o with
  | nil => simp [runOracle]
  | cons p β ih =>
    have hp : p ≠ .reader i := fun h => hnot (by subst h; exact List.mem_cons_self)
    have hβ : Proc.reader i ∉ β := fun h => hnot (List.mem_cons_of_mem p h)
    rw [runOracle, ih (stepOracle o p) hβ]
    cases p with
    | sig =>
      simp [stepOracle]
    | reader j =>
      have hij : i ≠ j := fun h => hp (by subst h; rfl)
      simp [stepOracle, hij]

/-- Step-by-step online oracle correctness predicate: for every history `α` and reader `r_i`,
if `r_i` has already taken a preceding step (`seen i = true`), then `readerOut` equals
`sigSince i`. -/
def SolvesOracle (sys : SignalDetectionSys n V S_s S_r) : Prop :=
  ∀ (α : Schedule n) (i : Fin n),
    (runOracle (initOracle n) α).seen i = true →
    sys.readerOut (sys.exec sys.initConfig α) i = (runOracle (initOracle n) α).sigSince i

/-- Exact equivalence between the schedule-decomposition specification (`SolvesSignalDetection`)
and the step-by-step online oracle specification (`SolvesOracle`). -/
theorem solvesSignalDetection_iff_solvesOracle (sys : SignalDetectionSys n V S_s S_r) :
    sys.SolvesSignalDetection ↔ sys.SolvesOracle := by
  constructor
  · intro h α i hseen
    have hmem : Proc.reader i ∈ α := by
      have h1 := (runOracle_seen_eq_true_iff (initOracle n) α i).1 hseen
      simpa [initOracle] using h1
    obtain ⟨α₁, α₂, rfl, hnot⟩ := exists_last_mem_split hmem
    have hout := h α₁ α₂ i hnot trivial
    rw [hout, runOracle_append, runOracle_sigSince_of_not_mem _ hnot]
    simp [runOracle_append, runOracle, stepOracle, Function.update_self]
  · intro h α₁ α₂ i hnot _
    have hseen : (runOracle (initOracle n) (α₁ ++ [.reader i] ++ α₂)).seen i = true := by
      rw [runOracle_seen_eq_true_iff]
      right
      simp
    have hout := h (α₁ ++ [.reader i] ++ α₂) i hseen
    rw [hout, runOracle_append, runOracle_sigSince_of_not_mem _ hnot]
    simp [runOracle_append, runOracle, stepOracle, Function.update_self]

/-! ## Section 4: Restricted Protocol Classes -/

/-- A system has *oblivious processes* (Section 1.4 & Section 5) if the blackboard value written
by any process depends solely on its identity and the blackboard value it reads (while reader
return values may still depend on local state). -/
structure IsOblivious (sys : SignalDetectionSys n V S_s S_r) : Prop where
  -- Signaller's written blackboard value is independent of its local state.
  sig_oblivious : ∀ s₁ s₂ v, (sys.sigStep s₁ v).2 = (sys.sigStep s₂ v).2
  -- Each reader's written blackboard value is independent of its local state.
  reader_oblivious : ∀ i s₁ s₂ v, (sys.readerStep i s₁ v).2.1 = (sys.readerStep i s₂ v).2.1

/-- In an oblivious system, executing the same schedule from two configurations with the same
blackboard value produces configurations with the same blackboard value. -/
theorem bb_exec_eq_of_oblivious {sys : SignalDetectionSys n V S_s S_r}
    (hobl : sys.IsOblivious) {C₁ C₂ : Config n V S_s S_r}
    (hbb : C₁.bb = C₂.bb) (α : Schedule n) :
    (sys.exec C₁ α).bb = (sys.exec C₂ α).bb := by
  induction α generalizing C₁ C₂ with
  | nil => exact hbb
  | cons p α ih =>
    apply ih
    cases p with
    | sig =>
      simp only [step, hbb]
      exact hobl.sig_oblivious C₁.sigState C₂.sigState C₂.bb
    | reader i =>
      simp only [step, hbb]
      exact hobl.reader_oblivious i (C₁.readerState i) (C₂.readerState i) C₂.bb

/-- A system uses *identical signals* (Section 1.4 & Section 4) if there is a fixed blackboard
value `v₀` to which the signaller resets the blackboard on every step. -/
def HasIdenticalSignals (sys : SignalDetectionSys n V S_s S_r) : Prop :=
  ∃ v₀ : V, ∀ s v, (sys.sigStep s v).2 = v₀

/-- A system has a *blackboard-independent signaller* (modeling a write-first read/write signaller
whose solo executions write a deterministic sequence independent of reader writes) if `sigStep`
does not depend on the blackboard value read. -/
def HasBlackboardIndependentSignaller (sys : SignalDetectionSys n V S_s S_r) : Prop :=
  ∀ s v₁ v₂, sys.sigStep s v₁ = sys.sigStep s v₂

/-! ## Section 5: Simple `m = 2^n` Bitvector Protocol (Section 1.2) -/

/-- The simple `m = 2^n` bitvector signal detection protocol from Section 1.2:
the blackboard stores `(b_0, ..., b_{n-1}) : Fin n → Bool`, initially all `false`.
The signaller sets every bit to `true`. Each reader `r_i` resets `b_i` to `false`, returns
`false` on its first step, and returns the old value of `b_i` on all subsequent steps. -/
def bitvectorProtocol (n : Nat) : SignalDetectionSys n (Fin n → Bool) Unit Bool where
  initVal := fun _ => false
  initSig := ()
  initReader := fun _ => false
  sigStep := fun _ _ => ((), fun _ => true)
  readerStep := fun i hasStepped bb =>
    (true, Function.update bb i false, if hasStepped then bb i else false)

/-- The bitvector protocol uses exactly `2^n` blackboard values. -/
theorem bitvectorProtocol_card (n : Nat) :
    Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_pi]

/-- The bitvector protocol has oblivious processes. -/
theorem bitvectorProtocol_isOblivious (n : Nat) :
    (bitvectorProtocol n).IsOblivious where
  sig_oblivious := fun _ _ _ => rfl
  reader_oblivious := fun _ _ _ _ => rfl

/-- The bitvector protocol uses identical signals (resetting to `fun _ => true`). -/
theorem bitvectorProtocol_hasIdenticalSignals (n : Nat) :
    (bitvectorProtocol n).HasIdenticalSignals :=
  ⟨fun _ => true, fun _ _ => rfl⟩

/-- The bitvector protocol has a blackboard-independent signaller. -/
theorem bitvectorProtocol_hasBlackboardIndependentSignaller (n : Nat) :
    (bitvectorProtocol n).HasBlackboardIndependentSignaller :=
  fun _ _ _ => rfl

/-- In `bitvectorProtocol`, along any schedule `β` avoiding `r_i`, bit `i` of the blackboard
becomes `true` iff `s` steps in `β` (or bit `i` was already `true`). -/
private theorem bitvector_bb_of_not_mem {n : Nat} (C : Config n (Fin n → Bool) Unit Bool)
    {i : Fin n} {β : Schedule n} (hnot : Proc.reader i ∉ β) :
    ((bitvectorProtocol n).exec C β).bb i = (C.bb i || decide (Proc.sig ∈ β)) := by
  induction β generalizing C with
  | nil => simp
  | cons p β ih =>
    have hp : p ≠ .reader i := fun h => hnot (by subst h; exact List.mem_cons_self)
    have hβ : Proc.reader i ∉ β := fun h => hnot (List.mem_cons_of_mem p h)
    rw [exec_cons, ih ((bitvectorProtocol n).step C p) hβ]
    cases p with
    | sig =>
      simp [step, bitvectorProtocol]
    | reader j =>
      have hij : i ≠ j := fun h => hp (by subst h; rfl)
      simp [step, bitvectorProtocol, Function.update_of_ne hij]

/-- The simple `m = 2^n` bitvector protocol solves unrestricted signal detection for every `n`. -/
theorem bitvectorProtocol_solves (n : Nat) :
    (bitvectorProtocol n).SolvesSignalDetection := by
  intro α₁ α₂ i hnot _
  set C₁ := (bitvectorProtocol n).exec (bitvectorProtocol n).initConfig (α₁ ++ [.reader i])
  have hst₁ : C₁.readerState i = true := by
    simp [C₁, exec_append, step, bitvectorProtocol, Function.update_self]
  have hbb₁ : C₁.bb i = false := by
    simp [C₁, exec_append, step, bitvectorProtocol, Function.update_self]
  have hst₂ : ((bitvectorProtocol n).exec C₁ α₂).readerState i = true := by
    rw [readerState_exec_of_not_mem _ C₁ hnot, hst₁]
  have hbb₂ : ((bitvectorProtocol n).exec C₁ α₂).bb i = decide (Proc.sig ∈ α₂) := by
    rw [bitvector_bb_of_not_mem C₁ hnot, hbb₁, Bool.false_or]
  rw [exec_append]
  change (if ((bitvectorProtocol n).exec C₁ α₂).readerState i then
      ((bitvectorProtocol n).exec C₁ α₂).bb i else false) = decide (Proc.sig ∈ α₂)
  rw [hst₂, hbb₂]
  rfl

/-! ## Section 6: Sequential Machine (`Moore56`) and Cell-Probe (`GM07`) Bridges -/

/-- Every signal detection system is a deterministic Moore sequential machine (`Moore56`)
whose states are global configurations, inputs are scheduled processes, and outputs are the
shared blackboard values. -/
def toMooreMach (sys : SignalDetectionSys n V S_s S_r) :
    MooreMach (Config n V S_s S_r) (Proc n) V where
  step := sys.step
  out := Config.bb

/-- Running `sys.toMooreMach` along `α` coincides identically with `sys.exec`. -/
theorem toMooreMach_run_eq_exec (sys : SignalDetectionSys n V S_s S_r)
    (C : Config n V S_s S_r) (α : Schedule n) :
    sys.toMooreMach.run C α = sys.exec C α := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (sys.step C p)

/-- The final output of `sys.toMooreMach.outTrace C α` equals `(sys.exec C α).bb`. -/
theorem toMooreMach_getLast_outTrace (sys : SignalDetectionSys n V S_s S_r)
    (C : Config n V S_s S_r) (α : Schedule n) :
    (sys.toMooreMach.outTrace C α).getLast (sys.toMooreMach.outTrace_ne_nil C α) =
      (sys.exec C α).bb := by
  rw [MooreMach.getLast_outTrace, toMooreMach_run_eq_exec]
  rfl

/-- Every signal detection system also induces a Mealy machine (`Moore56`) emitting `some b` on
reader steps and `none` on signaller steps. -/
def toReaderMealy (sys : SignalDetectionSys n V S_s S_r) :
    MealyMach (Config n V S_s S_r) (Proc n) (Option Bool) where
  step := sys.step
  out := fun C p => match p with
    | .sig => none
    | .reader i => some (sys.readerOut C i)

/-- The Mealy output on a reader step equals `some (sys.readerOut C i)`. -/
@[simp]
theorem toReaderMealy_out_reader (sys : SignalDetectionSys n V S_s S_r)
    (C : Config n V S_s S_r) (i : Fin n) :
    sys.toReaderMealy.out C (.reader i) = some (sys.readerOut C i) := rfl

/-- Quotient Moore machine on the `m`-element blackboard domain `V` itself, capturing the exact
blackboard dynamics of any oblivious signal detection system. -/
def obliviousBlackboardMach (sys : SignalDetectionSys n V S_s S_r) :
    MooreMach V (Proc n) V where
  step := fun v p => match p with
    | .sig => (sys.sigStep sys.initSig v).2
    | .reader i => (sys.readerStep i (sys.initReader i) v).2.1
  out := id

/-- For any oblivious system, the `m`-state blackboard Moore machine tracks `(sys.exec C α).bb`
exactly from any configuration `C` and any schedule `α`. -/
theorem obliviousBlackboardMach_run_eq_bb {sys : SignalDetectionSys n V S_s S_r}
    (hobl : sys.IsOblivious) (C : Config n V S_s S_r) (α : Schedule n) :
    sys.obliviousBlackboardMach.run C.bb α = (sys.exec C α).bb := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih =>
    rw [MooreMach.run_cons, exec_cons]
    have hstep : sys.obliviousBlackboardMach.step C.bb p = (sys.step C p).bb := by
      cases p with
      | sig => exact hobl.sig_oblivious sys.initSig C.sigState C.bb
      | reader i => exact hobl.reader_oblivious i (sys.initReader i) (C.readerState i) C.bb
    rw [hstep]
    exact ih (sys.step C p)

/-- Static 1-cell, 1-probe `SuccinctDS` (`GM07`) induced by an injective schedule-to-blackboard
encoding `enc : D → V`, witnessing that distinguishing `|D|` schedules forces `|D| ≤ |V|`. -/
def bbEncodingSuccinctDS {D V : Type} (enc : D → V) :
    SuccinctDS D Unit V 1 V 1 (fun d _ => enc d) where
  encode := fun d _ => enc d
  query := fun _ => .branch ⟨0, Nat.zero_lt_one⟩ (fun v => .leaf v)
  depth_le := fun _ => .branch ⟨0, Nat.zero_lt_one⟩ _ 0 (fun v => .leaf v 0)
  correct := fun _ _ => rfl

/-- Any injective schedule-to-blackboard encoding `enc : D → V` yields `|D| ≤ |V|` via
`GM07SuccinctCellProbeCore.SuccinctDS.card_le_mem_card`. -/
theorem card_le_bb_via_succinctDS {D V : Type} [Fintype D] [Fintype V]
    (enc : D → V) (hinj : Function.Injective enc) :
    Fintype.card D ≤ Fintype.card V := by
  have hsep : IsSeparating (fun d (_ : Unit) => enc d) := by
    intro d₁ d₂ h
    exact hinj (h ())
  have hcard := (bbEncodingSuccinctDS enc).card_le_mem_card hsep
  simpa using hcard

/-- Bit-space lower bound bridge: `2^k ≤ |V|` implies `k ≤ Nat.log 2 |V|`, pairing directly
with `GM07SuccinctCellProbeCore.two_pow_log2_le` (`2^(Nat.log 2 |V|) ≤ |V|`). -/
theorem bitSpace_le_log2_card {V : Type} [Fintype V] {k : Nat}
    (h : 2 ^ k ≤ Fintype.card V) :
    k ≤ Nat.log 2 (Fintype.card V) ∧ 2 ^ Nat.log 2 (Fintype.card V) ≤ Fintype.card V := by
  have hpos : 0 < Fintype.card V := lt_of_lt_of_le (Nat.two_pow_pos k) h
  exact ⟨Nat.le_log_of_pow_le (by omega) h, two_pow_log2_le hpos⟩

end SignalDetectionSys

end PNP.EGWZ19SignalDetectionCore
