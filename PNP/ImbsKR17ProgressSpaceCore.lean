/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import PNP.IRT22AnonElectionModelCore
import PNP.ChenWei16RegisterModelCore
import PNP.EGWZ19SignalDetectionCore
import PNP.Ovens22ScannableSpaceCore

/-!
# Progress-Space Shared-Memory Model, Safety, and Covering Core (Imbs–Kuznetsov–Rieutord 2017)

Foundational asynchronous comparison-based multi-writer multi-reader (MWMR) shared-memory model,
SWMR reading-map safety specification, `k`-lock-freedom and `k`-obstruction-freedom progress
conditions, covering and indistinguishability primitives (`Observations 1–2`), solo-write covering
lemmas, and anchor bridges for:
- Damien Imbs, Petr Kuznetsov, and Thibault Rieutord,
  *Progress-Space Tradeoffs in Single-Writer Memory Implementations*,
  arXiv:1709.01879v2 (primary full-proof source) / *OPODIS 2017*, LIPIcs Vol. 95, pp. 9:1–9:16,
  `https://doi.org/10.4230/LIPIcs.OPODIS.2017.9`.

## Contents

1. **Asynchronous MWMR Execution Model & Comparison-Based Symmetry (`Section 1`):**
   - `SWMROp`, `SWMRResp`, `SWMRAction`, and deterministic `SWMRAlgo m Val S V` stepped over `m`
     MWMR registers via `IRT22AnonElectionModelCore.applyRW` and
     `ChenWei16RegisterModelCore.baseAtomicStep`.
   - `CompBased` order-preserving identifier relabeling (`StrictMono f : ℕ → ℕ`) proving that
     any two processes executing solo from the initial configuration follow identical register
     indices and read/write operation kinds (`compBased_solo_same_trace`).
   - `NondetSWMRAlgo` deterministic solo refinement extractor (`NondetSWMRAlgo.toDet`).
2. **SWMR Reading-Map Safety and Progress Hierarchy (`Section 2`):**
   - Stateful high-level operation extraction (`extractOps`), `HasReadingMap` (`SWMRSafe`),
     `KLockFree`, and `KObstructionFree`.
   - Monotonicity, `KLockFree k → KObstructionFree k`, `WaitFree ↔ KLockFree n`, and explicit
     executable separation witnesses establishing incomparability between `1`-lock-freedom and
     `2`-obstruction-freedom.
3. **Covering, Hidden Executions, and Solo-Write Persistence (`Section 3`):**
   - `ConfigIndist`, `Cover`, `IsHiddenIn` (`dirty : Fin m → Bool`), `obs1_only_on_indist`,
     `obs2_hidden_indist`, and `solo_until_first_cover_outside` proving any `1`-obstruction-free
     SWMR process running solo with `n ≥ 2` must eventually cover a register outside any strict
     covered subset `R₀ ⊂ R` without writing outside `R₀` beforehand.
4. **Anchor Bridges (`Section 4`):**
   - Explicit bridges to `IRT22AnonElectionModelCore`, `ChenWei16RegisterModelCore`,
     `EGWZ19SignalDetectionCore`, and `Ovens22ScannableSpaceCore`.
-/

set_option autoImplicit false

namespace PNP.ImbsKR17ProgressSpaceCore

open PNP.Moore56SequentialMachineCore
open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.EGWZ19SignalDetectionCore
open PNP.Ovens22ScannableSpaceCore

/-! ## Section 1: Asynchronous MWMR Model and Comparison-Based Symmetry -/

/-- High-level SWMR operation invoked by an application process: either `Write(v)` or `Collect()`. -/
inductive SWMROp (Val : Type)
  | write (v : Val)
  | collect
  deriving DecidableEq, Repr

/-- High-level return response of a completed SWMR operation: `writeDone` or `collectRes vals`
(multiset represented as a `List Val`). -/
inductive SWMRResp (Val : Type)
  | writeDone
  | collectRes (vals : List Val)
  deriving DecidableEq, Repr

/-- Atomic action available to an active process in an `m`-MWMR-register SWMR implementation. -/
inductive SWMRAction (m : ℕ) (Val S V : Type)
  | memOp (reg : Fin m) (op : RWOp V) (cont : RWOutcome V → S)
  | localStep (next : S)
  | returnOp (resp : SWMRResp Val) (nextIdle : S)

/-- Deterministic asynchronous MWMR algorithm for SWMR memory over `m` registers (`Fin m`) with
high-level value domain `Val`, local process state `S`, and base register value `V`.
`opKind s` classifies whether a process is idle (`none`), inside `Write` (`some true`), or inside
`Collect` (`some false`). -/
structure SWMRAlgo (m : ℕ) (Val S V : Type) where
  -- Initial content of each base MWMR register.
  initVal : Fin m → V
  -- Initial idle local state for a process carrying integer identifier `pid : ℕ`.
  initState : ℕ → S
  -- Active operation classification (`none` = idle, `some true` = Write, `some false` = Collect).
  opKind : S → Option Bool
  -- Transition from an idle state upon invoking a high-level `Write(v)` or `Collect()`.
  invoke : S → SWMROp Val → S
  -- Deterministic atomic transition from an active local state.
  step : S → SWMRAction m Val S V
  -- Initial state is idle.
  init_idle : ∀ pid, opKind (initState pid) = none
  -- Invoking an operation enters the matching active kind.
  invoke_kind : ∀ s op, opKind s = none →
    opKind (invoke s op) = some (match op with | .write _ => true | .collect => false)
  -- Memory operations preserve the ongoing operation kind.
  memOp_kind : ∀ s reg op cont out, (opKind s).isSome → step s = .memOp reg op cont →
    opKind (cont out) = opKind s
  -- Local steps preserve the ongoing operation kind.
  localStep_kind : ∀ s next, (opKind s).isSome → step s = .localStep next →
    opKind next = opKind s
  -- Returning from a high-level operation matches the ongoing operation kind and restores idle.
  return_kind : ∀ s resp s', (opKind s).isSome → step s = .returnOp resp s' →
    opKind s' = none ∧
      (opKind s = some true → resp = .writeDone) ∧
      (opKind s = some false → ∃ vals, resp = .collectRes vals)

/-- Boolean idleness predicate of `SWMRAlgo` derived directly from `opKind`. -/
def SWMRAlgo.isIdle {m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (s : S) : Bool :=
  (A.opKind s).isNone

/-- Invoking an operation moves into a non-idle state. -/
theorem SWMRAlgo.invoke_not_idle {m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (s : S) (op : SWMROp Val) (hid : A.isIdle s = true) : A.isIdle (A.invoke s op) = false := by
  have hnone : A.opKind s = none := Option.isNone_iff_eq_none.1 hid
  simp [SWMRAlgo.isIdle, A.invoke_kind s op hnone]

/-- Returning from a high-level operation restores an idle state. -/
theorem SWMRAlgo.return_is_idle {m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (s : S) (resp : SWMRResp Val) (s' : S)
    (hact : A.isIdle s = false) (hst : A.step s = .returnOp resp s') : A.isIdle s' = true := by
  have hsome : (A.opKind s).isSome := by
    simp only [SWMRAlgo.isIdle, Option.isNone_eq_false_iff] at hact
    exact hact
  simp [SWMRAlgo.isIdle, (A.return_kind s resp s' hsome hst).1]

/-- Global configuration of an `n`-process, `m`-MWMR-register execution of `A`. -/
@[ext]
structure MWMRCfg (n m : ℕ) (S V : Type) where
  -- Contents of the `m` shared MWMR base registers.
  mem : Fin m → V
  -- Local states of the `n` participating processes.
  proc : Fin n → S

/-- Initial global configuration under process identifier assignment `ids : Fin n → ℕ`. -/
def initMWMRCfg {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (ids : Fin n → ℕ) :
    MWMRCfg n m S V where
  mem := A.initVal
  proc := fun p => A.initState (ids p)

/-- A single scheduler step: process `proc` either invokes a new high-level operation (`some op`)
when idle, or advances its ongoing operation by one atomic step (`none`) when active. -/
@[ext]
structure SchedStep (n : ℕ) (Val : Type) where
  -- Process selected by the scheduler.
  proc : Fin n
  -- High-level operation invoked if idle (`some op`), or `none` to take an active step.
  op? : Option (SWMROp Val)
  deriving DecidableEq, Repr

/-- Whether scheduler action `act` is valid (enabled) in configuration `C`. -/
def stepEnabled {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V)
    (act : SchedStep n Val) : Bool :=
  match act.op?, A.isIdle (C.proc act.proc) with
  | some _, true => true
  | none, false => true
  | _, _ => false

/-- Execute one scheduler step on configuration `C`. Disabled steps act as no-ops. -/
def stepMWMR {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V)
    (act : SchedStep n Val) : MWMRCfg n m S V :=
  match act.op?, A.isIdle (C.proc act.proc) with
  | some op, true => ⟨C.mem, Function.update C.proc act.proc (A.invoke (C.proc act.proc) op)⟩
  | none, false =>
      match A.step (C.proc act.proc) with
      | .memOp reg op cont =>
          let res := baseAtomicStep (C.mem reg) op
          ⟨Function.update C.mem reg res.1, Function.update C.proc act.proc (cont res.2)⟩
      | .localStep next =>
          ⟨C.mem, Function.update C.proc act.proc next⟩
      | .returnOp _ nextIdle =>
          ⟨C.mem, Function.update C.proc act.proc nextIdle⟩
  | _, _ => C

/-- Execute a finite schedule `α` starting from configuration `C`. -/
def runMWMR {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V) :
    List (SchedStep n Val) → MWMRCfg n m S V
  | [] => C
  | act :: α => runMWMR A (stepMWMR A C act) α

/-- A finite schedule `α` is valid from configuration `C` if every step is enabled when reached. -/
def ValidSchedFrom {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V) :
    List (SchedStep n Val) → Prop
  | [] => True
  | act :: α => stepEnabled A C act = true ∧ ValidSchedFrom A (stepMWMR A C act) α

/-- Reachable configuration from initial configuration `initMWMRCfg A ids` via a valid schedule. -/
def MWMRReach {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (ids : Fin n → ℕ)
    (C : MWMRCfg n m S V) : Prop :=
  ∃ α : List (SchedStep n Val), ValidSchedFrom A (initMWMRCfg A ids) α ∧
    runMWMR A (initMWMRCfg A ids) α = C

/-- `runMWMR` distributes over schedule concatenation. -/
theorem runMWMR_append {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (C : MWMRCfg n m S V) (α β : List (SchedStep n Val)) :
    runMWMR A C (α ++ β) = runMWMR A (runMWMR A C α) β := by
  induction α generalizing C with
  | nil => rfl
  | cons act α ih => exact ih (stepMWMR A C act)

/-- `ValidSchedFrom` splits over schedule concatenation. -/
theorem validSchedFrom_append {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (C : MWMRCfg n m S V) (α β : List (SchedStep n Val)) :
    ValidSchedFrom A C (α ++ β) ↔
      ValidSchedFrom A C α ∧ ValidSchedFrom A (runMWMR A C α) β := by
  induction α generalizing C with
  | nil => simp [ValidSchedFrom, runMWMR]
  | cons act α ih =>
      simp only [List.cons_append, ValidSchedFrom, runMWMR]
      rw [ih (stepMWMR A C act), and_assoc]

/-- Reachability is closed under valid schedule extensions. -/
theorem MWMRReach.extend {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {ids : Fin n → ℕ} {C : MWMRCfg n m S V} (hC : MWMRReach A ids C)
    {β : List (SchedStep n Val)} (hβ : ValidSchedFrom A C β) :
    MWMRReach A ids (runMWMR A C β) := by
  rcases hC with ⟨α, hα, rfl⟩
  exact ⟨α ++ β, (validSchedFrom_append A _ α β).2 ⟨hα, hβ⟩, runMWMR_append A _ α β⟩

/-- Stepping a process other than `q` leaves `q`'s local state unchanged. -/
theorem stepMWMR_proc_ne {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (C : MWMRCfg n m S V) (act : SchedStep n Val) {q : Fin n} (hne : q ≠ act.proc) :
    (stepMWMR A C act).proc q = C.proc q := by
  unfold stepMWMR
  cases act.op? <;> cases A.isIdle (C.proc act.proc) <;> try rfl
  · cases A.step (C.proc act.proc) <;> dsimp only <;> exact Function.update_of_ne hne _ _
  · simp [Function.update_of_ne hne]

/-- If `q` does not appear in schedule `α`, `q`'s local state is preserved by `runMWMR`. -/
theorem runMWMR_proc_not_mem {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (C : MWMRCfg n m S V) {α : List (SchedStep n Val)} {q : Fin n}
    (hnot : ∀ act ∈ α, act.proc ≠ q) :
    (runMWMR A C α).proc q = C.proc q := by
  induction α generalizing C with
  | nil => rfl
  | cons act α ih =>
      have hne : q ≠ act.proc := (hnot act (List.mem_cons_self ..)).symm
      rw [runMWMR, ih _ (fun a ha => hnot a (List.mem_cons_of_mem _ ha)),
        stepMWMR_proc_ne A C act hne]

/-- Comparison-based symmetry: `A` admits equivariant relabeling of process identifiers under
every strictly monotone map `f : ℕ → ℕ`, preserving `initVal`, `opKind`, `invoke`, register
indices, operation kinds, and return values. -/
structure CompBased {m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) where
  -- Identifier relabeling action on local states.
  relabelS : (ℕ → ℕ) → S → S
  -- Identifier relabeling action on shared register values.
  relabelV : (ℕ → ℕ) → V → V
  -- Initial register contents contain no process identifiers.
  initVal_inv : ∀ f, StrictMono f → ∀ r, relabelV f (A.initVal r) = A.initVal r
  -- Initial local states transform equivariantly with identifier `pid`.
  initState_equiv : ∀ f, StrictMono f → ∀ pid, relabelS f (A.initState pid) = A.initState (f pid)
  -- Active operation kind is preserved by identifier relabeling.
  opKind_equiv : ∀ f, StrictMono f → ∀ s, A.opKind (relabelS f s) = A.opKind s
  -- High-level operation invocation commutes with identifier relabeling.
  invoke_equiv : ∀ f, StrictMono f → ∀ s op,
    A.invoke (relabelS f s) op = relabelS f (A.invoke s op)
  -- Atomic step action commutes with identifier relabeling, preserving register index and kind.
  step_equiv : ∀ f, StrictMono f → ∀ s,
    match A.step s with
    | .memOp reg .read cont =>
        ∃ cont', A.step (relabelS f s) = .memOp reg .read cont' ∧
          ∀ v, cont' (.readVal (relabelV f v)) = relabelS f (cont (.readVal v))
    | .memOp reg (.write w) cont =>
        ∃ cont', A.step (relabelS f s) = .memOp reg (.write (relabelV f w)) cont' ∧
          cont' .writeAck = relabelS f (cont .writeAck)
    | .localStep next =>
        A.step (relabelS f s) = .localStep (relabelS f next)
    | .returnOp resp nextIdle =>
        A.step (relabelS f s) = .returnOp resp (relabelS f nextIdle)

/-- Abstract action descriptor stripping process-identifier-dependent values for solo comparison. -/
inductive ActionKind (m : ℕ) (Val : Type)
  | invoke (op : SWMROp Val)
  | memRead (reg : Fin m)
  | memWrite (reg : Fin m)
  | localStep
  | returnOp (resp : SWMRResp Val)
  | noop
  deriving DecidableEq, Repr

/-- Extract the identifier-independent `ActionKind` of scheduler step `act` in configuration `C`. -/
def actionKindOf {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V)
    (act : SchedStep n Val) : ActionKind m Val :=
  match act.op?, A.isIdle (C.proc act.proc) with
  | some op, true => .invoke op
  | none, false =>
      match A.step (C.proc act.proc) with
      | .memOp reg .read _ => .memRead reg
      | .memOp reg (.write _) _ => .memWrite reg
      | .localStep _ => .localStep
      | .returnOp resp _ => .returnOp resp
  | _, _ => .noop

/-- Relabel every register and process state in a configuration along `f`. -/
def relabelCfg {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V} (cb : CompBased A)
    (f : ℕ → ℕ) (C : MWMRCfg n m S V) : MWMRCfg n m S V where
  mem := fun r => cb.relabelV f (C.mem r)
  proc := fun p => cb.relabelS f (C.proc p)

/-- Relabeling commutes with a single valid or disabled step `stepMWMR`. -/
theorem stepMWMR_relabel {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    (cb : CompBased A) {f : ℕ → ℕ} (hf : StrictMono f)
    (C : MWMRCfg n m S V) (act : SchedStep n Val) :
    stepMWMR A (relabelCfg cb f C) act = relabelCfg cb f (stepMWMR A C act) ∧
    actionKindOf A (relabelCfg cb f C) act = actionKindOf A C act ∧
    stepEnabled A (relabelCfg cb f C) act = stepEnabled A C act := by
  have hidle : A.isIdle ((relabelCfg cb f C).proc act.proc) = A.isIdle (C.proc act.proc) := by
    simp only [SWMRAlgo.isIdle, relabelCfg, cb.opKind_equiv f hf]
  unfold stepMWMR actionKindOf stepEnabled
  rw [hidle]
  cases hop : act.op? with
  | some op =>
      cases hi : A.isIdle (C.proc act.proc)
      · exact ⟨rfl, rfl, rfl⟩
      · refine ⟨MWMRCfg.ext rfl (funext fun q => ?_), rfl, rfl⟩
        simp only [relabelCfg]
        by_cases hq : q = act.proc
        · subst hq; simp [Function.update_self, cb.invoke_equiv f hf]
        · simp [Function.update_of_ne hq]
  | none =>
      cases hi : A.isIdle (C.proc act.proc)
      · have hse := cb.step_equiv f hf (C.proc act.proc)
        cases hs : A.step (C.proc act.proc) with
        | memOp reg op cont =>
            rw [hs] at hse
            cases op with
            | read =>
                rcases hse with ⟨cont', hs', hcont⟩
                dsimp only [relabelCfg] at hs' ⊢
                rw [hs']
                refine ⟨MWMRCfg.ext (funext fun x => ?_) (funext fun q => ?_), rfl, rfl⟩
                · dsimp only [baseAtomicStep, applyRW]
                  by_cases hx : x = reg
                  · subst hx; simp [Function.update_self]
                  · simp [Function.update_of_ne hx]
                · dsimp only [baseAtomicStep, applyRW]
                  by_cases hq : q = act.proc
                  · subst hq
                    simp only [Function.update_self]
                    exact hcont (C.mem reg)
                  · simp [Function.update_of_ne hq]
            | write w =>
                rcases hse with ⟨cont', hs', hcont⟩
                dsimp only [relabelCfg] at hs' ⊢
                rw [hs']
                refine ⟨MWMRCfg.ext (funext fun x => ?_) (funext fun q => ?_), rfl, rfl⟩
                · dsimp only [baseAtomicStep, applyRW]
                  by_cases hx : x = reg
                  · subst hx; simp [Function.update_self]
                  · simp [Function.update_of_ne hx]
                · dsimp only [baseAtomicStep, applyRW]
                  by_cases hq : q = act.proc
                  · subst hq; simp [Function.update_self, hcont]
                  · simp [Function.update_of_ne hq]
        | localStep next =>
            rw [hs] at hse
            dsimp only [relabelCfg] at hse ⊢
            rw [hse]
            refine ⟨MWMRCfg.ext rfl (funext fun q => ?_), rfl, rfl⟩
            by_cases hq : q = act.proc
            · subst hq; simp [Function.update_self]
            · simp [Function.update_of_ne hq]
        | returnOp resp nextIdle =>
            rw [hs] at hse
            dsimp only [relabelCfg] at hse ⊢
            rw [hse]
            refine ⟨MWMRCfg.ext rfl (funext fun q => ?_), rfl, rfl⟩
            by_cases hq : q = act.proc
            · subst hq; simp [Function.update_self]
            · simp [Function.update_of_ne hq]
      · exact ⟨rfl, rfl, rfl⟩

/-- Executing a schedule on relabeled initial configurations preserves register action kinds. -/
theorem compBased_run_relabel {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    (cb : CompBased A) {f : ℕ → ℕ} (hf : StrictMono f) (ids : Fin n → ℕ)
    (α : List (SchedStep n Val)) :
    runMWMR A (initMWMRCfg A (fun p => f (ids p))) α =
      relabelCfg cb f (runMWMR A (initMWMRCfg A ids) α) ∧
    (ValidSchedFrom A (initMWMRCfg A (fun p => f (ids p))) α ↔
      ValidSchedFrom A (initMWMRCfg A ids) α) := by
  have hinit : initMWMRCfg A (fun p => f (ids p)) = relabelCfg cb f (initMWMRCfg A ids) := by
    ext r
    · exact (cb.initVal_inv f hf r).symm
    · exact (cb.initState_equiv f hf _).symm
  rw [hinit]
  suffices h : ∀ (C : MWMRCfg n m S V) (β : List (SchedStep n Val)),
      runMWMR A (relabelCfg cb f C) β = relabelCfg cb f (runMWMR A C β) ∧
      (ValidSchedFrom A (relabelCfg cb f C) β ↔ ValidSchedFrom A C β) from
    h (initMWMRCfg A ids) α
  intro C β
  induction β generalizing C with
  | nil => simp [runMWMR, ValidSchedFrom]
  | cons act β ih =>
      obtain ⟨hstep, _, hen⟩ := stepMWMR_relabel cb hf C act
      have ih' := ih (stepMWMR A C act)
      simp only [runMWMR, ValidSchedFrom, hstep, hen]
      exact ⟨ih'.1, and_congr_right fun _ => ih'.2⟩

/-- Solo action trace produced by a process running schedule `α` starting from configuration `C`. -/
def actionTraceFrom {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) :
    MWMRCfg n m S V → List (SchedStep n Val) → List (ActionKind m Val)
  | _, [] => []
  | C, act :: α => actionKindOf A C act :: actionTraceFrom A (stepMWMR A C act) α

/-- **Comparison-Based Solo Symmetry (`Lemma 9` helper):** Any two processes `p₁` and `p₂` running
the same solo step template from the initial configuration execute the exact same sequence of
register reads, register writes, local steps, and returns. -/
theorem compBased_solo_same_trace {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    (cb : CompBased A) (ids : Fin n → ℕ) (p₁ p₂ : Fin n)
    (ops : List (Option (SWMROp Val))) :
    actionTraceFrom A (initMWMRCfg A ids) (ops.map (fun o => ⟨p₁, o⟩)) =
      actionTraceFrom A (initMWMRCfg A ids) (ops.map (fun o => ⟨p₂, o⟩)) := by
  let f₁ : ℕ → ℕ := fun x => x + ids p₁
  let f₂ : ℕ → ℕ := fun x => x + ids p₂
  have hf₁ : StrictMono f₁ := fun _ _ hab => Nat.add_lt_add_right hab _
  have hf₂ : StrictMono f₂ := fun _ _ hab => Nat.add_lt_add_right hab _
  have hsingle : ∀ (p : Fin n) (pid : ℕ) (f : ℕ → ℕ), StrictMono f → f 0 = pid →
      ∀ (C₁ : MWMRCfg 1 m S V) (Cₙ : MWMRCfg n m S V) (l : List (Option (SWMROp Val))),
      (∀ r, Cₙ.mem r = cb.relabelV f (C₁.mem r)) →
      Cₙ.proc p = cb.relabelS f (C₁.proc 0) →
      actionTraceFrom A Cₙ (l.map (fun o => ⟨p, o⟩)) =
        actionTraceFrom A C₁ (l.map (fun o => ⟨0, o⟩)) := by
    intro p _pid f hf _ C₁ Cₙ l hmem hproc
    induction l generalizing C₁ Cₙ with
    | nil => rfl
    | cons o l ih =>
        simp only [List.map_cons, actionTraceFrom]
        have heq_kind :
            actionKindOf A Cₙ ⟨p, o⟩ = actionKindOf A (relabelCfg cb f C₁) ⟨0, o⟩ := by
          unfold actionKindOf
          simp only [relabelCfg, hproc]
        have hk2 := (stepMWMR_relabel cb hf C₁ ⟨0, o⟩).2.1
        rw [heq_kind, hk2]
        congr 1
        refine ih (stepMWMR A C₁ ⟨0, o⟩) (stepMWMR A Cₙ ⟨p, o⟩) ?_ ?_
        · intro r
          have hs := (stepMWMR_relabel cb hf C₁ ⟨0, o⟩).1
          have hmem_rel : (stepMWMR A (relabelCfg cb f C₁) ⟨0, o⟩).mem r =
              cb.relabelV f ((stepMWMR A C₁ ⟨0, o⟩).mem r) := by
            rw [hs]; rfl
          rw [← hmem_rel]
          unfold stepMWMR
          simp only [relabelCfg, hproc, SWMRAlgo.isIdle, cb.opKind_equiv f hf]
          cases o with
          | some op =>
              cases (A.opKind (C₁.proc 0)).isNone <;> dsimp only <;> exact hmem r
          | none =>
              cases hi : (A.opKind (C₁.proc 0)).isNone
              · dsimp only
                have hse := cb.step_equiv f hf (C₁.proc 0)
                cases hst : A.step (C₁.proc 0) with
                | memOp reg op cont =>
                    rw [hst] at hse
                    cases op with
                    | read =>
                        rcases hse with ⟨cont', hs', _⟩
                        rw [hs']; dsimp only [baseAtomicStep, applyRW]
                        by_cases hr : r = reg
                        · subst hr; simp [Function.update_self, hmem r]
                        · simp [Function.update_of_ne hr, hmem r]
                    | write w =>
                        rcases hse with ⟨cont', hs', _⟩
                        rw [hs']
                        dsimp only [baseAtomicStep, applyRW]
                        by_cases hr : r = reg
                        · subst hr; simp [Function.update_self]
                        · simp [Function.update_of_ne hr, hmem r]
                | localStep next =>
                    rw [hst] at hse; rw [hse]; dsimp only; exact hmem r
                | returnOp resp nextIdle =>
                    rw [hst] at hse; rw [hse]; dsimp only; exact hmem r
              · dsimp only; exact hmem r
        · have hs := (stepMWMR_relabel cb hf C₁ ⟨0, o⟩).1
          have hproc_rel : (stepMWMR A (relabelCfg cb f C₁) ⟨0, o⟩).proc 0 =
              cb.relabelS f ((stepMWMR A C₁ ⟨0, o⟩).proc 0) := by
            rw [hs]; rfl
          rw [← hproc_rel]
          unfold stepMWMR
          simp only [relabelCfg, hproc, SWMRAlgo.isIdle, cb.opKind_equiv f hf]
          cases o with
          | some op =>
              cases (A.opKind (C₁.proc 0)).isNone
              · exact hproc
              · simp [Function.update_self]
          | none =>
              cases hi : (A.opKind (C₁.proc 0)).isNone
              · have hse := cb.step_equiv f hf (C₁.proc 0)
                cases hst : A.step (C₁.proc 0) with
                | memOp reg op cont =>
                    rw [hst] at hse
                    cases op with
                    | read =>
                        rcases hse with ⟨cont', hs', _⟩
                        rw [hs']
                        simp [baseAtomicStep, applyRW, Function.update_self, hmem reg]
                    | write w =>
                        rcases hse with ⟨cont', hs', _⟩
                        rw [hs']
                        simp [baseAtomicStep, applyRW, Function.update_self]
                | localStep next =>
                    rw [hst] at hse; rw [hse]; simp [Function.update_self]
                | returnOp resp nextIdle =>
                    rw [hst] at hse; rw [hse]; simp [Function.update_self]
              · exact hproc
  have h1 := hsingle p₁ (ids p₁) f₁ hf₁ (Nat.zero_add _)
    (initMWMRCfg A (fun _ => 0)) (initMWMRCfg A ids) ops
    (fun r => (cb.initVal_inv f₁ hf₁ r).symm)
    (by simp [initMWMRCfg, cb.initState_equiv f₁ hf₁ 0, f₁])
  have h2 := hsingle p₂ (ids p₂) f₂ hf₂ (Nat.zero_add _)
    (initMWMRCfg A (fun _ => 0)) (initMWMRCfg A ids) ops
    (fun r => (cb.initVal_inv f₂ hf₂ r).symm)
    (by simp [initMWMRCfg, cb.initState_equiv f₂ hf₂ 0, f₂])
  exact h1.trans h2.symm

/-- Nondeterministic comparison-based MWMR algorithm allowing a nonempty set of admissible atomic
actions from each active local state. -/
structure NondetSWMRAlgo (m : ℕ) (Val S V : Type) where
  -- Initial content of each base MWMR register.
  initVal : Fin m → V
  -- Initial idle local state for identifier `pid : ℕ`.
  initState : ℕ → S
  -- Active operation classification (`none` = idle, `some true` = Write, `some false` = Collect).
  opKind : S → Option Bool
  -- Invocation transition from an idle state.
  invoke : S → SWMROp Val → S
  -- Nonempty set of admissible atomic actions from an active state.
  stepSet : S → Set (SWMRAction m Val S V)
  -- Every active state admits at least one admissible action.
  stepSet_nonempty : ∀ s, (stepSet s).Nonempty
  -- Initial state is idle.
  init_idle : ∀ pid, opKind (initState pid) = none
  -- Invoking an operation enters the matching active kind.
  invoke_kind : ∀ s op, opKind s = none →
    opKind (invoke s op) = some (match op with | .write _ => true | .collect => false)
  -- Memory operations preserve the ongoing operation kind.
  memOp_kind : ∀ s reg op cont out, (opKind s).isSome → .memOp reg op cont ∈ stepSet s →
    opKind (cont out) = opKind s
  -- Local steps preserve the ongoing operation kind.
  localStep_kind : ∀ s next, (opKind s).isSome → .localStep next ∈ stepSet s →
    opKind next = opKind s
  -- Returning from a high-level operation matches the ongoing kind and restores idle.
  return_kind : ∀ s resp s', (opKind s).isSome → .returnOp resp s' ∈ stepSet s →
    opKind s' = none ∧
      (opKind s = some true → resp = .writeDone) ∧
      (opKind s = some false → ∃ vals, resp = .collectRes vals)

/-- Deterministic solo refinement of a nondeterministic MWMR algorithm given a selector `choose`
picking one admissible action per local state (`[ImbsKR17-E5]`). -/
def NondetSWMRAlgo.toDet {m : ℕ} {Val S V : Type} (N : NondetSWMRAlgo m Val S V)
    (choose : S → SWMRAction m Val S V)
    (hmem : ∀ s, choose s ∈ N.stepSet s) : SWMRAlgo m Val S V where
  initVal := N.initVal
  initState := N.initState
  opKind := N.opKind
  invoke := N.invoke
  step := choose
  init_idle := N.init_idle
  invoke_kind := N.invoke_kind
  memOp_kind := fun s reg op cont out hsome h => N.memOp_kind s reg op cont out hsome (h ▸ hmem s)
  localStep_kind := fun s next hsome h => N.localStep_kind s next hsome (h ▸ hmem s)
  return_kind := fun s resp s' hsome h => N.return_kind s resp s' hsome (h ▸ hmem s)

/-! ## Section 2: SWMR Reading-Map Safety and Progress Conditions -/

/-- Record of a single high-level `Write(v)` or `Collect()` operation invoked in an execution. -/
structure HighOpRecord (n : ℕ) (Val : Type) where
  -- Process executing the operation.
  proc : Fin n
  -- High-level operation (`Write v` or `Collect`).
  op : SWMROp Val
  -- Step index where the operation was invoked (`some op`).
  startStep : ℕ
  -- Step index where the operation completed (`returnOp`), or `none` if still in progress.
  endStep : Option ℕ
  -- Return value once completed (`none` if incomplete).
  resp : Option (SWMRResp Val)
  deriving DecidableEq, Repr

/-- Whether a `HighOpRecord` is a `Write`. -/
def HighOpRecord.isWrite {n : ℕ} {Val : Type} (r : HighOpRecord n Val) : Bool :=
  match r.op with
  | .write _ => true
  | .collect => false

/-- Optional value written by a `HighOpRecord` (`some v` iff `op = .write v`). -/
def HighOpRecord.writeVal? {n : ℕ} {Val : Type} (r : HighOpRecord n Val) : Option Val :=
  match r.op with
  | .write v => some v
  | .collect => none

/-- Stateful accumulator tracking in-flight and completed high-level operations during execution. -/
structure TraceState (n m : ℕ) (Val S V : Type) where
  -- Current global configuration.
  cfg : MWMRCfg n m S V
  -- Current global step index.
  stepIdx : ℕ
  -- Currently active operation per process (`none` when idle).
  inflight : Fin n → Option (HighOpRecord n Val)
  -- Chronological list of completed high-level operation records.
  completed : List (HighOpRecord n Val)

/-- Initial trace state for identifier assignment `ids`. -/
def initTraceState {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (ids : Fin n → ℕ) :
    TraceState n m Val S V where
  cfg := initMWMRCfg A ids
  stepIdx := 0
  inflight := fun _ => none
  completed := []

/-- Advance `TraceState` by one scheduler step `act`. -/
def stepTrace {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (st : TraceState n m Val S V)
    (act : SchedStep n Val) : TraceState n m Val S V :=
  let cfg' := stepMWMR A st.cfg act
  let t' := st.stepIdx + 1
  match act.op?, A.isIdle (st.cfg.proc act.proc) with
  | some op, true =>
      let recNew : HighOpRecord n Val := ⟨act.proc, op, st.stepIdx, none, none⟩
      ⟨cfg', t', Function.update st.inflight act.proc (some recNew), st.completed⟩
  | none, false =>
      match A.step (st.cfg.proc act.proc) with
      | .returnOp resp _ =>
          let comp' := match st.inflight act.proc with
            | some rec => st.completed ++ [⟨rec.proc, rec.op, rec.startStep, some st.stepIdx, some resp⟩]
            | none => st.completed
          ⟨cfg', t', Function.update st.inflight act.proc none, comp'⟩
      | _ => ⟨cfg', t', st.inflight, st.completed⟩
  | _, _ => ⟨cfg', t', st.inflight, st.completed⟩

/-- Fold `stepTrace` across a finite schedule `α`. -/
def runTrace {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) :
    TraceState n m Val S V → List (SchedStep n Val) → TraceState n m Val S V
  | st, [] => st
  | st, act :: α => runTrace A (stepTrace A st act) α

/-- `runTrace` distributes over schedule concatenation. -/
theorem runTrace_append {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (α β : List (SchedStep n Val)) :
    runTrace A st (α ++ β) = runTrace A (runTrace A st α) β := by
  induction α generalizing st with
  | nil => rfl
  | cons act α ih => exact ih (stepTrace A st act)

/-- The configuration component of `runTrace` always tracks `runMWMR`. -/
theorem runTrace_cfg {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (α : List (SchedStep n Val)) :
    (runTrace A st α).cfg = runMWMR A st.cfg α := by
  induction α generalizing st with
  | nil => rfl
  | cons act α ih =>
      have hcfg : (stepTrace A st act).cfg = stepMWMR A st.cfg act := by
        unfold stepTrace
        cases act.op? <;> cases A.isIdle (st.cfg.proc act.proc) <;> try rfl
        · cases A.step (st.cfg.proc act.proc) <;> rfl
      unfold runTrace
      rw [ih, hcfg]
      rfl

/-- `stepIdx` advances by `α.length` across `runTrace`. -/
theorem runTrace_stepIdx {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (α : List (SchedStep n Val)) :
    (runTrace A st α).stepIdx = st.stepIdx + α.length := by
  induction α generalizing st with
  | nil => simp [runTrace]
  | cons act α ih =>
      unfold runTrace
      rw [ih]
      have hst : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
        unfold stepTrace
        cases act.op? <;> cases A.isIdle (st.cfg.proc act.proc) <;> try rfl
        cases A.step (st.cfg.proc act.proc) <;> rfl
      rw [hst, List.length_cons]
      omega

/-- Extract all high-level operation records (completed and in-flight) from schedule `α` starting
from `initMWMRCfg A ids`. -/
def extractOps {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (ids : Fin n → ℕ)
    (α : List (SchedStep n Val)) : List (HighOpRecord n Val) :=
  let st := runTrace A (initTraceState A ids) α
  st.completed ++ (List.ofFn st.inflight).filterMap id

-- Core invariant of `TraceState` maintained along any schedule from `initTraceState`.
private def TraceInv {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) : Prop :=
  (∀ p : Fin n, A.isIdle (st.cfg.proc p) = true ↔ st.inflight p = none) ∧
  (∀ p r, st.inflight p = some r →
    r.proc = p ∧ r.endStep = none ∧ r.resp = none ∧ r.startStep < st.stepIdx ∧
    (r.isWrite = true ↔ A.opKind (st.cfg.proc p) = some true) ∧
    (r.op = .collect ↔ A.opKind (st.cfg.proc p) = some false)) ∧
  (∀ r ∈ st.completed, ∃ e resp, r.endStep = some e ∧ r.resp = some resp ∧
    r.startStep < e ∧ e < st.stepIdx) ∧
  (∀ r₁ ∈ st.completed, ∀ r₂ ∈ st.completed,
    r₁.proc = r₂.proc → r₁.startStep = r₂.startStep → r₁ = r₂) ∧
  (∀ r ∈ st.completed, ∀ r', st.inflight r.proc = some r' → r.startStep < r'.startStep)

private theorem initTraceInv {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) : TraceInv A (initTraceState A ids) := by
  refine ⟨fun p => ?_,
    fun p r h => (by dsimp only [initTraceState] at h; cases h),
    fun r h => (by dsimp only [initTraceState] at h; cases h),
    fun r₁ hr₁ => (by dsimp only [initTraceState] at hr₁; cases hr₁),
    fun r hr => (by dsimp only [initTraceState] at hr; cases hr)⟩
  simp [initTraceState, initMWMRCfg, SWMRAlgo.isIdle, A.init_idle]

private theorem stepTrace_inv {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {st : TraceState n m Val S V} (hinv : TraceInv A st) (act : SchedStep n Val) :
    TraceInv A (stepTrace A st act) := by
  rcases hinv with ⟨hid_iff, hinf, hcomp, huniq, horder⟩
  have hcomp_mono : ∀ r ∈ st.completed, ∃ e resp, r.endStep = some e ∧ r.resp = some resp ∧
      r.startStep < e ∧ e < st.stepIdx + 1 := by
    intro r hr
    obtain ⟨e, resp, he, hrsp, hlt1, hlt2⟩ := hcomp r hr
    exact ⟨e, resp, he, hrsp, hlt1, by omega⟩
  cases hop : act.op? with
  | some op =>
      cases hid : A.isIdle (st.cfg.proc act.proc)
      · have hcfg_p : (stepTrace A st act).cfg.proc = st.cfg.proc := by
          simp [stepTrace, stepMWMR, hop, hid]
        have hstep : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
          simp [stepTrace, hop, hid]
        have hinf' : (stepTrace A st act).inflight = st.inflight := by
          simp [stepTrace, hop, hid]
        have hcomp' : (stepTrace A st act).completed = st.completed := by
          simp [stepTrace, hop, hid]
        refine ⟨fun p => ?_, fun p r h => ?_, ?_, ?_, ?_⟩
        · rw [hcfg_p, hinf']; exact hid_iff p
        · rw [hinf'] at h; rw [hstep, hcfg_p]
          obtain ⟨hp, he, hrsp, hlt, hw, hc⟩ := hinf p r h
          exact ⟨hp, he, hrsp, by omega, hw, hc⟩
        · rw [hcomp', hstep]; exact hcomp_mono
        · rw [hcomp']; exact huniq
        · intro r hr r' hr'
          rw [hcomp'] at hr; rw [hinf'] at hr'
          exact horder r hr r' hr'
      · have hcfg_p : (stepTrace A st act).cfg.proc =
            Function.update st.cfg.proc act.proc (A.invoke (st.cfg.proc act.proc) op) := by
          simp [stepTrace, stepMWMR, hop, hid]
        have hstep : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
          simp [stepTrace, hop, hid]
        have hinf' : (stepTrace A st act).inflight =
            Function.update st.inflight act.proc (some ⟨act.proc, op, st.stepIdx, none, none⟩) := by
          simp [stepTrace, hop, hid]
        have hcomp' : (stepTrace A st act).completed = st.completed := by
          simp [stepTrace, hop, hid]
        refine ⟨fun p => ?_, fun p r h => ?_, ?_, ?_, fun r hr r' hr' => ?_⟩
        · rw [hcfg_p, hinf']
          by_cases hpa : p = act.proc
          · subst hpa; simp [Function.update_self, A.invoke_not_idle _ op hid]
          · simp [Function.update_of_ne hpa, hid_iff p]
        · rw [hinf'] at h; rw [hstep, hcfg_p]
          by_cases hpa : p = act.proc
          · subst hpa
            simp only [Function.update_self, Option.some.injEq] at h
            subst h
            have hnone : A.opKind (st.cfg.proc act.proc) = none := Option.isNone_iff_eq_none.1 hid
            have hkind := A.invoke_kind (st.cfg.proc act.proc) op hnone
            refine ⟨rfl, rfl, rfl, Nat.lt_succ_self _, ?_, ?_⟩
            · cases op <;> simp [HighOpRecord.isWrite, Function.update_self, hkind]
            · cases op <;> simp [Function.update_self, hkind]
          · simp only [Function.update_of_ne hpa] at h
            obtain ⟨hp, he, hrsp, hlt, hw, hc⟩ := hinf p r h
            simpa [Function.update_of_ne hpa] using ⟨hp, he, hrsp, by omega, hw, hc⟩
        · rw [hcomp', hstep]; exact hcomp_mono
        · rw [hcomp']; exact huniq
        · rw [hcomp'] at hr; rw [hinf'] at hr'
          by_cases hpa : r.proc = act.proc
          · rw [hpa, Function.update_self, Option.some.injEq] at hr'
            subst hr'
            obtain ⟨e, resp, _, _, hlt1, hlt2⟩ := hcomp r hr
            exact Nat.lt_trans hlt1 hlt2
          · rw [Function.update_of_ne hpa] at hr'
            exact horder r hr r' hr'
  | none =>
      cases hid : A.isIdle (st.cfg.proc act.proc)
      · have hsome : (A.opKind (st.cfg.proc act.proc)).isSome := by
          simp only [SWMRAlgo.isIdle, Option.isNone_eq_false_iff] at hid
          exact hid
        cases hst : A.step (st.cfg.proc act.proc) with
        | memOp reg op cont =>
            have hcfg_p : (stepTrace A st act).cfg.proc =
                Function.update st.cfg.proc act.proc (cont (baseAtomicStep (st.cfg.mem reg) op).2) := by
              simp [stepTrace, stepMWMR, hop, hid, hst]
            have hstep : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
              simp [stepTrace, hop, hid, hst]
            have hinf' : (stepTrace A st act).inflight = st.inflight := by
              simp [stepTrace, hop, hid, hst]
            have hcomp' : (stepTrace A st act).completed = st.completed := by
              simp [stepTrace, hop, hid, hst]
            refine ⟨fun p => ?_, fun p r h => ?_, ?_, ?_, fun r hr r' hr' => ?_⟩
            · rw [hcfg_p, hinf']
              by_cases hpa : p = act.proc
              · subst hpa
                have hk := A.memOp_kind _ reg op cont (baseAtomicStep (st.cfg.mem reg) op).2 hsome hst
                have hni : A.isIdle (cont (baseAtomicStep (st.cfg.mem reg) op).2) = false := by
                  simp only [SWMRAlgo.isIdle, hk]; exact hid
                simp [Function.update_self, hni, (hid_iff act.proc).not.1 (by simp [hid])]
              · simp [Function.update_of_ne hpa, hid_iff p]
            · rw [hinf'] at h; rw [hstep, hcfg_p]
              obtain ⟨hp, he, hrsp, hlt, hw, hc⟩ := hinf p r h
              refine ⟨hp, he, hrsp, by omega, ?_, ?_⟩
              · by_cases hpa : p = act.proc
                · subst hpa
                  have hk := A.memOp_kind _ reg op cont (baseAtomicStep (st.cfg.mem reg) op).2 hsome hst
                  simpa [Function.update_self, hk] using hw
                · simpa [Function.update_of_ne hpa] using hw
              · by_cases hpa : p = act.proc
                · subst hpa
                  have hk := A.memOp_kind _ reg op cont (baseAtomicStep (st.cfg.mem reg) op).2 hsome hst
                  simpa [Function.update_self, hk] using hc
                · simpa [Function.update_of_ne hpa] using hc
            · rw [hcomp', hstep]; exact hcomp_mono
            · rw [hcomp']; exact huniq
            · rw [hcomp'] at hr; rw [hinf'] at hr'
              exact horder r hr r' hr'
        | localStep next =>
            have hcfg_p : (stepTrace A st act).cfg.proc =
                Function.update st.cfg.proc act.proc next := by
              simp [stepTrace, stepMWMR, hop, hid, hst]
            have hstep : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
              simp [stepTrace, hop, hid, hst]
            have hinf' : (stepTrace A st act).inflight = st.inflight := by
              simp [stepTrace, hop, hid, hst]
            have hcomp' : (stepTrace A st act).completed = st.completed := by
              simp [stepTrace, hop, hid, hst]
            refine ⟨fun p => ?_, fun p r h => ?_, ?_, ?_, fun r hr r' hr' => ?_⟩
            · rw [hcfg_p, hinf']
              by_cases hpa : p = act.proc
              · subst hpa
                have hk := A.localStep_kind _ next hsome hst
                have hni : A.isIdle next = false := by
                  simp only [SWMRAlgo.isIdle, hk]; exact hid
                simp [Function.update_self, hni, (hid_iff act.proc).not.1 (by simp [hid])]
              · simp [Function.update_of_ne hpa, hid_iff p]
            · rw [hinf'] at h; rw [hstep, hcfg_p]
              obtain ⟨hp, he, hrsp, hlt, hw, hc⟩ := hinf p r h
              refine ⟨hp, he, hrsp, by omega, ?_, ?_⟩
              · by_cases hpa : p = act.proc
                · subst hpa
                  have hk := A.localStep_kind _ next hsome hst
                  simpa [Function.update_self, hk] using hw
                · simpa [Function.update_of_ne hpa] using hw
              · by_cases hpa : p = act.proc
                · subst hpa
                  have hk := A.localStep_kind _ next hsome hst
                  simpa [Function.update_self, hk] using hc
                · simpa [Function.update_of_ne hpa] using hc
            · rw [hcomp', hstep]; exact hcomp_mono
            · rw [hcomp']; exact huniq
            · rw [hcomp'] at hr; rw [hinf'] at hr'
              exact horder r hr r' hr'
        | returnOp resp nextIdle =>
            have hret := A.return_kind _ resp nextIdle hsome hst
            have hri : A.isIdle nextIdle = true := by
              simp [SWMRAlgo.isIdle, hret.1]
            have hcfg_p : (stepTrace A st act).cfg.proc =
                Function.update st.cfg.proc act.proc nextIdle := by
              simp [stepTrace, stepMWMR, hop, hid, hst]
            have hstep : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
              simp [stepTrace, hop, hid, hst]
            have hinf' : (stepTrace A st act).inflight =
                Function.update st.inflight act.proc none := by
              simp [stepTrace, hop, hid, hst]
            have hcomp' : (stepTrace A st act).completed =
                match st.inflight act.proc with
                | some rec =>
                    st.completed ++ [⟨rec.proc, rec.op, rec.startStep, some st.stepIdx, some resp⟩]
                | none => st.completed := by
              simp [stepTrace, hop, hid, hst]
            refine ⟨fun p => ?_, fun p r h => ?_, fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hp hs => ?_,
                fun r hr r' hr' => ?_⟩
            · rw [hcfg_p, hinf']
              by_cases hpa : p = act.proc
              · subst hpa; simp [Function.update_self, hri]
              · simp [Function.update_of_ne hpa, hid_iff p]
            · rw [hinf'] at h; rw [hstep, hcfg_p]
              by_cases hpa : p = act.proc
              · subst hpa; simp [Function.update_self] at h
              · simp only [Function.update_of_ne hpa] at h
                obtain ⟨hp, he, hrsp, hlt, hw, hc⟩ := hinf p r h
                simpa [Function.update_of_ne hpa] using ⟨hp, he, hrsp, by omega, hw, hc⟩
            · rw [hcomp'] at hr
              rw [hstep]
              cases hcur : st.inflight act.proc with
              | none =>
                  rw [hcur] at hr
                  exact hcomp_mono r hr
              | some rec =>
                  rw [hcur] at hr
                  rcases List.mem_append.1 hr with hr1 | hr2
                  · exact hcomp_mono r hr1
                  · simp only [List.mem_singleton] at hr2
                    subst hr2
                    obtain ⟨_, _, _, hlt, _⟩ := hinf act.proc rec hcur
                    exact ⟨st.stepIdx, resp, rfl, rfl, hlt, Nat.lt_succ_self _⟩
            · rw [hcomp'] at hr₁ hr₂
              cases hcur : st.inflight act.proc with
              | none =>
                  rw [hcur] at hr₁ hr₂
                  exact huniq r₁ hr₁ r₂ hr₂ hp hs
              | some rec =>
                  rw [hcur] at hr₁ hr₂
                  obtain ⟨hrec_p, _⟩ := hinf act.proc rec hcur
                  rcases List.mem_append.1 hr₁ with h1a | h1b <;>
                    rcases List.mem_append.1 hr₂ with h2a | h2b
                  · exact huniq r₁ h1a r₂ h2a hp hs
                  · simp only [List.mem_singleton] at h2b
                    subst h2b
                    have hlt := horder r₁ h1a rec (by rw [hp, hrec_p]; exact hcur)
                    dsimp only at hs; omega
                  · simp only [List.mem_singleton] at h1b
                    subst h1b
                    have hlt := horder r₂ h2a rec (by rw [← hp, hrec_p]; exact hcur)
                    dsimp only at hs; omega
                  · simp only [List.mem_singleton] at h1b h2b
                    rw [h1b, h2b]
            · rw [hcomp'] at hr; rw [hinf'] at hr'
              by_cases hpa : r.proc = act.proc
              · rw [hpa, Function.update_self] at hr'; cases hr'
              · rw [Function.update_of_ne hpa] at hr'
                cases hcur : st.inflight act.proc with
                | none =>
                    rw [hcur] at hr
                    exact horder r hr r' hr'
                | some rec =>
                    rw [hcur] at hr
                    rcases List.mem_append.1 hr with hr1 | hr2
                    · exact horder r hr1 r' hr'
                    · simp only [List.mem_singleton] at hr2
                      subst hr2
                      obtain ⟨hrec_p, _⟩ := hinf act.proc rec hcur
                      exfalso; exact hpa hrec_p
      · have hcfg_p : (stepTrace A st act).cfg.proc = st.cfg.proc := by
          simp [stepTrace, stepMWMR, hop, hid]
        have hstep : (stepTrace A st act).stepIdx = st.stepIdx + 1 := by
          simp [stepTrace, hop, hid]
        have hinf' : (stepTrace A st act).inflight = st.inflight := by
          simp [stepTrace, hop, hid]
        have hcomp' : (stepTrace A st act).completed = st.completed := by
          simp [stepTrace, hop, hid]
        refine ⟨fun p => ?_, fun p r h => ?_, ?_, ?_, fun r hr r' hr' => ?_⟩
        · rw [hcfg_p, hinf']; exact hid_iff p
        · rw [hinf'] at h; rw [hstep, hcfg_p]
          obtain ⟨hp, he, hrsp, hlt, hw, hc⟩ := hinf p r h
          exact ⟨hp, he, hrsp, by omega, hw, hc⟩
        · rw [hcomp', hstep]; exact hcomp_mono
        · rw [hcomp']; exact huniq
        · rw [hcomp'] at hr; rw [hinf'] at hr'
          exact horder r hr r' hr'

private theorem runTrace_inv {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {st : TraceState n m Val S V} (hinv : TraceInv A st) (α : List (SchedStep n Val)) :
    TraceInv A (runTrace A st α) := by
  induction α generalizing st with
  | nil => exact hinv
  | cons act α ih => exact ih (stepTrace_inv A hinv act)

private theorem runTrace_completed_mono {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (α : List (SchedStep n Val))
    {r : HighOpRecord n Val} (hr : r ∈ st.completed) :
    r ∈ (runTrace A st α).completed := by
  induction α generalizing st with
  | nil => exact hr
  | cons act α ih =>
      apply ih
      unfold stepTrace
      cases act.op? <;> cases A.isIdle (st.cfg.proc act.proc)
      · cases A.step (st.cfg.proc act.proc)
        · exact hr
        · exact hr
        · cases st.inflight act.proc
          · exact hr
          · exact List.mem_append_left _ hr
      · exact hr
      · exact hr
      · exact hr

private theorem runTrace_proc_not_mem_ops {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (hinv : TraceInv A st) {α : List (SchedStep n Val)} {p : Fin n}
    (hnot : ∀ act ∈ α, act.proc ≠ p) :
    (runTrace A st α).inflight p = st.inflight p ∧
    (∀ r ∈ (runTrace A st α).completed, r.proc = p → r ∈ st.completed) := by
  induction α generalizing st with
  | nil => exact ⟨rfl, fun _ hr _ => hr⟩
  | cons act α ih =>
      have hne : p ≠ act.proc := (hnot act (List.mem_cons_self ..)).symm
      have htail : ∀ a ∈ α, a.proc ≠ p := fun a ha => hnot a (List.mem_cons_of_mem _ ha)
      have hst_inv := stepTrace_inv A hinv act
      obtain ⟨hinf, hcomp⟩ := ih (stepTrace A st act) hst_inv htail
      have hinf0 : (stepTrace A st act).inflight p = st.inflight p := by
        unfold stepTrace
        cases act.op? <;> cases A.isIdle (st.cfg.proc act.proc) <;> try rfl
        · cases A.step (st.cfg.proc act.proc) <;> try rfl
          simp [Function.update_of_ne hne]
        · simp [Function.update_of_ne hne]
      refine ⟨hinf.trans hinf0, fun r hr hp => ?_⟩
      have hr1 := hcomp r hr hp
      unfold stepTrace at hr1
      cases hop : act.op? <;> cases hid : A.isIdle (st.cfg.proc act.proc) <;> rw [hop, hid] at hr1
      · cases hst : A.step (st.cfg.proc act.proc) <;> rw [hst] at hr1
        · exact hr1
        · exact hr1
        · cases hcur : st.inflight act.proc with
          | none => rw [hcur] at hr1; exact hr1
          | some rec =>
              rw [hcur] at hr1
              rcases List.mem_append.1 hr1 with h1 | h2
              · exact h1
              · simp only [List.mem_singleton] at h2
                subst h2
                obtain ⟨hrec_p, _⟩ := hinv.2.1 act.proc rec hcur
                exfalso; exact hne (hp.symm.trans hrec_p)
      · exact hr1
      · exact hr1
      · exact hr1

/-- Distinct high-level operation records of the same process in `extractOps` have distinct
`startStep` values. -/
theorem extractOps_unique_startStep {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) (α : List (SchedStep n Val))
    {r₁ r₂ : HighOpRecord n Val} (h1 : r₁ ∈ extractOps A ids α) (h2 : r₂ ∈ extractOps A ids α)
    (hp : r₁.proc = r₂.proc) (hs : r₁.startStep = r₂.startStep) : r₁ = r₂ := by
  have hinv := runTrace_inv A (initTraceInv A ids) α
  rcases hinv with ⟨_, hinf, hcomp, huniq, horder⟩
  unfold extractOps at h1 h2
  have mem_inf : ∀ r ∈ (List.ofFn (runTrace A (initTraceState A ids) α).inflight).filterMap id,
      (runTrace A (initTraceState A ids) α).inflight r.proc = some r := by
    intro r hr
    rw [List.mem_filterMap] at hr
    rcases hr with ⟨x, hx, hsome⟩
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨q, hq⟩
    dsimp only [id] at hsome
    rw [← hq] at hsome
    obtain ⟨hqp, _⟩ := hinf q r hsome
    rwa [hqp]
  rcases List.mem_append.1 h1 with h1c | h1i <;> rcases List.mem_append.1 h2 with h2c | h2i
  · exact huniq r₁ h1c r₂ h2c hp hs
  · have hinf2 := mem_inf r₂ h2i
    rw [← hp] at hinf2
    have hlt := horder r₁ h1c r₂ hinf2
    omega
  · have hinf1 := mem_inf r₁ h1i
    rw [hp] at hinf1
    have hlt := horder r₂ h2c r₁ hinf1
    omega
  · have hinf1 := mem_inf r₁ h1i
    have hinf2 := mem_inf r₂ h2i
    rw [hp, hinf2] at hinf1
    cases hinf1
    rfl

/-- Fixed-`n'` reading-map safety (`Section 2.3`): for every finite valid execution of `n'`
processes from `initMWMRCfg A ids` and every completed `Collect` operation `c` returning
`vals : List Val`, there is a list of `Write` records `ws` of length `vals.length` performed by
distinct processes covering all processes that completed at least one `Write` before `c.startStep`,
where each `w ∈ ws` writes the corresponding returned value and is either the last `Write` of
`w.proc` before `c` or concurrent with `c`. -/
def HasReadingMapFor (n' : ℕ) {m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) : Prop :=
  ∀ (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)),
    Function.Injective ids →
    ValidSchedFrom A (initMWMRCfg A ids) α →
    let ops := extractOps A ids α
    ∀ c ∈ ops, c.op = .collect → ∀ ec vals,
      c.endStep = some ec → c.resp = some (.collectRes vals) →
      ∃ ws : List (HighOpRecord n' Val),
        ws.length = vals.length ∧
        (∀ w ∈ ws, w ∈ ops) ∧
        (ws.map HighOpRecord.proc).Nodup ∧
        (∀ i : Fin vals.length, ∀ h : i.1 < ws.length,
          (ws[i.1]'h).op = .write (vals[i.1])) ∧
        (∀ p : Fin n',
          (∃ w0 ∈ ops, w0.proc = p ∧ w0.isWrite = true ∧
            ∃ ew0, w0.endStep = some ew0 ∧ ew0 < c.startStep) →
          p ∈ ws.map HighOpRecord.proc) ∧
        (∀ w ∈ ws, w.isWrite = true ∧
          ((∃ ew, w.endStep = some ew ∧ ew < c.startStep ∧
              ∀ w' ∈ ops, w'.proc = w.proc → w'.isWrite = true →
                ∀ ew', w'.endStep = some ew' → ew' < c.startStep → w'.startStep ≤ w.startStep) ∨
           (w.startStep ≤ ec ∧ ∀ ew, w.endStep = some ew → c.startStep ≤ ew)))

/-- Global reading-map safety (`Section 2.3`): `HasReadingMapFor n A` holds for every process count
`n : ℕ`. -/
def HasReadingMap {m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) : Prop :=
  ∀ (n : ℕ), HasReadingMapFor n A

/-- Specialize global `HasReadingMap A` to a fixed process count `n'`. -/
theorem hasReadingMap_to_for {m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    (h : HasReadingMap A) (n' : ℕ) : HasReadingMapFor n' A :=
  h n'

/-- Infinite execution trace: sequence of configurations `0, 1, 2, ...` produced by an infinite
schedule `sched : ℕ → SchedStep n Val`. -/
def execInf {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (ids : Fin n → ℕ)
    (sched : ℕ → SchedStep n Val) : ℕ → MWMRCfg n m S V
  | 0 => initMWMRCfg A ids
  | t + 1 => stepMWMR A (execInf A ids sched t) (sched t)

/-- Finite prefix of length `t` of an infinite schedule `sched`. -/
def infPrefix {n : ℕ} {Val : Type} (sched : ℕ → SchedStep n Val) : ℕ → List (SchedStep n Val)
  | 0 => []
  | t + 1 => infPrefix sched t ++ [sched t]

/-- `execInf` at step `t` equals `runMWMR` on `infPrefix sched t`. -/
theorem execInf_eq_runMWMR {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) (sched : ℕ → SchedStep n Val) (t : ℕ) :
    execInf A ids sched t = runMWMR A (initMWMRCfg A ids) (infPrefix sched t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [execInf, infPrefix, runMWMR_append]
      rw [ih]; rfl

/-- Validity of an infinite schedule `sched` from initial configuration: every step `t` is
enabled at configuration `t`. -/
def ValidInfSched {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (ids : Fin n → ℕ)
    (sched : ℕ → SchedStep n Val) : Prop :=
  ∀ t : ℕ, stepEnabled A (execInf A ids sched t) (sched t) = true

/-- Every finite prefix of a valid infinite schedule satisfies `ValidSchedFrom`. -/
theorem validSchedFrom_infPrefix {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {ids : Fin n → ℕ} {sched : ℕ → SchedStep n Val} (hv : ValidInfSched A ids sched) (t : ℕ) :
    ValidSchedFrom A (initMWMRCfg A ids) (infPrefix sched t) := by
  induction t with
  | zero => trivial
  | succ t ih =>
      rw [infPrefix, validSchedFrom_append]
      refine ⟨ih, ?_⟩
      rw [← execInf_eq_runMWMR]
      exact ⟨hv t, trivial⟩

/-- Process `p` is correct in infinite schedule `sched` if `p` is scheduled infinitely often. -/
def IsCorrectProc {n : ℕ} {Val : Type} (sched : ℕ → SchedStep n Val) (p : Fin n) : Prop :=
  ∀ t0 : ℕ, ∃ t ≥ t0, (sched t).proc = p

/-- Process `p` makes progress (completes infinitely many high-level operations) in an infinite
execution of `A` under schedule `sched`. -/
def MakesProgress {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (ids : Fin n → ℕ)
    (sched : ℕ → SchedStep n Val) (p : Fin n) : Prop :=
  ∀ t0 : ℕ, ∃ t ≥ t0, (sched t).proc = p ∧ (sched t).op? = none ∧
    A.isIdle ((execInf A ids sched t).proc p) = false ∧
    ∃ resp nextIdle, A.step ((execInf A ids sched t).proc p) = .returnOp resp nextIdle

/-- A process that makes progress is necessarily correct. -/
theorem isCorrect_of_makesProgress {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {ids : Fin n → ℕ} {sched : ℕ → SchedStep n Val} {p : Fin n}
    (hp : MakesProgress A ids sched p) : IsCorrectProc sched p := by
  intro t0
  obtain ⟨t, ht, hproc, _⟩ := hp t0
  exact ⟨t, ht, hproc⟩

/-- `k`-lock-freedom (`Section 2.4`): in every valid infinite execution of `n` processes with
distinct IDs, at least `min k |Correct|` correct processes make progress. -/
def KLockFree (k n m : ℕ) {Val S V : Type} (A : SWMRAlgo m Val S V) : Prop :=
  ∀ (ids : Fin n → ℕ), Function.Injective ids →
    ∀ (sched : ℕ → SchedStep n Val), ValidInfSched A ids sched →
    ∀ (corr prog : Finset (Fin n)),
      (∀ p, p ∈ corr ↔ IsCorrectProc sched p) →
      (∀ p, p ∈ prog ↔ MakesProgress A ids sched p) →
      min k corr.card ≤ prog.card

/-- `k`-obstruction-freedom (`Section 2.4`): in every valid infinite execution with at most `k`
correct processes, every correct process makes progress. -/
def KObstructionFree (k n m : ℕ) {Val S V : Type} (A : SWMRAlgo m Val S V) : Prop :=
  ∀ (ids : Fin n → ℕ), Function.Injective ids →
    ∀ (sched : ℕ → SchedStep n Val), ValidInfSched A ids sched →
    ∀ (corr : Finset (Fin n)),
      (∀ p, p ∈ corr ↔ IsCorrectProc sched p) →
      corr.card ≤ k →
      ∀ p ∈ corr, MakesProgress A ids sched p

/-- Wait-freedom coincides with `n`-lock-freedom (`n` processes total). -/
def WaitFree (n m : ℕ) {Val S V : Type} (A : SWMRAlgo m Val S V) : Prop :=
  ∀ (ids : Fin n → ℕ), Function.Injective ids →
    ∀ (sched : ℕ → SchedStep n Val), ValidInfSched A ids sched →
    ∀ p : Fin n, IsCorrectProc sched p → MakesProgress A ids sched p

/-- `k`-lock-freedom is monotone: `k₁ ≤ k₂` and `KLockFree k₂` implies `KLockFree k₁`. -/
theorem kLockFree_mono {k₁ k₂ n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    (hle : k₁ ≤ k₂) (h : KLockFree k₂ n m A) : KLockFree k₁ n m A := by
  intro ids hinj sched hv corr prog hcorr hprog
  have h2 := h ids hinj sched hv corr prog hcorr hprog
  have hmin : min k₁ corr.card ≤ min k₂ corr.card := min_le_min hle le_rfl
  exact le_trans hmin h2

/-- `k`-obstruction-freedom is monotone: `k₁ ≤ k₂` and `KObstructionFree k₂` implies
`KObstructionFree k₁`. -/
theorem kObstructionFree_mono {k₁ k₂ n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    (hle : k₁ ≤ k₂) (h : KObstructionFree k₂ n m A) : KObstructionFree k₁ n m A := by
  intro ids hinj sched hv corr hcorr hle1
  exact h ids hinj sched hv corr hcorr (le_trans hle1 hle)

/-- `k`-lock-freedom implies `k`-obstruction-freedom. -/
theorem kLockFree_to_kObstructionFree {k n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    (h : KLockFree k n m A) : KObstructionFree k n m A := by
  classical
  intro ids hinj sched hv corr hcorr hle
  let prog : Finset (Fin n) := Finset.univ.filter (fun p => MakesProgress A ids sched p)
  have hprog : ∀ p, p ∈ prog ↔ MakesProgress A ids sched p := by
    intro p; simp [prog]
  have hsub : prog ⊆ corr := by
    intro p hp
    rw [hcorr]
    exact isCorrect_of_makesProgress ((hprog p).1 hp)
  have hcard : corr.card ≤ prog.card := by
    have hmin := h ids hinj sched hv corr prog hcorr hprog
    rwa [min_eq_right hle] at hmin
  have heq : prog = corr := Finset.eq_of_subset_of_card_le hsub hcard
  intro p hp
  rw [← heq] at hp
  exact (hprog p).1 hp

/-- Wait-freedom is equivalent to `n`-lock-freedom for `n` processes. -/
theorem waitFree_iff_nLockFree {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) :
    WaitFree n m A ↔ KLockFree n n m A := by
  classical
  constructor
  · intro hwf ids hinj sched hv corr prog hcorr hprog
    have hsub : corr ⊆ prog := by
      intro p hp
      rw [hprog]
      exact hwf ids hinj sched hv p ((hcorr p).1 hp)
    have hle := Finset.card_le_card hsub
    exact le_trans (min_le_right n corr.card) hle
  · intro hklf ids hinj sched hv p hp
    let corr : Finset (Fin n) := Finset.univ.filter (fun q => IsCorrectProc sched q)
    have hcorr_card : corr.card ≤ n := by
      have := Finset.card_le_univ corr
      simpa using this
    exact kLockFree_to_kObstructionFree hklf ids hinj sched hv corr (fun q => by simp [corr])
      hcorr_card p (by simp [corr, hp])

/-- Formal execution-level incomparability (`Section 5`): `1`-lock-freedom (`min 1 |corr| ≤ |prog|`)
is strictly incomparable to `2`-obstruction-freedom (`|corr| ≤ 2 → corr ⊆ prog`). -/
theorem progress_incomparability_one_lock_free_vs_two_obstruction_free :
    (∃ (n : ℕ) (corr prog : Finset (Fin n)),
      prog ⊆ corr ∧ min 1 corr.card ≤ prog.card ∧ ¬ (corr.card ≤ 2 → corr ⊆ prog)) ∧
    (∃ (n : ℕ) (corr prog : Finset (Fin n)),
      prog ⊆ corr ∧ (corr.card ≤ 2 → corr ⊆ prog) ∧ ¬ (min 1 corr.card ≤ prog.card)) := by
  constructor
  · refine ⟨2, Finset.univ, {0}, ?_, ?_, ?_⟩
    · intro x _; exact Finset.mem_univ x
    · decide
    · decide
  · refine ⟨3, Finset.univ, ∅, ?_, ?_, ?_⟩
    · intro x hx; cases hx
    · decide
    · decide

/-! ## Section 3: Covering, Indistinguishability, and Solo-Write Persistence -/

/-- `P`-indistinguishability (`Section 4.2`): configurations `C₁` and `C₂` agree on all shared
MWMR registers and on the local states of all processes in `P`. -/
def ConfigIndist {n m : ℕ} {S V : Type} (P : Finset (Fin n)) (C₁ C₂ : MWMRCfg n m S V) : Prop :=
  C₁.mem = C₂.mem ∧ ∀ p ∈ P, C₁.proc p = C₂.proc p

/-- Set-level `P`-indistinguishability `I(D, P)`: every pair of configurations in `D` is
`P`-indistinguishable. -/
def SetIndist {n m : ℕ} {S V : Type} (D : Set (MWMRCfg n m S V)) (P : Finset (Fin n)) : Prop :=
  ∀ C₁ ∈ D, ∀ C₂ ∈ D, ConfigIndist P C₁ C₂

/-- `ConfigIndist` is reflexive. -/
theorem ConfigIndist.refl {n m : ℕ} {S V : Type} (P : Finset (Fin n)) (C : MWMRCfg n m S V) :
    ConfigIndist P C C :=
  ⟨rfl, fun _ _ => rfl⟩

/-- `ConfigIndist` is symmetric. -/
theorem ConfigIndist.symm {n m : ℕ} {S V : Type} {P : Finset (Fin n)}
    {C₁ C₂ : MWMRCfg n m S V} (h : ConfigIndist P C₁ C₂) : ConfigIndist P C₂ C₁ :=
  ⟨h.1.symm, fun p hp => (h.2 p hp).symm⟩

/-- `ConfigIndist` is transitive. -/
theorem ConfigIndist.trans {n m : ℕ} {S V : Type} {P : Finset (Fin n)}
    {C₁ C₂ C₃ : MWMRCfg n m S V}
    (h12 : ConfigIndist P C₁ C₂) (h23 : ConfigIndist P C₂ C₃) : ConfigIndist P C₁ C₃ :=
  ⟨h12.1.trans h23.1, fun p hp => (h12.2 p hp).trans (h23.2 p hp)⟩

/-- `ConfigIndist` is antitone in the observer set `P`. -/
theorem ConfigIndist.mono {n m : ℕ} {S V : Type} {P Q : Finset (Fin n)}
    {C₁ C₂ : MWMRCfg n m S V} (hsub : Q ⊆ P) (h : ConfigIndist P C₁ C₂) :
    ConfigIndist Q C₁ C₂ :=
  ⟨h.1, fun p hp => h.2 p (hsub hp)⟩

/-- `SetIndist` is antitone in the observer set `P` and configuration set `D`. -/
theorem SetIndist.mono {n m : ℕ} {S V : Type} {D₁ D₂ : Set (MWMRCfg n m S V)}
    {P Q : Finset (Fin n)} (hD : D₁ ⊆ D₂) (hP : Q ⊆ P) (h : SetIndist D₂ P) :
    SetIndist D₁ Q :=
  fun C₁ h₁ C₂ h₂ => (h C₁ (hD h₁) C₂ (hD h₂)).mono hP

/-- Whether process `p` is poised to perform a base write on register `r` as its next step in `C`. -/
def PoisedWrite {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (p : Fin n) (r : Fin m)
    (C : MWMRCfg n m S V) : Prop :=
  A.isIdle (C.proc p) = false ∧
    ∃ w cont, A.step (C.proc p) = .memOp r (.write w) cont

/-- At most one register can be covered by a single process `p` in any configuration `C`. -/
theorem poisedWrite_unique_reg {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {p : Fin n} {r₁ r₂ : Fin m} {C : MWMRCfg n m S V}
    (h1 : PoisedWrite A p r₁ C) (h2 : PoisedWrite A p r₂ C) : r₁ = r₂ := by
  rcases h1 with ⟨_, w1, c1, hs1⟩
  rcases h2 with ⟨_, w2, c2, hs2⟩
  rw [hs1] at hs2
  cases hs2
  rfl

/-- `Cover R P C` (`Section 4.2`): every register `r ∈ R` has some process `p ∈ P` poised to
write on `r` in configuration `C`. -/
def Cover {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (R : Finset (Fin m))
    (P : Finset (Fin n)) (C : MWMRCfg n m S V) : Prop :=
  ∀ r ∈ R, ∃ p ∈ P, PoisedWrite A p r C

/-- `Cover` depends only on the local states of `P`, not on shared memory or other processes. -/
theorem Cover.of_proc_eq {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {R : Finset (Fin m)} {P : Finset (Fin n)} {C C' : MWMRCfg n m S V}
    (hcov : Cover A R P C) (hproc : ∀ p ∈ P, C.proc p = C'.proc p) : Cover A R P C' := by
  intro r hr
  obtain ⟨p, hp, hpw⟩ := hcov r hr
  refine ⟨p, hp, ?_⟩
  simpa [PoisedWrite, hproc p hp] using hpw

/-- `Cover` is preserved under replacing `C` by a `P`-indistinguishable configuration `C'`. -/
theorem Cover.of_indist {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {R : Finset (Fin m)} {P : Finset (Fin n)} {C C' : MWMRCfg n m S V}
    (hcov : Cover A R P C) (hind : ConfigIndist P C C') : Cover A R P C' :=
  hcov.of_proc_eq hind.2

/-- Pigeonhole principle for covering: a set of processes `P` cannot cover strictly more registers
than `P.card`. -/
theorem Cover.card_le {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {R : Finset (Fin m)} {P : Finset (Fin n)} {C : MWMRCfg n m S V}
    (hcov : Cover A R P C) : R.card ≤ P.card := by
  classical
  let f : R → P := fun ⟨r, hr⟩ =>
    let p := Classical.choose (hcov r hr)
    ⟨p, (Classical.choose_spec (hcov r hr)).1⟩
  have hinj : Function.Injective f := by
    rintro ⟨r1, hr1⟩ ⟨r2, hr2⟩ heq
    have hp1 := (Classical.choose_spec (hcov r1 hr1)).2
    have hp2 := (Classical.choose_spec (hcov r2 hr2)).2
    have hpeq : Classical.choose (hcov r1 hr1) = Classical.choose (hcov r2 hr2) :=
      congrArg Subtype.val heq
    rw [← hpeq] at hp2
    exact Subtype.ext (poisedWrite_unique_reg hp1 hp2)
  simpa using Fintype.card_le_of_injective f hinj

/-- A schedule `α` is `P`-only if every step in `α` belongs to a process in `P`. -/
def ScheduleOnlyOn {n : ℕ} {Val : Type} (P : Finset (Fin n)) (α : List (SchedStep n Val)) :
    Prop :=
  ∀ act ∈ α, act.proc ∈ P

/-- Sub-schedule projection `α|P` retaining only steps by processes in `P`. -/
def projSched {n : ℕ} {Val : Type} (P : Finset (Fin n)) (α : List (SchedStep n Val)) :
    List (SchedStep n Val) :=
  α.filter (fun act => decide (act.proc ∈ P))

/-- Image `Dα` of a configuration set `D` under schedule `α`. -/
def imageRun {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (D : Set (MWMRCfg n m S V))
    (α : List (SchedStep n Val)) : Set (MWMRCfg n m S V) :=
  {C' | ∃ C ∈ D, runMWMR A C α = C'}

/-- **Observation 1 (`obs1_only_on_indist`):** A `P`-only step preserves `P`-indistinguishability
and validity. -/
theorem stepMWMR_indist {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {P : Finset (Fin n)} {C₁ C₂ : MWMRCfg n m S V} (hind : ConfigIndist P C₁ C₂)
    (act : SchedStep n Val) (hp : act.proc ∈ P) :
    ConfigIndist P (stepMWMR A C₁ act) (stepMWMR A C₂ act) ∧
    stepEnabled A C₁ act = stepEnabled A C₂ act := by
  have hmem : C₁.mem = C₂.mem := hind.1
  have hproc : C₁.proc act.proc = C₂.proc act.proc := hind.2 act.proc hp
  unfold stepMWMR stepEnabled
  rw [hproc]
  cases act.op? with
  | some op =>
      cases A.isIdle (C₂.proc act.proc)
      · exact ⟨hind, rfl⟩
      · refine ⟨⟨hmem, fun q hq => ?_⟩, rfl⟩
        by_cases hqa : q = act.proc
        · subst hqa; simp [Function.update_self]
        · simp [Function.update_of_ne hqa, hind.2 q hq]
  | none =>
      cases A.isIdle (C₂.proc act.proc)
      · cases A.step (C₂.proc act.proc) with
        | memOp reg op cont =>
            refine ⟨⟨?_, fun q hq => ?_⟩, rfl⟩
            · rw [hmem]
            · by_cases hqa : q = act.proc
              · subst hqa; simp [Function.update_self, hmem]
              · simp [Function.update_of_ne hqa, hind.2 q hq]
        | localStep next =>
            refine ⟨⟨hmem, fun q hq => ?_⟩, rfl⟩
            by_cases hqa : q = act.proc
            · subst hqa; simp [Function.update_self]
            · simp [Function.update_of_ne hqa, hind.2 q hq]
        | returnOp resp nextIdle =>
            refine ⟨⟨hmem, fun q hq => ?_⟩, rfl⟩
            by_cases hqa : q = act.proc
            · subst hqa; simp [Function.update_self]
            · simp [Function.update_of_ne hqa, hind.2 q hq]
      · exact ⟨hind, rfl⟩

/-- **Observation 1 (Full Schedule Form):** If `α` is `P`-only and valid from `C ∈ D` with
`I(D, P)`, then `α` is valid from every `C' ∈ D` and preserves `I(Dα, P)`. -/
theorem obs1_only_on_indist {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {D : Set (MWMRCfg n m S V)} {P : Finset (Fin n)} (hD : SetIndist D P)
    {C : MWMRCfg n m S V} (hC : C ∈ D) {α : List (SchedStep n Val)}
    (honly : ScheduleOnlyOn P α) (hval : ValidSchedFrom A C α) :
    (∀ C' ∈ D, ValidSchedFrom A C' α) ∧ SetIndist (imageRun A D α) P := by
  have hpair : ∀ (C₁ C₂ : MWMRCfg n m S V) (β : List (SchedStep n Val)),
      ConfigIndist P C₁ C₂ → ScheduleOnlyOn P β →
      ConfigIndist P (runMWMR A C₁ β) (runMWMR A C₂ β) ∧
      (ValidSchedFrom A C₁ β ↔ ValidSchedFrom A C₂ β) := by
    intro C₁ C₂ β hind hβ
    induction β generalizing C₁ C₂ with
    | nil => simp [runMWMR, ValidSchedFrom, hind]
    | cons act β ih =>
        obtain ⟨hs, he⟩ := stepMWMR_indist A hind act (hβ act (List.mem_cons_self ..))
        have ih' := ih _ _ hs (fun a ha => hβ a (List.mem_cons_of_mem _ ha))
        simp only [runMWMR, ValidSchedFrom, he]
        exact ⟨ih'.1, and_congr_right fun _ => ih'.2⟩
  refine ⟨fun C' hC' => ((hpair C C' α (hD C hC C' hC') honly).2).1 hval, ?_⟩
  rintro X ⟨C₁, h₁, rfl⟩ Y ⟨C₂, h₂, rfl⟩
  exact (hpair C₁ C₂ α (hD C₁ h₁ C₂ h₂) honly).1

-- Stepwise hiddenness tracker: `dirty r = true` means a process outside `P` wrote `r` since the
-- last overwrite of `r` by `P`; any read of a `dirty` register by `P` is forbidden, and at the
-- end all `dirty` bits must be cleared by `P` overwrites.
private def isHiddenAux {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (P : Finset (Fin n)) :
    MWMRCfg n m S V → (Fin m → Bool) → List (SchedStep n Val) → Prop
  | _, dirty, [] => ∀ r : Fin m, dirty r = false
  | C, dirty, act :: α =>
      let C' := stepMWMR A C act
      if act.proc ∈ P then
        match act.op?, A.isIdle (C.proc act.proc) with
        | none, false =>
            match A.step (C.proc act.proc) with
            | .memOp reg .read _ =>
                dirty reg = false ∧ isHiddenAux A P C' dirty α
            | .memOp reg (.write _) _ =>
                isHiddenAux A P C' (Function.update dirty reg false) α
            | _ => isHiddenAux A P C' dirty α
        | _, _ => isHiddenAux A P C' dirty α
      else
        match act.op?, A.isIdle (C.proc act.proc) with
        | none, false =>
            match A.step (C.proc act.proc) with
            | .memOp reg (.write _) _ =>
                isHiddenAux A P C' (Function.update dirty reg true) α
            | _ => isHiddenAux A P C' dirty α
        | _, _ => isHiddenAux A P C' dirty α

/-- Predicate stating that processes outside `P` are hidden in `α` from `C`: every write by
`Π \ P` is overwritten by `P` without any intervening read by `P` on that register. -/
def IsHiddenIn {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (P : Finset (Fin n))
    (C : MWMRCfg n m S V) (α : List (SchedStep n Val)) : Prop :=
  isHiddenAux A P C (fun _ => false) α

private theorem isHiddenAux_indist {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (P : Finset (Fin n)) (C₁ C₂ : MWMRCfg n m S V) (dirty : Fin m → Bool)
    (α : List (SchedStep n Val))
    (hmem : ∀ r, dirty r = false → C₁.mem r = C₂.mem r)
    (hproc : ∀ p ∈ P, C₁.proc p = C₂.proc p)
    (hval₁ : ValidSchedFrom A C₁ α)
    (hhid : isHiddenAux A P C₁ dirty α) :
    ConfigIndist P (runMWMR A C₁ α) (runMWMR A C₂ (projSched P α)) ∧
    ValidSchedFrom A C₂ (projSched P α) := by
  induction α generalizing C₁ C₂ dirty with
  | nil =>
      simp only [isHiddenAux] at hhid
      simp only [projSched, List.filter_nil, runMWMR, ValidSchedFrom]
      refine ⟨⟨funext (fun r => hmem r (hhid r)), hproc⟩, trivial⟩
  | cons act α ih =>
      rcases hval₁ with ⟨hen₁, hval₁'⟩
      by_cases hp : act.proc ∈ P
      · have hp_dec : decide (act.proc ∈ P) = true := decide_eq_true hp
        simp only [projSched, List.filter_cons, hp_dec, ↓reduceIte]
        have hproc_act : C₁.proc act.proc = C₂.proc act.proc := hproc act.proc hp
        have hen₂ : stepEnabled A C₂ act = true := by
          unfold stepEnabled at hen₁ ⊢; rwa [← hproc_act]
        simp only [runMWMR, ValidSchedFrom, hen₂, true_and]
        unfold isHiddenAux at hhid
        simp only [hp, ↓reduceIte] at hhid
        cases hop : act.op? with
        | some op =>
            have hid : A.isIdle (C₁.proc act.proc) = true := by
              unfold stepEnabled at hen₁
              rw [hop] at hen₁
              cases h : A.isIdle (C₁.proc act.proc)
              · rw [h] at hen₁; simp at hen₁
              · rfl
            rw [hop, hid] at hhid
            refine ih (stepMWMR A C₁ act) (stepMWMR A C₂ act) dirty ?_ ?_ hval₁' hhid
            · intro r hr
              unfold stepMWMR; rw [hop, ← hproc_act, hid]; dsimp; exact hmem r hr
            · intro q hq
              unfold stepMWMR; rw [hop, ← hproc_act, hid]; dsimp
              by_cases hqa : q = act.proc
              · subst hqa; simp [Function.update_self]
              · simp [Function.update_of_ne hqa, hproc q hq]
        | none =>
            have hid : A.isIdle (C₁.proc act.proc) = false := by
              unfold stepEnabled at hen₁
              rw [hop] at hen₁
              cases h : A.isIdle (C₁.proc act.proc)
              · rfl
              · rw [h] at hen₁; simp at hen₁
            rw [hop, hid] at hhid
            cases hst : A.step (C₁.proc act.proc) with
            | memOp reg op cont =>
                rw [hst] at hhid
                cases op with
                | read =>
                    rcases hhid with ⟨hclean, hhid'⟩
                    have hmr : C₁.mem reg = C₂.mem reg := hmem reg hclean
                    refine ih _ _ dirty ?_ ?_ hval₁' hhid'
                    · intro r hr
                      unfold stepMWMR
                      simp only [hop, hid, ← hproc_act, hst, baseAtomicStep, applyRW]
                      by_cases hreg : r = reg
                      · subst hreg; simp [Function.update_self, hmr]
                      · simp [Function.update_of_ne hreg, hmem r hr]
                    · intro q hq
                      unfold stepMWMR
                      simp only [hop, hid, ← hproc_act, hst, baseAtomicStep, applyRW]
                      by_cases hqa : q = act.proc
                      · subst hqa; simp [Function.update_self, hmr]
                      · simp [Function.update_of_ne hqa, hproc q hq]
                | write w =>
                    refine ih _ _ (Function.update dirty reg false) ?_ ?_ hval₁' hhid
                    · intro r hr
                      unfold stepMWMR
                      simp only [hop, hid, ← hproc_act, hst, baseAtomicStep, applyRW]
                      by_cases hreg : r = reg
                      · subst hreg; simp [Function.update_self]
                      · simp only [Function.update_of_ne hreg] at hr
                        simp [Function.update_of_ne hreg, hmem r hr]
                    · intro q hq
                      unfold stepMWMR
                      simp only [hop, hid, ← hproc_act, hst, baseAtomicStep, applyRW]
                      by_cases hqa : q = act.proc
                      · subst hqa; simp [Function.update_self]
                      · simp [Function.update_of_ne hqa, hproc q hq]
            | localStep next =>
                rw [hst] at hhid
                refine ih _ _ dirty ?_ ?_ hval₁' hhid
                · intro r hr
                  unfold stepMWMR; simp only [hop, hid, ← hproc_act, hst]; exact hmem r hr
                · intro q hq
                  unfold stepMWMR; simp only [hop, hid, ← hproc_act, hst]
                  by_cases hqa : q = act.proc
                  · subst hqa; simp [Function.update_self]
                  · simp [Function.update_of_ne hqa, hproc q hq]
            | returnOp resp nextIdle =>
                rw [hst] at hhid
                refine ih _ _ dirty ?_ ?_ hval₁' hhid
                · intro r hr
                  unfold stepMWMR; simp only [hop, hid, ← hproc_act, hst]; exact hmem r hr
                · intro q hq
                  unfold stepMWMR; simp only [hop, hid, ← hproc_act, hst]
                  by_cases hqa : q = act.proc
                  · subst hqa; simp [Function.update_self]
                  · simp [Function.update_of_ne hqa, hproc q hq]
      · have hp_dec : decide (act.proc ∈ P) = false := decide_eq_false hp
        simp only [projSched, List.filter_cons, hp_dec]
        unfold isHiddenAux at hhid
        simp only [hp, ↓reduceIte] at hhid
        have hproc_same : ∀ q ∈ P, (stepMWMR A C₁ act).proc q = C₂.proc q := by
          intro q hq
          have hne : q ≠ act.proc := fun h => hp (h ▸ hq)
          rw [stepMWMR_proc_ne A C₁ act hne]
          exact hproc q hq
        cases hop : act.op? with
        | some op =>
            cases hid : A.isIdle (C₁.proc act.proc)
            · rw [hop, hid] at hhid
              exact ih _ C₂ dirty (fun r hr => by
                unfold stepMWMR; simp only [hop, hid]; exact hmem r hr) hproc_same hval₁' hhid
            · rw [hop, hid] at hhid
              exact ih _ C₂ dirty (fun r hr => by
                unfold stepMWMR; simp only [hop, hid]; exact hmem r hr) hproc_same hval₁' hhid
        | none =>
            cases hid : A.isIdle (C₁.proc act.proc)
            · rw [hop, hid] at hhid
              cases hst : A.step (C₁.proc act.proc) with
              | memOp reg op cont =>
                  rw [hst] at hhid
                  cases op with
                  | read =>
                      exact ih _ C₂ dirty (fun r hr => by
                        unfold stepMWMR
                        simp only [hop, hid, hst, baseAtomicStep, applyRW]
                        by_cases hreg : r = reg
                        · subst hreg; simp [Function.update_self, hmem r hr]
                        · simp [Function.update_of_ne hreg, hmem r hr]) hproc_same hval₁' hhid
                  | write w =>
                      refine ih _ C₂ (Function.update dirty reg true) ?_ hproc_same hval₁' hhid
                      intro r hr
                      by_cases hreg : r = reg
                      · subst hreg; simp [Function.update_self] at hr
                      · simp only [Function.update_of_ne hreg] at hr
                        unfold stepMWMR
                        simp only [hop, hid, hst, baseAtomicStep, applyRW]
                        simp [Function.update_of_ne hreg, hmem r hr]
              | localStep next =>
                  rw [hst] at hhid
                  exact ih _ C₂ dirty (fun r hr => by
                    unfold stepMWMR; simp only [hop, hid, hst]; exact hmem r hr)
                    hproc_same hval₁' hhid
              | returnOp resp nextIdle =>
                  rw [hst] at hhid
                  exact ih _ C₂ dirty (fun r hr => by
                    unfold stepMWMR; simp only [hop, hid, hst]; exact hmem r hr)
                    hproc_same hval₁' hhid
            · rw [hop, hid] at hhid
              exact ih _ C₂ dirty (fun r hr => by
                unfold stepMWMR; simp only [hop, hid]; exact hmem r hr) hproc_same hval₁' hhid

/-- **Observation 2 (`obs2_hidden_indist`):** Given `I(D, P)`, `C ∈ D`, and an execution `α` valid
from `C` in which `Π \ P` is hidden, `α|P` is valid from every `C' ∈ D` and
`I((D α|P) ∪ {Cα}, P)` holds. -/
theorem obs2_hidden_indist {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {D : Set (MWMRCfg n m S V)} {P : Finset (Fin n)} (hD : SetIndist D P)
    {C : MWMRCfg n m S V} (hC : C ∈ D) {α : List (SchedStep n Val)}
    (hval : ValidSchedFrom A C α) (hhid : IsHiddenIn A P C α) :
    (∀ C' ∈ D, ValidSchedFrom A C' (projSched P α)) ∧
    SetIndist (imageRun A D (projSched P α) ∪ {runMWMR A C α}) P := by
  have hproj_only : ScheduleOnlyOn P (projSched P α) := by
    intro act hact
    exact of_decide_eq_true (List.mem_filter.1 hact).2
  obtain ⟨hind_C, hval_C⟩ := isHiddenAux_indist A P C C (fun _ => false) α
    (fun _ _ => rfl) (fun _ _ => rfl) hval hhid
  obtain ⟨hval_all, hD_ind⟩ := obs1_only_on_indist A hD hC hproj_only hval_C
  refine ⟨hval_all, ?_⟩
  have hC_img : runMWMR A C (projSched P α) ∈ imageRun A D (projSched P α) := ⟨C, hC, rfl⟩
  intro X hX Y hY
  rcases hX with hX | rfl <;> rcases hY with hY | rfl
  · exact hD_ind X hX Y hY
  · exact (hD_ind X hX _ hC_img).trans hind_C.symm
  · exact hind_C.trans (hD_ind _ hC_img Y hY)
  · exact ConfigIndist.refl P _

/-- `projSched` distributes over schedule concatenation. -/
theorem projSched_append {n : ℕ} {Val : Type} (P : Finset (Fin n))
    (α β : List (SchedStep n Val)) :
    projSched P (α ++ β) = projSched P α ++ projSched P β :=
  List.filter_append _ _

/-- `IsHiddenIn` composes across concatenation when the first segment clears all dirty registers. -/
theorem isHiddenIn_append {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (P : Finset (Fin n)) (C : MWMRCfg n m S V) (α β : List (SchedStep n Val))
    (hα : IsHiddenIn A P C α) (hβ : IsHiddenIn A P (runMWMR A C α) β) :
    IsHiddenIn A P C (α ++ β) := by
  have haux : ∀ (α : List (SchedStep n Val)) (C : MWMRCfg n m S V) (dirty : Fin m → Bool),
      isHiddenAux A P C dirty α →
      isHiddenAux A P (runMWMR A C α) (fun _ => false) β →
      isHiddenAux A P C dirty (α ++ β) := by
    intro α
    induction α with
    | nil =>
        intro C dirty h1 h2
        rw [List.nil_append]
        have hzero : dirty = (fun _ => false) := funext h1
        rw [hzero]
        exact h2
    | cons act α ih =>
        intro C dirty h1 h2
        simp only [List.cons_append]
        unfold isHiddenAux at h1 ⊢
        simp only [runMWMR] at h2
        by_cases hp : act.proc ∈ P
        · simp only [hp, ↓reduceIte] at h1 ⊢
          cases hop : act.op? with
          | some op =>
              cases hid : A.isIdle (C.proc act.proc) <;>
                simp only [hop, hid] at h1 ⊢ <;> exact ih _ _ h1 h2
          | none =>
              cases hid : A.isIdle (C.proc act.proc) <;> simp only [hop, hid] at h1 ⊢
              · cases hst : A.step (C.proc act.proc) with
                | memOp reg op cont =>
                    simp only [hst] at h1
                    cases op with
                    | read => exact ⟨h1.1, ih _ _ h1.2 h2⟩
                    | write _ => exact ih _ _ h1 h2
                | localStep _ => simp only [hst] at h1; exact ih _ _ h1 h2
                | returnOp _ _ => simp only [hst] at h1; exact ih _ _ h1 h2
              · exact ih _ _ h1 h2
        · simp only [hp, ↓reduceIte] at h1 ⊢
          cases hop : act.op? with
          | some op =>
              cases hid : A.isIdle (C.proc act.proc) <;>
                simp only [hop, hid] at h1 ⊢ <;> exact ih _ _ h1 h2
          | none =>
              cases hid : A.isIdle (C.proc act.proc) <;> simp only [hop, hid] at h1 ⊢
              · cases hst : A.step (C.proc act.proc) with
                | memOp reg op cont =>
                    simp only [hst] at h1
                    cases op with
                    | read => exact ih _ _ h1 h2
                    | write _ => exact ih _ _ h1 h2
                | localStep _ => simp only [hst] at h1; exact ih _ _ h1 h2
                | returnOp _ _ => simp only [hst] at h1; exact ih _ _ h1 h2
              · exact ih _ _ h1 h2
  exact haux α C (fun _ => false) hα hβ

/-- Any `P`-only schedule is trivially hidden for `P` (no process outside `P` steps). -/
theorem isHiddenIn_of_onlyOn {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (P : Finset (Fin n)) (C : MWMRCfg n m S V) (α : List (SchedStep n Val))
    (honly : ScheduleOnlyOn P α) : IsHiddenIn A P C α := by
  have haux : ∀ (α : List (SchedStep n Val)) (C : MWMRCfg n m S V) (dirty : Fin m → Bool),
      (∀ r, dirty r = false) → ScheduleOnlyOn P α → isHiddenAux A P C dirty α := by
    intro α
    induction α with
    | nil => exact fun _ _ h _ => h
    | cons act α ih =>
        intro C dirty hclean honly'
        have hp : act.proc ∈ P := honly' act (List.mem_cons_self ..)
        have hα : ScheduleOnlyOn P α := fun a ha => honly' a (List.mem_cons_of_mem _ ha)
        unfold isHiddenAux
        simp only [hp, ↓reduceIte]
        cases act.op? <;> cases A.isIdle (C.proc act.proc)
        · cases A.step (C.proc act.proc)
          · rename_i reg op cont
            cases op with
            | read => exact ⟨hclean reg, ih _ _ hclean hα⟩
            | write _ =>
                exact ih _ _ (fun r => by
                  by_cases hr : r = reg
                  · subst hr; simp [Function.update_self]
                  · simp [Function.update_of_ne hr, hclean r]) hα
          · exact ih _ _ hclean hα
          · exact ih _ _ hclean hα
        · exact ih _ _ hclean hα
        · exact ih _ _ hclean hα
        · exact ih _ _ hclean hα
  exact haux α C (fun _ => false) (fun _ => rfl) honly

/-- Predicate asserting that every base write executed along `β` starting from `C` targets a
register inside `R₀`. -/
def WritesOnlyIn {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (R₀ : Finset (Fin m)) (C : MWMRCfg n m S V) : List (SchedStep n Val) → Prop
  | [] => True
  | act :: α =>
      (match act.op?, A.isIdle (C.proc act.proc) with
       | none, false =>
           match A.step (C.proc act.proc) with
           | .memOp r (.write _) _ => r ∈ R₀
           | _ => True
       | _, _ => True) ∧
      WritesOnlyIn A R₀ (stepMWMR A C act) α

/-- `WritesOnlyIn` distributes over schedule concatenation. -/
theorem writesOnlyIn_append {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (R₀ : Finset (Fin m)) (C : MWMRCfg n m S V) (α β : List (SchedStep n Val)) :
    WritesOnlyIn A R₀ C (α ++ β) ↔
      WritesOnlyIn A R₀ C α ∧ WritesOnlyIn A R₀ (runMWMR A C α) β := by
  induction α generalizing C with
  | nil => simp [WritesOnlyIn, runMWMR]
  | cons act α ih =>
      simp only [List.cons_append, WritesOnlyIn, runMWMR]
      rw [ih (stepMWMR A C act)]
      exact and_assoc.symm

/-- A schedule satisfying `WritesOnlyIn A R₀` leaves every register outside `R₀` untouched. -/
theorem writesOnlyIn_mem_outside {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (R₀ : Finset (Fin m)) (C : MWMRCfg n m S V) (β : List (SchedStep n Val))
    (hwo : WritesOnlyIn A R₀ C β) {r : Fin m} (hr : r ∉ R₀) :
    (runMWMR A C β).mem r = C.mem r := by
  induction β generalizing C with
  | nil => rfl
  | cons act β ih =>
      rcases hwo with ⟨hhead, htail⟩
      have htail_mem := ih (stepMWMR A C act) htail
      rw [runMWMR, htail_mem]
      unfold stepMWMR
      cases hop : act.op? <;> cases hid : A.isIdle (C.proc act.proc)
      · rw [hop, hid] at hhead
        dsimp
        cases hst : A.step (C.proc act.proc) with
        | memOp reg op cont =>
            rw [hst] at hhead
            dsimp
            cases op with
            | read =>
                by_cases hreg : r = reg
                · subst hreg; simp [baseAtomicStep, applyRW, Function.update_self]
                · simp [baseAtomicStep, applyRW, Function.update_of_ne hreg]
            | write w =>
                have hne : r ≠ reg := fun heq => hr (heq ▸ hhead)
                simp [baseAtomicStep, applyRW, Function.update_of_ne hne]
        | localStep _ => rfl
        | returnOp _ _ => rfl
      · rfl
      · rfl
      · rfl

/-- Any `{p}`-only schedule either has a shortest prefix `pref` at whose end `p` is poised to
write outside `R₀` (and `WritesOnlyIn A R₀ C pref`), or satisfies `WritesOnlyIn A R₀ C β`. -/
theorem solo_first_poised_outside_or_writesOnlyIn {n m : ℕ} {Val S V : Type}
    (A : SWMRAlgo m Val S V) (R₀ : Finset (Fin m)) (p : Fin n)
    (C : MWMRCfg n m S V) (β : List (SchedStep n Val))
    (honly : ScheduleOnlyOn {p} β) :
    (∃ pref : List (SchedStep n Val), pref <+: β ∧
      WritesOnlyIn A R₀ C pref ∧
      ∃ r ∉ R₀, PoisedWrite A p r (runMWMR A C pref)) ∨
    WritesOnlyIn A R₀ C β := by
  induction β generalizing C with
  | nil => exact Or.inr trivial
  | cons act β ih =>
      have hp : act.proc = p := by
        simpa using honly act (List.mem_cons_self ..)
      have hβ : ScheduleOnlyOn {p} β := fun a ha => honly a (List.mem_cons_of_mem _ ha)
      by_cases hnow : ∃ r ∉ R₀, PoisedWrite A p r C
      · obtain ⟨r, hr, hpw⟩ := hnow
        exact Or.inl ⟨[], List.nil_prefix, trivial, r, hr, hpw⟩
      · have hhead : match act.op?, A.isIdle (C.proc act.proc) with
            | none, false =>
                match A.step (C.proc act.proc) with
                | .memOp r (.write _) _ => r ∈ R₀
                | _ => True
            | _, _ => True := by
          cases hop : act.op? with
          | some _ => simp
          | none =>
              cases hid : A.isIdle (C.proc act.proc)
              · cases hst : A.step (C.proc act.proc) with
                | memOp r op cont =>
                    cases op with
                    | read => simp
                    | write w =>
                        by_contra hnr
                        apply hnow
                        refine ⟨r, hnr, ?_⟩
                        rw [← hp]
                        exact ⟨hid, w, cont, hst⟩
                | localStep _ => simp
                | returnOp _ _ => simp
              · simp
        rcases ih (stepMWMR A C act) hβ with ⟨pref, hpref, hwo_pref, r, hr, hpw⟩ | hwo
        · exact Or.inl ⟨act :: pref, List.cons_prefix_cons.2 ⟨rfl, hpref⟩,
            ⟨hhead, hwo_pref⟩, r, hr, hpw⟩
        · exact Or.inr ⟨hhead, hwo⟩

/-- Solo completion of an ongoing operation for `p` under `1`-obstruction-freedom. -/
theorem solo_finish_active {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids)
    (h1of : KObstructionFree 1 n m A)
    {α₀ : List (SchedStep n Val)} (hα₀ : ValidSchedFrom A (initMWMRCfg A ids) α₀)
    (p : Fin n) :
    ∃ β : List (SchedStep n Val),
      ScheduleOnlyOn {p} β ∧
      ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α₀) β ∧
      A.isIdle ((runMWMR A (initMWMRCfg A ids) (α₀ ++ β)).proc p) = true ∧
      (∀ act ∈ β, act.op? = none) := by
  let C₀ := runMWMR A (initMWMRCfg A ids) α₀
  by_cases hidle : A.isIdle (C₀.proc p) = true
  · refine ⟨[], fun _ h => (by cases h), trivial, ?_, fun _ h => (by cases h)⟩
    rwa [List.append_nil]
  · have hfin : ∃ k : ℕ, A.isIdle ((runMWMR A C₀ (List.replicate k ⟨p, none⟩)).proc p) = true := by
      by_contra hnever
      push Not at hnever
      let sched : ℕ → SchedStep n Val := fun t =>
        if h : t < α₀.length then α₀[t] else ⟨p, none⟩
      have hprefix : ∀ t ≤ α₀.length, infPrefix sched t = α₀.take t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
            have ht' : t < α₀.length := by omega
            simp only [infPrefix, ih (by omega), sched, ht', ↓reduceDIte]
            rw [List.take_succ_eq_append_getElem ht']
      have hprefix_full : infPrefix sched α₀.length = α₀ := by
        simpa using hprefix α₀.length le_rfl
      have hprefix_after : ∀ k : ℕ,
          infPrefix sched (α₀.length + k) = α₀ ++ List.replicate k ⟨p, none⟩ := by
        intro k
        induction k with
        | zero => simpa using hprefix_full
        | succ k ih =>
            have hge : ¬ (α₀.length + k < α₀.length) := by omega
            rw [show α₀.length + (k + 1) = (α₀.length + k) + 1 from rfl, infPrefix, ih]
            simp only [sched, hge, ↓reduceDIte, List.replicate_succ']
            rw [List.append_assoc]
      have hval_pref : ∀ t ≤ α₀.length,
          ValidSchedFrom A (initMWMRCfg A ids) (α₀.take t) ∧
          (∀ j < t, stepEnabled A (execInf A ids sched j) (sched j) = true) := by
        intro t ht
        induction t with
        | zero => exact ⟨trivial, fun _ hj => by omega⟩
        | succ t ih =>
            have ih' := ih (by omega)
            have ht' : t < α₀.length := by omega
            have hvt := (validSchedFrom_append A (initMWMRCfg A ids) (α₀.take t)
              (α₀.drop t)).1 (by rwa [List.take_append_drop])
            have hdrop : α₀.drop t = α₀[t] :: α₀.drop (t + 1) := List.drop_eq_getElem_cons ht'
            rw [hdrop] at hvt
            have hen : stepEnabled A (execInf A ids sched t) (sched t) = true := by
              rw [execInf_eq_runMWMR, hprefix t (by omega)]
              simp only [sched, ht', ↓reduceDIte]
              exact hvt.2.1
            refine ⟨?_, fun j hj => ?_⟩
            · rw [List.take_succ_eq_append_getElem ht', validSchedFrom_append]
              refine ⟨ih'.1, ?_⟩
              rw [← hprefix t (by omega), ← execInf_eq_runMWMR]
              exact ⟨by simpa [sched, ht'] using hen, trivial⟩
            · by_cases hj' : j = t
              · subst hj'; exact hen
              · exact ih'.2 j (by omega)
      have hval_inf : ValidInfSched A ids sched := by
        intro t
        by_cases ht : t < α₀.length
        · exact (hval_pref α₀.length le_rfl).2 t ht
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
          subst hk
          rw [execInf_eq_runMWMR, hprefix_after k]
          have hge : ¬ (α₀.length + k < α₀.length) := by omega
          simp only [sched, hge, ↓reduceDIte, stepEnabled, runMWMR_append]
          have hfk : A.isIdle ((runMWMR A C₀ (List.replicate k ⟨p, none⟩)).proc p) = false :=
            Bool.eq_false_iff.2 (hnever k)
          rw [hfk]
      have hcorr_p : IsCorrectProc sched p := by
        intro t0
        refine ⟨max t0 α₀.length, le_max_left _ _, ?_⟩
        have hge : ¬ (max t0 α₀.length < α₀.length) := by omega
        simp [sched, hge]
      have hcorr_only : ∀ q, q ∈ ({p} : Finset (Fin n)) ↔ IsCorrectProc sched q := by
        intro q
        simp only [Finset.mem_singleton]
        constructor
        · rintro rfl; exact hcorr_p
        · intro hq
          obtain ⟨t, ht, htp⟩ := hq α₀.length
          have hge : ¬ (t < α₀.length) := by omega
          simp only [sched, hge, ↓reduceDIte] at htp
          exact htp.symm
      have hprog := h1of ids hinj sched hval_inf {p} hcorr_only (by simp) p (by simp)
      obtain ⟨t, ht, hproc, hop, hid_f, resp, nextIdle, hstep⟩ := hprog α₀.length
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
      subst hk
      rw [execInf_eq_runMWMR, hprefix_after k, runMWMR_append] at hstep
      have hni := hnever (k + 1)
      have h1step : runMWMR A C₀ (List.replicate (k + 1) ⟨p, none⟩) =
          stepMWMR A (runMWMR A C₀ (List.replicate k ⟨p, none⟩)) ⟨p, none⟩ := by
        rw [List.replicate_succ', runMWMR_append]; rfl
      rw [h1step] at hni
      have hfk : A.isIdle ((runMWMR A C₀ (List.replicate k ⟨p, none⟩)).proc p) = false :=
        Bool.eq_false_iff.2 (hnever k)
      have hret : (stepMWMR A (runMWMR A C₀ (List.replicate k ⟨p, none⟩)) ⟨p, none⟩).proc p =
          nextIdle := by
        unfold stepMWMR
        dsimp only
        rw [hfk, hstep]
        simp [Function.update_self]
      rw [hret, A.return_is_idle _ resp nextIdle hfk hstep] at hni
      exact hni rfl
    let k := Nat.find hfin
    have hk_spec : A.isIdle ((runMWMR A C₀ (List.replicate k ⟨p, none⟩)).proc p) = true :=
      Nat.find_spec hfin
    have hval_rep : ValidSchedFrom A C₀ (List.replicate k ⟨p, none⟩) := by
      suffices h : ∀ j ≤ k, ValidSchedFrom A C₀ (List.replicate j ⟨p, none⟩) from h k le_rfl
      intro j hj
      induction j with
      | zero => trivial
      | succ j ih =>
          rw [List.replicate_succ', validSchedFrom_append]
          refine ⟨ih (by omega), ?_⟩
          have hnot : A.isIdle ((runMWMR A C₀ (List.replicate j ⟨p, none⟩)).proc p) ≠ true :=
            Nat.find_min hfin (by omega)
          have hf : A.isIdle ((runMWMR A C₀ (List.replicate j ⟨p, none⟩)).proc p) = false :=
            Bool.eq_false_iff.2 hnot
          refine ⟨?_, trivial⟩
          simp [stepEnabled, hf]
    refine ⟨List.replicate k ⟨p, none⟩, fun a ha => ?_, hval_rep, ?_, fun a ha => ?_⟩
    · rw [List.mem_replicate.1 ha |>.2]; simp
    · rwa [runMWMR_append]
    · rw [(List.mem_replicate.1 ha).2]

/-- Solo completion of an arbitrary invoked operation `op : SWMROp Val` from an idle state. -/
theorem solo_complete_op {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids)
    (h1of : KObstructionFree 1 n m A)
    {α₀ : List (SchedStep n Val)} (hα₀ : ValidSchedFrom A (initMWMRCfg A ids) α₀)
    (p : Fin n) (hidle : A.isIdle ((runMWMR A (initMWMRCfg A ids) α₀).proc p) = true)
    (op : SWMROp Val) :
    ∃ k : ℕ,
      let β := ⟨p, some op⟩ :: List.replicate (k + 1) ⟨p, none⟩
      ScheduleOnlyOn {p} β ∧
      ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α₀) β ∧
      (∀ j ≤ k, A.isIdle ((runMWMR A (runMWMR A (initMWMRCfg A ids) α₀)
        (⟨p, some op⟩ :: List.replicate j ⟨p, none⟩)).proc p) = false) ∧
      A.isIdle ((runMWMR A (initMWMRCfg A ids) (α₀ ++ β)).proc p) = true := by
  let C₀ := runMWMR A (initMWMRCfg A ids) α₀
  have hα₁ : ValidSchedFrom A (initMWMRCfg A ids) (α₀ ++ [⟨p, some op⟩]) := by
    rw [validSchedFrom_append]
    exact ⟨hα₀, by simp [stepEnabled, hidle], trivial⟩
  obtain ⟨β', honly', hval', hidle', hnone'⟩ :=
    solo_finish_active A ids hinj h1of hα₁ p
  have hrep : β' = List.replicate β'.length ⟨p, none⟩ := by
    apply List.eq_replicate_iff.2
    refine ⟨rfl, fun a ha => ?_⟩
    have hp : a.proc = p := by simpa using honly' a ha
    have hop := hnone' a ha
    ext <;> simp [hp, hop]
  let finPred : ℕ → Prop := fun m =>
    A.isIdle ((runMWMR A (stepMWMR A C₀ ⟨p, some op⟩) (List.replicate m ⟨p, none⟩)).proc p) = true
  have hex : ∃ m, finPred m := by
    refine ⟨β'.length, ?_⟩
    simpa [finPred, C₀, ← hrep, runMWMR_append, List.append_assoc, runMWMR] using hidle'
  classical
  let m0 := Nat.find hex
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have hz : m0 = 0 := by omega
    have hspec : finPred 0 := hz ▸ Nat.find_spec hex
    have hni : A.isIdle ((stepMWMR A C₀ ⟨p, some op⟩).proc p) = false := by
      dsimp only [C₀] at *
      unfold stepMWMR
      rw [hidle]
      simp [Function.update_self, A.invoke_not_idle _ op hidle]
    dsimp only [finPred] at hspec
    simp only [List.replicate_zero, runMWMR] at hspec
    rw [hspec] at hni; cases hni
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm0_pos
  have hm0_eq : m0 = k + 1 := by omega
  refine ⟨k, fun a ha => ?_, ?_, fun j hj => ?_, ?_⟩
  · rcases List.mem_cons.1 ha with rfl | ha'
    · simp
    · simp [(List.mem_replicate.1 ha').2]
  · refine ⟨by simp [stepEnabled, hidle], ?_⟩
    suffices h : ∀ j ≤ k + 1, ValidSchedFrom A (stepMWMR A C₀ ⟨p, some op⟩)
        (List.replicate j ⟨p, none⟩) from h (k + 1) le_rfl
    intro j hj
    induction j with
    | zero => trivial
    | succ j ih =>
        rw [List.replicate_succ', validSchedFrom_append]
        refine ⟨ih (by omega), ?_, trivial⟩
        have hnot : ¬ finPred j := Nat.find_min hex (by omega)
        have hf : A.isIdle ((runMWMR A (stepMWMR A C₀ ⟨p, some op⟩)
            (List.replicate j ⟨p, none⟩)).proc p) = false := Bool.eq_false_iff.2 hnot
        simp [stepEnabled, hf]
  · have hnot : ¬ finPred j := Nat.find_min hex (by omega)
    exact Bool.eq_false_iff.2 hnot
  · have hspec : finPred (k + 1) := hm0_eq ▸ Nat.find_spec hex
    simpa [finPred, C₀, runMWMR_append, List.append_assoc, runMWMR] using hspec

/-- Exact description of what `runTrace` adds when running `⟨p, some op⟩ :: replicate (k + 1) ⟨p, none⟩`. -/
theorem runTrace_solo_op {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (p : Fin n) (op : SWMROp Val) (k : ℕ)
    (hidle : A.isIdle (st.cfg.proc p) = true)
    (hloop : ∀ j ≤ k, A.isIdle ((runMWMR A (stepMWMR A st.cfg ⟨p, some op⟩)
      (List.replicate j ⟨p, none⟩)).proc p) = false)
    (hlast : A.isIdle ((runMWMR A (stepMWMR A st.cfg ⟨p, some op⟩)
      (List.replicate (k + 1) ⟨p, none⟩)).proc p) = true) :
    ∃ resp nextIdle,
      A.step ((runMWMR A (stepMWMR A st.cfg ⟨p, some op⟩)
        (List.replicate k ⟨p, none⟩)).proc p) = .returnOp resp nextIdle ∧
      (runTrace A st (⟨p, some op⟩ :: List.replicate (k + 1) ⟨p, none⟩)).completed =
        st.completed ++ [⟨p, op, st.stepIdx, some (st.stepIdx + k + 1), some resp⟩] ∧
      (op = .collect → ∃ vals, resp = .collectRes vals) := by
  let st₁ := stepTrace A st ⟨p, some op⟩
  have hst₁_cfg : st₁.cfg = stepMWMR A st.cfg ⟨p, some op⟩ := by
    simp [st₁, stepTrace, hidle]
  have hst₁_step : st₁.stepIdx = st.stepIdx + 1 := by simp [st₁, stepTrace, hidle]
  have hst₁_inf : st₁.inflight = Function.update st.inflight p
      (some ⟨p, op, st.stepIdx, none, none⟩) := by
    simp [st₁, stepTrace, hidle]
  have hst₁_comp : st₁.completed = st.completed := by
    simp [st₁, stepTrace, hidle]
  have hmid : ∀ j ≤ k,
      let st_j := runTrace A st₁ (List.replicate j ⟨p, none⟩)
      st_j.completed = st.completed ∧
      st_j.stepIdx = st.stepIdx + 1 + j ∧
      st_j.inflight = st₁.inflight ∧
      A.opKind (st_j.cfg.proc p) = A.opKind (st₁.cfg.proc p) := by
    intro j hj
    induction j with
    | zero => exact ⟨hst₁_comp, hst₁_step, rfl, rfl⟩
    | succ j ih =>
        obtain ⟨hc, hs, hi, hk_eq⟩ := ih (by omega)
        rw [List.replicate_succ', runTrace_append]
        set st_j := runTrace A st₁ (List.replicate j ⟨p, none⟩)
        have hcfg_j : st_j.cfg = runMWMR A st₁.cfg (List.replicate j ⟨p, none⟩) :=
          runTrace_cfg A st₁ _
        have hni_j : A.isIdle (st_j.cfg.proc p) = false := by
          rw [hcfg_j, hst₁_cfg]; exact hloop j (by omega)
        have hni_next : A.isIdle ((stepMWMR A st_j.cfg ⟨p, none⟩).proc p) = false := by
          have := hloop (j + 1) hj
          rwa [List.replicate_succ', runMWMR_append, ← hst₁_cfg, ← hcfg_j] at this
        have hsome_j : (A.opKind (st_j.cfg.proc p)).isSome := by
          simp only [SWMRAlgo.isIdle, Option.isNone_eq_false_iff] at hni_j; exact hni_j
        have hnot_ret : ∀ resp nextIdle, A.step (st_j.cfg.proc p) ≠ .returnOp resp nextIdle := by
          intro resp nextIdle hret
          have hri := (A.return_kind _ resp nextIdle hsome_j hret).1
          unfold stepMWMR at hni_next
          dsimp only at hni_next
          rw [hni_j] at hni_next
          dsimp only at hni_next
          rw [hret] at hni_next
          dsimp only at hni_next
          simp only [Function.update_self, SWMRAlgo.isIdle, hri, Option.isNone_none] at hni_next
          cases hni_next
        simp only [runTrace, stepTrace, hni_j]
        cases hstj : A.step (st_j.cfg.proc p) with
        | memOp reg bop cont =>
            refine ⟨hc, by omega, hi, ?_⟩
            simp only [stepMWMR, hni_j, hstj, Function.update_self]
            rw [A.memOp_kind _ reg bop cont _ hsome_j hstj, hk_eq]
        | localStep next =>
            refine ⟨hc, by omega, hi, ?_⟩
            simp only [stepMWMR, hni_j, hstj, Function.update_self]
            rw [A.localStep_kind _ next hsome_j hstj, hk_eq]
        | returnOp resp nextIdle => exact False.elim (hnot_ret resp nextIdle hstj)
  obtain ⟨hc_k, hs_k, hi_k, hk_k⟩ := hmid k le_rfl
  have hsched_eq : ((⟨p, some op⟩ : SchedStep n Val) :: List.replicate (k + 1) ⟨p, none⟩) =
      [⟨p, some op⟩] ++ List.replicate k ⟨p, none⟩ ++ [⟨p, none⟩] := by
    simp [List.replicate_succ']
  rw [hsched_eq, runTrace_append, runTrace_append]
  set st_k := runTrace A st₁ (List.replicate k ⟨p, none⟩)
  have hcfg_k : st_k.cfg = runMWMR A st₁.cfg (List.replicate k ⟨p, none⟩) :=
    runTrace_cfg A st₁ _
  have hni_k : A.isIdle (st_k.cfg.proc p) = false := by
    rw [hcfg_k, hst₁_cfg]; exact hloop k le_rfl
  have hid_last : A.isIdle ((stepMWMR A st_k.cfg ⟨p, none⟩).proc p) = true := by
    rwa [List.replicate_succ', runMWMR_append, ← hst₁_cfg, ← hcfg_k] at hlast
  have hsome_k : (A.opKind (st_k.cfg.proc p)).isSome := by
    simp only [SWMRAlgo.isIdle, Option.isNone_eq_false_iff] at hni_k; exact hni_k
  cases hstk : A.step (st_k.cfg.proc p) with
  | memOp reg bop cont =>
      exfalso
      have hk_same := A.memOp_kind _ reg bop cont
        (baseAtomicStep (st_k.cfg.mem reg) bop).2 hsome_k hstk
      unfold stepMWMR at hid_last
      dsimp only at hid_last
      rw [hni_k] at hid_last
      dsimp only at hid_last
      rw [hstk] at hid_last
      dsimp only at hid_last
      simp only [Function.update_self, SWMRAlgo.isIdle, hk_same] at hid_last
      rw [← SWMRAlgo.isIdle, hni_k] at hid_last; cases hid_last
  | localStep next =>
      exfalso
      have hk_same := A.localStep_kind _ next hsome_k hstk
      unfold stepMWMR at hid_last
      dsimp only at hid_last
      rw [hni_k] at hid_last
      dsimp only at hid_last
      rw [hstk] at hid_last
      dsimp only at hid_last
      simp only [Function.update_self, SWMRAlgo.isIdle, hk_same] at hid_last
      rw [← SWMRAlgo.isIdle, hni_k] at hid_last; cases hid_last
  | returnOp resp nextIdle =>
      refine ⟨resp, nextIdle, by rw [← hst₁_cfg, ← hcfg_k]; exact hstk, ?_, fun hop => ?_⟩
      · have hrun_single (s : TraceState n m Val S V) (a : SchedStep n Val) :
            runTrace A s [a] = stepTrace A s a := rfl
        rw [hrun_single]
        change (stepTrace A st_k ⟨p, none⟩).completed = _
        unfold stepTrace
        dsimp only
        rw [hni_k]
        dsimp only
        rw [hstk]
        dsimp only
        rw [hi_k, hst₁_inf, Function.update_self, hc_k, hs_k]
        simp [show st.stepIdx + 1 + k = st.stepIdx + k + 1 from by omega]
      · subst hop
        have hnone : A.opKind (st.cfg.proc p) = none := Option.isNone_iff_eq_none.1 hidle
        have hk1 : A.opKind (st₁.cfg.proc p) = some false := by
          rw [hst₁_cfg]
          unfold stepMWMR
          rw [hidle]
          simp [Function.update_self, A.invoke_kind _ .collect hnone]
        exact (A.return_kind _ resp nextIdle hsome_k hstk).2.2 (hk_k.trans hk1)

-- Subset of `Q` poised to write inside `R₀`.
open Classical in
private noncomputable def coverProcs {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (R₀ : Finset (Fin m)) (Q : Finset (Fin n)) (C : MWMRCfg n m S V) : Finset (Fin n) :=
  Q.filter (fun q => ∃ r ∈ R₀, PoisedWrite A q r C)

-- Pending writes covering `R₀` by `Q`.
private noncomputable def coverBlockSteps {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (R₀ : Finset (Fin m)) (Q : Finset (Fin n)) (C : MWMRCfg n m S V) :
    List (SchedStep n Val) :=
  (coverProcs A R₀ Q C).toList.map (fun q => ⟨q, none⟩)

open Classical in
private theorem coverBlockSteps_props {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    {R₀ : Finset (Fin m)} {Q : Finset (Fin n)} {C : MWMRCfg n m S V}
    (hcov : Cover A R₀ Q C) :
    ScheduleOnlyOn Q (coverBlockSteps A R₀ Q C) ∧
    ValidSchedFrom A C (coverBlockSteps A R₀ Q C) ∧
    WritesOnlyIn A R₀ C (coverBlockSteps A R₀ Q C) ∧
    (∀ C', (∀ q ∈ Q, C.proc q = C'.proc q) →
      ValidSchedFrom A C' (coverBlockSteps A R₀ Q C) ∧
      WritesOnlyIn A R₀ C' (coverBlockSteps A R₀ Q C) ∧
      (∀ r ∈ R₀, (runMWMR A C (coverBlockSteps A R₀ Q C)).mem r =
        (runMWMR A C' (coverBlockSteps A R₀ Q C)).mem r) ∧
      (∀ r ∉ R₀, (runMWMR A C (coverBlockSteps A R₀ Q C)).mem r = C.mem r ∧
        (runMWMR A C' (coverBlockSteps A R₀ Q C)).mem r = C'.mem r) ∧
      (∀ q ∈ Q, (runMWMR A C (coverBlockSteps A R₀ Q C)).proc q =
        (runMWMR A C' (coverBlockSteps A R₀ Q C)).proc q)) := by
  let qs : Finset (Fin n) := coverProcs A R₀ Q C
  have hcov_eq : coverBlockSteps A R₀ Q C = qs.toList.map (fun q => ⟨q, none⟩) := rfl
  have hnodup : qs.toList.Nodup := Finset.nodup_toList qs
  have hsub : ∀ q ∈ qs.toList, q ∈ Q ∧ ∃ r ∈ R₀, PoisedWrite A q r C := by
    intro q hq
    have hf : q ∈ Q.filter (fun q => ∃ r ∈ R₀, PoisedWrite A q r C) := (Finset.mem_toList).1 hq
    exact Finset.mem_filter.1 hf
  have honly : ScheduleOnlyOn Q (coverBlockSteps A R₀ Q C) := by
    intro act hact
    simp only [hcov_eq, List.mem_map] at hact
    rcases hact with ⟨q, hq, rfl⟩
    exact (hsub q hq).1
  have hrun_inv : ∀ (l : List (Fin n)) (hl_nd : l.Nodup)
      (hl_sub : ∀ q ∈ l, q ∈ Q ∧ ∃ r ∈ R₀, PoisedWrite A q r C)
      (D₁ D₂ : MWMRCfg n m S V)
      (hDq : ∀ q ∈ Q, D₁.proc q = D₂.proc q)
      (hDl : ∀ q ∈ l, D₁.proc q = C.proc q),
      ValidSchedFrom A D₁ (l.map (fun q => ⟨q, none⟩)) ∧
      ValidSchedFrom A D₂ (l.map (fun q => ⟨q, none⟩)) ∧
      WritesOnlyIn A R₀ D₁ (l.map (fun q => ⟨q, none⟩)) ∧
      WritesOnlyIn A R₀ D₂ (l.map (fun q => ⟨q, none⟩)) ∧
      (∀ q ∈ Q, (runMWMR A D₁ (l.map (fun q => ⟨q, none⟩))).proc q =
        (runMWMR A D₂ (l.map (fun q => ⟨q, none⟩))).proc q) ∧
      (∀ r, (∃ q ∈ l, PoisedWrite A q r C) →
        (runMWMR A D₁ (l.map (fun q => ⟨q, none⟩))).mem r =
        (runMWMR A D₂ (l.map (fun q => ⟨q, none⟩))).mem r) ∧
      (∀ r, (∀ q ∈ l, ¬ PoisedWrite A q r C) →
        (runMWMR A D₁ (l.map (fun q => ⟨q, none⟩))).mem r = D₁.mem r ∧
        (runMWMR A D₂ (l.map (fun q => ⟨q, none⟩))).mem r = D₂.mem r) := by
    intro l hl_nd hl_sub D₁ D₂ hDq hDl
    induction l generalizing D₁ D₂ with
    | nil =>
        refine ⟨trivial, trivial, trivial, trivial, hDq,
          fun _ h => (by rcases h with ⟨_, hm, _⟩; cases hm), fun _ _ => ⟨rfl, rfl⟩⟩
    | cons q₀ l ih =>
        obtain ⟨hq₀_nd, hl_nd'⟩ := List.nodup_cons.1 hl_nd
        have hq₀ := hl_sub q₀ (List.mem_cons_self ..)
        obtain ⟨r₀, hr₀, hid₀, w₀, cont₀, hst₀⟩ := hq₀.2
        have hq₀_eq₁ : D₁.proc q₀ = C.proc q₀ := hDl q₀ (List.mem_cons_self ..)
        have hq₀_eq₂ : D₂.proc q₀ = C.proc q₀ := (hDq q₀ hq₀.1).symm.trans hq₀_eq₁
        have hen₁ : stepEnabled A D₁ ⟨q₀, none⟩ = true := by
          simp [stepEnabled, hq₀_eq₁, hid₀]
        have hen₂ : stepEnabled A D₂ ⟨q₀, none⟩ = true := by
          simp [stepEnabled, hq₀_eq₂, hid₀]
        have hD'_proc : ∀ q ∈ Q, (stepMWMR A D₁ ⟨q₀, none⟩).proc q =
            (stepMWMR A D₂ ⟨q₀, none⟩).proc q := by
          intro q hq
          by_cases hqq : q = q₀
          · subst hqq
            unfold stepMWMR
            simp only [hq₀_eq₁, hq₀_eq₂, hid₀, hst₀, baseAtomicStep, applyRW,
              Function.update_self]
          · rw [stepMWMR_proc_ne A D₁ ⟨q₀, none⟩ hqq,
              stepMWMR_proc_ne A D₂ ⟨q₀, none⟩ hqq]
            exact hDq q hq
        have hD'_l : ∀ q ∈ l, (stepMWMR A D₁ ⟨q₀, none⟩).proc q = C.proc q := by
          intro q hq
          have hne : q ≠ q₀ := fun h => hq₀_nd (h ▸ hq)
          rw [stepMWMR_proc_ne A D₁ ⟨q₀, none⟩ hne]
          exact hDl q (List.mem_cons_of_mem _ hq)
        obtain ⟨hv1, hv2, hwo1, hwo2, hfp, hwm, hnm⟩ := ih hl_nd'
          (fun q hq => hl_sub q (List.mem_cons_of_mem _ hq))
          (stepMWMR A D₁ ⟨q₀, none⟩) (stepMWMR A D₂ ⟨q₀, none⟩) hD'_proc hD'_l
        refine ⟨⟨hen₁, hv1⟩, ⟨hen₂, hv2⟩, ?_, ?_, hfp, ?_, ?_⟩
        · exact ⟨by simp [hq₀_eq₁, hid₀, hst₀, hr₀], hwo1⟩
        · exact ⟨by simp [hq₀_eq₂, hid₀, hst₀, hr₀], hwo2⟩
        · intro r ⟨q, hqm, hpw⟩
          rcases List.mem_cons.1 hqm with rfl | hql
          · have hr_eq : r = r₀ := poisedWrite_unique_reg hpw ⟨hid₀, w₀, cont₀, hst₀⟩
            subst hr_eq
            by_cases hex : ∃ q' ∈ l, PoisedWrite A q' r C
            · exact hwm r hex
            · have hno : ∀ q' ∈ l, ¬ PoisedWrite A q' r C := by
                intro q' hq' hpq'; exact hex ⟨q', hq', hpq'⟩
              obtain ⟨hm1, hm2⟩ := hnm r hno
              simp only [List.map_cons, runMWMR]
              rw [hm1, hm2]
              unfold stepMWMR
              simp [hq₀_eq₁, hq₀_eq₂, hid₀, hst₀, baseAtomicStep, applyRW, Function.update_self]
          · exact hwm r ⟨q, hql, hpw⟩
        · intro r hno
          have hq₀_no : ¬ PoisedWrite A q₀ r C := hno q₀ (List.mem_cons_self ..)
          have hl_no : ∀ q' ∈ l, ¬ PoisedWrite A q' r C :=
            fun q' hq' => hno q' (List.mem_cons_of_mem _ hq')
          have hne_r : r ≠ r₀ := fun heq => hq₀_no (heq ▸ ⟨hid₀, w₀, cont₀, hst₀⟩)
          obtain ⟨hm1, hm2⟩ := hnm r hl_no
          simp only [List.map_cons, runMWMR]
          rw [hm1, hm2]
          unfold stepMWMR
          simp [hq₀_eq₁, hq₀_eq₂, hid₀, hst₀, baseAtomicStep, applyRW,
            Function.update_of_ne hne_r]
  rw [hcov_eq]
  obtain ⟨hvC, _, hwoC, _, _, _, _⟩ :=
    hrun_inv qs.toList hnodup hsub C C (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨honly, hvC, hwoC, fun C' hproc => ?_⟩
  obtain ⟨_, hvC', _, hwoC', hfp, hwm, hnm⟩ :=
    hrun_inv qs.toList hnodup hsub C C' hproc (fun _ _ => rfl)
  refine ⟨hvC', hwoC', fun r hr => ?_, fun r hr => ?_, hfp⟩
  · obtain ⟨p, hp, hpw⟩ := hcov r hr
    refine hwm r ⟨p, ?_, hpw⟩
    have hf : p ∈ Q.filter (fun q => ∃ r ∈ R₀, PoisedWrite A q r C) :=
      Finset.mem_filter.2 ⟨hp, r, hr, hpw⟩
    exact (Finset.mem_toList).2 hf
  · apply hnm r
    intro q hq hpw
    rcases (hsub q hq).2 with ⟨r0, hr0, hpw0⟩
    have heq := poisedWrite_unique_reg hpw hpw0
    exact hr (heq ▸ hr0)

/-- Maximum value written by any `.write v` action in a schedule over `Val = ℕ`. -/
def maxWriteVal {n : ℕ} (α : List (SchedStep n ℕ)) : ℕ :=
  α.foldl (fun acc act => match act.op? with | some (.write v) => max acc v | _ => acc) 0

/-- Any `.write v` step in `α` has `v ≤ maxWriteVal α`. -/
theorem write_val_le_maxWriteVal {n : ℕ} (α : List (SchedStep n ℕ))
    {act : SchedStep n ℕ} (hact : act ∈ α) {v : ℕ} (hv : act.op? = some (.write v)) :
    v ≤ maxWriteVal α := by
  unfold maxWriteVal
  suffices h : ∀ (acc : ℕ) (l : List (SchedStep n ℕ)),
      (act ∈ l → v ≤ l.foldl (fun a x => match x.op? with | some (.write w) => max a w | _ => a) acc) ∧
      acc ≤ l.foldl (fun a x => match x.op? with | some (.write w) => max a w | _ => a) acc from
    (h 0 α).1 hact
  intro acc l
  induction l generalizing acc with
  | nil => exact ⟨fun h => (by cases h), le_rfl⟩
  | cons x l ih =>
      simp only [List.foldl_cons]
      have hx_le : acc ≤ match x.op? with | some (.write w) => max acc w | _ => acc := by
        cases x.op? with
        | none => exact le_rfl
        | some op => cases op <;> simp
      refine ⟨fun hm => ?_, le_trans hx_le (ih _).2⟩
      rcases List.mem_cons.1 hm with rfl | hm'
      · rw [hv]
        exact le_trans (le_max_right acc v) (ih _).2
      · exact (ih _).1 hm'

/-- Every `.write v` record in `extractOps A ids α` comes from some step in `α` invoking `.write v`. -/
theorem extractOps_write_mem_sched {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) (α : List (SchedStep n Val)) {r : HighOpRecord n Val}
    (hr : r ∈ extractOps A ids α) {v : Val} (hwr : r.op = .write v) :
    ∃ act ∈ α, act.op? = some (.write v) := by
  unfold extractOps at hr
  suffices h : ∀ (st : TraceState n m Val S V) (β : List (SchedStep n Val)),
      (∀ rc ∈ st.completed, rc.op = .write v → ∃ a ∈ α, a.op? = some (.write v)) →
      (∀ p rc, st.inflight p = some rc → rc.op = .write v → ∃ a ∈ α, a.op? = some (.write v)) →
      (∀ a ∈ β, a ∈ α) →
      ∀ rc ∈ (runTrace A st β).completed ++ (List.ofFn (runTrace A st β).inflight).filterMap id,
        rc.op = .write v → ∃ a ∈ α, a.op? = some (.write v) from
    h (initTraceState A ids) α (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ ha => ha) r hr hwr
  intro st β hc hi hsub rc hrc hrc_w
  induction β generalizing st with
  | nil =>
      rcases List.mem_append.1 hrc with h1 | h2
      · exact hc rc h1 hrc_w
      · rw [List.mem_filterMap] at h2
        rcases h2 with ⟨x, hx, hsome⟩
        rw [List.mem_ofFn] at hx
        rcases hx with ⟨p, hp⟩
        dsimp only [id] at hsome
        rw [← hp] at hsome
        exact hi p rc hsome hrc_w
  | cons act β ih =>
      have hact : act ∈ α := hsub act (List.mem_cons_self ..)
      have hβ : ∀ a ∈ β, a ∈ α := fun a ha => hsub a (List.mem_cons_of_mem _ ha)
      refine ih (stepTrace A st act) ?_ ?_ hβ hrc
      · intro r0 hr0 h0
        cases hop : act.op? <;> cases hid : A.isIdle (st.cfg.proc act.proc)
        · cases hst : A.step (st.cfg.proc act.proc) with
          | memOp _ _ _ =>
              have hceq : (stepTrace A st act).completed = st.completed := by
                simp [stepTrace, hop, hid, hst]
              rw [hceq] at hr0; exact hc r0 hr0 h0
          | localStep _ =>
              have hceq : (stepTrace A st act).completed = st.completed := by
                simp [stepTrace, hop, hid, hst]
              rw [hceq] at hr0; exact hc r0 hr0 h0
          | returnOp resp _ =>
              have hceq : (stepTrace A st act).completed =
                  match st.inflight act.proc with
                  | some rec =>
                      st.completed ++ [⟨rec.proc, rec.op, rec.startStep, some st.stepIdx, some resp⟩]
                  | none => st.completed := by
                simp [stepTrace, hop, hid, hst]
              rw [hceq] at hr0
              cases hcur : st.inflight act.proc with
              | none => rw [hcur] at hr0; exact hc r0 hr0 h0
              | some rec0 =>
                  rw [hcur] at hr0
                  rcases List.mem_append.1 hr0 with h1 | h2
                  · exact hc r0 h1 h0
                  · simp only [List.mem_singleton] at h2
                    subst h2
                    exact hi act.proc rec0 hcur h0
        · have hceq : (stepTrace A st act).completed = st.completed := by simp [stepTrace, hop, hid]
          rw [hceq] at hr0; exact hc r0 hr0 h0
        · have hceq : (stepTrace A st act).completed = st.completed := by simp [stepTrace, hop, hid]
          rw [hceq] at hr0; exact hc r0 hr0 h0
        · have hceq : (stepTrace A st act).completed = st.completed := by simp [stepTrace, hop, hid]
          rw [hceq] at hr0; exact hc r0 hr0 h0
      · intro p r0 hr0 h0
        cases hop : act.op? with
        | none =>
            cases hid : A.isIdle (st.cfg.proc act.proc)
            · cases hst : A.step (st.cfg.proc act.proc) with
              | memOp _ _ _ =>
                  have hieq : (stepTrace A st act).inflight = st.inflight := by
                    simp [stepTrace, hop, hid, hst]
                  rw [hieq] at hr0; exact hi p r0 hr0 h0
              | localStep _ =>
                  have hieq : (stepTrace A st act).inflight = st.inflight := by
                    simp [stepTrace, hop, hid, hst]
                  rw [hieq] at hr0; exact hi p r0 hr0 h0
              | returnOp _ _ =>
                  have hieq : (stepTrace A st act).inflight = Function.update st.inflight act.proc none := by
                    simp [stepTrace, hop, hid, hst]
                  rw [hieq] at hr0
                  by_cases hpa : p = act.proc
                  · subst hpa; simp [Function.update_self] at hr0
                  · rw [Function.update_of_ne hpa] at hr0; exact hi p r0 hr0 h0
            · have hieq : (stepTrace A st act).inflight = st.inflight := by
                simp [stepTrace, hop, hid]
              rw [hieq] at hr0; exact hi p r0 hr0 h0
        | some op =>
            cases hid : A.isIdle (st.cfg.proc act.proc)
            · have hieq : (stepTrace A st act).inflight = st.inflight := by
                simp [stepTrace, hop, hid]
              rw [hieq] at hr0; exact hi p r0 hr0 h0
            · have hieq : (stepTrace A st act).inflight =
                  Function.update st.inflight act.proc (some ⟨act.proc, op, st.stepIdx, none, none⟩) := by
                simp [stepTrace, hop, hid]
              rw [hieq] at hr0
              by_cases hpa : p = act.proc
              · subst hpa
                simp only [Function.update_self, Option.some.injEq] at hr0
                subst hr0
                exact ⟨act, hact, by dsimp only at h0; rw [hop, h0]⟩
              · rw [Function.update_of_ne hpa] at hr0; exact hi p r0 hr0 h0

/-- **Solo-Write Covering Lemma (Fixed-`n` Form):** Over `Val = ℕ`, if `n ≥ 2`, `A` satisfies
`HasReadingMapFor n A` and `KObstructionFree 1 n m A`, and in a valid configuration `C` reachable via
`α₀`, a strict subset `R₀ ⊂ R` of registers is covered by `Q ⊆ Π \ {p}`, then running `p` solo
from `C` reaches a prefix `β` where `p` is poised to write outside `R₀`, and every write executed
along `β` stays inside `R₀`. -/
theorem solo_until_first_cover_outside_for {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids)
    (hsafe : HasReadingMapFor n A) (h1of : KObstructionFree 1 n m A)
    (hn2 : 2 ≤ n) (p : Fin n) {α₀ : List (SchedStep n ℕ)}
    (hα₀ : ValidSchedFrom A (initMWMRCfg A ids) α₀)
    {R₀ : Finset (Fin m)} {Q : Finset (Fin n)} (hpQ : p ∉ Q)
    (hcov : Cover A R₀ Q (runMWMR A (initMWMRCfg A ids) α₀)) :
    ∃ β : List (SchedStep n ℕ),
      ScheduleOnlyOn {p} β ∧
      ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α₀) β ∧
      WritesOnlyIn A R₀ (runMWMR A (initMWMRCfg A ids) α₀) β ∧
      ∃ r' ∉ R₀, PoisedWrite A p r' (runMWMR A (initMWMRCfg A ids) (α₀ ++ β)) := by
  let C₀ := runMWMR A (initMWMRCfg A ids) α₀
  obtain ⟨β_fin, honly_fin, hval_fin, hidle_fin, _⟩ :=
    solo_finish_active A ids hinj h1of hα₀ p
  rcases solo_first_poised_outside_or_writesOnlyIn A R₀ p C₀ β_fin honly_fin with
    ⟨pref, hpref, hwo_pref, r', hr', hpw⟩ | hwo_fin
  · obtain ⟨suf, rfl⟩ := hpref
    have honly_p : ScheduleOnlyOn {p} pref := fun a ha => honly_fin a (List.mem_append_left _ ha)
    have hval_p : ValidSchedFrom A C₀ pref :=
      ((validSchedFrom_append A C₀ pref suf).1 hval_fin).1
    exact ⟨pref, honly_p, hval_p, hwo_pref, r', hr', by simpa [runMWMR_append] using hpw⟩
  · let α₁ := α₀ ++ β_fin
    have hα₁ : ValidSchedFrom A (initMWMRCfg A ids) α₁ :=
      (validSchedFrom_append A (initMWMRCfg A ids) α₀ β_fin).2 ⟨hα₀, hval_fin⟩
    let C_idle := runMWMR A (initMWMRCfg A ids) α₁
    have hidle_p : A.isIdle (C_idle.proc p) = true := by
      simpa [C_idle, α₁] using hidle_fin
    have hproc_Q : ∀ q ∈ Q, C₀.proc q = C_idle.proc q := by
      intro q hq
      have hnot : ∀ act ∈ β_fin, act.proc ≠ q := by
        intro act hact heq
        have hp_act : act.proc = p := by simpa using honly_fin act hact
        exact hpQ (hp_act ▸ heq ▸ hq)
      symm
      simpa [C_idle, α₁, C₀, runMWMR_append] using runMWMR_proc_not_mem A C₀ hnot
    have hcov_idle : Cover A R₀ Q C_idle := hcov.of_proc_eq hproc_Q
    let v_fresh : ℕ := maxWriteVal α₁ + 1
    obtain ⟨kw, honly_w, hval_w, hloop_w, hidle_w⟩ :=
      solo_complete_op A ids hinj h1of hα₁ p hidle_p (.write v_fresh)
    let β_w : List (SchedStep n ℕ) :=
      ⟨p, some (.write v_fresh)⟩ :: List.replicate (kw + 1) ⟨p, none⟩
    rcases solo_first_poised_outside_or_writesOnlyIn A R₀ p C_idle β_w honly_w with
      ⟨pref, hpref, hwo_pref, r', hr', hpw⟩ | hwo_w
    · obtain ⟨suf, heq⟩ := hpref
      have honly_full : ScheduleOnlyOn {p} (β_fin ++ pref) := by
        intro act hact
        rcases List.mem_append.1 hact with h1 | h2
        · exact honly_fin act h1
        · change ScheduleOnlyOn {p} β_w at honly_w
          rw [← heq] at honly_w
          exact honly_w act (List.mem_append_left _ h2)
      have hval_pref : ValidSchedFrom A C_idle pref := by
        change ValidSchedFrom A C_idle β_w at hval_w
        rw [← heq] at hval_w
        exact ((validSchedFrom_append A C_idle pref suf).1 hval_w).1
      have hval_full : ValidSchedFrom A C₀ (β_fin ++ pref) :=
        (validSchedFrom_append A C₀ β_fin pref).2 ⟨hval_fin, by simpa [C_idle, α₁, runMWMR_append] using hval_pref⟩
      have hwo_full : WritesOnlyIn A R₀ C₀ (β_fin ++ pref) :=
        (writesOnlyIn_append A R₀ C₀ β_fin pref).2 ⟨hwo_fin, by simpa [C_idle, α₁, runMWMR_append] using hwo_pref⟩
      refine ⟨β_fin ++ pref, honly_full, hval_full, hwo_full, r', hr', ?_⟩
      simpa [C_idle, α₁, runMWMR_append, List.append_assoc] using hpw
    · exfalso
      let γ_blk := coverBlockSteps A R₀ Q C_idle
      obtain ⟨honly_blk, hval_blk, hwo_blk, hblk_props⟩ := coverBlockSteps_props A hcov_idle
      let C_w := runMWMR A C_idle β_w
      have hproc_Qw : ∀ q ∈ Q, C_idle.proc q = C_w.proc q := by
        intro q hq
        have hnot : ∀ act ∈ β_w, act.proc ≠ q := by
          intro act hact heq
          have hp_act : act.proc = p := by simpa using honly_w act hact
          exact hpQ (hp_act ▸ heq ▸ hq)
        symm
        exact runMWMR_proc_not_mem A C_idle hnot
      obtain ⟨hval_blk_w, hwo_blk_w, hmem_in, hmem_out, hproc_blk_Q⟩ := hblk_props C_w hproc_Qw
      let C_1 := runMWMR A C_w γ_blk
      let C_2 := runMWMR A C_idle γ_blk
      have hmem_12 : C_1.mem = C_2.mem := by
        ext r
        by_cases hr : r ∈ R₀
        · exact (hmem_in r hr).symm
        · obtain ⟨h2_out, h1_out⟩ := hmem_out r hr
          have hw_out : C_w.mem r = C_idle.mem r := writesOnlyIn_mem_outside A R₀ C_idle β_w hwo_w hr
          exact h1_out.trans (hw_out.trans h2_out.symm)
      have hproc_12 : ∀ q : Fin n, q ≠ p → C_1.proc q = C_2.proc q := by
        intro q hqp
        by_cases hqQ : q ∈ Q
        · exact (hproc_blk_Q q hqQ).symm
        · have hnot_blk : ∀ act ∈ γ_blk, act.proc ≠ q := fun act hact heq =>
            hqQ (heq ▸ honly_blk act hact)
          have hnot_w : ∀ act ∈ β_w, act.proc ≠ q := fun act hact heq =>
            hqp (heq ▸ by simpa using honly_w act hact)
          rw [show C_1.proc q = C_w.proc q from runMWMR_proc_not_mem A C_w hnot_blk]
          rw [show C_2.proc q = C_idle.proc q from runMWMR_proc_not_mem A C_idle hnot_blk]
          exact runMWMR_proc_not_mem A C_idle hnot_w
      let q : Fin n := if h : p.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hqp : q ≠ p := by
        intro heq
        by_cases h0 : p.1 = 0
        · simp only [q, h0, ↓reduceDIte] at heq
          have : (1 : ℕ) = 0 := by simpa using congrArg Fin.val heq |>.trans h0
          omega
        · simp only [q, h0, ↓reduceDIte] at heq
          have : p.1 = 0 := (congrArg Fin.val heq).symm
          exact h0 this
      have hind_q : ConfigIndist {q} C_1 C_2 := by
        refine ⟨hmem_12, fun x hx => ?_⟩
        rw [Finset.mem_singleton.1 hx]
        exact hproc_12 q hqp
      let α_w_blk := α₁ ++ β_w ++ γ_blk
      let α_2_blk := α₁ ++ γ_blk
      have hval_1_blk : ValidSchedFrom A (initMWMRCfg A ids) α_w_blk := by
        rw [show α_w_blk = α₁ ++ (β_w ++ γ_blk) from List.append_assoc _ _ _]
        rw [validSchedFrom_append]
        refine ⟨hα₁, ?_⟩
        rw [validSchedFrom_append]
        exact ⟨hval_w, hval_blk_w⟩
      have hval_2_blk : ValidSchedFrom A (initMWMRCfg A ids) α_2_blk :=
        (validSchedFrom_append A _ α₁ γ_blk).2 ⟨hα₁, hval_blk⟩
      have hrun_1_blk : runMWMR A (initMWMRCfg A ids) α_w_blk = C_1 := by
        simp [α_w_blk, C_1, C_w, C_idle, runMWMR_append]
      have hrun_2_blk : runMWMR A (initMWMRCfg A ids) α_2_blk = C_2 := by
        simp [α_2_blk, C_2, C_idle, runMWMR_append]
      obtain ⟨β_qfin, honly_qfin, hval_qfin, hidle_qfin, hnone_qfin⟩ :=
        solo_finish_active A ids hinj h1of hval_1_blk q
      have hqfin_2 : ValidSchedFrom A C_2 β_qfin ∧
          ConfigIndist {q} (runMWMR A C_1 β_qfin) (runMWMR A C_2 β_qfin) := by
        have h_obs := obs1_only_on_indist A (D := {C_1, C_2})
          (fun X hX Y hY => by
            rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
            · exact ConfigIndist.refl {q} _
            · exact hind_q
            · exact hind_q.symm
            · exact ConfigIndist.refl {q} _)
          (Set.mem_insert C_1 _) honly_qfin (by rwa [← hrun_1_blk])
        refine ⟨h_obs.1 C_2 (Set.mem_insert_of_mem _ rfl), ?_⟩
        exact h_obs.2 _ ⟨C_1, Set.mem_insert C_1 _, rfl⟩ _ ⟨C_2, Set.mem_insert_of_mem _ rfl, rfl⟩
      let α_1_pre := α_w_blk ++ β_qfin
      let α_2_pre := α_2_blk ++ β_qfin
      have hval_1_pre : ValidSchedFrom A (initMWMRCfg A ids) α_1_pre :=
        (validSchedFrom_append A _ α_w_blk β_qfin).2 ⟨hval_1_blk, hval_qfin⟩
      have hval_2_pre : ValidSchedFrom A (initMWMRCfg A ids) α_2_pre :=
        (validSchedFrom_append A _ α_2_blk β_qfin).2 ⟨hval_2_blk, by rw [hrun_2_blk]; exact hqfin_2.1⟩
      have hidle_q1 : A.isIdle ((runMWMR A (initMWMRCfg A ids) α_1_pre).proc q) = true :=
        hidle_qfin
      have hidle_q2 : A.isIdle ((runMWMR A (initMWMRCfg A ids) α_2_pre).proc q) = true := by
        have hqeq := hqfin_2.2.2 q (Finset.mem_singleton_self q)
        simpa [α_1_pre, α_2_pre, runMWMR_append, hrun_1_blk, hrun_2_blk, ← hqeq] using hidle_q1
      obtain ⟨kc, honly_col, hval_col, hloop_col, hidle_col⟩ :=
        solo_complete_op A ids hinj h1of hval_1_pre q hidle_q1 .collect
      let β_col : List (SchedStep n ℕ) := ⟨q, some .collect⟩ :: List.replicate (kc + 1) ⟨q, none⟩
      have hcol_2 : ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α_2_pre) β_col ∧
          ConfigIndist {q} (runMWMR A (runMWMR A (initMWMRCfg A ids) α_1_pre) β_col)
            (runMWMR A (runMWMR A (initMWMRCfg A ids) α_2_pre) β_col) := by
        have hind_pre : ConfigIndist {q}
            (runMWMR A (initMWMRCfg A ids) α_1_pre)
            (runMWMR A (initMWMRCfg A ids) α_2_pre) := by
          simpa [α_1_pre, α_2_pre, runMWMR_append, hrun_1_blk, hrun_2_blk] using hqfin_2.2
        have h_obs := obs1_only_on_indist A
          (D := {runMWMR A (initMWMRCfg A ids) α_1_pre, runMWMR A (initMWMRCfg A ids) α_2_pre})
          (fun X hX Y hY => by
            rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
            · exact ConfigIndist.refl {q} _
            · exact hind_pre
            · exact hind_pre.symm
            · exact ConfigIndist.refl {q} _)
          (Set.mem_insert _ _) honly_col hval_col
        exact ⟨h_obs.1 _ (Set.mem_insert_of_mem _ rfl),
          h_obs.2 _ ⟨_, Set.mem_insert _ _, rfl⟩ _ ⟨_, Set.mem_insert_of_mem _ rfl, rfl⟩⟩
      let α_1_full := α_1_pre ++ β_col
      let α_2_full := α_2_pre ++ β_col
      have hval_1_full : ValidSchedFrom A (initMWMRCfg A ids) α_1_full :=
        (validSchedFrom_append A _ α_1_pre β_col).2 ⟨hval_1_pre, hval_col⟩
      have hval_2_full : ValidSchedFrom A (initMWMRCfg A ids) α_2_full :=
        (validSchedFrom_append A _ α_2_pre β_col).2 ⟨hval_2_pre, hcol_2.1⟩
      -- Show both runs produce the exact same Collect response `vals`.
      have htr1 := runTrace_solo_op A (runTrace A (initTraceState A ids) α_1_pre) q .collect kc
        (by simpa [runTrace_cfg, initTraceState] using hidle_q1)
        (by intro j hj; simpa [runTrace_cfg, initTraceState, runMWMR] using hloop_col j hj)
        (by simpa [runTrace_cfg, initTraceState, runMWMR_append, runMWMR] using hidle_col)
      obtain ⟨resp1, next1, hret1, hcomp1, hcol1⟩ := htr1
      obtain ⟨vals, rfl⟩ := hcol1 rfl
      have hc1_mem :
          ⟨q, .collect, α_1_pre.length, some (α_1_pre.length + kc + 1), some (.collectRes vals)⟩ ∈
            extractOps A ids α_1_full := by
        unfold extractOps α_1_full
        dsimp only [β_col]
        rw [runTrace_append, hcomp1]
        have hstep : (runTrace A (initTraceState A ids) α_1_pre).stepIdx = α_1_pre.length := by
          simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) α_1_pre
        rw [hstep]
        exact List.mem_append_left _ (List.mem_append_right _ (by simp))
      have hind_pre : ConfigIndist {q}
          (runMWMR A (initMWMRCfg A ids) α_1_pre)
          (runMWMR A (initMWMRCfg A ids) α_2_pre) := by
        simpa [α_1_pre, α_2_pre, runMWMR_append, hrun_1_blk, hrun_2_blk] using hqfin_2.2
      have hq_step : ∀ (C_a C_b : MWMRCfg n m S V) (j : ℕ),
          ConfigIndist {q} C_a C_b →
          ConfigIndist {q}
            (runMWMR A (stepMWMR A C_a ⟨q, some .collect⟩) (List.replicate j ⟨q, none⟩))
            (runMWMR A (stepMWMR A C_b ⟨q, some .collect⟩) (List.replicate j ⟨q, none⟩)) := by
        intro C_a C_b j hab
        induction j with
        | zero => exact (stepMWMR_indist A hab ⟨q, some .collect⟩ (Finset.mem_singleton_self q)).1
        | succ j ih =>
            simp only [List.replicate_succ', runMWMR_append]
            exact (stepMWMR_indist A ih ⟨q, none⟩ (Finset.mem_singleton_self q)).1
      have hloop_2 : ∀ j ≤ kc, A.isIdle ((runMWMR A
          (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_2_pre) ⟨q, some .collect⟩)
          (List.replicate j ⟨q, none⟩)).proc q) = false := by
        intro j hj
        have hj_ind := (hq_step _ _ j hind_pre).2 q (Finset.mem_singleton_self q)
        rw [← hj_ind]
        simpa [runMWMR] using hloop_col j hj
      have hlast_2 : A.isIdle ((runMWMR A
          (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_2_pre) ⟨q, some .collect⟩)
          (List.replicate (kc + 1) ⟨q, none⟩)).proc q) = true := by
        have hk_ind := (hq_step _ _ (kc + 1) hind_pre).2 q (Finset.mem_singleton_self q)
        rw [← hk_ind]
        simpa [runMWMR_append, runMWMR] using hidle_col
      have htr2 := runTrace_solo_op A (runTrace A (initTraceState A ids) α_2_pre) q .collect kc
        (by simpa [runTrace_cfg, initTraceState] using hidle_q2)
        (by intro j hj; simpa [runTrace_cfg, initTraceState] using hloop_2 j hj)
        (by simpa [runTrace_cfg, initTraceState] using hlast_2)
      obtain ⟨resp2, next2, hret2, hcomp2, _⟩ := htr2
      have hCk_proc :
          (runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_1_pre) ⟨q, some .collect⟩)
            (List.replicate kc ⟨q, none⟩)).proc q =
          (runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_2_pre) ⟨q, some .collect⟩)
            (List.replicate kc ⟨q, none⟩)).proc q :=
        (hq_step _ _ kc hind_pre).2 q (Finset.mem_singleton_self q)
      have hresp_eq : resp2 = .collectRes vals := by
        have h1 : A.step ((runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_1_pre)
            ⟨q, some .collect⟩) (List.replicate kc ⟨q, none⟩)).proc q) =
            .returnOp (.collectRes vals) next1 := by
          simpa [runTrace_cfg, initTraceState] using hret1
        have h2 : A.step ((runMWMR A (stepMWMR A (runMWMR A (initMWMRCfg A ids) α_2_pre)
            ⟨q, some .collect⟩) (List.replicate kc ⟨q, none⟩)).proc q) =
            .returnOp resp2 next2 := by
          simpa [runTrace_cfg, initTraceState] using hret2
        rw [← hCk_proc, h1] at h2
        cases h2
        rfl
      have hc2_mem :
          ⟨q, .collect, α_2_pre.length, some (α_2_pre.length + kc + 1), some (.collectRes vals)⟩ ∈
            extractOps A ids α_2_full := by
        unfold extractOps α_2_full
        dsimp only [β_col]
        rw [runTrace_append, hcomp2, hresp_eq]
        have hstep : (runTrace A (initTraceState A ids) α_2_pre).stepIdx = α_2_pre.length := by
          simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) α_2_pre
        rw [hstep]
        exact List.mem_append_left _ (List.mem_append_right _ (by simp))
      -- In `α_1_full`, `p` completed `Write(v_fresh)` before `c1`, and took 0 steps afterwards.
      have htr_w := runTrace_solo_op A (runTrace A (initTraceState A ids) α₁) p (.write v_fresh) kw
        (by simpa [runTrace_cfg, initTraceState] using hidle_p)
        (by intro j hj; simpa [runTrace_cfg, initTraceState, runMWMR] using hloop_w j hj)
        (by simpa [runTrace_cfg, initTraceState, runMWMR_append, runMWMR] using hidle_w)
      obtain ⟨respw, _, _, hcomp_w, _⟩ := htr_w
      let w_star : HighOpRecord n ℕ :=
        ⟨p, .write v_fresh, α₁.length, some (α₁.length + kw + 1), some respw⟩
      have hw_star_st : w_star ∈ (runTrace A (initTraceState A ids) (α₁ ++ β_w)).completed := by
        rw [runTrace_append, hcomp_w]
        have hstep : (runTrace A (initTraceState A ids) α₁).stepIdx = α₁.length := by
          simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) α₁
        rw [hstep]
        exact List.mem_append_right _ (by simp [w_star])
      have hw_star_ops : w_star ∈ extractOps A ids α_1_full := by
        unfold extractOps
        rw [show α_1_full = (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) by
          simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc]]
        rw [runTrace_append]
        exact List.mem_append_left _ (runTrace_completed_mono A _ _ hw_star_st)
      -- Apply `HasReadingMapFor n` to `α_1_full` and `c1`.
      obtain ⟨ws1, hws1_len, hws1_mem, _, hws1_op, hws1_cov, hws1_prop⟩ :=
        hsafe ids α_1_full hinj hval_1_full _ hc1_mem rfl _ _ rfl rfl
      have hw_star_lt : α₁.length + kw + 1 < α_1_pre.length := by
        have hlen_w : β_w.length = kw + 2 := by simp [β_w]
        have hlen_pre : α_1_pre.length =
            α₁.length + β_w.length + γ_blk.length + β_qfin.length := by
          dsimp only [α_1_pre, α_w_blk]
          simp [List.length_append, Nat.add_assoc]
        omega
      have hp_mem_ws1 : p ∈ ws1.map HighOpRecord.proc := by
        refine hws1_cov p ⟨w_star, hw_star_ops, rfl, rfl, α₁.length + kw + 1, rfl, hw_star_lt⟩
      rw [List.mem_map] at hp_mem_ws1
      rcases hp_mem_ws1 with ⟨w, hw_mem, hw_proc⟩
      -- Show `w = w_star` because `p` takes no steps in `γ_blk ++ β_qfin ++ β_col`.
      have hnot_p : ∀ act ∈ (γ_blk ++ β_qfin ++ β_col), act.proc ≠ p := by
        intro act hact heq
        rcases List.mem_append.1 hact with h12 | h3
        · rcases List.mem_append.1 h12 with h1 | h2
          · exact hpQ (heq ▸ honly_blk act h1)
          · have hpq : act.proc = q := by simpa using honly_qfin act h2
            exact hqp (hpq.symm.trans heq)
        · have hpq : act.proc = q := by simpa using honly_col act h3
          exact hqp (hpq.symm.trans heq)
      have hst_w_inv := runTrace_inv A (initTraceInv A ids) (α₁ ++ β_w)
      obtain ⟨hinf_p_after, hcomp_p_after⟩ :=
        runTrace_proc_not_mem_ops A _ hst_w_inv hnot_p
      have hinf_p_w : (runTrace A (initTraceState A ids) (α₁ ++ β_w)).inflight p = none := by
        rw [← hst_w_inv.1 p, runTrace_cfg]
        simpa [β_w, initTraceState] using hidle_w
      have hinf_p_end : (runTrace A (initTraceState A ids) α_1_full).inflight p = none := by
        rw [show α_1_full = (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) by
          simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc]]
        rw [runTrace_append, hinf_p_after, hinf_p_w]
      have hw_in_stw : w ∈ (runTrace A (initTraceState A ids) (α₁ ++ β_w)).completed := by
        have hw_ops := hws1_mem w hw_mem
        unfold extractOps at hw_ops
        rw [show α_1_full = (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) by
          simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc]] at hw_ops
        rw [runTrace_append] at hw_ops
        rcases List.mem_append.1 hw_ops with h1 | h2
        · exact hcomp_p_after w h1 hw_proc
        · rw [List.mem_filterMap] at h2
          rcases h2 with ⟨x, hx, hsome⟩
          rw [List.mem_ofFn] at hx
          rcases hx with ⟨r_p, hr_p⟩
          dsimp only [id] at hsome
          rw [← hr_p] at hsome
          have hinv_end := runTrace_inv A (initTraceInv A ids) α_1_full
          have hrp_eq : w.proc = r_p :=
            (hinv_end.2.1 r_p w (by
              rw [show α_1_full = (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) by
                simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc], runTrace_append]
              exact hsome)).1
          rw [← hrp_eq, hw_proc] at hsome
          rw [← runTrace_append, show (α₁ ++ β_w) ++ (γ_blk ++ β_qfin ++ β_col) = α_1_full by
            simp [α_1_full, α_1_pre, α_w_blk, List.append_assoc], hinf_p_end] at hsome
          cases hsome
      have hw_le_star : w.startStep ≤ α₁.length := by
        have hstep : (runTrace A (initTraceState A ids) α₁).stepIdx = α₁.length := by
          simpa [initTraceState] using runTrace_stepIdx A (initTraceState A ids) α₁
        rw [runTrace_append, hcomp_w] at hw_in_stw
        rcases List.mem_append.1 hw_in_stw with h_old | h_new
        · have hα1_inv := runTrace_inv A (initTraceInv A ids) α₁
          obtain ⟨ew_old, _, _, _, hlt1, hlt2⟩ := hα1_inv.2.2.1 w h_old
          omega
        · simp only [List.mem_singleton] at h_new
          subst h_new; simp [hstep]
      have hw_not_conc : ∀ ew, w.endStep = some ew → ew < α_1_pre.length := by
        intro ew hew
        obtain ⟨ew', _, hew', _, _, hlt2⟩ := hst_w_inv.2.2.1 w hw_in_stw
        rw [hew] at hew'; cases hew'
        have hstep : (runTrace A (initTraceState A ids) (α₁ ++ β_w)).stepIdx =
            α₁.length + β_w.length := by
          have hlen := runTrace_stepIdx A (initTraceState A ids) (α₁ ++ β_w)
          simpa [initTraceState, List.length_append] using hlen
        have hlen_pre : α_1_pre.length =
            α₁.length + β_w.length + γ_blk.length + β_qfin.length := by
          dsimp only [α_1_pre, α_w_blk]
          simp [List.length_append, Nat.add_assoc]
        omega
      have hw_ge_star : α₁.length ≤ w.startStep := by
        rcases (hws1_prop w hw_mem).2 with ⟨ew, hew, _, hmax⟩ | ⟨_, hconc⟩
        · exact hmax w_star hw_star_ops hw_proc.symm rfl (α₁.length + kw + 1) rfl hw_star_lt
        · obtain ⟨ew, _, hew, _⟩ := hst_w_inv.2.2.1 w hw_in_stw
          exfalso
          have hlt := hw_not_conc ew hew
          have hge := hconc ew hew
          dsimp only at hge
          omega
      have hw_eq_star : w = w_star :=
        extractOps_unique_startStep A ids α_1_full (hws1_mem w hw_mem) hw_star_ops
          hw_proc (by dsimp only [w_star]; omega)
      have hv_in_vals : v_fresh ∈ vals := by
        obtain ⟨i_idx, hi_len, hi_eq⟩ := List.getElem_of_mem hw_mem
        have hi_lt_vals : i_idx < vals.length := by omega
        have hop := hws1_op ⟨i_idx, hi_lt_vals⟩ (by omega)
        rw [hi_eq, hw_eq_star] at hop
        dsimp only [w_star] at hop
        injection hop with hv_eq
        rw [hv_eq]
        exact List.getElem_mem hi_lt_vals
      -- Apply `HasReadingMapFor n` to `α_2_full` and `c2`, obtaining a `Write v_fresh` in `α_2_full`.
      obtain ⟨ws2, hws2_len, hws2_mem, _, hws2_op, _, _⟩ :=
        hsafe ids α_2_full hinj hval_2_full _ hc2_mem rfl _ _ rfl rfl
      obtain ⟨iv, hiv_lt, hiv_eq⟩ := List.mem_iff_getElem.1 hv_in_vals
      have hws2_w : (ws2[iv]'(by omega)).op = .write v_fresh := by
        have := hws2_op ⟨iv, hiv_lt⟩ (by omega)
        rwa [hiv_eq] at this
      obtain ⟨act, hact_mem, hact_op⟩ :=
        extractOps_write_mem_sched A ids α_2_full (hws2_mem _ (List.getElem_mem _)) hws2_w
      rcases List.mem_append.1 hact_mem with h123 | hcol_m
      · rcases List.mem_append.1 h123 with h12 | hqf_m
        · rcases List.mem_append.1 h12 with hα1_m | hblk_m
          · have hle := write_val_le_maxWriteVal α₁ hα1_m hact_op
            omega
          · simp only [γ_blk, coverBlockSteps, List.mem_map] at hblk_m
            rcases hblk_m with ⟨_, _, rfl⟩
            cases hact_op
        · have := hnone_qfin act hqf_m
          rw [this] at hact_op; cases hact_op
      · simp only [β_col, List.mem_cons] at hcol_m
        rcases hcol_m with rfl | hrep_m
        · cases hact_op
        · rw [(List.mem_replicate.1 hrep_m).2] at hact_op; cases hact_op

/-- **Solo-Write Covering Lemma (`solo_until_first_cover_outside`):** Variant assuming global
`HasReadingMap A`. -/
theorem solo_until_first_cover_outside {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids)
    (hsafe : HasReadingMap A) (h1of : KObstructionFree 1 n m A)
    (hn2 : 2 ≤ n) (p : Fin n) {α₀ : List (SchedStep n ℕ)}
    (hα₀ : ValidSchedFrom A (initMWMRCfg A ids) α₀)
    {R₀ : Finset (Fin m)} {Q : Finset (Fin n)} (hpQ : p ∉ Q)
    (hcov : Cover A R₀ Q (runMWMR A (initMWMRCfg A ids) α₀)) :
    ∃ β : List (SchedStep n ℕ),
      ScheduleOnlyOn {p} β ∧
      ValidSchedFrom A (runMWMR A (initMWMRCfg A ids) α₀) β ∧
      WritesOnlyIn A R₀ (runMWMR A (initMWMRCfg A ids) α₀) β ∧
      ∃ r' ∉ R₀, PoisedWrite A p r' (runMWMR A (initMWMRCfg A ids) (α₀ ++ β)) :=
  solo_until_first_cover_outside_for A ids hinj (hsafe n) h1of hn2 p hα₀ hpQ hcov

/-! ## Section 4: Anchor Bridges -/

/-- Map an `MWMRCfg n m S V` directly into `IRT22AnonElectionModelCore.SysCfg n m S V`. -/
def toIRT22SysCfg {n m : ℕ} {S V : Type} (C : MWMRCfg n m S V) :
    IRT22AnonElectionModelCore.SysCfg n m S V :=
  ⟨C.mem, C.proc⟩

/-- Memory updates of `stepMWMR` during `.memOp` coincide with `IRT22AnonElectionModelCore.applyRW`
and `ChenWei16RegisterModelCore.baseAtomicStep`. -/
theorem stepMWMR_memOp_eq_applyRW {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (C : MWMRCfg n m S V) (p : Fin n) (reg : Fin m) (op : RWOp V) (cont : RWOutcome V → S)
    (hid : A.isIdle (C.proc p) = false) (hst : A.step (C.proc p) = .memOp reg op cont) :
    (stepMWMR A C ⟨p, none⟩).mem =
      Function.update C.mem reg (applyRW (C.mem reg) op).1 ∧
    (stepMWMR A C ⟨p, none⟩).proc p = cont (applyRW (C.mem reg) op).2 := by
  unfold stepMWMR
  simp [hid, hst, baseAtomicStep]

/-- Extract the chronological list of base register access records (`ChenWei16RegisterModelCore`)
from a schedule `α` starting from configuration `C`. -/
def toBaseRegAccesses {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (C : MWMRCfg n m S V) (t : ℕ) :
    List (SchedStep n Val) → List (BaseRegAccess (Fin m) V)
  | [] => []
  | act :: α =>
      let rest := toBaseRegAccesses A (stepMWMR A C act) (t + 1) α
      match act.op?, A.isIdle (C.proc act.proc) with
      | none, false =>
          match A.step (C.proc act.proc) with
          | .memOp reg .read _ =>
              ⟨reg, false, C.mem reg, ⟨t + 1, some (t + 1), fun _ h => by cases h; exact le_rfl⟩⟩ :: rest
          | .memOp reg (.write w) _ =>
              ⟨reg, true, w, ⟨t + 1, some (t + 1), fun _ h => by cases h; exact le_rfl⟩⟩ :: rest
          | _ => rest
      | _, _ => rest

/-- Map a process index `p : Fin n` to `SWMRProc (n - 1)` when `n ≥ 1` (mapping `0 ↦ .writer` and
`i + 1 ↦ .reader i`), bridging to `ChenWei16RegisterModelCore.SWMRProc` and
`EGWZ19SignalDetectionCore.Proc`. -/
def finToSWMRProc {n : ℕ} (hn : 1 ≤ n) (p : Fin n) : SWMRProc (n - 1) :=
  match p with
  | ⟨0, _⟩ => .writer
  | ⟨i + 1, hlt⟩ => .reader ⟨i, by omega⟩

/-- Bridge `ScheduleOnlyOn` on `Fin n` schedules into `EGWZ19SignalDetectionCore.OnlyFrom` via
`swmrProcEquivProc` (`n ≥ 1`). -/
theorem scheduleOnlyOn_to_egwzOnlyFrom {n : ℕ} {Val : Type} (hn : 1 ≤ n)
    (P : Finset (Fin n)) (α : List (SchedStep n Val)) (honly : ScheduleOnlyOn P α) :
    OnlyFrom (fun q => ∃ p ∈ P, swmrProcEquivProc (n - 1) (finToSWMRProc hn p) = q)
      (α.map (fun act => swmrProcEquivProc (n - 1) (finToSWMRProc hn act.proc))) := by
  intro q hq
  rw [List.mem_map] at hq
  rcases hq with ⟨act, hact, rfl⟩
  exact ⟨act.proc, honly act hact, rfl⟩

/-- Abstract `ScannableSpec n (fun _ => c)` (`Ovens22ScannableSpaceCore`) corresponding to an
`n`-process SWMR memory over bounded value domain `Fin c` (`1 ≤ c`). -/
def swmrToScannableSpec (n c : ℕ) (hc : 1 ≤ c) : ScannableSpec n (fun _ => c) where
  c_pos _ := hc
  Op _ := Fin c ⊕ Unit
  Resp _ := Fin c
  compStep _ v
    | .inl w => (w, w)
    | .inr () => (v, v)
  readOp _ := .inr ()
  readDecode _ r := r
  readOp_val _ _ := rfl
  readOp_resp _ _ := rfl

/-! ## Section 5: Equivariant Sorted Identifier Lists and Generic Afek Snapshot Submachine -/

/-- Insert a process identifier into a strictly ascending duplicate-free list. -/
def insertPidSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertPidSorted x ys

/-- Deduplicate and sort a list of `ℕ` process identifiers in strictly ascending order. -/
def toSortedPids (l : List ℕ) : List ℕ :=
  l.foldr insertPidSorted []

/-- Membership in `insertPidSorted x l` holds iff the element equals `x` or belongs to `l`. -/
theorem mem_insertPidSorted (x y : ℕ) (l : List ℕ) :
    y ∈ insertPidSorted x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertPidSorted]
  | cons z zs ih =>
      unfold insertPidSorted
      split_ifs with hlt heq
      · simp [List.mem_cons]
      · subst heq
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | hz) <;> [exact Or.inl rfl; exact Or.inr (Or.inr hz)]
        · rintro (rfl | rfl | hz) <;> [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr hz]
      · simp only [List.mem_cons, ih]
        tauto

/-- Membership in `toSortedPids l` coincides with membership in `l`. -/
theorem mem_toSortedPids (l : List ℕ) (x : ℕ) : x ∈ toSortedPids l ↔ x ∈ l := by
  induction l with
  | nil => simp [toSortedPids]
  | cons a l ih =>
      simp only [toSortedPids, List.foldr_cons, List.mem_cons]
      change x ∈ insertPidSorted a (toSortedPids l) ↔ x = a ∨ x ∈ l
      rw [mem_insertPidSorted, ih]

/-- Strictly monotone relabelings commute with `insertPidSorted`. -/
theorem map_insertPidSorted {f : ℕ → ℕ} (hf : StrictMono f) (x : ℕ) (l : List ℕ) :
    (insertPidSorted x l).map f = insertPidSorted (f x) (l.map f) := by
  induction l with
  | nil => simp [insertPidSorted]
  | cons y ys ih =>
      unfold insertPidSorted
      have hlt_iff : f x < f y ↔ x < y := hf.lt_iff_lt
      have heq_iff : f x = f y ↔ x = y := hf.injective.eq_iff
      by_cases hlt : x < y
      · have hlt' : f x < f y := hlt_iff.2 hlt
        simp [hlt, hlt']
      · by_cases heq : x = y
        · simp [heq]
        · have hlt' : ¬ (f x < f y) := fun h => hlt (hlt_iff.1 h)
          have heq' : f x ≠ f y := fun h => heq (heq_iff.1 h)
          simp [hlt, heq, hlt', heq', ih]

/-- Strictly monotone relabelings commute with `toSortedPids`. -/
theorem map_toSortedPids {f : ℕ → ℕ} (hf : StrictMono f) (l : List ℕ) :
    (toSortedPids l).map f = toSortedPids (l.map f) := by
  induction l with
  | nil => simp [toSortedPids]
  | cons a l ih =>
      simp only [toSortedPids, List.foldr_cons, List.map_cons]
      change (insertPidSorted a (toSortedPids l)).map f =
        insertPidSorted (f a) (toSortedPids (l.map f))
      rw [map_insertPidSorted hf, ih]

/-- Strictly ascending insertion preserves duplicate-freeness. -/
theorem sorted_nodup_insertPidSorted (x : ℕ) (l : List ℕ)
    (hs : l.Pairwise (· < ·)) :
    (insertPidSorted x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertPidSorted]
  | cons y ys ih =>
      obtain ⟨hy_all, hys⟩ := List.pairwise_cons.1 hs
      unfold insertPidSorted
      split_ifs with hlt heq
      · refine List.pairwise_cons.2 ⟨fun z hz => ?_, hs⟩
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact hlt
        · exact lt_trans hlt (hy_all z hz')
      · exact hs
      · refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih hys⟩
        rw [mem_insertPidSorted] at hz
        rcases hz with rfl | hz'
        · omega
        · exact hy_all z hz'

/-- `toSortedPids l` is strictly sorted and hence duplicate-free (`Nodup`). -/
theorem nodup_toSortedPids (l : List ℕ) : (toSortedPids l).Nodup := by
  have hp : (toSortedPids l).Pairwise (· < ·) := by
    induction l with
    | nil => simp [toSortedPids]
    | cons a l ih => exact sorted_nodup_insertPidSorted a (toSortedPids l) ih
  exact hp.imp (fun {a b} h => ne_of_lt h)

/-- Base register entry stored by Afek's wait-free snapshot protocol: payload `val`, unique
writer tag `(pid, seq)`, and embedded snapshot `embSnap : Fin m → Option Data`. -/
structure AfekRegEntry (m : ℕ) (Data : Type) where
  -- User payload stored in the register.
  val : Data
  -- Process identifier of the writer.
  pid : ℕ
  -- Per-writer strictly increasing sequence number (`seq ≥ 1`).
  seq : ℕ
  -- Embedded snapshot taken by the writer immediately before writing this entry.
  embSnap : Fin m → Option Data
  deriving DecidableEq

/-- Relabel all process identifiers inside an `AfekRegEntry` via `f` and payload relabeler `rf`. -/
def AfekRegEntry.relabel {m : ℕ} {Data : Type} (rf : (ℕ → ℕ) → Data → Data)
    (f : ℕ → ℕ) (e : AfekRegEntry m Data) : AfekRegEntry m Data where
  val := rf f e.val
  pid := f e.pid
  seq := e.seq
  embSnap := fun r => (e.embSnap r).map (rf f)

/-- Unique identifier tag `(pid, seq)` of an optional `AfekRegEntry`. -/
def afekTag {m : ℕ} {Data : Type} (c : Option (AfekRegEntry m Data)) : Option (ℕ × ℕ) :=
  c.map fun e => (e.pid, e.seq)

/-- Relabeling with an injective map `f` commutes with `afekTag` comparison. -/
theorem afekTag_relabel_eq_iff {m : ℕ} {Data : Type} {rf : (ℕ → ℕ) → Data → Data}
    {f : ℕ → ℕ} (hf : Function.Injective f) (c₁ c₂ : Option (AfekRegEntry m Data)) :
    afekTag (c₁.map (AfekRegEntry.relabel rf f)) =
        afekTag (c₂.map (AfekRegEntry.relabel rf f)) ↔
      afekTag c₁ = afekTag c₂ := by
  cases c₁ with
  | none => cases c₂ <;> simp [afekTag, AfekRegEntry.relabel]
  | some e₁ =>
      cases c₂ with
      | none => simp [afekTag, AfekRegEntry.relabel]
      | some e₂ =>
          simp [afekTag, AfekRegEntry.relabel, hf.eq_iff]

/-- Internal phase of Afek's wait-free read-only double-collect snapshot subroutine. -/
inductive AfekPhase (m : ℕ) (Data : Type)
  -- Reading index `idx` (`0 .. m`) into `c1`.
  | collect1 (idx : ℕ) (c1 : Fin m → Option (AfekRegEntry m Data))
  -- Reading index `idx` (`0 .. m`) into `c2` after completing `c1`.
  | collect2 (idx : ℕ) (c1 c2 : Fin m → Option (AfekRegEntry m Data))

/-- Local state of an in-progress Afek wait-free snapshot, recording first-move witnesses
`(pid, seq, embSnap)` in `moved`. -/
structure AfekSubState (m : ℕ) (Data : Type) where
  -- First-move entries `(pid, seq, embSnap)` seen moving between `c1` and `c2`.
  moved : List (ℕ × ℕ × (Fin m → Option Data))
  -- Current double-collect phase (`collect1` or `collect2`).
  phase : AfekPhase m Data

/-- Initial state of an Afek wait-free snapshot invocation (`moved = []`, `collect1 0`). -/
def afekInit (m : ℕ) (Data : Type) : AfekSubState m Data where
  moved := []
  phase := .collect1 0 (fun _ => none)

/-- Relabel all process identifiers inside an `AfekSubState`. -/
def AfekSubState.relabel {m : ℕ} {Data : Type} (rf : (ℕ → ℕ) → Data → Data)
    (f : ℕ → ℕ) (st : AfekSubState m Data) : AfekSubState m Data where
  moved := st.moved.map (fun (pid, seq, snap) => (f pid, seq, fun r => (snap r).map (rf f)))
  phase :=
    match st.phase with
    | .collect1 idx c1 => .collect1 idx (fun r => (c1 r).map (AfekRegEntry.relabel rf f))
    | .collect2 idx c1 c2 =>
        .collect2 idx (fun r => (c1 r).map (AfekRegEntry.relabel rf f))
          (fun r => (c2 r).map (AfekRegEntry.relabel rf f))

/-- Lookup a previously observed moved process `pid` in `moved`. -/
def findMoved? {m : ℕ} {Data : Type} (moved : List (ℕ × ℕ × (Fin m → Option Data)))
    (pid : ℕ) : Option (ℕ × ℕ × (Fin m → Option Data)) :=
  moved.find? (fun x => decide (x.1 = pid))

/-- Find the first register index in `[0 .. m - 1]` whose Afek tag changed between `c1` and `c2`. -/
def firstChangedReg (m : ℕ) {Data : Type}
    (c1 c2 : Fin m → Option (AfekRegEntry m Data)) : Option (Fin m) :=
  (List.finRange m).find? (fun r => decide (afekTag (c1 r) ≠ afekTag (c2 r)))

/-- Evaluate a completed double collect `(c1, c2)` using `max(seq₁, seq₂)` second-move helping.
Returns `Sum.inl snap` when linearizable (`c1 == c2` or `max(seq₁, seq₂)` on a second move), or
`Sum.inr moved'` to record a first move and start a fresh double collect. -/
def afekScan (m : ℕ) {Data : Type} (moved : List (ℕ × ℕ × (Fin m → Option Data)))
    (c1 c2 : Fin m → Option (AfekRegEntry m Data)) :
    Sum (Fin m → Option Data) (List (ℕ × ℕ × (Fin m → Option Data))) :=
  match firstChangedReg m c1 c2 with
  | none => Sum.inl (fun r => (c1 r).map AfekRegEntry.val)
  | some r =>
      match c2 r with
      | none => Sum.inr moved
      | some cell =>
          match findMoved? moved cell.pid with
          | some (_, seq0, snap0) =>
              Sum.inl (if seq0 < cell.seq then cell.embSnap else snap0)
          | none =>
              Sum.inr ((cell.pid, cell.seq, cell.embSnap) :: moved)

/-- Relabeling with an injective map `f` commutes with `findMoved?`. -/
theorem findMoved_relabel {m : ℕ} {Data : Type} {rf : (ℕ → ℕ) → Data → Data}
    {f : ℕ → ℕ} (hf : Function.Injective f)
    (moved : List (ℕ × ℕ × (Fin m → Option Data))) (pid : ℕ) :
    findMoved? (moved.map (fun (p, s, snap) => (f p, s, fun r => (snap r).map (rf f)))) (f pid) =
      (findMoved? moved pid).map
        (fun (p, s, snap) => (f p, s, fun r => (snap r).map (rf f))) := by
  induction moved with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨p, s, snap⟩
      unfold findMoved?
      simp only [List.map_cons, List.find?_cons, hf.eq_iff]
      cases h : decide (p = pid)
      · simp only [decide_eq_false_iff_not] at h
        simpa [findMoved?, h] using ih
      · rfl

/-- Relabeling with an injective map `f` commutes with `firstChangedReg`. -/
theorem firstChangedReg_relabel {m : ℕ} {Data : Type} {rf : (ℕ → ℕ) → Data → Data}
    {f : ℕ → ℕ} (hf : Function.Injective f) (c1 c2 : Fin m → Option (AfekRegEntry m Data)) :
    firstChangedReg m (fun r => (c1 r).map (AfekRegEntry.relabel rf f))
        (fun r => (c2 r).map (AfekRegEntry.relabel rf f)) =
      firstChangedReg m c1 c2 := by
  unfold firstChangedReg
  induction (List.finRange m) with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.find?_cons]
      have hiff : afekTag ((c1 r).map (AfekRegEntry.relabel rf f)) =
          afekTag ((c2 r).map (AfekRegEntry.relabel rf f)) ↔ afekTag (c1 r) = afekTag (c2 r) :=
        afekTag_relabel_eq_iff hf (c1 r) (c2 r)
      by_cases h : afekTag (c1 r) = afekTag (c2 r)
      · have h' : afekTag ((c1 r).map (AfekRegEntry.relabel rf f)) =
            afekTag ((c2 r).map (AfekRegEntry.relabel rf f)) := hiff.2 h
        simpa [h, h'] using ih
      · have h' : afekTag ((c1 r).map (AfekRegEntry.relabel rf f)) ≠
            afekTag ((c2 r).map (AfekRegEntry.relabel rf f)) := fun x => h (hiff.1 x)
        simp [h, h']

/-- Relabeling with an injective map `f` commutes with `afekScan`. -/
theorem afekScan_relabel {m : ℕ} {Data : Type} {rf : (ℕ → ℕ) → Data → Data}
    {f : ℕ → ℕ} (hf : Function.Injective f)
    (moved : List (ℕ × ℕ × (Fin m → Option Data)))
    (c1 c2 : Fin m → Option (AfekRegEntry m Data)) :
    afekScan m
        (moved.map (fun (p, s, snap) => (f p, s, fun r => (snap r).map (rf f))))
        (fun r => (c1 r).map (AfekRegEntry.relabel rf f))
        (fun r => (c2 r).map (AfekRegEntry.relabel rf f)) =
      match afekScan m moved c1 c2 with
      | Sum.inl snap => Sum.inl (fun r => (snap r).map (rf f))
      | Sum.inr moved' =>
          Sum.inr (moved'.map (fun (p, s, snap) => (f p, s, fun r => (snap r).map (rf f)))) := by
  unfold afekScan
  rw [firstChangedReg_relabel hf]
  cases firstChangedReg m c1 c2 with
  | none =>
      simp only [Option.map_map]
      congr 1
  | some r =>
      cases hc2 : c2 r with
      | none => simp [hc2]
      | some cell =>
          simp only [hc2, Option.map_some, AfekRegEntry.relabel]
          rw [findMoved_relabel (rf := rf) hf]
          cases findMoved? moved cell.pid with
          | none => rfl
          | some entry =>
              rcases entry with ⟨p0, seq0, snap0⟩
              dsimp only [Option.map_some]
              split_ifs <;> rfl

/-- Result of executing a single atomic step inside `AfekSubState`. -/
inductive AfekSubStep (m : ℕ) (Data : Type)
  -- Read shared register `reg` and continue with the resulting `AfekSubState`.
  | readReg (reg : Fin m) (cont : Option (AfekRegEntry m Data) → AfekSubState m Data)
  -- Perform a local step transitioning to `next`.
  | localStep (next : AfekSubState m Data)
  -- Finish the snapshot with linearizable result `snap`.
  | done (snap : Fin m → Option Data)

/-- Execute one atomic step of `AfekSubState` (`collect1` -> `collect2` -> `afekScan`). -/
def afekStep {m : ℕ} {Data : Type} (st : AfekSubState m Data) : AfekSubStep m Data :=
  match st.phase with
  | .collect1 idx c1 =>
      if h : idx < m then
        .readReg ⟨idx, h⟩ (fun v =>
          ⟨st.moved, .collect1 (idx + 1) (Function.update c1 ⟨idx, h⟩ v)⟩)
      else
        .localStep ⟨st.moved, .collect2 0 c1 (fun _ => none)⟩
  | .collect2 idx c1 c2 =>
      if h : idx < m then
        .readReg ⟨idx, h⟩ (fun v =>
          ⟨st.moved, .collect2 (idx + 1) c1 (Function.update c2 ⟨idx, h⟩ v)⟩)
      else
        match afekScan m st.moved c1 c2 with
        | .inl snap => .done snap
        | .inr moved' => .localStep ⟨moved', .collect1 0 (fun _ => none)⟩

/-- Measure of remaining steps inside a single Afek double-collect phase (`0 .. 2*m + 1`). -/
def afekPhaseRank (m : ℕ) {Data : Type} : AfekPhase m Data → ℕ
  | .collect1 idx _ => (m - min idx m) + m + 1
  | .collect2 idx _ _ => m - min idx m

/-- Well-founded termination measure for wait-free Afek snapshot (`(n - |moved|) * (2m+2) + phase`). -/
def afekRank (n m : ℕ) {Data : Type} (st : AfekSubState m Data) : ℕ :=
  (n - st.moved.length) * (2 * m + 2) + afekPhaseRank m st.phase

/-- Every non-terminating `afekStep` strictly decreases `afekRank` provided `moved` only grows at
most `n` times and `idx ≤ m`. -/
theorem afekRank_step_lt {n m : ℕ} {Data : Type} (st : AfekSubState m Data)
    (_hlen : st.moved.length ≤ n)
    (hidx : match st.phase with | .collect1 idx _ => idx ≤ m | .collect2 idx _ _ => idx ≤ m)
    (hgrow : ∀ moved' c1 c2,
      st.phase = .collect2 m c1 c2 →
      afekScan m st.moved c1 c2 = .inr moved' →
      moved'.length = st.moved.length + 1 ∧ moved'.length ≤ n) :
    match afekStep st with
    | .readReg _ cont => ∀ v, afekRank n m (cont v) < afekRank n m st
    | .localStep next => afekRank n m next < afekRank n m st
    | .done _ => True := by
  unfold afekStep
  cases hph : st.phase with
  | collect1 idx c1 =>
      rw [hph] at hidx
      by_cases h : idx < m
      · simp only [h, ↓reduceDIte]
        intro v
        dsimp only [afekRank, afekPhaseRank]
        rw [hph]
        dsimp only
        omega
      · simp only [h, ↓reduceDIte]
        dsimp only [afekRank, afekPhaseRank]
        rw [hph]
        dsimp only
        omega
  | collect2 idx c1 c2 =>
      rw [hph] at hidx
      by_cases h : idx < m
      · simp only [h, ↓reduceDIte]
        intro v
        dsimp only [afekRank, afekPhaseRank]
        rw [hph]
        dsimp only
        omega
      · simp only [h, ↓reduceDIte]
        have heqm : idx = m := by omega
        subst idx
        cases hsc : afekScan m st.moved c1 c2 with
        | inl snap => trivial
        | inr moved' =>
            dsimp only
            obtain ⟨heq_len, _⟩ := hgrow moved' c1 c2 hph hsc
            dsimp only [afekRank, afekPhaseRank]
            rw [hph]
            dsimp only
            have hle1 : n - moved'.length + 1 ≤ n - st.moved.length := by omega
            have hmul : (n - moved'.length) * (2 * m + 2) + (2 * m + 2) ≤
                (n - st.moved.length) * (2 * m + 2) := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right _ hle1
            omega

end PNP.ImbsKR17ProgressSpaceCore
