/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import PNP.IRT22AnonElectionModelCore
import PNP.ChenWei16RegisterModelCore
import PNP.Ovens22ScannableSpaceCore
import PNP.AspnesHT18AbortableLockCore

/-!
# Recoverable Shared-Memory Model, Detectability, and Doubly-Perturbing Core (BBHR 2020)

Foundational system model, durable linearizability, detectability, progress conditions, memory
equivalence, modifying steps, and doubly-perturbing object definitions for:
- Ohad Ben-Baruch, Danny Hendler, and Matan Rusanovsky,
  *"Upper and Lower Bounds on the Space Complexity of Detectable Objects"*,
  `arXiv:2002.11378v1` (Feb 2020) / *PODC 2020* (`https://doi.org/10.1145/3382734.3405725`).

## Contents

1. **Abstract Sequential Objects & Cross-Anchor Bridges (`Section 1`):**
   - `AbsObj`: deterministic sequential object `(State, init, Op, Resp, step)` with sequential
     folding `fold` and response execution `execSeq`.
   - Standard object instantiations (`rwAbsObj`, `casAbsObj`, `maxRegAbsObj`,
     `boundedCounterAbsObj`, `faaAbsObj`, `queueAbsObj`) and exact bridges to
     `IRT22AnonElectionModelCore.applyRW`/`applyRMW`, `Ovens22ScannableSpaceCore.BaseObj`,
     `ChenWei16RegisterModelCore.ceilLog2`/`baseAtomicStep`, and
     `AspnesHT18AbortableLockCore.SharedStep`/`allocateOnUseSpace`.
2. **Private-Cache Crash-Recovery Shared-Memory Execution (`Section 2`):**
   - `RecImpl`: general `N`-process recoverable implementation with arbitrary shared NVM
     (`Shared`), per-process private NVM (`PrivNVM`), volatile local state (`Local`, reset on
     system crash), program counters (`PC`), optional auxiliary arguments (`Arg`), and external
     caller/system invocation hooks (`onInvokeShared`, `onInvokePriv`).
   - Computable operational semantics (`execEvent`, `runSched`) separating atomic `.shared`,
     `.priv`, `.localStep`, and `.ret` steps, system-wide `.crash`, and asynchronous `.rec`.
3. **Durable Linearizability, Detectability, and Progress (`Section 3`):**
   - Pure-`ℕ` operation history tracking (`OpHistEntry`) and `ValidLin` combining real-time
     durable linearizability with detectability (`fail` iff unlinearized; `ok r` iff linearized
     with sequential response `r`).
   - Progress hierarchy: `BoundedWaitFree` -> `ObstructionFree` -> `WeakObstructionFree`.
4. **Indistinguishability, Modifying Steps, and Auxiliary State (`Section 4`):**
   - `MemEquiv`, `IndistOn` (`C₁ ~_Q C₂`), step-invariance lemmas under `Q`-only and
     `p`-free schedules, shared-only modifying-step lemma (`priv` invariance across a modifying
     step), `DoublyPerturbing` (`Definition 2`), and `UsesNoAuxState` (`Definition 1`).
-/

set_option autoImplicit false

namespace PNP.BenBaruchHR20RecoverableModelCore

open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.Ovens22ScannableSpaceCore
open PNP.AspnesHT18AbortableLockCore

/-! ## Section 1: Abstract Sequential Objects and Anchor Bridges -/

section AbsObjSec

/-- A deterministic sequential abstract object specification with state domain `State`, initial
state `init`, operation type `Op`, response type `Resp`, and transition `step`. -/
structure AbsObj where
  -- Abstract sequential state of the object.
  State : Type
  -- Initial abstract state.
  init : State
  -- Abstract operations supported by the object.
  Op : Type
  -- Abstract responses returned by operations.
  Resp : Type
  -- Deterministic sequential transition `(newState, response) = step oldState op`.
  step : State → Op → State × Resp

/-- Sequential fold of a list of operations on `O` starting from state `s`. -/
def AbsObj.fold (O : AbsObj) : O.State → List O.Op → O.State
  | s, [] => s
  | s, op :: ops => O.fold (O.step s op).1 ops

/-- Concatenation law for `AbsObj.fold`. -/
theorem AbsObj.fold_append (O : AbsObj) (s : O.State) (ops₁ ops₂ : List O.Op) :
    O.fold s (ops₁ ++ ops₂) = O.fold (O.fold s ops₁) ops₂ := by
  induction ops₁ generalizing s with
  | nil => rfl
  | cons op ops₁ ih => exact ih (O.step s op).1

/-- Sequential execution of `ops` from `s`, returning the final state and response list. -/
def AbsObj.execSeq (O : AbsObj) : O.State → List O.Op → O.State × List O.Resp
  | s, [] => (s, [])
  | s, op :: ops =>
      let (s', r) := O.step s op
      let (s'', rs) := O.execSeq s' ops
      (s'', r :: rs)

/-- Read/write register abstract object over `Val` initialized to `vInit`, backed directly by
`IRT22AnonElectionModelCore.applyRW`. -/
def rwAbsObj (Val : Type) (vInit : Val) : AbsObj where
  State := Val
  init := vInit
  Op := RWOp Val
  Resp := RWOutcome Val
  step := applyRW

/-- Equivalence between `rwAbsObj` steps and `ChenWei16RegisterModelCore.baseAtomicStep`. -/
theorem rwAbsObj_step_eq_baseAtomicStep {Val : Type} (vInit s : Val) (op : RWOp Val) :
    (rwAbsObj Val vInit).step s op = baseAtomicStep s op :=
  rfl

/-- Operations of an abstract Compare-And-Swap (`CAS`) object over `Val`. -/
inductive CASObjOp (Val : Type)
  | read
  | cas (old new : Val)
  deriving DecidableEq, Repr

/-- Responses of an abstract `CAS` object over `Val`. -/
inductive CASObjResp (Val : Type)
  | readVal (v : Val)
  | casRes (ok : Bool)
  deriving DecidableEq, Repr

/-- Embed a `CASObjOp` into `IRT22AnonElectionModelCore.RMWOp`. -/
def CASObjOp.toRMWOp {Val : Type} : CASObjOp Val → RMWOp Val
  | .read => .read
  | .cas old new => .cas old new

/-- Embed a `CASObjResp` into `IRT22AnonElectionModelCore.RMWOutcome`. -/
def CASObjResp.toRMWOutcome {Val : Type} : CASObjResp Val → RMWOutcome Val
  | .readVal v => .readVal v
  | .casRes ok => .casRes ok

/-- Compare-And-Swap (`CAS`) abstract object over `Val` initialized to `vInit`. -/
def casAbsObj (Val : Type) [DecidableEq Val] (vInit : Val) : AbsObj where
  State := Val
  init := vInit
  Op := CASObjOp Val
  Resp := CASObjResp Val
  step := fun cur op =>
    match op with
    | .read => (cur, .readVal cur)
    | .cas old new =>
        if cur = old then (new, .casRes true) else (cur, .casRes false)

/-- Exact transition correspondence between `casAbsObj` and `IRT22AnonElectionModelCore.applyRMW`. -/
theorem casAbsObj_step_toRMW {Val : Type} [DecidableEq Val] (vInit cur : Val) (op : CASObjOp Val) :
    let res := (casAbsObj Val vInit).step cur op
    applyRMW cur op.toRMWOp = (res.1, res.2.toRMWOutcome) := by
  cases op with
  | read => rfl
  | cas old new =>
      simp only [casAbsObj, CASObjOp.toRMWOp, applyRMW]
      split_ifs <;> rfl

/-- Operations of a Max-Register over `ℕ`. -/
inductive MaxRegOp
  | writeMax (val : ℕ)
  | read
  deriving DecidableEq, Repr

/-- Responses of a Max-Register over `ℕ`. -/
inductive MaxRegResp
  | ack
  | readVal (val : ℕ)
  deriving DecidableEq, Repr

/-- Max-Register abstract object over `ℕ`, initialized to `0`. -/
def maxRegAbsObj : AbsObj where
  State := ℕ
  init := 0
  Op := MaxRegOp
  Resp := MaxRegResp
  step := fun cur op =>
    match op with
    | .writeMax v => (max cur v, .ack)
    | .read => (cur, .readVal cur)

/-- Operations of a counter object. -/
inductive CounterOp
  | inc
  | read
  deriving DecidableEq, Repr

/-- Responses of a counter object. -/
inductive CounterResp
  | ack
  | readVal (val : ℕ)
  deriving DecidableEq, Repr

/-- Saturating bounded counter abstract object over `{0, ..., maxVal}`, initialized to `0`. -/
def boundedCounterAbsObj (maxVal : ℕ) : AbsObj where
  State := ℕ
  init := 0
  Op := CounterOp
  Resp := CounterResp
  step := fun cur op =>
    match op with
    | .inc => (min (cur + 1) maxVal, .ack)
    | .read => (cur, .readVal cur)

/-- Operations of a Fetch-and-Add (`FAA`) object over `ℕ`. -/
inductive FAAOp
  | faa (delta : ℕ)
  | read
  deriving DecidableEq, Repr

/-- Responses of a Fetch-and-Add (`FAA`) object over `ℕ`. -/
inductive FAAResp
  | prevVal (val : ℕ)
  | readVal (val : ℕ)
  deriving DecidableEq, Repr

/-- Fetch-and-Add (`FAA`) abstract object over `ℕ`, initialized to `0`. -/
def faaAbsObj : AbsObj where
  State := ℕ
  init := 0
  Op := FAAOp
  Resp := FAAResp
  step := fun cur op =>
    match op with
    | .faa d => (cur + d, .prevVal cur)
    | .read => (cur, .readVal cur)

/-- Operations of a FIFO queue over `Val`. -/
inductive QueueOp (Val : Type)
  | enq (val : Val)
  | deq
  deriving DecidableEq, Repr

/-- Responses of a FIFO queue over `Val`. -/
inductive QueueResp (Val : Type)
  | ack
  | deqVal (val : Option Val)
  deriving DecidableEq, Repr

/-- FIFO queue abstract object over `Val`, initialized to `[]`. -/
def queueAbsObj (Val : Type) : AbsObj where
  State := List Val
  init := []
  Op := QueueOp Val
  Resp := QueueResp Val
  step := fun cur op =>
    match op with
    | .enq v => (cur ++ [v], .ack)
    | .deq =>
        match cur with
        | [] => ([], .deqVal none)
        | x :: xs => (xs, .deqVal (some x))

/-- Instantiate a read/write register over finite `Val` as an `Ovens22ScannableSpaceCore.BaseObj`. -/
def rwBaseObj (Val : Type) [Fintype Val] [DecidableEq Val] (vInit : Val) : BaseObj where
  Dom := Val
  fintypeDom := inferInstance
  decEqDom := inferInstance
  init := vInit
  Prim := RWOp Val
  Resp := RWOutcome Val
  spec := applyRW

/-- Instantiate a CAS object over finite `Val` as an `Ovens22ScannableSpaceCore.BaseObj`. -/
def casBaseObj (Val : Type) [Fintype Val] [DecidableEq Val] (vInit : Val) : BaseObj where
  Dom := Val
  fintypeDom := inferInstance
  decEqDom := inferInstance
  init := vInit
  Prim := RMWOp Val
  Resp := RMWOutcome Val
  spec := applyRMW

/-- Exact bit-lower-bound bridge via `ChenWei16RegisterModelCore.ceilLog2`:
for `1 ≤ N`, `2 ^ (N - 1) ≤ M` implies `N - 1 ≤ ceilLog2 M`. -/
theorem sub_one_le_ceilLog2_of_pow_le {N M : ℕ} (hN : 1 ≤ N) (hpow : 2 ^ (N - 1) ≤ M) :
    N - 1 ≤ ceilLog2 M := by
  by_cases h1 : N = 1
  · subst h1; simp
  · have hM2 : 2 ≤ M := by
      have h2 : 2 ^ 1 ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    by_contra hlt
    have hle : ceilLog2 M ≤ N - 2 := by omega
    have hM : M ≤ 2 ^ ceilLog2 M := le_two_pow_ceilLog2 M
    have hpow2 : 2 ^ ceilLog2 M ≤ 2 ^ (N - 2) := Nat.pow_le_pow_right (by decide) hle
    have hltpow : 2 ^ (N - 2) < 2 ^ (N - 1) := by
      have hexp : N - 1 = (N - 2) + 1 := by omega
      rw [hexp, pow_succ]
      have hpos : 0 < 2 ^ (N - 2) := Nat.pow_pos (by decide)
      omega
    omega

/-- `rwBaseObj` domain cardinality equals `Fintype.card Val`. -/
theorem card_rwBaseObj (Val : Type) [Fintype Val] [DecidableEq Val] (vInit : Val) :
    @Fintype.card (rwBaseObj Val vInit).Dom (rwBaseObj Val vInit).fintypeDom = Fintype.card Val :=
  rfl

/-- `casBaseObj` domain cardinality equals `Fintype.card Val`. -/
theorem card_casBaseObj (Val : Type) [Fintype Val] [DecidableEq Val] (vInit : Val) :
    @Fintype.card (casBaseObj Val vInit).Dom (casBaseObj Val vInit).fintypeDom = Fintype.card Val :=
  rfl

end AbsObjSec

/-! ## Section 2: Private-Cache Crash-Recovery Execution Model -/

section CrashRecoveryModel

/-- Outcome returned by an operation or recovery function: either `fail` (recovery inferred the
crashed operation was not linearized) or `ok r` (operation or recovery returned `r`). -/
inductive RecOutcome (Resp : Type)
  | fail
  | ok (resp : Resp)
  deriving DecidableEq, Repr

/-- Atomic step effect executed by a process in either normal operation mode or recovery mode.
Each atomic step touches either shared NVM + volatile local state (`.shared`), private NVM +
volatile local state (`.priv`), volatile local state alone (`.localStep`), or completes and
returns an outcome (`.ret`). -/
inductive StepAction (Shared PrivNVM Local PC RespOut : Type)
  | shared (fn : Shared → Local → Shared × Local × PC)
  | priv (fn : PrivNVM → Local → PrivNVM × Local × PC)
  | localStep (fn : Local → Local × PC)
  | ret (res : Local → RespOut)

/-- Check whether a `StepAction` accesses shared memory (`.shared _`). -/
def StepAction.isShared {Shared PrivNVM Local PC RespOut : Type} :
    StepAction Shared PrivNVM Local PC RespOut → Bool
  | .shared _ => true
  | _ => false

/-- Asynchronous `N`-process recoverable shared-memory implementation of an abstract object `O`
in the private-cache crash-recovery model. -/
structure RecImpl (N : ℕ) (O : AbsObj) where
  -- Shared non-volatile state (`Shared`).
  Shared : Type
  -- Per-process private non-volatile state (`PrivNVM`).
  PrivNVM : Type
  -- Per-process volatile local state (`Local`, reset to `initLocal` on crash).
  Local : Type
  -- Program counter / control location (`PC`, lost on crash).
  PC : Type
  -- Additional argument type passed on operation invocation (e.g., `Unit` if none).
  Arg : Type
  -- Initial shared NVM state.
  initShared : Shared
  -- Initial per-process private NVM state.
  initPrivNVM : PrivNVM
  -- Initial/post-crash volatile local state.
  initLocal : Local
  -- Entry program counter for normal operation execution.
  opInitPC : PC
  -- Entry program counter for recovery execution (`Op.Recover`).
  recInitPC : PC
  -- Optional external shared-NVM write performed between invocations (upon invoking `op`).
  onInvokeShared : Fin N → O.Op → Arg → Shared → Shared
  -- Optional external private-NVM write performed between invocations (upon invoking `op`).
  onInvokePriv : Fin N → O.Op → Arg → PrivNVM → PrivNVM
  -- One atomic step of normal operation execution.
  opStep : Fin N → O.Op → Arg → PC → Local → StepAction Shared PrivNVM Local PC O.Resp
  -- One atomic step of recovery execution (`Op.Recover`).
  recStep : Fin N → O.Op → Arg → PC → Local →
    StepAction Shared PrivNVM Local PC (RecOutcome O.Resp)

/-- Execution status of a process `p : Fin N`, carrying ghost operation identifier `opId`.
`opStep` and `recStep` do not depend on `opId`. -/
inductive ProcStatus (Op Arg PC : Type)
  | idle
  | running (op : Op) (arg : Arg) (opId : ℕ) (pc : PC)
  | crashed (op : Op) (arg : Arg) (opId : ℕ)
  | recovering (op : Op) (arg : Arg) (opId : ℕ) (pc : PC)
  deriving DecidableEq, Repr

/-- Check whether a process status is `idle`. -/
def ProcStatus.isIdle {Op Arg PC : Type} : ProcStatus Op Arg PC → Bool
  | .idle => true
  | _ => false

/-- Check whether a process status is `crashed`. -/
def ProcStatus.isCrashed {Op Arg PC : Type} : ProcStatus Op Arg PC → Bool
  | .crashed _ _ _ => true
  | _ => false

/-- Visible (implementation-accessible) projection of `ProcStatus`, erasing the ghost `opId`. -/
inductive VisibleProcStatus (Op Arg PC : Type)
  | idle
  | running (op : Op) (arg : Arg) (pc : PC)
  | crashed (op : Op) (arg : Arg)
  | recovering (op : Op) (arg : Arg) (pc : PC)
  deriving DecidableEq, Repr

/-- Project `ProcStatus` onto `VisibleProcStatus` by forgetting `opId`. -/
def ProcStatus.visible {Op Arg PC : Type} : ProcStatus Op Arg PC → VisibleProcStatus Op Arg PC
  | .idle => .idle
  | .running op arg _ pc => .running op arg pc
  | .crashed op arg _ => .crashed op arg
  | .recovering op arg _ pc => .recovering op arg pc

/-- Project `ProcStatus` onto its crashed-visible status (forgetting volatile `pc` and `opId`). -/
def ProcStatus.afterCrashVisible {Op Arg PC : Type} :
    ProcStatus Op Arg PC → VisibleProcStatus Op Arg PC
  | .idle => .idle
  | .running op arg _ _ => .crashed op arg
  | .crashed op arg _ => .crashed op arg
  | .recovering op arg _ _ => .crashed op arg

/-- Extract the active/crashed/recovering `opId` of process `p`, if any. -/
def ProcStatus.opId? {Op Arg PC : Type} : ProcStatus Op Arg PC → Option ℕ
  | .idle => none
  | .running _ _ id _ => some id
  | .crashed _ _ id => some id
  | .recovering _ _ id _ => some id

/-- System configuration of a recoverable implementation `A`. -/
structure RecConfig {N : ℕ} {O : AbsObj} (A : RecImpl N O) where
  -- Current shared non-volatile memory state.
  shared : A.Shared
  -- Per-process private non-volatile memory state.
  priv : Fin N → A.PrivNVM
  -- Per-process volatile local variables.
  localVar : Fin N → A.Local
  -- Per-process control status.
  status : Fin N → ProcStatus O.Op A.Arg A.PC

/-- Initial system configuration of `A`. -/
def initRecConfig {N : ℕ} {O : AbsObj} (A : RecImpl N O) : RecConfig A where
  shared := A.initShared
  priv := fun _ => A.initPrivNVM
  localVar := fun _ => A.initLocal
  status := fun _ => .idle

/-- Ghost history record for one invoked operation instance. -/
structure OpHistEntry (Op Resp : Type) where
  -- Unique invocation index in the execution (`0, 1, ...`).
  id : ℕ
  -- Process index (`p.val`) that invoked this operation.
  proc : ℕ
  -- Abstract operation invoked.
  op : Op
  -- Step timestamp at invocation.
  invTime : ℕ
  -- Completion outcome (`none` while pending/crashed, `some (.ok r)` or `some .fail` once complete).
  outcome : Option (RecOutcome Resp)
  -- Step timestamp immediately after completion (`none` while incomplete).
  endTime : Option ℕ
  deriving DecidableEq, Repr

/-- Full execution state pairing the implementation configuration `cfg` with the ghost history
`hist` and discrete step clock `time`. -/
structure ExecState {N : ℕ} {O : AbsObj} (A : RecImpl N O) where
  -- System configuration.
  cfg : RecConfig A
  -- List of invoked operations in invocation order.
  hist : List (OpHistEntry O.Op O.Resp)
  -- Current discrete event counter.
  time : ℕ

/-- Initial execution state of `A`. -/
def initExecState {N : ℕ} {O : AbsObj} (A : RecImpl N O) : ExecState A where
  cfg := initRecConfig A
  hist := []
  time := 0

/-- Scheduler event in the crash-recovery asynchronous shared-memory model. -/
inductive SchedEvent (N : ℕ) (Op Arg : Type)
  | inv (p : Fin N) (op : Op) (arg : Arg)
  | step (p : Fin N)
  | crash
  | recover (p : Fin N)
  deriving DecidableEq, Repr

/-- Process index associated with a scheduler event, or `none` for system-wide `.crash`. -/
def SchedEvent.proc? {N : ℕ} {Op Arg : Type} : SchedEvent N Op Arg → Option (Fin N)
  | .inv p _ _ => some p
  | .step p => some p
  | .crash => none
  | .recover p => some p

/-- Apply one `StepAction` for process `p` using response handler `wrapOut`, updating `cfg`,
`hist`, and `time`. -/
def applyStepAction {N : ℕ} {O : AbsObj} (A : RecImpl N O) (st : ExecState A) (p : Fin N)
    (opId : ℕ) (mkStatus : A.PC → ProcStatus O.Op A.Arg A.PC)
    {RespOut : Type} (wrapOut : RespOut → RecOutcome O.Resp)
    (act : StepAction A.Shared A.PrivNVM A.Local A.PC RespOut) : ExecState A :=
  match act with
  | .shared fn =>
      let (sh', loc', pc') := fn st.cfg.shared (st.cfg.localVar p)
      { cfg :=
          { shared := sh'
            priv := st.cfg.priv
            localVar := Function.update st.cfg.localVar p loc'
            status := Function.update st.cfg.status p (mkStatus pc') }
        hist := st.hist
        time := st.time + 1 }
  | .priv fn =>
      let (pv', loc', pc') := fn (st.cfg.priv p) (st.cfg.localVar p)
      { cfg :=
          { shared := st.cfg.shared
            priv := Function.update st.cfg.priv p pv'
            localVar := Function.update st.cfg.localVar p loc'
            status := Function.update st.cfg.status p (mkStatus pc') }
        hist := st.hist
        time := st.time + 1 }
  | .localStep fn =>
      let (loc', pc') := fn (st.cfg.localVar p)
      { cfg :=
          { shared := st.cfg.shared
            priv := st.cfg.priv
            localVar := Function.update st.cfg.localVar p loc'
            status := Function.update st.cfg.status p (mkStatus pc') }
        hist := st.hist
        time := st.time + 1 }
  | .ret res =>
      let out := wrapOut (res (st.cfg.localVar p))
      let hist' :=
        match st.hist[opId]? with
        | some e => st.hist.set opId { e with outcome := some out, endTime := some (st.time + 1) }
        | none => st.hist
      { cfg :=
          { shared := st.cfg.shared
            priv := st.cfg.priv
            localVar := st.cfg.localVar
            status := Function.update st.cfg.status p .idle }
        hist := hist'
        time := st.time + 1 }

/-- Execute one scheduler event if valid in `st`; returns `none` if the event precondition
fails (`inv` when not idle, `step` when idle/crashed, `rec` when not crashed). -/
def execEvent {N : ℕ} {O : AbsObj} (A : RecImpl N O) (st : ExecState A) :
    SchedEvent N O.Op A.Arg → Option (ExecState A)
  | .inv p op arg =>
      match st.cfg.status p with
      | .idle =>
          let newId := st.hist.length
          let entry : OpHistEntry O.Op O.Resp := ⟨newId, p.val, op, st.time, none, none⟩
          some
            { cfg :=
                { shared := A.onInvokeShared p op arg st.cfg.shared
                  priv := Function.update st.cfg.priv p (A.onInvokePriv p op arg (st.cfg.priv p))
                  localVar := Function.update st.cfg.localVar p A.initLocal
                  status := Function.update st.cfg.status p (.running op arg newId A.opInitPC) }
              hist := st.hist ++ [entry]
              time := st.time + 1 }
      | _ => none
  | .step p =>
      match st.cfg.status p with
      | .running op arg opId pc =>
          some (applyStepAction A st p opId (.running op arg opId) .ok
            (A.opStep p op arg pc (st.cfg.localVar p)))
      | .recovering op arg opId pc =>
          some (applyStepAction A st p opId (.recovering op arg opId) id
            (A.recStep p op arg pc (st.cfg.localVar p)))
      | _ => none
  | .crash =>
      some
        { cfg :=
            { shared := st.cfg.shared
              priv := st.cfg.priv
              localVar := fun _ => A.initLocal
              status := fun q =>
                match st.cfg.status q with
                | .idle => .idle
                | .running op arg opId _ => .crashed op arg opId
                | .crashed op arg opId => .crashed op arg opId
                | .recovering op arg opId _ => .crashed op arg opId }
          hist := st.hist
          time := st.time + 1 }
  | .recover p =>
      match st.cfg.status p with
      | .crashed op arg opId =>
          some
            { cfg :=
                { shared := st.cfg.shared
                  priv := st.cfg.priv
                  localVar := Function.update st.cfg.localVar p A.initLocal
                  status := Function.update st.cfg.status p (.recovering op arg opId A.recInitPC) }
              hist := st.hist
              time := st.time + 1 }
      | _ => none

/-- Execute a finite list of scheduler events starting from `st`. -/
def runSched {N : ℕ} {O : AbsObj} (A : RecImpl N O) :
    ExecState A → List (SchedEvent N O.Op A.Arg) → Option (ExecState A)
  | st, [] => some st
  | st, ev :: rest =>
      match execEvent A st ev with
      | none => none
      | some st' => runSched A st' rest

/-- Append law for `runSched`. -/
theorem runSched_append {N : ℕ} {O : AbsObj} (A : RecImpl N O) (st : ExecState A)
    (s₁ s₂ : List (SchedEvent N O.Op A.Arg)) :
    runSched A st (s₁ ++ s₂) =
      match runSched A st s₁ with
      | none => none
      | some st' => runSched A st' s₂ := by
  induction s₁ generalizing st with
  | nil => rfl
  | cons ev s₁ ih =>
      simp only [List.cons_append, runSched]
      cases execEvent A st ev with
      | none => rfl
      | some st₁ => exact ih st₁

/-- Extract the intermediate state from `runSched A st (s₁ ++ s₂) = some st''`. -/
theorem runSched_append_some {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st st'' : ExecState A}
    {s₁ s₂ : List (SchedEvent N O.Op A.Arg)} (h : runSched A st (s₁ ++ s₂) = some st'') :
    ∃ st', runSched A st s₁ = some st' ∧ runSched A st' s₂ = some st'' := by
  rw [runSched_append] at h
  cases h₁ : runSched A st s₁ with
  | none => rw [h₁] at h; cases h
  | some st' => rw [h₁] at h; exact ⟨st', rfl, h⟩

/-- Reachability of an execution state `st` from `initExecState A` along schedule `s`. -/
def ReachableVia {N : ℕ} {O : AbsObj} (A : RecImpl N O) (s : List (SchedEvent N O.Op A.Arg))
    (st : ExecState A) : Prop :=
  runSched A (initExecState A) s = some st

/-- Reachability of an execution state `st` from `initExecState A`. -/
def Reachable {N : ℕ} {O : AbsObj} (A : RecImpl N O) (st : ExecState A) : Prop :=
  ∃ s, ReachableVia A s st

/-- Reachability of `st` via a crash-free schedule `s`. -/
def CrashFreeReachableVia {N : ℕ} {O : AbsObj} (A : RecImpl N O)
    (s : List (SchedEvent N O.Op A.Arg)) (st : ExecState A) : Prop :=
  .crash ∉ s ∧ ReachableVia A s st

/-- Crash-free reachability from `initExecState A`. -/
def CrashFreeReachable {N : ℕ} {O : AbsObj} (A : RecImpl N O) (st : ExecState A) : Prop :=
  ∃ s, CrashFreeReachableVia A s st

/-- `CrashFreeReachable` implies `Reachable`. -/
theorem CrashFreeReachable.toReachable {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st : ExecState A}
    (h : CrashFreeReachable A st) : Reachable A st :=
  let ⟨s, _, hs⟩ := h
  ⟨s, hs⟩

/-- Extending a reachable state by a valid schedule yields a reachable state. -/
theorem Reachable.extend {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st st' : ExecState A}
    {s : List (SchedEvent N O.Op A.Arg)} (h : Reachable A st)
    (hs : runSched A st s = some st') : Reachable A st' := by
  rcases h with ⟨s₀, hs₀⟩
  refine ⟨s₀ ++ s, ?_⟩
  rw [ReachableVia, runSched_append, hs₀]
  exact hs

/-- Extending a crash-free reachable state by a crash-free schedule yields a crash-free reachable
state. -/
theorem CrashFreeReachable.extend {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st st' : ExecState A}
    {s : List (SchedEvent N O.Op A.Arg)} (h : CrashFreeReachable A st) (hcf : .crash ∉ s)
    (hs : runSched A st s = some st') : CrashFreeReachable A st' := by
  rcases h with ⟨s₀, hcf₀, hs₀⟩
  refine ⟨s₀ ++ s, ?_, ?_⟩
  · simp [hcf₀, hcf]
  · rw [ReachableVia, runSched_append, hs₀]
    exact hs

/-- Extract shared-memory accesses from a schedule `s` starting at `st` into a list of
`AspnesHT18AbortableLockCore.SharedStep` records using a step-level object/kind classifier. -/
def execSharedSteps {N : ℕ} {O : AbsObj} {Obj : Type} (A : RecImpl N O)
    (classify : Fin N → O.Op → A.Arg → Bool → A.PC → A.Local → Option (Obj × OpKind)) :
    ExecState A → List (SchedEvent N O.Op A.Arg) → List (SharedStep (Fin N) Obj)
  | _, [] => []
  | st, ev :: rest =>
      let stepEntry :=
        match ev with
        | .step p =>
            match st.cfg.status p with
            | .running op arg _ pc =>
                match classify p op arg false pc (st.cfg.localVar p) with
                | some (obj, k) => [⟨p, obj, k⟩]
                | none => []
            | .recovering op arg _ pc =>
                match classify p op arg true pc (st.cfg.localVar p) with
                | some (obj, k) => [⟨p, obj, k⟩]
                | none => []
            | _ => []
        | _ => []
      match execEvent A st ev with
      | none => stepEntry
      | some st' => stepEntry ++ execSharedSteps A classify st' rest

/-- Any finite-object `RecImpl` execution incurs allocate-on-use space at most
`Fintype.card Obj`. -/
theorem allocateOnUseSpace_execSharedSteps_le {N : ℕ} {O : AbsObj} {Obj : Type}
    [DecidableEq Obj] [Fintype Obj] (A : RecImpl N O)
    (classify : Fin N → O.Op → A.Arg → Bool → A.PC → A.Local → Option (Obj × OpKind))
    (st : ExecState A) (s : List (SchedEvent N O.Op A.Arg)) :
    allocateOnUseSpace (execSharedSteps A classify st s) ≤ Fintype.card Obj :=
  allocateOnUseSpace_le_fintype_card (execSharedSteps A classify st s)

/-- Well-formedness invariant linking `ExecState.cfg`, `hist`, and `time`. -/
structure WellFormedState {N : ℕ} {O : AbsObj} (A : RecImpl N O) (st : ExecState A) : Prop where
  -- Every history entry records its exact index, valid timing, and completion time `≤ st.time`.
  hist_valid : ∀ (i : ℕ) (hi : i < st.hist.length),
    (st.hist[i]).id = i ∧
    (st.hist[i]).invTime < st.time ∧
    (∀ et, (st.hist[i]).endTime = some et →
      (st.hist[i]).invTime < et ∧ et ≤ st.time ∧ (st.hist[i]).outcome.isSome)
  -- Every active/crashed/recovering process points to a valid incomplete history entry.
  status_valid : ∀ p : Fin N,
    match st.cfg.status p with
    | .idle => True
    | .running op _ id _ => ∃ hi : id < st.hist.length,
        (st.hist[id]).proc = p.val ∧ (st.hist[id]).op = op ∧ (st.hist[id]).endTime = none
    | .crashed op _ id => ∃ hi : id < st.hist.length,
        (st.hist[id]).proc = p.val ∧ (st.hist[id]).op = op ∧ (st.hist[id]).endTime = none
    | .recovering op _ id _ => ∃ hi : id < st.hist.length,
        (st.hist[id]).proc = p.val ∧ (st.hist[id]).op = op ∧ (st.hist[id]).endTime = none
  -- Distinct active/crashed/recovering processes hold distinct `opId`s.
  active_inj : ∀ p q : Fin N,
    match st.cfg.status p, st.cfg.status q with
    | .running _ _ id₁ _, .running _ _ id₂ _ => id₁ = id₂ → p = q
    | .running _ _ id₁ _, .crashed _ _ id₂ => id₁ = id₂ → p = q
    | .running _ _ id₁ _, .recovering _ _ id₂ _ => id₁ = id₂ → p = q
    | .crashed _ _ id₁, .running _ _ id₂ _ => id₁ = id₂ → p = q
    | .crashed _ _ id₁, .crashed _ _ id₂ => id₁ = id₂ → p = q
    | .crashed _ _ id₁, .recovering _ _ id₂ _ => id₁ = id₂ → p = q
    | .recovering _ _ id₁ _, .running _ _ id₂ _ => id₁ = id₂ → p = q
    | .recovering _ _ id₁ _, .crashed _ _ id₂ => id₁ = id₂ → p = q
    | .recovering _ _ id₁ _, .recovering _ _ id₂ _ => id₁ = id₂ → p = q
    | _, _ => True

/-- `initExecState A` satisfies `WellFormedState`. -/
theorem wellFormed_init {N : ℕ} {O : AbsObj} (A : RecImpl N O) :
    WellFormedState A (initExecState A) where
  hist_valid i hi := by simp [initExecState] at hi
  status_valid p := by simp [initExecState, initRecConfig]
  active_inj p q := by simp [initExecState, initRecConfig]

/-- Auxiliary lemma: `applyStepAction` preserves `WellFormedState`. -/
private theorem applyStepAction_wellFormed {N : ℕ} {O : AbsObj} (A : RecImpl N O)
    (st : ExecState A) (hwf : WellFormedState A st) (p : Fin N) (op : O.Op)
    (opId : ℕ)
    (hopId : match st.cfg.status p with
      | .running op' _ id' _ => op' = op ∧ id' = opId
      | .recovering op' _ id' _ => op' = op ∧ id' = opId
      | _ => False)
    (mkStatus : A.PC → ProcStatus O.Op A.Arg A.PC)
    (hmkEntry : ∀ pc, match mkStatus pc with
      | .idle => True
      | .running op' _ id' _ => op' = op ∧ id' = opId
      | .crashed op' _ id' => op' = op ∧ id' = opId
      | .recovering op' _ id' _ => op' = op ∧ id' = opId)
    {RespOut : Type} (wrapOut : RespOut → RecOutcome O.Resp)
    (act : StepAction A.Shared A.PrivNVM A.Local A.PC RespOut) :
    WellFormedState A (applyStepAction A st p opId mkStatus wrapOut act) := by
  have hsv := hwf.status_valid p
  have hopIdBound : ∃ hi : opId < st.hist.length,
      (st.hist[opId]).proc = p.val ∧ (st.hist[opId]).op = op ∧ (st.hist[opId]).endTime = none := by
    cases hst : st.cfg.status p with
    | idle => simp [hst] at hopId
    | crashed _ _ _ => simp [hst] at hopId
    | running op' arg' id' pc' =>
        simp only [hst] at hopId hsv
        rcases hopId with ⟨rfl, rfl⟩
        exact hsv
    | recovering op' arg' id' pc' =>
        simp only [hst] at hopId hsv
        rcases hopId with ⟨rfl, rfl⟩
        exact hsv
  have hst_id : (st.cfg.status p).opId? = some opId := by
    cases hst : st.cfg.status p <;> simp [hst] at hopId <;> simp [ProcStatus.opId?, hopId.2]
  rcases hopIdBound with ⟨hid_lt, hid_proc, hid_op, hid_end⟩
  cases act with
  | shared fn =>
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have ⟨h1, h2, h3⟩ := hwf.hist_valid i hi
        exact ⟨h1, Nat.lt_succ_of_lt h2, fun et het =>
          let ⟨a, b, c⟩ := h3 et het
          ⟨a, Nat.le_succ_of_le b, c⟩⟩
      · intro q
        by_cases hqp : q = p
        · subst hqp
          simp only [applyStepAction, Function.update_self]
          have hmk' := hmkEntry (fn st.cfg.shared (st.cfg.localVar q)).2.2
          cases hms : mkStatus (fn st.cfg.shared (st.cfg.localVar q)).2.2 <;>
            simp [hms] at hmk' ⊢
          all_goals rcases hmk' with ⟨rfl, rfl⟩; exact ⟨hid_lt, hid_proc, hid_op, hid_end⟩
        · simp only [applyStepAction, Function.update_of_ne hqp]
          exact hwf.status_valid q
      · intro q₁ q₂
        have hinj := hwf.active_inj q₁ q₂
        by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
        · subst h1 h2; simp only [applyStepAction, Function.update_self]
          cases mkStatus _ <;> simp
        · subst h1
          simp only [applyStepAction, Function.update_self, Function.update_of_ne h2]
          have hmk' := hmkEntry (fn st.cfg.shared (st.cfg.localVar q₁)).2.2
          cases hsq1 : st.cfg.status q₁ <;> cases hsq2 : st.cfg.status q₂ <;>
            cases hms : mkStatus (fn st.cfg.shared (st.cfg.localVar q₁)).2.2 <;>
            simp [hsq1, hsq2, hms, ProcStatus.opId?] at hst_id hinj hmk' ⊢
          all_goals subst hst_id; rcases hmk' with ⟨_, rfl⟩; exact hinj
        · subst h2
          simp only [applyStepAction, Function.update_self, Function.update_of_ne h1]
          have hmk' := hmkEntry (fn st.cfg.shared (st.cfg.localVar q₂)).2.2
          cases hsq1 : st.cfg.status q₁ <;> cases hsq2 : st.cfg.status q₂ <;>
            cases hms : mkStatus (fn st.cfg.shared (st.cfg.localVar q₂)).2.2 <;>
            simp [hsq1, hsq2, hms, ProcStatus.opId?] at hst_id hinj hmk' ⊢
          all_goals subst hst_id; rcases hmk' with ⟨_, rfl⟩; exact hinj
        · simp only [applyStepAction, Function.update_of_ne h1, Function.update_of_ne h2]
          exact hinj
  | priv fn =>
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have ⟨h1, h2, h3⟩ := hwf.hist_valid i hi
        exact ⟨h1, Nat.lt_succ_of_lt h2, fun et het =>
          let ⟨a, b, c⟩ := h3 et het
          ⟨a, Nat.le_succ_of_le b, c⟩⟩
      · intro q
        by_cases hqp : q = p
        · subst hqp
          simp only [applyStepAction, Function.update_self]
          have hmk' := hmkEntry (fn (st.cfg.priv q) (st.cfg.localVar q)).2.2
          cases hms : mkStatus (fn (st.cfg.priv q) (st.cfg.localVar q)).2.2 <;>
            simp [hms] at hmk' ⊢
          all_goals rcases hmk' with ⟨rfl, rfl⟩; exact ⟨hid_lt, hid_proc, hid_op, hid_end⟩
        · simp only [applyStepAction, Function.update_of_ne hqp]
          exact hwf.status_valid q
      · intro q₁ q₂
        have hinj := hwf.active_inj q₁ q₂
        by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
        · subst h1 h2; simp only [applyStepAction, Function.update_self]
          cases mkStatus _ <;> simp
        · subst h1
          simp only [applyStepAction, Function.update_self, Function.update_of_ne h2]
          have hmk' := hmkEntry (fn (st.cfg.priv q₁) (st.cfg.localVar q₁)).2.2
          cases hsq1 : st.cfg.status q₁ <;> cases hsq2 : st.cfg.status q₂ <;>
            cases hms : mkStatus (fn (st.cfg.priv q₁) (st.cfg.localVar q₁)).2.2 <;>
            simp [hsq1, hsq2, hms, ProcStatus.opId?] at hst_id hinj hmk' ⊢
          all_goals subst hst_id; rcases hmk' with ⟨_, rfl⟩; exact hinj
        · subst h2
          simp only [applyStepAction, Function.update_self, Function.update_of_ne h1]
          have hmk' := hmkEntry (fn (st.cfg.priv q₂) (st.cfg.localVar q₂)).2.2
          cases hsq1 : st.cfg.status q₁ <;> cases hsq2 : st.cfg.status q₂ <;>
            cases hms : mkStatus (fn (st.cfg.priv q₂) (st.cfg.localVar q₂)).2.2 <;>
            simp [hsq1, hsq2, hms, ProcStatus.opId?] at hst_id hinj hmk' ⊢
          all_goals subst hst_id; rcases hmk' with ⟨_, rfl⟩; exact hinj
        · simp only [applyStepAction, Function.update_of_ne h1, Function.update_of_ne h2]
          exact hinj
  | localStep fn =>
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have ⟨h1, h2, h3⟩ := hwf.hist_valid i hi
        exact ⟨h1, Nat.lt_succ_of_lt h2, fun et het =>
          let ⟨a, b, c⟩ := h3 et het
          ⟨a, Nat.le_succ_of_le b, c⟩⟩
      · intro q
        by_cases hqp : q = p
        · subst hqp
          simp only [applyStepAction, Function.update_self]
          have hmk' := hmkEntry (fn (st.cfg.localVar q)).2
          cases hms : mkStatus (fn (st.cfg.localVar q)).2 <;>
            simp [hms] at hmk' ⊢
          all_goals rcases hmk' with ⟨rfl, rfl⟩; exact ⟨hid_lt, hid_proc, hid_op, hid_end⟩
        · simp only [applyStepAction, Function.update_of_ne hqp]
          exact hwf.status_valid q
      · intro q₁ q₂
        have hinj := hwf.active_inj q₁ q₂
        by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
        · subst h1 h2; simp only [applyStepAction, Function.update_self]
          cases mkStatus _ <;> simp
        · subst h1
          simp only [applyStepAction, Function.update_self, Function.update_of_ne h2]
          have hmk' := hmkEntry (fn (st.cfg.localVar q₁)).2
          cases hsq1 : st.cfg.status q₁ <;> cases hsq2 : st.cfg.status q₂ <;>
            cases hms : mkStatus (fn (st.cfg.localVar q₁)).2 <;>
            simp [hsq1, hsq2, hms, ProcStatus.opId?] at hst_id hinj hmk' ⊢
          all_goals subst hst_id; rcases hmk' with ⟨_, rfl⟩; exact hinj
        · subst h2
          simp only [applyStepAction, Function.update_self, Function.update_of_ne h1]
          have hmk' := hmkEntry (fn (st.cfg.localVar q₂)).2
          cases hsq1 : st.cfg.status q₁ <;> cases hsq2 : st.cfg.status q₂ <;>
            cases hms : mkStatus (fn (st.cfg.localVar q₂)).2 <;>
            simp [hsq1, hsq2, hms, ProcStatus.opId?] at hst_id hinj hmk' ⊢
          all_goals subst hst_id; rcases hmk' with ⟨_, rfl⟩; exact hinj
        · simp only [applyStepAction, Function.update_of_ne h1, Function.update_of_ne h2]
          exact hinj
  | ret res =>
      have hget : st.hist[opId]? = some st.hist[opId] := List.getElem?_eq_getElem hid_lt
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        simp only [applyStepAction, hget, List.length_set] at hi ⊢
        have ⟨h1, h2, h3⟩ := hwf.hist_valid i hi
        by_cases hiid : i = opId
        · subst hiid
          simp only [List.getElem_set_self]
          refine ⟨h1, Nat.lt_succ_of_lt h2, ?_⟩
          intro et het
          cases het
          exact ⟨Nat.lt_succ_of_lt h2, le_rfl, rfl⟩
        · simp only [List.getElem_set_ne (Ne.symm hiid)]
          exact ⟨h1, Nat.lt_succ_of_lt h2, fun et het =>
            let ⟨a, b, c⟩ := h3 et het
            ⟨a, Nat.le_succ_of_le b, c⟩⟩
      · intro q
        by_cases hqp : q = p
        · subst hqp
          simp [applyStepAction]
        · have hsq := hwf.status_valid q
          simp only [applyStepAction, hget, Function.update_of_ne hqp, List.length_set]
          cases hsq' : st.cfg.status q with
          | idle => trivial
          | running opq argq idq pcq =>
              simp only [hsq'] at hsq
              rcases hsq with ⟨hq_lt, hq_p, hq_op, hq_end⟩
              have hne : idq ≠ opId := by
                intro heq
                have hinj := hwf.active_inj q p
                cases hsp : st.cfg.status p <;>
                  simp [hsq', hsp, ProcStatus.opId?] at hst_id hinj
                all_goals subst hst_id; exact hqp (hinj heq)
              refine ⟨hq_lt, ?_⟩
              simp [List.getElem_set_ne hne.symm, hq_p, hq_op, hq_end]
          | crashed opq argq idq =>
              simp only [hsq'] at hsq
              rcases hsq with ⟨hq_lt, hq_p, hq_op, hq_end⟩
              have hne : idq ≠ opId := by
                intro heq
                have hinj := hwf.active_inj q p
                cases hsp : st.cfg.status p <;>
                  simp [hsq', hsp, ProcStatus.opId?] at hst_id hinj
                all_goals subst hst_id; exact hqp (hinj heq)
              refine ⟨hq_lt, ?_⟩
              simp [List.getElem_set_ne hne.symm, hq_p, hq_op, hq_end]
          | recovering opq argq idq pcq =>
              simp only [hsq'] at hsq
              rcases hsq with ⟨hq_lt, hq_p, hq_op, hq_end⟩
              have hne : idq ≠ opId := by
                intro heq
                have hinj := hwf.active_inj q p
                cases hsp : st.cfg.status p <;>
                  simp [hsq', hsp, ProcStatus.opId?] at hst_id hinj
                all_goals subst hst_id; exact hqp (hinj heq)
              refine ⟨hq_lt, ?_⟩
              simp [List.getElem_set_ne hne.symm, hq_p, hq_op, hq_end]
      · intro q₁ q₂
        by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
        · subst h1 h2; simp [applyStepAction]
        · subst h1; simp [applyStepAction, Function.update_of_ne h2]
        · subst h2; simp [applyStepAction, Function.update_of_ne h1]
        · simp only [applyStepAction, Function.update_of_ne h1, Function.update_of_ne h2]
          exact hwf.active_inj q₁ q₂

/-- `execEvent` preserves `WellFormedState`. -/
theorem execEvent_wellFormed {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st st' : ExecState A}
    {ev : SchedEvent N O.Op A.Arg} (hwf : WellFormedState A st) (hev : execEvent A st ev = some st') :
    WellFormedState A st' := by
  cases ev with
  | inv p op arg =>
      simp only [execEvent] at hev
      cases hsp : st.cfg.status p with
      | idle =>
          rw [hsp] at hev
          cases hev
          refine ⟨?_, ?_, ?_⟩
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < st.hist.length
            · rw [List.getElem_append_left hlt]
              have ⟨h1, h2, h3⟩ := hwf.hist_valid i hlt
              exact ⟨h1, Nat.lt_succ_of_lt h2, fun et het =>
                let ⟨a, b, c⟩ := h3 et het
                ⟨a, Nat.le_succ_of_le b, c⟩⟩
            · have hi_eq : i = st.hist.length := by omega
              subst hi_eq
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
              exact ⟨trivial, Nat.lt_succ_self _, fun et het => by cases het⟩
          · intro q
            by_cases hqp : q = p
            · subst hqp
              simp [Function.update_self]
            · simp only [Function.update_of_ne hqp, List.length_append, List.length_singleton]
              have hsq := hwf.status_valid q
              cases hsq' : st.cfg.status q with
              | idle => trivial
              | running opq argq idq pcq =>
                  simp only [hsq'] at hsq
                  rcases hsq with ⟨hq_lt, hq_p, hq_op, hq_end⟩
                  refine ⟨Nat.lt_succ_of_lt hq_lt, ?_⟩
                  simp [List.getElem_append_left hq_lt, hq_p, hq_op, hq_end]
              | crashed opq argq idq =>
                  simp only [hsq'] at hsq
                  rcases hsq with ⟨hq_lt, hq_p, hq_op, hq_end⟩
                  refine ⟨Nat.lt_succ_of_lt hq_lt, ?_⟩
                  simp [List.getElem_append_left hq_lt, hq_p, hq_op, hq_end]
              | recovering opq argq idq pcq =>
                  simp only [hsq'] at hsq
                  rcases hsq with ⟨hq_lt, hq_p, hq_op, hq_end⟩
                  refine ⟨Nat.lt_succ_of_lt hq_lt, ?_⟩
                  simp [List.getElem_append_left hq_lt, hq_p, hq_op, hq_end]
          · intro q₁ q₂
            by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
            · subst h1 h2; simp [Function.update_self]
            · subst h1; simp only [Function.update_self, Function.update_of_ne h2]
              have hsq2 := hwf.status_valid q₂
              cases hsq2' : st.cfg.status q₂ <;> simp [hsq2'] at hsq2 ⊢
              all_goals rcases hsq2 with ⟨hlt, _⟩; intro heq; omega
            · subst h2; simp only [Function.update_self, Function.update_of_ne h1]
              have hsq1 := hwf.status_valid q₁
              cases hsq1' : st.cfg.status q₁ <;> simp [hsq1'] at hsq1 ⊢
              all_goals rcases hsq1 with ⟨hlt, _⟩; intro heq; omega
            · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
              exact hwf.active_inj q₁ q₂
      | running _ _ _ _ => rw [hsp] at hev; cases hev
      | crashed _ _ _ => rw [hsp] at hev; cases hev
      | recovering _ _ _ _ => rw [hsp] at hev; cases hev
  | step p =>
      simp only [execEvent] at hev
      cases hsp : st.cfg.status p with
      | idle => rw [hsp] at hev; cases hev
      | crashed _ _ _ => rw [hsp] at hev; cases hev
      | running op arg opId pc =>
          rw [hsp] at hev
          cases hev
          exact applyStepAction_wellFormed A st hwf p op opId
            (by simp [hsp]) (.running op arg opId)
            (fun _ => ⟨rfl, rfl⟩) .ok _
      | recovering op arg opId pc =>
          rw [hsp] at hev
          cases hev
          exact applyStepAction_wellFormed A st hwf p op opId
            (by simp [hsp]) (.recovering op arg opId)
            (fun _ => ⟨rfl, rfl⟩) id _
  | crash =>
      simp only [execEvent] at hev
      cases hev
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have ⟨h1, h2, h3⟩ := hwf.hist_valid i hi
        exact ⟨h1, Nat.lt_succ_of_lt h2, fun et het =>
          let ⟨a, b, c⟩ := h3 et het
          ⟨a, Nat.le_succ_of_le b, c⟩⟩
      · intro q
        have hsq := hwf.status_valid q
        cases hsq' : st.cfg.status q <;> simp only [hsq'] at hsq ⊢
        all_goals exact hsq
      · intro q₁ q₂
        have hinj := hwf.active_inj q₁ q₂
        cases hq1 : st.cfg.status q₁ <;> cases hq2 : st.cfg.status q₂ <;>
          simp only [hq1, hq2] at hinj ⊢
        all_goals exact hinj
  | recover p =>
      simp only [execEvent] at hev
      cases hsp : st.cfg.status p with
      | crashed op arg opId =>
          rw [hsp] at hev
          cases hev
          refine ⟨?_, ?_, ?_⟩
          · intro i hi
            have ⟨h1, h2, h3⟩ := hwf.hist_valid i hi
            exact ⟨h1, Nat.lt_succ_of_lt h2, fun et het =>
              let ⟨a, b, c⟩ := h3 et het
              ⟨a, Nat.le_succ_of_le b, c⟩⟩
          · intro q
            by_cases hqp : q = p
            · subst hqp
              have hsq := hwf.status_valid q
              simp only [hsp] at hsq
              simp only [Function.update_self]
              exact hsq
            · simp only [Function.update_of_ne hqp]
              exact hwf.status_valid q
          · intro q₁ q₂
            have hinj := hwf.active_inj q₁ q₂
            by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
            · subst h1 h2; simp [Function.update_self]
            · subst h1; simp only [Function.update_self, Function.update_of_ne h2]
              cases hsq2 : st.cfg.status q₂ <;> simp [hsp, hsq2] at hinj ⊢
              all_goals exact hinj
            · subst h2; simp only [Function.update_self, Function.update_of_ne h1]
              cases hsq1 : st.cfg.status q₁ <;> simp [hsp, hsq1] at hinj ⊢
              all_goals exact hinj
            · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
              exact hinj
      | idle => rw [hsp] at hev; cases hev
      | running _ _ _ _ => rw [hsp] at hev; cases hev
      | recovering _ _ _ _ => rw [hsp] at hev; cases hev

/-- Every reachable execution state satisfies `WellFormedState`. -/
theorem Reachable.wellFormed {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st : ExecState A}
    (h : Reachable A st) : WellFormedState A st := by
  rcases h with ⟨s, hs⟩
  have hgen : ∀ (s' : List (SchedEvent N O.Op A.Arg)) (st₀ : ExecState A),
      WellFormedState A st₀ → runSched A st₀ s' = some st → WellFormedState A st := by
    intro s'
    induction s' with
    | nil =>
        intro st₀ hwf hrun
        simp [runSched] at hrun
        subst hrun
        exact hwf
    | cons ev rest ih =>
        intro st₀ hwf hrun
        simp only [runSched] at hrun
        cases hev : execEvent A st₀ ev with
        | none => rw [hev] at hrun; cases hrun
        | some st₁ =>
            rw [hev] at hrun
            exact ih st₁ (execEvent_wellFormed hwf hev) hrun
  exact hgen s (initExecState A) (wellFormed_init A) hs

end CrashRecoveryModel

/-! ## Section 3: Durable Linearizability, Detectability, and Progress -/

section CorrectnessAndProgress

/-- Sequential evaluation of a list of operation indices `L` against `O` starting from state `s`. -/
def seqEval {O : AbsObj} (getOp : ℕ → O.Op) : O.State → List ℕ → List (ℕ × O.Resp)
  | _, [] => []
  | s, id :: rest =>
      let (s', r) := O.step s (getOp id)
      (id, r) :: seqEval getOp s' rest

/-- `ValidLin O hist L` certifies that `L : List ℕ` is a valid durable linearization of `hist`
satisfying detectability:
1. `L` contains distinct valid operation indices `< hist.length`.
2. Every operation completing with `ok r` appears in `L` with sequential response `r`;
   every operation completing recovery with `fail` does NOT appear in `L`.
3. Real-time precedence (`e₁.endTime ≤ e₂.invTime`) is preserved in `L`. -/
def ValidLin (O : AbsObj) (hist : List (OpHistEntry O.Op O.Resp)) (L : List ℕ) : Prop :=
  L.Nodup ∧
  (∀ id ∈ L, id < hist.length) ∧
  (∀ (i : Fin hist.length),
    match hist[i].outcome with
    | some (.ok r) => (i.1, r) ∈ seqEval (fun j => match hist[j]? with
        | some e => e.op
        | none => hist[i].op) O.init L
    | some .fail => i.1 ∉ L
    | none => True) ∧
  (∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b →
    ∀ (h₁ : L[a] < hist.length) (h₂ : L[b] < hist.length),
      ¬ ∃ et, (hist[L[b]]).endTime = some et ∧ et ≤ (hist[L[a]]).invTime)

/-- `seqEval` depends only on `getOp` values at indices present in `L`. -/
theorem seqEval_congr {O : AbsObj} (g₁ g₂ : ℕ → O.Op) (s : O.State) (L : List ℕ)
    (h : ∀ id ∈ L, g₁ id = g₂ id) :
    seqEval g₁ s L = seqEval g₂ s L := by
  induction L generalizing s with
  | nil => rfl
  | cons id rest ih =>
      simp only [seqEval]
      have hid : g₁ id = g₂ id := h id (by simp)
      rw [hid]
      congr 1
      exact ih (O.step s (g₂ id)).1 (fun x hx => h x (by simp [hx]))

/-- If `(id, r) ∈ seqEval getOp s L`, then `id ∈ L`. -/
theorem mem_of_mem_seqEval {O : AbsObj} {getOp : ℕ → O.Op} {s : O.State} {L : List ℕ}
    {id : ℕ} {r : O.Resp} (h : (id, r) ∈ seqEval getOp s L) : id ∈ L := by
  induction L generalizing s with
  | nil => simp [seqEval] at h
  | cons x xs ih =>
      simp only [seqEval, List.mem_cons] at h ⊢
      rcases h with heq | hmem
      · cases heq; exact Or.inl rfl
      · exact Or.inr (ih hmem)

/-- If `L.Nodup` and `id ∈ L`, `seqEval` produces a unique response `(id, r)`. -/
theorem seqEval_unique_resp {O : AbsObj} {getOp : ℕ → O.Op} {s : O.State} {L : List ℕ}
    (hnodup : L.Nodup) {id : ℕ} {r₁ r₂ : O.Resp}
    (h₁ : (id, r₁) ∈ seqEval getOp s L) (h₂ : (id, r₂) ∈ seqEval getOp s L) :
    r₁ = r₂ := by
  induction L generalizing s with
  | nil => simp [seqEval] at h₁
  | cons x xs ih =>
      rw [List.nodup_cons] at hnodup
      simp only [seqEval, List.mem_cons] at h₁ h₂
      rcases h₁ with heq₁ | hm₁ <;> rcases h₂ with heq₂ | hm₂
      · cases heq₁; cases heq₂; rfl
      · cases heq₁; exact False.elim (hnodup.1 (mem_of_mem_seqEval hm₂))
      · cases heq₂; exact False.elim (hnodup.1 (mem_of_mem_seqEval hm₁))
      · exact ih hnodup.2 hm₁ hm₂

/-- Splitting `seqEval` along `L₁ ++ L₂` threads the folded `O.State` cleanly. -/
theorem seqEval_append {O : AbsObj} (getOp : ℕ → O.Op) (s : O.State) (L₁ L₂ : List ℕ) :
    seqEval getOp s (L₁ ++ L₂) =
      seqEval getOp s L₁ ++ seqEval getOp (O.fold s (L₁.map getOp)) L₂ := by
  induction L₁ generalizing s with
  | nil => rfl
  | cons id rest ih =>
      simp only [List.cons_append, seqEval, List.map_cons, AbsObj.fold]
      rw [ih (O.step s (getOp id)).1]

/-- Splitting `seqEval` at `L₁ ++ [id] ++ L₂` gives the exact response of `id` after `L₁`. -/
theorem mem_seqEval_split {O : AbsObj} {getOp : ℕ → O.Op} {s : O.State} {L₁ L₂ : List ℕ}
    {id : ℕ} (hnodup : (L₁ ++ id :: L₂).Nodup) {r : O.Resp}
    (h : (id, r) ∈ seqEval getOp s (L₁ ++ id :: L₂)) :
    r = (O.step (O.fold s (L₁.map getOp)) (getOp id)).2 := by
  rw [seqEval_append] at h
  simp only [List.mem_append, seqEval, List.mem_cons] at h
  rcases h with hm₁ | heq | hm₂
  · have hm : id ∈ L₁ := mem_of_mem_seqEval hm₁
    have hnd := List.nodup_append.1 hnodup
    exact False.elim (hnd.2.2 id hm id (by simp) rfl)
  · cases heq; rfl
  · have hm : id ∈ L₂ := mem_of_mem_seqEval hm₂
    have hnd := List.nodup_append.1 hnodup
    have hnd2 := (List.nodup_cons.1 hnd.2.1).1
    exact False.elim (hnd2 hm)

/-- Real-time order extraction from `ValidLin`: if `id₂` completed before `id₁` was invoked
(`et ≤ inv₁`), and both appear in `L`, then `id₂` precedes `id₁` in `L`. -/
theorem validLin_precedes {O : AbsObj} {hist : List (OpHistEntry O.Op O.Resp)} {L : List ℕ}
    (hv : ValidLin O hist L) {a b : ℕ} (ha : a < L.length) (hb : b < L.length)
    (h₁ : L[a] < hist.length) (h₂ : L[b] < hist.length)
    {et : ℕ} (het : (hist[L[b]]).endTime = some et) (hle : et ≤ (hist[L[a]]).invTime)
    (hne : L[a] ≠ L[b]) : b < a := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (hv.2.2.2 a b ha hb hlt h₁ h₂ ⟨et, het, hle⟩)
  · exact False.elim (hne (by simp [heq]))
  · exact hgt

/-- An implementation `A` is durably linearizable and detectable (`DLinAndDetectable`) iff every
reachable execution state has a `ValidLin` witness. -/
def DLinAndDetectable {N : ℕ} {O : AbsObj} (A : RecImpl N O) : Prop :=
  ∀ st : ExecState A, Reachable A st → ∃ L : List ℕ, ValidLin O st.hist L

/-- Solo termination from `st` for process `p` without crashes. -/
def TerminatesSoloFrom {N : ℕ} {O : AbsObj} (A : RecImpl N O) (st : ExecState A) (p : Fin N) :
    Prop :=
  (st.cfg.status p = .idle →
    ∀ (op : O.Op) (arg : A.Arg), ∃ k : ℕ, 1 ≤ k ∧
      ∃ st', runSched A st (.inv p op arg :: List.replicate k (.step p)) = some st' ∧
        st'.cfg.status p = .idle) ∧
  ((∃ op arg id pc, st.cfg.status p = .running op arg id pc ∨
      st.cfg.status p = .recovering op arg id pc) →
    ∃ k : ℕ, ∃ st', runSched A st (List.replicate k (.step p)) = some st' ∧
      st'.cfg.status p = .idle) ∧
  ((∃ op arg id, st.cfg.status p = .crashed op arg id) →
    ∃ k : ℕ, 1 ≤ k ∧
      ∃ st', runSched A st (.recover p :: List.replicate k (.step p)) = some st' ∧
        st'.cfg.status p = .idle)

/-- Obstruction-freedom: starting from any reachable state, any process `p` running solo without
crashes terminates. -/
def ObstructionFree {N : ℕ} {O : AbsObj} (A : RecImpl N O) : Prop :=
  ∀ st : ExecState A, Reachable A st → ∀ p : Fin N, TerminatesSoloFrom A st p

/-- Weak obstruction-freedom: starting from any reachable state where all processes other than `p`
are idle, `p` running solo without crashes terminates. -/
def WeakObstructionFree {N : ℕ} {O : AbsObj} (A : RecImpl N O) : Prop :=
  ∀ st : ExecState A, Reachable A st → ∀ p : Fin N,
    (∀ q : Fin N, q ≠ p → st.cfg.status q = .idle) → TerminatesSoloFrom A st p

/-- `ObstructionFree` implies `WeakObstructionFree`. -/
theorem ObstructionFree.toWeak {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    (h : ObstructionFree A) : WeakObstructionFree A :=
  fun st hreach p _ => h st hreach p

/-- Uniform bounded wait-freedom witness: a step-ranking function `rank ≤ B` that vanishes
on `.idle` and strictly decreases on every `.step p`. -/
structure BoundedWaitFreeWitness {N : ℕ} {O : AbsObj} (A : RecImpl N O) (B : ℕ) where
  -- Remaining steps of `p` until returning (`0` iff `p` is `.idle`).
  rank : ExecState A → Fin N → ℕ
  -- Uniform upper bound on `rank` across all reachable states.
  rank_le : ∀ st, Reachable A st → ∀ p, rank st p ≤ B
  -- `rank st p = 0` iff `p` is `.idle`.
  rank_zero_iff : ∀ st, Reachable A st → ∀ p, rank st p = 0 ↔ st.cfg.status p = .idle
  -- On every `.step p` from an active state, `rank` decreases strictly by at least `1`.
  step_self_lt : ∀ st, Reachable A st → ∀ p st',
    execEvent A st (.step p) = some st' → rank st' p < rank st p
  -- On every valid non-crash event by `q ≠ p`, `rank` of `p` does not increase.
  other_le : ∀ st, Reachable A st → ∀ p ev st',
    ev ≠ .crash → ev.proc? ≠ some p → execEvent A st ev = some st' → rank st' p ≤ rank st p

/-- Uniform bounded wait-freedom of `A` with step bound `B`. -/
def BoundedWaitFree {N : ℕ} {O : AbsObj} (A : RecImpl N O) (B : ℕ) : Prop :=
  Nonempty (BoundedWaitFreeWitness A B)

/-- Helper: from a `BoundedWaitFreeWitness`, any active (`running` or `recovering`) state of `p`
terminates solo in at most `rank st p` steps. -/
private theorem boundedWaitFree_solo_active {N : ℕ} {O : AbsObj} {A : RecImpl N O} {B : ℕ}
    (W : BoundedWaitFreeWitness A B) :
    ∀ (r : ℕ) (st : ExecState A), Reachable A st → ∀ p : Fin N,
      (st.cfg.status p).isCrashed = false →
      W.rank st p ≤ r →
      ∃ k ≤ r, ∃ st', runSched A st (List.replicate k (.step p)) = some st' ∧
        st'.cfg.status p = .idle := by
  intro r
  induction r with
  | zero =>
      intro st hreach p _ hle
      have h0 : W.rank st p = 0 := Nat.le_zero.1 hle
      have hidle := (W.rank_zero_iff st hreach p).1 h0
      exact ⟨0, le_rfl, st, rfl, hidle⟩
  | succ r ih =>
      intro st hreach p hnc hle
      by_cases hidle : st.cfg.status p = .idle
      · exact ⟨0, Nat.zero_le _, st, rfl, hidle⟩
      · have hstep_some : ∃ st', execEvent A st (.step p) = some st' := by
          cases hsp : st.cfg.status p with
          | idle => exact False.elim (hidle hsp)
          | crashed _ _ _ => simp [hsp, ProcStatus.isCrashed] at hnc
          | running op arg opId pc =>
              simp only [execEvent, hsp]
              exact ⟨_, rfl⟩
          | recovering op arg opId pc =>
              simp only [execEvent, hsp]
              exact ⟨_, rfl⟩
        rcases hstep_some with ⟨st₁, hstep⟩
        have hreach₁ : Reachable A st₁ :=
          hreach.extend (s := [.step p]) (by dsimp [runSched]; rw [hstep])
        have hlt : W.rank st₁ p < W.rank st p := W.step_self_lt st hreach p st₁ hstep
        have hnc₁ : (st₁.cfg.status p).isCrashed = false := by
          cases hsp : st.cfg.status p <;> simp [execEvent, hsp] at hstep
          · subst hstep
            cases A.opStep p _ _ _ _ <;> simp [applyStepAction, ProcStatus.isCrashed]
          · subst hstep
            cases A.recStep p _ _ _ _ <;> simp [applyStepAction, ProcStatus.isCrashed]
        have ih_res := ih st₁ hreach₁ p hnc₁ (by omega)
        rcases ih_res with ⟨k, hk, st₂, hrun₂, hidle₂⟩
        refine ⟨k + 1, Nat.succ_le_succ hk, st₂, ?_, hidle₂⟩
        simp only [List.replicate_succ, runSched, hstep]
        exact hrun₂

/-- `BoundedWaitFree` implies `ObstructionFree`. -/
theorem BoundedWaitFree.toObstructionFree {N : ℕ} {O : AbsObj} {A : RecImpl N O} {B : ℕ}
    (h : BoundedWaitFree A B) : ObstructionFree A := by
  rcases h with ⟨W⟩
  intro st hreach p
  refine ⟨?_, ?_, ?_⟩
  · intro hidle op arg
    have hinv : ∃ st₁, execEvent A st (.inv p op arg) = some st₁ := by
      simp [execEvent, hidle]
    rcases hinv with ⟨st₁, hinv⟩
    have hreach₁ : Reachable A st₁ :=
      hreach.extend (s := [.inv p op arg]) (by dsimp [runSched]; rw [hinv])
    have hst₁_nc : (st₁.cfg.status p).isCrashed = false := by
      simp only [execEvent, hidle] at hinv
      cases hinv
      simp [ProcStatus.isCrashed]
    have hst₁_ni : st₁.cfg.status p ≠ .idle := by
      simp only [execEvent, hidle] at hinv
      cases hinv
      simp
    rcases boundedWaitFree_solo_active W B st₁ hreach₁ p hst₁_nc (W.rank_le st₁ hreach₁ p) with
      ⟨k, _, st₂, hrun, hidle₂⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      simp [runSched] at hrun
      subst hrun
      exact hst₁_ni hidle₂
    refine ⟨k, hk_pos, st₂, ?_, hidle₂⟩
    simp only [runSched, hinv]
    exact hrun
  · intro hact
    have hnc : (st.cfg.status p).isCrashed = false := by
      rcases hact with ⟨_, _, _, _, h | h⟩ <;> simp [h, ProcStatus.isCrashed]
    rcases boundedWaitFree_solo_active W B st hreach p hnc (W.rank_le st hreach p) with
      ⟨k, _, st', hrun, hidle⟩
    exact ⟨k, st', hrun, hidle⟩
  · intro hcr
    rcases hcr with ⟨op, arg, id, hcr⟩
    have hrec : ∃ st₁, execEvent A st (.recover p) = some st₁ := by
      simp [execEvent, hcr]
    rcases hrec with ⟨st₁, hrec⟩
    have hreach₁ : Reachable A st₁ :=
      hreach.extend (s := [.recover p]) (by dsimp [runSched]; rw [hrec])
    have hst₁_nc : (st₁.cfg.status p).isCrashed = false := by
      simp only [execEvent, hcr] at hrec
      cases hrec
      simp [ProcStatus.isCrashed]
    have hst₁_ni : st₁.cfg.status p ≠ .idle := by
      simp only [execEvent, hcr] at hrec
      cases hrec
      simp
    rcases boundedWaitFree_solo_active W B st₁ hreach₁ p hst₁_nc (W.rank_le st₁ hreach₁ p) with
      ⟨k, _, st₂, hrun, hidle₂⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      simp [runSched] at hrun
      subst hrun
      exact hst₁_ni hidle₂
    refine ⟨k, hk_pos, st₂, ?_, hidle₂⟩
    simp only [runSched, hrec]
    exact hrun

end CorrectnessAndProgress

/-! ## Section 4: Indistinguishability, Modifying Steps, and Auxiliary State -/

section IndistAndPerturbing

/-- Memory equivalence: two configurations hold identical shared non-volatile state. -/
def MemEquiv {N : ℕ} {O : AbsObj} {A : RecImpl N O} (C₁ C₂ : RecConfig A) : Prop :=
  C₁.shared = C₂.shared

/-- Process-set configuration indistinguishability (`C₁ ~_Q C₂`): identical shared memory and
identical private NVM, volatile locals, and visible process status for every `q` satisfying `Q q`. -/
def IndistOn {N : ℕ} {O : AbsObj} {A : RecImpl N O} (C₁ C₂ : RecConfig A)
    (Q : Fin N → Prop) : Prop :=
  C₁.shared = C₂.shared ∧
  ∀ q : Fin N, Q q →
    C₁.priv q = C₂.priv q ∧
    C₁.localVar q = C₂.localVar q ∧
    (C₁.status q).visible = (C₂.status q).visible

/-- A schedule `s` acts only on processes satisfying `Q` and contains no crashes. -/
def IsOnlyOn {N : ℕ} {Op Arg : Type} (Q : Fin N → Prop)
    (s : List (SchedEvent N Op Arg)) : Prop :=
  ∀ ev ∈ s, ∃ p : Fin N, ev.proc? = some p ∧ Q p

/-- Symmetry of `IndistOn`. -/
theorem IndistOn.symm {N : ℕ} {O : AbsObj} {A : RecImpl N O} {C₁ C₂ : RecConfig A}
    {Q : Fin N → Prop} (h : IndistOn C₁ C₂ Q) : IndistOn C₂ C₁ Q :=
  ⟨h.1.symm, fun q hq =>
    let ⟨hpv, hloc, hst⟩ := h.2 q hq
    ⟨hpv.symm, hloc.symm, hst.symm⟩⟩

/-- Restricting `IndistOn` to a smaller predicate `Q'`. -/
theorem IndistOn.mono {N : ℕ} {O : AbsObj} {A : RecImpl N O} {C₁ C₂ : RecConfig A}
    {Q Q' : Fin N → Prop} (hsub : ∀ q, Q' q → Q q) (h : IndistOn C₁ C₂ Q) :
    IndistOn C₁ C₂ Q' :=
  ⟨h.1, fun q hq => h.2 q (hsub q hq)⟩

/-- Helper: `applyStepAction` preserves `IndistOn` across `st₁` and `st₂` when `p ∈ Q` has matching
private NVM, local state, and action. -/
private theorem indistOn_applyStepAction {N : ℕ} {O : AbsObj} (A : RecImpl N O)
    {st₁ st₂ : ExecState A} {Q : Fin N → Prop} (hind : IndistOn st₁.cfg st₂.cfg Q)
    {p : Fin N} (hp : Q p) (id₁ id₂ : ℕ)
    (mk₁ mk₂ : A.PC → ProcStatus O.Op A.Arg A.PC)
    (hmk : ∀ pc, (mk₁ pc).visible = (mk₂ pc).visible)
    {RespOut : Type} (w₁ w₂ : RespOut → RecOutcome O.Resp)
    (act : StepAction A.Shared A.PrivNVM A.Local A.PC RespOut) :
    IndistOn (applyStepAction A st₁ p id₁ mk₁ w₁ act).cfg
      (applyStepAction A st₂ p id₂ mk₂ w₂ act).cfg Q := by
  have ⟨hpv_p, hloc_p, _⟩ := hind.2 p hp
  cases act with
  | shared fn =>
      simp only [applyStepAction, hind.1, hloc_p]
      refine ⟨rfl, fun q hq => ?_⟩
      by_cases hqp : q = p
      · subst hqp
        simp [Function.update_self, hpv_p, hmk]
      · simp [Function.update_of_ne hqp, hind.2 q hq]
  | priv fn =>
      simp only [applyStepAction, hpv_p, hloc_p]
      refine ⟨hind.1, fun q hq => ?_⟩
      by_cases hqp : q = p
      · subst hqp
        simp [Function.update_self, hmk]
      · simp [Function.update_of_ne hqp, hind.2 q hq]
  | localStep fn =>
      simp only [applyStepAction, hloc_p]
      refine ⟨hind.1, fun q hq => ?_⟩
      by_cases hqp : q = p
      · subst hqp
        simp [Function.update_self, hpv_p, hmk]
      · simp [Function.update_of_ne hqp, hind.2 q hq]
  | ret res =>
      simp only [applyStepAction]
      refine ⟨hind.1, fun q hq => ?_⟩
      by_cases hqp : q = p
      · subst hqp
        simp [Function.update_self, hpv_p, hloc_p, ProcStatus.visible]
      · simp [Function.update_of_ne hqp, hind.2 q hq]

/-- Single-event indistinguishability preservation: any non-crash event on `Q` executes identically
from `IndistOn` states and preserves `IndistOn`, returning identical outcomes upon `.ret`. -/
theorem indistOn_execEvent {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st₁ st₂ st₁' : ExecState A}
    {Q : Fin N → Prop} (hind : IndistOn st₁.cfg st₂.cfg Q)
    {ev : SchedEvent N O.Op A.Arg} {p : Fin N} (hev_p : ev.proc? = some p) (hp : Q p)
    (hstep₁ : execEvent A st₁ ev = some st₁') :
    ∃ st₂', execEvent A st₂ ev = some st₂' ∧ IndistOn st₁'.cfg st₂'.cfg Q ∧
      (∀ r, ¬ Q r → st₁'.cfg.priv r = st₁.cfg.priv r ∧
        st₂'.cfg.priv r = st₂.cfg.priv r ∧
        st₁'.cfg.localVar r = st₁.cfg.localVar r ∧
        st₂'.cfg.localVar r = st₂.cfg.localVar r ∧
        st₁'.cfg.status r = st₁.cfg.status r ∧
        st₂'.cfg.status r = st₂.cfg.status r) ∧
      (st₁'.cfg.status p = .idle ↔ st₂'.cfg.status p = .idle) ∧
      (∀ id₁ id₂,
        (st₁.cfg.status p).opId? = some id₁ → (st₂.cfg.status p).opId? = some id₂ →
        id₁ < st₁.hist.length → id₂ < st₂.hist.length →
        st₁'.cfg.status p = .idle →
        (st₁'.hist[id₁]?).bind OpHistEntry.outcome =
          (st₂'.hist[id₂]?).bind OpHistEntry.outcome) := by
  have ⟨hpv_p, hloc_p, hst_p⟩ := hind.2 p hp
  cases ev with
  | crash => simp [SchedEvent.proc?] at hev_p
  | inv q op arg =>
      simp only [SchedEvent.proc?, Option.some.injEq] at hev_p
      subst hev_p
      simp only [execEvent] at hstep₁ ⊢
      cases hq₁ : st₁.cfg.status q with
      | running _ _ _ _ => rw [hq₁] at hstep₁; cases hstep₁
      | crashed _ _ _ => rw [hq₁] at hstep₁; cases hstep₁
      | recovering _ _ _ _ => rw [hq₁] at hstep₁; cases hstep₁
      | idle =>
          have hq₂ : st₂.cfg.status q = .idle := by
            cases h2 : st₂.cfg.status q <;> simp [hq₁, h2, ProcStatus.visible] at hst_p ⊢
          rw [hq₁] at hstep₁
          cases hstep₁
          simp only [hq₂]
          refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
          · refine ⟨by rw [hind.1], fun r hr => ?_⟩
            by_cases hrq : r = q
            · subst hrq
              simp [Function.update_self, hpv_p, ProcStatus.visible]
            · simp [Function.update_of_ne hrq, hind.2 r hr]
          · intro r hr
            have hrq : r ≠ q := fun h => hr (h ▸ hp)
            simp [Function.update_of_ne hrq]
          · simp [Function.update_self]
          · intro id₁ _ hid₁
            simp [ProcStatus.opId?] at hid₁
  | recover q =>
      simp only [SchedEvent.proc?, Option.some.injEq] at hev_p
      subst hev_p
      simp only [execEvent] at hstep₁ ⊢
      cases hq₁ : st₁.cfg.status q with
      | idle => rw [hq₁] at hstep₁; cases hstep₁
      | running _ _ _ _ => rw [hq₁] at hstep₁; cases hstep₁
      | recovering _ _ _ _ => rw [hq₁] at hstep₁; cases hstep₁
      | crashed op arg id₁ =>
          have hq₂ : ∃ id₂, st₂.cfg.status q = .crashed op arg id₂ := by
            cases h2 : st₂.cfg.status q <;> simp [hq₁, h2, ProcStatus.visible] at hst_p
            rcases hst_p with ⟨rfl, rfl⟩
            exact ⟨_, rfl⟩
          rcases hq₂ with ⟨id₂, hq₂⟩
          rw [hq₁] at hstep₁
          cases hstep₁
          simp only [hq₂]
          refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
          · refine ⟨hind.1, fun r hr => ?_⟩
            by_cases hrq : r = q
            · subst hrq
              simp [Function.update_self, hpv_p, ProcStatus.visible]
            · simp [Function.update_of_ne hrq, hind.2 r hr]
          · intro r hr
            have hrq : r ≠ q := fun h => hr (h ▸ hp)
            simp [Function.update_of_ne hrq]
          · simp [Function.update_self]
          · intro _ _ _ _ _ _ hidle
            simp [Function.update_self] at hidle
  | step q =>
      simp only [SchedEvent.proc?, Option.some.injEq] at hev_p
      subst hev_p
      simp only [execEvent] at hstep₁ ⊢
      cases hq₁ : st₁.cfg.status q with
      | idle => rw [hq₁] at hstep₁; cases hstep₁
      | crashed _ _ _ => rw [hq₁] at hstep₁; cases hstep₁
      | running op arg id₁ pc =>
          have hq₂ : ∃ id₂, st₂.cfg.status q = .running op arg id₂ pc := by
            cases h2 : st₂.cfg.status q <;> simp [hq₁, h2, ProcStatus.visible] at hst_p
            rcases hst_p with ⟨rfl, rfl, rfl⟩
            exact ⟨_, rfl⟩
          rcases hq₂ with ⟨id₂, hq₂⟩
          rw [hq₁] at hstep₁
          cases hstep₁
          simp only [hq₂, ← hloc_p]
          refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
          · exact indistOn_applyStepAction A hind hp id₁ id₂
              (.running op arg id₁) (.running op arg id₂) (fun _ => rfl) .ok .ok _
          · intro r hr
            have hrq : r ≠ q := fun h => hr (h ▸ hp)
            cases A.opStep q op arg pc (st₁.cfg.localVar q) <;>
              simp [applyStepAction, Function.update_of_ne hrq]
          · cases hact : A.opStep q op arg pc (st₁.cfg.localVar q) <;>
              simp [applyStepAction, Function.update_self]
          · intro i₁ i₂ hi₁ hi₂ hlt₁ hlt₂ hidle
            simp [ProcStatus.opId?] at hi₁ hi₂
            subst hi₁ hi₂
            cases hact : A.opStep q op arg pc (st₁.cfg.localVar q) with
            | shared _ => simp [applyStepAction, hact, Function.update_self] at hidle
            | priv _ => simp [applyStepAction, hact, Function.update_self] at hidle
            | localStep _ => simp [applyStepAction, hact, Function.update_self] at hidle
            | ret res =>
                simp only [applyStepAction, ← hloc_p, List.getElem?_eq_getElem hlt₁,
                  List.getElem?_eq_getElem hlt₂, List.getElem?_set_self hlt₁,
                  List.getElem?_set_self hlt₂, Option.bind_some]
      | recovering op arg id₁ pc =>
          have hq₂ : ∃ id₂, st₂.cfg.status q = .recovering op arg id₂ pc := by
            cases h2 : st₂.cfg.status q <;> simp [hq₁, h2, ProcStatus.visible] at hst_p
            rcases hst_p with ⟨rfl, rfl, rfl⟩
            exact ⟨_, rfl⟩
          rcases hq₂ with ⟨id₂, hq₂⟩
          rw [hq₁] at hstep₁
          cases hstep₁
          simp only [hq₂, ← hloc_p]
          refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
          · exact indistOn_applyStepAction A hind hp id₁ id₂
              (.recovering op arg id₁) (.recovering op arg id₂) (fun _ => rfl) id id _
          · intro r hr
            have hrq : r ≠ q := fun h => hr (h ▸ hp)
            cases A.recStep q op arg pc (st₁.cfg.localVar q) <;>
              simp [applyStepAction, Function.update_of_ne hrq]
          · cases hact : A.recStep q op arg pc (st₁.cfg.localVar q) <;>
              simp [applyStepAction, Function.update_self]
          · intro i₁ i₂ hi₁ hi₂ hlt₁ hlt₂ hidle
            simp [ProcStatus.opId?] at hi₁ hi₂
            subst hi₁ hi₂
            cases hact : A.recStep q op arg pc (st₁.cfg.localVar q) with
            | shared _ => simp [applyStepAction, hact, Function.update_self] at hidle
            | priv _ => simp [applyStepAction, hact, Function.update_self] at hidle
            | localStep _ => simp [applyStepAction, hact, Function.update_self] at hidle
            | ret res =>
                simp only [applyStepAction, ← hloc_p, List.getElem?_eq_getElem hlt₁,
                  List.getElem?_eq_getElem hlt₂, List.getElem?_set_self hlt₁,
                  List.getElem?_set_self hlt₂, Option.bind_some]

/-- Multi-step indistinguishability preservation: any `Q`-only crash-free schedule executes
identically from `IndistOn` states and preserves `IndistOn` as well as non-`Q` process state. -/
theorem indistOn_runSched {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {Q : Fin N → Prop} {s : List (SchedEvent N O.Op A.Arg)} (honly : IsOnlyOn Q s) :
    ∀ {st₁ st₂ st₁' : ExecState A}, IndistOn st₁.cfg st₂.cfg Q →
      runSched A st₁ s = some st₁' →
      ∃ st₂', runSched A st₂ s = some st₂' ∧ IndistOn st₁'.cfg st₂'.cfg Q ∧
        (∀ r, ¬ Q r → st₁'.cfg.priv r = st₁.cfg.priv r ∧
          st₂'.cfg.priv r = st₂.cfg.priv r ∧
          st₁'.cfg.localVar r = st₁.cfg.localVar r ∧
          st₂'.cfg.localVar r = st₂.cfg.localVar r ∧
          st₁'.cfg.status r = st₁.cfg.status r ∧
          st₂'.cfg.status r = st₂.cfg.status r) := by
  induction s with
  | nil =>
      intro st₁ st₂ st₁' hind hrun
      simp only [runSched, Option.some.injEq] at hrun
      subst hrun
      exact ⟨st₂, rfl, hind, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons ev rest ih =>
      intro st₁ st₂ st₁' hind hrun
      rcases honly ev (by simp) with ⟨p, hev_p, hp⟩
      simp only [runSched] at hrun
      cases h1 : execEvent A st₁ ev with
      | none => rw [h1] at hrun; cases hrun
      | some mid₁ =>
          rw [h1] at hrun
          rcases indistOn_execEvent hind hev_p hp h1 with
            ⟨mid₂, h2, hind_mid, hnonQ_mid, _, _⟩
          have hrest : IsOnlyOn Q rest := fun e he => honly e (by simp [he])
          rcases ih hrest hind_mid hrun with ⟨st₂', hrun₂, hind', hnonQ_rest⟩
          refine ⟨st₂', ?_, hind', fun r hr => ?_⟩
          · simp only [runSched, h2]
            exact hrun₂
          · have hm := hnonQ_mid r hr
            have hs := hnonQ_rest r hr
            exact ⟨hs.1.trans hm.1, hs.2.1.trans hm.2.1,
              hs.2.2.1.trans hm.2.2.1, hs.2.2.2.1.trans hm.2.2.2.1,
              hs.2.2.2.2.1.trans hm.2.2.2.2.1, hs.2.2.2.2.2.trans hm.2.2.2.2.2⟩

/-- Executing a solo completion `List.replicate k (.step p)` from `IndistOn` active states
produces identical final outcomes when `p` finishes at `.idle`. -/
theorem indistOn_solo_replicate_outcome {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {Q : Fin N → Prop} {p : Fin N} (hp : Q p) :
    ∀ (k : ℕ) {st₁ st₂ st₁' st₂' : ExecState A} {id₁ id₂ : ℕ},
      IndistOn st₁.cfg st₂.cfg Q →
      (st₁.cfg.status p).opId? = some id₁ → (st₂.cfg.status p).opId? = some id₂ →
      id₁ < st₁.hist.length → id₂ < st₂.hist.length →
      runSched A st₁ (List.replicate k (.step p)) = some st₁' →
      runSched A st₂ (List.replicate k (.step p)) = some st₂' →
      st₁'.cfg.status p = .idle →
      (st₁'.hist[id₁]?).bind OpHistEntry.outcome =
        (st₂'.hist[id₂]?).bind OpHistEntry.outcome := by
  intro k
  induction k with
  | zero =>
      intro st₁ st₂ st₁' st₂' id₁ id₂ _ hid₁ _ _ _ h1 h2 hidle
      simp only [List.replicate_zero, runSched, Option.some.injEq] at h1 h2
      subst h1 h2
      cases hst : st₁.cfg.status p <;> simp [hst, ProcStatus.opId?] at hid₁ hidle
  | succ k ih =>
      intro st₁ st₂ st₁' st₂' id₁ id₂ hind hid₁ hid₂ hlt₁ hlt₂ h1 h2 hidle
      simp only [List.replicate_succ, runSched] at h1 h2
      cases hs1 : execEvent A st₁ (.step p) with
      | none => rw [hs1] at h1; cases h1
      | some mid₁ =>
          rw [hs1] at h1
          rcases indistOn_execEvent hind (p := p) rfl hp hs1 with
            ⟨mid₂, hs2, hind_mid, _, hiff_idle, hout⟩
          rw [hs2] at h2
          by_cases hmid_idle : mid₁.cfg.status p = .idle
          · have hmid₂_idle : mid₂.cfg.status p = .idle := hiff_idle.1 hmid_idle
            have hk0 : k = 0 := by
              by_contra hkpos
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
              simp only [List.replicate_succ, runSched, execEvent, hmid_idle] at h1
              cases h1
            subst hk0
            simp only [List.replicate_zero, runSched, Option.some.injEq] at h1 h2
            subst h1 h2
            exact hout id₁ id₂ hid₁ hid₂ hlt₁ hlt₂ hmid_idle
          · have hstep_keeps : ∀ {st st' : ExecState A} {id : ℕ},
                (st.cfg.status p).opId? = some id → id < st.hist.length →
                execEvent A st (.step p) = some st' → st'.cfg.status p ≠ .idle →
                (st'.cfg.status p).opId? = some id ∧ id < st'.hist.length := by
              intro st st' id hid hlt hstep hni
              cases hsp : st.cfg.status p <;> simp [execEvent, hsp] at hstep
              · subst hstep
                cases hact : A.opStep p _ _ _ _ <;>
                  simp [applyStepAction, hact, Function.update_self] at hni ⊢
                all_goals simp [hsp, ProcStatus.opId?] at hid ⊢; exact ⟨hid, hlt⟩
              · subst hstep
                cases hact : A.recStep p _ _ _ _ <;>
                  simp [applyStepAction, hact, Function.update_self] at hni ⊢
                all_goals simp [hsp, ProcStatus.opId?] at hid ⊢; exact ⟨hid, hlt⟩
            have hmid₂_ni : mid₂.cfg.status p ≠ .idle := fun h => hmid_idle (hiff_idle.2 h)
            have hk1 := hstep_keeps hid₁ hlt₁ hs1 hmid_idle
            have hk2 := hstep_keeps hid₂ hlt₂ hs2 hmid₂_ni
            exact ih hind_mid hk1.1 hk2.1 hk1.2 hk2.2 h1 h2 hidle

/-- Solo invocation + completion `(.inv p op arg :: List.replicate k (.step p))` from `IndistOn`
idle states yields identical outcomes for `p`. -/
theorem indistOn_solo_inv_outcome {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {Q : Fin N → Prop} {p : Fin N} (hp : Q p) (op : O.Op) (arg : A.Arg) (k : ℕ)
    {st₁ st₂ st₁' st₂' : ExecState A} (hind : IndistOn st₁.cfg st₂.cfg Q)
    (h1 : runSched A st₁ (.inv p op arg :: List.replicate k (.step p)) = some st₁')
    (h2 : runSched A st₂ (.inv p op arg :: List.replicate k (.step p)) = some st₂')
    (hidle : st₁'.cfg.status p = .idle) :
    (st₁'.hist[st₁.hist.length]?).bind OpHistEntry.outcome =
      (st₂'.hist[st₂.hist.length]?).bind OpHistEntry.outcome := by
  simp only [runSched] at h1 h2
  cases hi1 : execEvent A st₁ (.inv p op arg) with
  | none => rw [hi1] at h1; cases h1
  | some mid₁ =>
      rw [hi1] at h1
      rcases indistOn_execEvent hind (p := p) rfl hp hi1 with
        ⟨mid₂, hi2, hind_mid, _, _, _⟩
      rw [hi2] at h2
      have hst₁_p : st₁.cfg.status p = .idle := by
        cases hsp : st₁.cfg.status p <;> simp [execEvent, hsp] at hi1 ⊢
      have hst₂_p : st₂.cfg.status p = .idle := by
        cases hsp : st₂.cfg.status p <;> simp [execEvent, hsp] at hi2 ⊢
      simp only [execEvent, hst₁_p, Option.some.injEq] at hi1
      simp only [execEvent, hst₂_p, Option.some.injEq] at hi2
      subst hi1 hi2
      exact indistOn_solo_replicate_outcome hp k hind_mid
        (by simp [Function.update_self, ProcStatus.opId?])
        (by simp [Function.update_self, ProcStatus.opId?])
        (by simp) (by simp) h1 h2 hidle

/-- Non-`.shared` steps of process `p` leave `IndistOn _ _ (fun q => q ≠ p)` invariant. -/
theorem step_nonShared_indistOn_ne {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st st' : ExecState A} {p : Fin N} {op : O.Op} {arg : A.Arg} {id : ℕ} {pc : A.PC}
    (hst : st.cfg.status p = .running op arg id pc)
    (hstep : execEvent A st (.step p) = some st')
    (hns : (A.opStep p op arg pc (st.cfg.localVar p)).isShared = false) :
    IndistOn st.cfg st'.cfg (fun q => q ≠ p) := by
  simp only [execEvent, hst, Option.some.injEq] at hstep
  subst hstep
  cases hact : A.opStep p op arg pc (st.cfg.localVar p) with
  | shared _ => simp [hact, StepAction.isShared] at hns
  | priv _ =>
      refine ⟨rfl, fun q hqp => ?_⟩
      simp [applyStepAction, Function.update_of_ne hqp]
  | localStep _ =>
      refine ⟨rfl, fun q hqp => ?_⟩
      simp [applyStepAction, Function.update_of_ne hqp]
  | ret _ =>
      refine ⟨rfl, fun q hqp => ?_⟩
      simp [applyStepAction, Function.update_of_ne hqp]

/-- Modifying-step property (`Theorem 1` helper): if process `q ≠ p` obtains different outcomes from
running `op_q` solo after `st` vs after `step p` of `st`, then `p`'s step MUST be a `.shared`
step, and consequently preserves `p`'s private NVM (`st'.cfg.priv p = st.cfg.priv p`). -/
theorem modifying_step_is_shared {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st st' st_a st_b : ExecState A} {p q : Fin N} (hqp : q ≠ p)
    {op : O.Op} {arg : A.Arg} {id : ℕ} {pc : A.PC}
    (hst : st.cfg.status p = .running op arg id pc)
    (hstep : execEvent A st (.step p) = some st')
    (op_q : O.Op) (arg_q : A.Arg) {k₁ k₂ : ℕ}
    (ha : runSched A st (.inv q op_q arg_q :: List.replicate k₁ (.step q)) = some st_a)
    (hb : runSched A st' (.inv q op_q arg_q :: List.replicate k₂ (.step q)) = some st_b)
    (ha_idle : st_a.cfg.status q = .idle) (hb_idle : st_b.cfg.status q = .idle)
    (hdiff : (st_a.hist[st.hist.length]?).bind OpHistEntry.outcome ≠
      (st_b.hist[st'.hist.length]?).bind OpHistEntry.outcome) :
    (A.opStep p op arg pc (st.cfg.localVar p)).isShared = true ∧
    st'.cfg.priv p = st.cfg.priv p := by
  have hsh : (A.opStep p op arg pc (st.cfg.localVar p)).isShared = true := by
    by_contra hns
    have hns' : (A.opStep p op arg pc (st.cfg.localVar p)).isShared = false :=
      Bool.eq_false_iff.mpr hns
    have hind := step_nonShared_indistOn_ne hst hstep hns'
    have hrun_b : ∃ st_b', runSched A st' (.inv q op_q arg_q :: List.replicate k₁ (.step q)) =
        some st_b' ∧ st_b'.cfg.status q = .idle ∧
        (st_a.hist[st.hist.length]?).bind OpHistEntry.outcome =
          (st_b'.hist[st'.hist.length]?).bind OpHistEntry.outcome := by
      have honly : IsOnlyOn (fun r => r ≠ p) (.inv q op_q arg_q :: List.replicate k₁ (.step q)) := by
        intro ev hev
        simp only [List.mem_cons, List.mem_replicate] at hev
        rcases hev with rfl | ⟨_, rfl⟩
        · exact ⟨q, rfl, hqp⟩
        · exact ⟨q, rfl, hqp⟩
      rcases indistOn_runSched honly hind ha with ⟨st_b', hrun_b', hind_b', _⟩
      have hidle_b' : st_b'.cfg.status q = .idle := by
        have hst_q := (hind_b'.2 q hqp).2.2
        cases h2 : st_b'.cfg.status q <;> simp [ha_idle, h2, ProcStatus.visible] at hst_q ⊢
      refine ⟨st_b', hrun_b', hidle_b',
        indistOn_solo_inv_outcome (Q := fun r => r ≠ p) hqp op_q arg_q k₁ hind ha hrun_b' ha_idle⟩
    rcases hrun_b with ⟨st_b', hrun_b', hb'_idle, heq_out⟩
    -- Both `st_b` and `st_b'` run the same solo schedule from `st'`, so they reach the same state.
    have hsame_k : ∀ (k : ℕ) (x : ExecState A),
        runSched A x (.inv q op_q arg_q :: List.replicate k₁ (.step q)) = some st_b' →
        runSched A x (.inv q op_q arg_q :: List.replicate k₂ (.step q)) = some st_b →
        st_b'.cfg.status q = .idle → st_b.cfg.status q = .idle →
        st_b' = st_b := by
      intro _ x hr₁ hr₂ hi₁ hi₂
      simp only [runSched] at hr₁ hr₂
      cases hinv : execEvent A x (.inv q op_q arg_q) with
      | none => rw [hinv] at hr₁; cases hr₁
      | some x₁ =>
          rw [hinv] at hr₁ hr₂
          have hdet : ∀ (a b : ℕ) (y y₁ y₂ : ExecState A),
              runSched A y (List.replicate a (.step q)) = some y₁ →
              runSched A y (List.replicate b (.step q)) = some y₂ →
              y₁.cfg.status q = .idle → y₂.cfg.status q = .idle → y₁ = y₂ := by
            intro a
            induction a with
            | zero =>
                intro b y y₁ y₂ hy₁ hy₂ hi₁' hi₂'
                simp only [List.replicate_zero, runSched, Option.some.injEq] at hy₁
                subst hy₁
                cases b with
                | zero => simpa [runSched] using hy₂
                | succ b' =>
                    simp only [List.replicate_succ, runSched, execEvent, hi₁'] at hy₂
                    cases hy₂
            | succ a' iha =>
                intro b y y₁ y₂ hy₁ hy₂ hi₁' hi₂'
                cases b with
                | zero =>
                    simp only [List.replicate_zero, runSched, Option.some.injEq] at hy₂
                    subst hy₂
                    simp only [List.replicate_succ, runSched, execEvent, hi₂'] at hy₁
                    cases hy₁
                | succ b' =>
                    simp only [List.replicate_succ, runSched] at hy₁ hy₂
                    cases hs : execEvent A y (.step q) with
                    | none => rw [hs] at hy₁; cases hy₁
                    | some y' =>
                        rw [hs] at hy₁ hy₂
                        exact iha b' y' y₁ y₂ hy₁ hy₂ hi₁' hi₂'
          exact hdet k₁ k₂ x₁ st_b' st_b hr₁ hr₂ hi₁ hi₂
    have heq_st := hsame_k k₁ st' hrun_b' hb hb'_idle hb_idle
    subst heq_st
    exact hdiff heq_out
  refine ⟨hsh, ?_⟩
  simp only [execEvent, hst, Option.some.injEq] at hstep
  subst hstep
  cases hact : A.opStep p op arg pc (st.cfg.localVar p) with
  | shared _ => rfl
  | priv _ => simp [hact, StepAction.isShared] at hsh
  | localStep _ => simp [hact, StepAction.isShared] at hsh
  | ret _ => simp [hact, StepAction.isShared] at hsh

/-- Crash indistinguishability: if two configurations agree on `shared`, `priv`, and
`afterCrashVisible` status for every process, then after `.crash` they are `IndistOn _ _ (fun _ => True)`. -/
theorem indistOn_crash {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st₁ st₂ st₁' st₂' : ExecState A}
    (hsh : st₁.cfg.shared = st₂.cfg.shared)
    (hpv : ∀ p : Fin N, st₁.cfg.priv p = st₂.cfg.priv p)
    (hst : ∀ p : Fin N, (st₁.cfg.status p).afterCrashVisible = (st₂.cfg.status p).afterCrashVisible)
    (hc₁ : execEvent A st₁ .crash = some st₁')
    (hc₂ : execEvent A st₂ .crash = some st₂') :
    IndistOn st₁'.cfg st₂'.cfg (fun _ => True) := by
  simp only [execEvent, Option.some.injEq] at hc₁ hc₂
  subst hc₁ hc₂
  refine ⟨hsh, fun q _ => ⟨hpv q, rfl, ?_⟩⟩
  have hq := hst q
  cases h1 : st₁.cfg.status q <;> cases h2 : st₂.cfg.status q <;>
    simp [h1, h2, ProcStatus.afterCrashVisible, ProcStatus.visible] at hq ⊢
  all_goals exact hq

/-- Entry in a sequential abstract history pairing a process `Fin N` with an abstract operation. -/
abbrev SeqHistEntry (N : ℕ) (O : AbsObj) := Fin N × O.Op

/-- Sequential abstract history over `N` processes. -/
abbrev SeqHist (N : ℕ) (O : AbsObj) := List (SeqHistEntry N O)

/-- Extract the operation sequence of a `SeqHist`. -/
def SeqHist.ops {N : ℕ} {O : AbsObj} (H : SeqHist N O) : List O.Op :=
  H.map Prod.snd

/-- `op_p` by process `p` is perturbing after sequential history `H` iff some operation `op'` by
a process `q ≠ p` returns different responses in `H ∘ op_p ∘ op'` and `H ∘ op'`. -/
def PerturbingAfter {N : ℕ} (O : AbsObj) (H : SeqHist N O) (p : Fin N) (op_p : O.Op) : Prop :=
  ∃ (q : Fin N) (op' : O.Op), q ≠ p ∧
    (O.step (O.fold O.init (H.ops ++ [op_p])) op').2 ≠
    (O.step (O.fold O.init H.ops) op').2

/-- **Definition 2 (Ben-Baruch, Hendler, Rusanovsky 2020):** Object `O` is doubly-perturbing
(with respect to `N` processes) if there exist a witnessing process `p`, operation `op_p`, history
`H₁`, perturbed operation `(q₁, op₁)` (`q₁ ≠ p`), and `p`-free extension `ext` such that `op_p`
perturbs `op₁` after `H₁` and again perturbs some operation after `H₁ ∘ op_p ∘ op₁ ∘ ext`. -/
def DoublyPerturbing (N : ℕ) (O : AbsObj) : Prop :=
  ∃ (p : Fin N) (op_p : O.Op) (H₁ : SeqHist N O) (q₁ : Fin N) (op₁ : O.Op)
    (ext : SeqHist N O),
    q₁ ≠ p ∧
    (O.step (O.fold O.init (H₁.ops ++ [op_p])) op₁).2 ≠
      (O.step (O.fold O.init H₁.ops) op₁).2 ∧
    (∀ e ∈ ext, e.1 ≠ p) ∧
    PerturbingAfter O (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext) p op_p

/-- **Definition 1 (No Auxiliary State via NVM):** No non-volatile variable (shared or private)
accessible to the implementation is modified externally between successive invocations. -/
def NoAuxNVM {N : ℕ} {O : AbsObj} (A : RecImpl N O) : Prop :=
  (∀ p op arg sh, A.onInvokeShared p op arg sh = sh) ∧
  (∀ p op arg pv, A.onInvokePriv p op arg pv = pv)

/-- **Definition 1 (No External Auxiliary State):** Neither external NVM writes nor extra
invocation arguments are provided to `A`. -/
def UsesNoAuxState {N : ℕ} {O : AbsObj} (A : RecImpl N O) : Prop :=
  NoAuxNVM A ∧ Nonempty A.Arg ∧ Subsingleton A.Arg

end IndistAndPerturbing

/-! ## Section 6: Lexicographic Linearization Keys and Sorted Insertion -/

section KeyedLin

/-- Pure-`ℕ` three-level lexicographic key `(majorTime, subRank, minorTime)` for ordering
linearization events in detectable algorithms. -/
abbrev LinKey := ℕ × ℕ × ℕ

/-- Strict lexicographic order on `LinKey`. -/
def LinKey.lt (a b : LinKey) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

/-- Propositional strict lexicographic order on `LinKey`. -/
def LinKey.Lt (a b : LinKey) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- `LinKey.lt a b = true` iff `LinKey.Lt a b`. -/
theorem linKey_lt_iff (a b : LinKey) : LinKey.lt a b = true ↔ LinKey.Lt a b := by
  simp [LinKey.lt, LinKey.Lt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- `LinKey.Lt` is irreflexive. -/
theorem linKey_not_lt_self (a : LinKey) : ¬ LinKey.Lt a a := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> omega

/-- `LinKey.Lt` is transitive. -/
theorem linKey_lt_trans {a b c : LinKey} (hab : LinKey.Lt a b) (hbc : LinKey.Lt b c) :
    LinKey.Lt a c := by
  rcases hab with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩ <;> rcases hbc with h1' | ⟨e1', h2' | ⟨e2', h3'⟩⟩
  · exact Or.inl (Nat.lt_trans h1 h1')
  · exact Or.inl (e1' ▸ h1)
  · exact Or.inl (e1' ▸ h1)
  · exact Or.inl (e1.symm ▸ h1')
  · exact Or.inr ⟨e1.trans e1', Or.inl (Nat.lt_trans h2 h2')⟩
  · exact Or.inr ⟨e1.trans e1', Or.inl (e2' ▸ h2)⟩
  · exact Or.inl (e1.symm ▸ h1')
  · exact Or.inr ⟨e1.trans e1', Or.inl (e2.symm ▸ h2')⟩
  · exact Or.inr ⟨e1.trans e1', Or.inr ⟨e2.trans e2', Nat.lt_trans h3 h3'⟩⟩

/-- `LinKey.Lt` is trichotomous. -/
theorem linKey_lt_trichotomy (a b : LinKey) : LinKey.Lt a b ∨ a = b ∨ LinKey.Lt b a := by
  rcases Nat.lt_trichotomy a.1 b.1 with h1 | e1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases Nat.lt_trichotomy a.2.1 b.2.1 with h2 | e2 | h2
    · exact Or.inl (Or.inr ⟨e1, Or.inl h2⟩)
    · rcases Nat.lt_trichotomy a.2.2 b.2.2 with h3 | e3 | h3
      · exact Or.inl (Or.inr ⟨e1, Or.inr ⟨e2, h3⟩⟩)
      · exact Or.inr (Or.inl (Prod.ext e1 (Prod.ext e2 e3)))
      · exact Or.inr (Or.inr (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, h3⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e1.symm, Or.inl h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- Record pairing a `LinKey`, operation `id`, and predicted operation/response. -/
structure KeyedLinItem (Op Resp : Type) where
  -- Linearization sort key `(majorTime, subRank, minorTime)`.
  key : LinKey
  -- Operation index in `ExecState.hist`.
  id : ℕ
  -- Abstract operation executed.
  op : Op
  -- Expected sequential response.
  resp : Resp
  deriving DecidableEq, Repr

/-- Insert a `KeyedLinItem` into a `LinKey`-sorted list. -/
def insertKeyed {Op Resp : Type} (item : KeyedLinItem Op Resp) :
    List (KeyedLinItem Op Resp) → List (KeyedLinItem Op Resp)
  | [] => [item]
  | x :: xs => if LinKey.lt item.key x.key then item :: x :: xs else x :: insertKeyed item xs

/-- Remove any existing item with operation `id` from a keyed list. -/
def eraseById {Op Resp : Type} (targetId : ℕ) :
    List (KeyedLinItem Op Resp) → List (KeyedLinItem Op Resp)
  | [] => []
  | x :: xs => if x.id == targetId then eraseById targetId xs else x :: eraseById targetId xs

/-- Sortedness predicate for `List (KeyedLinItem Op Resp)` under `LinKey.Lt`. -/
def KeyedSorted {Op Resp : Type} (l : List (KeyedLinItem Op Resp)) : Prop :=
  l.Pairwise (fun a b => LinKey.Lt a.key b.key)

/-- Membership preservation under `eraseById`. -/
theorem mem_eraseById_iff {Op Resp : Type} (tid : ℕ) (x : KeyedLinItem Op Resp)
    (l : List (KeyedLinItem Op Resp)) :
    x ∈ eraseById tid l ↔ x ∈ l ∧ x.id ≠ tid := by
  induction l with
  | nil => simp [eraseById]
  | cons y ys ih =>
      unfold eraseById; split_ifs with heq <;> simp only [beq_iff_eq] at heq <;>
        simp only [List.mem_cons, ih] <;> constructor
      · rintro ⟨hm, hne⟩; exact ⟨Or.inr hm, hne⟩
      · rintro ⟨rfl | hm, hne⟩
        · exact False.elim (hne heq)
        · exact ⟨hm, hne⟩
      · rintro (rfl | ⟨hm, hne⟩); exact ⟨Or.inl rfl, heq⟩; exact ⟨Or.inr hm, hne⟩
      · rintro ⟨rfl | hm, hne⟩; exact Or.inl rfl; exact Or.inr ⟨hm, hne⟩

/-- `eraseById` preserves `KeyedSorted`. -/
theorem eraseById_sorted {Op Resp : Type} (id : ℕ) {l : List (KeyedLinItem Op Resp)}
    (hs : KeyedSorted l) : KeyedSorted (eraseById id l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
      unfold KeyedSorted at hs ⊢; rw [List.pairwise_cons] at hs
      unfold eraseById; split_ifs
      · exact ih hs.2
      · rw [List.pairwise_cons]
        exact ⟨fun y hy => hs.1 y ((mem_eraseById_iff id y xs).1 hy).1, ih hs.2⟩

/-- Membership preservation under `insertKeyed`. -/
theorem mem_insertKeyed_iff {Op Resp : Type} (item x : KeyedLinItem Op Resp)
    (l : List (KeyedLinItem Op Resp)) : x ∈ insertKeyed item l ↔ x = item ∨ x ∈ l := by
  induction l with
  | nil => simp [insertKeyed]
  | cons y ys ih => unfold insertKeyed; split_ifs; simp [List.mem_cons]; simp only [List.mem_cons, ih]; tauto

/-- `insertKeyed` preserves `KeyedSorted` whenever `item.key` is distinct from all existing keys. -/
theorem insertKeyed_sorted {Op Resp : Type} (item : KeyedLinItem Op Resp)
    {l : List (KeyedLinItem Op Resp)} (hs : KeyedSorted l) (huniq : ∀ y ∈ l, y.key ≠ item.key) :
    KeyedSorted (insertKeyed item l) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
      unfold KeyedSorted at hs ⊢; rw [List.pairwise_cons] at hs
      unfold insertKeyed; split_ifs with hlt
      · rw [linKey_lt_iff] at hlt; rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, List.pairwise_cons.2 hs⟩
        rcases List.mem_cons.1 hz with rfl | hzs
        · exact hlt
        · exact linKey_lt_trans hlt (hs.1 z hzs)
      · have hnot : ¬ LinKey.Lt item.key y.key := fun h => hlt ((linKey_lt_iff _ _).2 h)
        have hgt : LinKey.Lt y.key item.key := by
          rcases linKey_lt_trichotomy item.key y.key with h | heq | h
          · exact False.elim (hnot h)
          · exact False.elim (huniq y (by simp) heq.symm)
          · exact h
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, ih hs.2 (fun z hz => huniq z (by simp [hz]))⟩
        rw [mem_insertKeyed_iff] at hz
        rcases hz with rfl | hzs; exact hgt; exact hs.1 z hzs

/-- Helper: `insertKeyed` preserves `.id` `Nodup` when `item.id` is fresh. -/
theorem id_nodup_insertKeyed {Op Resp : Type} (item : KeyedLinItem Op Resp)
    (l : List (KeyedLinItem Op Resp)) (hnd : (l.map KeyedLinItem.id).Nodup)
    (hnot : item.id ∉ l.map KeyedLinItem.id) :
    ((insertKeyed item l).map KeyedLinItem.id).Nodup := by
  induction l with
  | nil => simp [insertKeyed]
  | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd hnot
      unfold insertKeyed; split_ifs
      · simp [List.map_cons, List.nodup_cons, hnot, hnd]
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 hnot.2⟩
        intro hmem; simp only [List.mem_map, mem_insertKeyed_iff] at hmem
        rcases hmem with ⟨z, rfl | hzs, hid⟩
        · exact hnot.1 hid
        · exact hnd.1 (List.mem_map.2 ⟨z, hzs, hid⟩)

/-- `Nodup` of `.id` is preserved by `eraseById` and `insertKeyed`. -/
theorem id_nodup_insertKeyed_erase {Op Resp : Type} (item : KeyedLinItem Op Resp)
    (l : List (KeyedLinItem Op Resp)) (hnd : (l.map KeyedLinItem.id).Nodup) :
    ((insertKeyed item (eraseById item.id l)).map KeyedLinItem.id).Nodup := by
  have hnd_erase : ((eraseById item.id l).map KeyedLinItem.id).Nodup := by
    induction l with
    | nil => simp [eraseById]
    | cons y ys ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd; unfold eraseById; split_ifs
        · exact ih hnd.2
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hmem; simp only [List.mem_map] at hmem
          rcases hmem with ⟨z, hz, hid⟩; rw [mem_eraseById_iff] at hz
          exact hnd.1 (hid ▸ List.mem_map_of_mem hz.1)
  have hnot : item.id ∉ (eraseById item.id l).map KeyedLinItem.id := by
    simp only [List.mem_map]; rintro ⟨z, hz, hid⟩; rw [mem_eraseById_iff] at hz; exact hz.2 hid
  exact id_nodup_insertKeyed item (eraseById item.id l) hnd_erase hnot

/-- Helper connecting `seqEval` over `(l.map KeyedLinItem.id)` to item-wise sequential states. -/
theorem seqEval_keyed_correct {O : AbsObj} (getOp : ℕ → O.Op)
    (l : List (KeyedLinItem O.Op O.Resp)) (s : O.State)
    (hmatch : ∀ item ∈ l, getOp item.id = item.op)
    (hstep : ∀ (i : ℕ) (hi : i < l.length),
      let prev := (l.take i).foldl (fun st x => (O.step st x.op).1) s
      (O.step prev l[i].op).2 = l[i].resp) :
    ∀ item ∈ l, (item.id, item.resp) ∈ seqEval getOp s (l.map KeyedLinItem.id) := by
  induction l generalizing s with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
      intro item hmem
      have hx_op : getOp x.id = x.op := hmatch x (by simp)
      have hx_resp : (O.step s x.op).2 = x.resp := by
        have h0 := hstep 0 (by simp)
        simpa only [List.take_zero, List.foldl_nil, List.getElem_cons_zero] using h0
      simp only [List.map_cons, seqEval, hx_op, List.mem_cons]
      rcases List.mem_cons.1 hmem with rfl | hxs
      · exact Or.inl (by simp [hx_resp])
      · right
        refine ih (O.step s x.op).1 (fun y hy => hmatch y (by simp [hy])) ?_ item hxs
        intro i hi
        have hs := hstep (i + 1) (Nat.succ_lt_succ hi)
        simpa [List.take_succ_cons, List.foldl_cons] using hs

/-- Sorted keys forbid `a < b` when `l[b].key.1 < l[a].key.1`. -/
theorem keyedSorted_lt_fst_of_idx_lt {Op Resp : Type} {l : List (KeyedLinItem Op Resp)}
    (hs : KeyedSorted l) {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hab : a < b) :
    l[a].key.1 ≤ l[b].key.1 := by
  rcases List.pairwise_iff_getElem.1 hs a b ha hb hab with hlt | ⟨heq, _⟩
  · exact Nat.le_of_lt hlt
  · exact le_of_eq heq

/-- Two members of an `.id`-`Nodup` list sharing an `.id` are equal. -/
theorem keyed_mem_eq_of_id_nodup {Op Resp : Type} {l : List (KeyedLinItem Op Resp)}
    (hnd : (l.map KeyedLinItem.id).Nodup) {x y : KeyedLinItem Op Resp}
    (hx : x ∈ l) (hy : y ∈ l) (hid : x.id = y.id) : x = y := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hx with rfl | hxs <;> rcases List.mem_cons.1 hy with rfl | hys
      · rfl
      · exact False.elim (hnd.1 (hid ▸ List.mem_map_of_mem hys))
      · exact False.elim (hnd.1 (hid.symm ▸ List.mem_map_of_mem hxs))
      · exact ih hnd.2 hxs hys

end KeyedLin

/-! ## Section 7: Counterexample Witness Helpers & Sequential RW Keyed Lemmas -/

section WitnessAndRWHelpers

/-- A `Nodup` list `L` whose elements all belong to `S` satisfies `L.length ≤ S.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {L S : List α}
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ S) : L.length ≤ S.length := by
  have hcard : L.toFinset.card ≤ S.toFinset.card := by
    refine Finset.card_le_card ?_
    intro x hx
    simp only [List.mem_toFinset] at hx ⊢
    exact hsub x hx
  rw [List.toFinset_card_of_nodup hnd] at hcard
  exact le_trans hcard (List.toFinset_card_le S)

/-- Composing two `runSched` chunks cleanly preserves final state existential witnesses. -/
theorem runSched_chain {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st0 st1 : ExecState A} {s1 s2 : List (SchedEvent N O.Op A.Arg)} {P : ExecState A → Prop}
    (h1 : runSched A st0 s1 = some st1)
    (h2 : ∃ st2, runSched A st1 s2 = some st2 ∧ P st2) :
    ∃ st2, runSched A st0 (s1 ++ s2) = some st2 ∧ P st2 := by
  rcases h2 with ⟨st2, hs2, hp⟩
  exact ⟨st2, by simp only [runSched_append, h1, hs2], hp⟩

/-- Boolean equality checker on `RecOutcome Resp`. -/
def eqRecOutcome {Resp : Type} (eqR : Resp → Resp → Bool) :
    RecOutcome Resp → RecOutcome Resp → Bool
  | .fail, .fail => true
  | .ok a, .ok b => eqR a b
  | _, _ => false

/-- Soundness of `eqRecOutcome`. -/
theorem eqRecOutcome_eq {Resp : Type} {eqR : Resp → Resp → Bool}
    (heq : ∀ a b : Resp, eqR a b = true → a = b) {x y : RecOutcome Resp}
    (h : eqRecOutcome eqR x y = true) : x = y := by
  cases x <;> cases y <;> simp [eqRecOutcome] at h ⊢
  exact heq _ _ h

/-- Boolean equality checker on `RWOp ℕ`. -/
def eqRWOpNat : RWOp ℕ → RWOp ℕ → Bool
  | .write a, .write b => decide (a = b)
  | .read, .read => true
  | _, _ => false

/-- Soundness of `eqRWOpNat`. -/
theorem eqRWOpNat_eq {a b : RWOp ℕ} (h : eqRWOpNat a b = true) : a = b := by
  cases a <;> cases b <;> simp [eqRWOpNat] at h ⊢
  exact h

/-- Boolean equality checker on `RWOutcome ℕ`. -/
def eqRWOutNat : RWOutcome ℕ → RWOutcome ℕ → Bool
  | .writeAck, .writeAck => true
  | .readVal a, .readVal b => decide (a = b)
  | _, _ => false

/-- Soundness of `eqRWOutNat`. -/
theorem eqRWOutNat_eq {a b : RWOutcome ℕ} (h : eqRWOutNat a b = true) : a = b := by
  cases a <;> cases b <;> simp [eqRWOutNat] at h ⊢
  exact h

/-- Typed alias of `eqRWOpNat` on `(rwAbsObj ℕ 0).Op`. -/
def eqRWOpNat' : (rwAbsObj ℕ 0).Op → (rwAbsObj ℕ 0).Op → Bool := eqRWOpNat

/-- Typed alias of `eqRWOutNat` on `(rwAbsObj ℕ 0).Resp`. -/
def eqRWOutNat' : (rwAbsObj ℕ 0).Resp → (rwAbsObj ℕ 0).Resp → Bool := eqRWOutNat

/-- Soundness of `eqRWOpNat'`. -/
theorem eqRWOpNat'_eq {a b : (rwAbsObj ℕ 0).Op} (h : eqRWOpNat' a b = true) : a = b :=
  eqRWOpNat_eq h

/-- Soundness of `eqRWOutNat'`. -/
theorem eqRWOutNat'_eq {a b : (rwAbsObj ℕ 0).Resp} (h : eqRWOutNat' a b = true) : a = b :=
  eqRWOutNat_eq h

/-- Boolean history check that entry `i` completed with `exp`. -/
def hasOut {Op Resp : Type} (eqR : Resp → Resp → Bool)
    (hist : List (OpHistEntry Op Resp)) (i : ℕ) (exp : RecOutcome Resp) : Bool :=
  match hist[i]? with
  | some e => match e.outcome with | some o => eqRecOutcome eqR o exp | none => false
  | none => false

/-- Soundness of `hasOut` via `hist[i]?`. -/
theorem hasOut_eq {Op Resp : Type} {eqR : Resp → Resp → Bool}
    (heq : ∀ a b : Resp, eqR a b = true → a = b)
    {hist : List (OpHistEntry Op Resp)} {i : ℕ} {exp : RecOutcome Resp}
    (h : hasOut eqR hist i exp = true) :
    (hist[i]?).bind OpHistEntry.outcome = some exp := by
  unfold hasOut at h
  cases hi : hist[i]? with
  | none => simp [hi] at h
  | some e =>
      simp only [hi] at h
      cases ho : e.outcome with
      | none => simp [ho] at h
      | some o =>
          simp only [ho] at h
          simp [Option.bind_some, ho, eqRecOutcome_eq heq h]

/-- Extraction of indexed `hist[i].outcome = some exp` from `hasOut`. -/
theorem outcome_of_hasOut {Op Resp : Type} {eqR : Resp → Resp → Bool}
    (heq : ∀ a b : Resp, eqR a b = true → a = b)
    {hist : List (OpHistEntry Op Resp)} {i : ℕ} {exp : RecOutcome Resp}
    (h : hasOut eqR hist i exp = true) (hi : i < hist.length) :
    hist[i].outcome = some exp := by
  have hb := hasOut_eq heq h
  simpa [List.getElem?_eq_getElem hi] using hb

/-- Boolean real-time precedence check `hist[i].endTime ≤ hist[j].invTime`. -/
def rtLe {Op Resp : Type} (hist : List (OpHistEntry Op Resp)) (i j : ℕ) : Bool :=
  match hist[i]?, hist[j]? with
  | some ei, some ej => match ei.endTime with | some et => decide (et ≤ ej.invTime) | none => false
  | _, _ => false

/-- Extraction of existential real-time witness from `rtLe`. -/
theorem rtLe_eq {Op Resp : Type} {hist : List (OpHistEntry Op Resp)} {i j : ℕ}
    (hi : i < hist.length) (hj : j < hist.length) (h : rtLe hist i j = true) :
    ∃ et, hist[i].endTime = some et ∧ et ≤ hist[j].invTime := by
  unfold rtLe at h
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
  cases he : hist[i].endTime with
  | none => simp [he] at h
  | some et =>
      simp only [he, decide_eq_true_eq] at h
      exact ⟨et, rfl, h⟩

/-- Boolean history check that entry `i` executed `op`. -/
def hasOp {Op Resp : Type} (eqO : Op → Op → Bool)
    (hist : List (OpHistEntry Op Resp)) (i : ℕ) (op : Op) : Bool :=
  match hist[i]? with
  | some e => eqO e.op op
  | none => false

/-- Extraction of `hist[i].op = op` from `hasOp`. -/
theorem hasOp_eq {Op Resp : Type} {eqO : Op → Op → Bool}
    (heq : ∀ a b : Op, eqO a b = true → a = b)
    {hist : List (OpHistEntry Op Resp)} {i : ℕ} {op : Op}
    (hi : i < hist.length) (h : hasOp eqO hist i op = true) : hist[i].op = op := by
  unfold hasOp at h
  simp only [List.getElem?_eq_getElem hi] at h
  exact heq _ _ h

/-- If a `ValidLin` list `L` only contains `{a, b, c}` (`a, b, c` distinct `< hist.length`), all
three appear, and real-time order forces `a ≺ b ≺ c`, then `L = [a, b, c]`. -/
theorem validLin_unique_3 {O : AbsObj} {hist : List (OpHistEntry O.Op O.Resp)} {L : List ℕ}
    (hL : ValidLin O hist L) {a b c : ℕ}
    (ha_lt : a < hist.length) (hb_lt : b < hist.length) (hc_lt : c < hist.length)
    (hab : a ≠ b) (hbc : b ≠ c)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hsub : ∀ x ∈ L, x ∈ [a, b, c])
    (hrt_ab : ∃ et, hist[a].endTime = some et ∧ et ≤ hist[b].invTime)
    (hrt_bc : ∃ et, hist[b].endTime = some et ∧ et ≤ hist[c].invTime) :
    L = [a, b, c] := by
  obtain ⟨ia, hia_lt, hia⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨ib, hib_lt, hib⟩ := List.mem_iff_getElem.1 hb
  obtain ⟨ic, hic_lt, hic⟩ := List.mem_iff_getElem.1 hc
  rcases hrt_ab with ⟨e1, he1, hl1⟩
  rcases hrt_bc with ⟨e2, he2, hl2⟩
  have h12 : ia < ib := validLin_precedes hL hib_lt hia_lt (hib ▸ hb_lt) (hia ▸ ha_lt)
    (by simpa [hia] using he1) (by simpa [hib] using hl1) (by rw [hib, hia]; exact hab.symm)
  have h23 : ib < ic := validLin_precedes hL hic_lt hib_lt (hic ▸ hc_lt) (hib ▸ hb_lt)
    (by simpa [hib] using he2) (by simpa [hic] using hl2) (by rw [hic, hib]; exact hbc.symm)
  have hlen_le : L.length ≤ 3 := nodup_length_le_of_subset hL.1 hsub
  have hlen3 : L.length = 3 := by omega
  rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen3
  have hi0 : ia = 0 := by omega
  have hi1 : ib = 1 := by omega
  have hi2 : ic = 2 := by omega
  subst hi0 hi1 hi2; simp at hia hib hic; simp [hia, hib, hic]

/-- Four-element analog of `validLin_unique_3` forcing `L = [a, b, c, d]`. -/
theorem validLin_unique_4 {O : AbsObj} {hist : List (OpHistEntry O.Op O.Resp)} {L : List ℕ}
    (hL : ValidLin O hist L) {a b c d : ℕ}
    (ha_lt : a < hist.length) (hb_lt : b < hist.length)
    (hc_lt : c < hist.length) (hd_lt : d < hist.length)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (hsub : ∀ x ∈ L, x ∈ [a, b, c, d])
    (hrt_ab : ∃ et, hist[a].endTime = some et ∧ et ≤ hist[b].invTime)
    (hrt_bc : ∃ et, hist[b].endTime = some et ∧ et ≤ hist[c].invTime)
    (hrt_cd : ∃ et, hist[c].endTime = some et ∧ et ≤ hist[d].invTime) :
    L = [a, b, c, d] := by
  obtain ⟨ia, hia_lt, hia⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨ib, hib_lt, hib⟩ := List.mem_iff_getElem.1 hb
  obtain ⟨ic, hic_lt, hic⟩ := List.mem_iff_getElem.1 hc
  obtain ⟨id_, hid_lt, hid⟩ := List.mem_iff_getElem.1 hd
  rcases hrt_ab with ⟨e1, he1, hl1⟩
  rcases hrt_bc with ⟨e2, he2, hl2⟩
  rcases hrt_cd with ⟨e3, he3, hl3⟩
  have h12 : ia < ib := validLin_precedes hL hib_lt hia_lt (hib ▸ hb_lt) (hia ▸ ha_lt)
    (by simpa [hia] using he1) (by simpa [hib] using hl1) (by rw [hib, hia]; exact hab.symm)
  have h23 : ib < ic := validLin_precedes hL hic_lt hib_lt (hic ▸ hc_lt) (hib ▸ hb_lt)
    (by simpa [hib] using he2) (by simpa [hic] using hl2) (by rw [hic, hib]; exact hbc.symm)
  have h34 : ic < id_ := validLin_precedes hL hid_lt hic_lt (hid ▸ hd_lt) (hic ▸ hc_lt)
    (by simpa [hic] using he3) (by simpa [hid] using hl3) (by rw [hid, hic]; exact hcd.symm)
  have hlen_le : L.length ≤ 4 := nodup_length_le_of_subset hL.1 hsub
  have hlen4 : L.length = 4 := by omega
  rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen4
  have hi0 : ia = 0 := by omega
  have hi1 : ib = 1 := by omega
  have hi2 : ic = 2 := by omega
  have hi3 : id_ = 3 := by omega
  subst hi0 hi1 hi2 hi3; simp at hia hib hic hid; simp [hia, hib, hic, hid]

/-- Sequential state folded by applying `RWOp Val` items starting from `s`. -/
def rwFold {Val : Type} (s : Val) (l : List (KeyedLinItem (RWOp Val) (RWOutcome Val))) : Val :=
  l.foldl (fun st x => (applyRW st x.op).1) s

/-- Inductive sequential step-soundness invariant for `KeyedLinItem (RWOp Val) (RWOutcome Val)`. -/
def RWSeqStepOK {Val : Type} : Val → List (KeyedLinItem (RWOp Val) (RWOutcome Val)) → Prop
  | _, [] => True
  | s, x :: xs => (applyRW s x.op).2 = x.resp ∧ RWSeqStepOK (applyRW s x.op).1 xs

/-- Bridge from `RWSeqStepOK` to prefix `List.take i` step-soundness for `seqEval_keyed_correct`. -/
theorem rwSeqStepOK_to_take {Val : Type} (s : Val)
    (l : List (KeyedLinItem (RWOp Val) (RWOutcome Val)))
    (h : RWSeqStepOK s l) (i : ℕ) (hi : i < l.length) :
    (applyRW ((l.take i).foldl (fun st x => (applyRW st x.op).1) s) l[i].op).2 = l[i].resp := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => exact h.1
      | succ i' =>
          simpa [List.take_succ_cons, List.foldl_cons] using
            ih (applyRW s x.op).1 h.2 i' (Nat.lt_of_succ_lt_succ hi)

/-- Appending via `insertKeyed` equals `l ++ [item]` when `item.key` strictly exceeds all keys in `l`. -/
theorem insertKeyed_eq_append {Op Resp : Type} (item : KeyedLinItem Op Resp)
    (l : List (KeyedLinItem Op Resp)) (h : ∀ y ∈ l, LinKey.Lt y.key item.key) :
    insertKeyed item l = l ++ [item] := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      have hy := h y (by simp)
      have hnot : ¬ LinKey.Lt item.key y.key := fun hlt => linKey_not_lt_self y.key (linKey_lt_trans hy hlt)
      have hfalse : LinKey.lt item.key y.key = false :=
        Bool.eq_false_iff.mpr (fun hlt => hnot ((linKey_lt_iff _ _).1 hlt))
      simp [insertKeyed, hfalse, ih (fun z hz => h z (by simp [hz]))]

/-- Appending one `RW` item preserves `RWSeqStepOK` and advances `rwFold`. -/
theorem rwSeqStepOK_append {Val : Type} (s : Val)
    (l : List (KeyedLinItem (RWOp Val) (RWOutcome Val)))
    (item : KeyedLinItem (RWOp Val) (RWOutcome Val))
    (h : RWSeqStepOK s l) (hitem : (applyRW (rwFold s l) item.op).2 = item.resp) :
    RWSeqStepOK s (l ++ [item]) ∧ rwFold s (l ++ [item]) = (applyRW (rwFold s l) item.op).1 := by
  induction l generalizing s with
  | nil => exact ⟨⟨hitem, trivial⟩, rfl⟩
  | cons x xs ih =>
      have ⟨h1, h2⟩ := ih (applyRW s x.op).1 h.2 hitem
      exact ⟨⟨h.1, h1⟩, h2⟩

/-- Erasing a `.read` item preserves `RWSeqStepOK` and `rwFold` unchanged. -/
theorem rwSeqStepOK_erase_read {Val : Type} (s : Val) (tid : ℕ)
    (l : List (KeyedLinItem (RWOp Val) (RWOutcome Val)))
    (h : RWSeqStepOK s l) (hr : ∀ x ∈ l, x.id = tid → x.op = .read) :
    RWSeqStepOK s (eraseById tid l) ∧ rwFold s (eraseById tid l) = rwFold s l := by
  induction l generalizing s with
  | nil => exact ⟨trivial, rfl⟩
  | cons x xs ih =>
      unfold eraseById; split_ifs with heq
      · simp only [beq_iff_eq] at heq
        have hx : x.op = .read := hr x (by simp) heq
        have hstep1 : (applyRW s x.op).1 = s := by simp [hx, applyRW]
        have ⟨h1, h2⟩ := ih s (by simpa [hstep1] using h.2) (fun y hy => hr y (by simp [hy]))
        exact ⟨h1, by simpa [rwFold, List.foldl_cons, hstep1] using h2⟩
      · have ⟨h1, h2⟩ := ih (applyRW s x.op).1 h.2 (fun y hy => hr y (by simp [hy]))
        exact ⟨⟨h.1, h1⟩, by simpa [rwFold, List.foldl_cons] using h2⟩

/-- Inserting an overwritten `.write v` immediately before an overwriting `.write` at `(tw, 1, 0)`
preserves `RWSeqStepOK` and leaves the final register value `rwFold` unchanged. -/
theorem rwSeqStepOK_insert_before_write {Val : Type} (s : Val) (tw tm : ℕ) (v : Val)
    (tid : ℕ) (l : List (KeyedLinItem (RWOp Val) (RWOutcome Val)))
    (h : RWSeqStepOK s l) (hs : KeyedSorted l)
    (hw : ∃ w ∈ l, w.key = (tw, 1, 0) ∧ ∃ vw, w.op = .write vw)
    (hnor : ∀ y ∈ l, y.op = .read → y.key.1 ≠ tw) :
    let item : KeyedLinItem (RWOp Val) (RWOutcome Val) := ⟨(tw, 0, tm), tid, .write v, .writeAck⟩
    RWSeqStepOK s (insertKeyed item l) ∧ rwFold s (insertKeyed item l) = rwFold s l := by
  intro item
  induction l generalizing s with
  | nil => rcases hw with ⟨w, hm, _⟩; simp at hm
  | cons y ys ih =>
      unfold insertKeyed; split_ifs with hlt
      · rw [linKey_lt_iff] at hlt
        have hy_fst : y.key.1 = tw := by
          rcases hw with ⟨w, hwm, hwkey, _⟩
          have hyw_le : y.key.1 ≤ tw := by
            rcases List.mem_cons.1 hwm with rfl | hwys
            · simp [hwkey]
            · have hpw := (List.pairwise_cons.1 hs).1 w hwys
              rw [hwkey] at hpw
              rcases hpw with hlt' | ⟨heq', _⟩ <;> omega
          have hiy_le : tw ≤ y.key.1 := by
            dsimp only [LinKey.Lt, item] at hlt
            rcases hlt with h1 | ⟨h1, _⟩ <;> omega
          omega
        have hy_write : ∃ vy, y.op = .write vy := by
          cases hyop : y.op with
          | write vy => exact ⟨vy, rfl⟩
          | read => exact False.elim (hnor y (by simp) hyop hy_fst)
        rcases hy_write with ⟨vy, hyop⟩
        refine ⟨⟨rfl, ⟨by simpa [applyRW, hyop] using h.1, by simpa [applyRW, hyop] using h.2⟩⟩, ?_⟩
        simp [item, rwFold, List.foldl_cons, applyRW, hyop]
      · have hnot : ¬ LinKey.Lt item.key y.key := fun hlt' => hlt ((linKey_lt_iff _ _).2 hlt')
        rcases hw with ⟨w, hwm, hwkey, vw, hwop⟩
        have hwys : w ∈ ys := by
          rcases List.mem_cons.1 hwm with rfl | hys
          · have hltw : LinKey.Lt item.key w.key :=
              Or.inr ⟨by simp [item, hwkey], Or.inl (by simp [item, hwkey])⟩
            exact False.elim (hnot hltw)
          · exact hys
        have hs_ys : KeyedSorted ys := (List.pairwise_cons.1 hs).2
        have ⟨h1, h2⟩ := ih (applyRW s y.op).1 h.2 hs_ys ⟨w, hwys, hwkey, vw, hwop⟩
          (fun z hz => hnor z (by simp [hz]))
        exact ⟨⟨h.1, h1⟩, by simpa [rwFold, List.foldl_cons] using h2⟩

end WitnessAndRWHelpers

end PNP.BenBaruchHR20RecoverableModelCore
