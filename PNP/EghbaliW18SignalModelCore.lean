/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.EGWZ19SignalDetectionCore
import PNP.IRT22AnonElectionModelCore

/-!
# Abortable Shared-Memory Model, RMR Accounting, and Safe Configurations (Eghbali–Woelfel 2018)

Core formalization of the abortable shared-memory system model, explicit `(writer, seq, payload)`
write tagging, knowing relations `K₁, K₂, K₃`, hidden processes `H`, and safe configurations
(`Safe`) from Sections 3.1–3.3 of:
- Aryaz Eghbali and Philipp Woelfel,
  *An Almost Tight RMR Lower Bound for Abortable Test-And-Set*,
  32nd International Symposium on Distributed Computing (*DISC 2018*),
  LIPIcs Vol. 121, Art. 21, pp. 21:1–21:18, `doi:10.4230/LIPIcs.DISC.2018.21`
  (full technical report: `https://arxiv.org/abs/1805.04840v1`).

## Main Components

1. **Abortable Shared-Memory Machine & Explicit `(writer, seq, payload)` Tagging:**
   - `SchedAct n`, `Schedule n`, `projSched`, `RegVal n V`, `AbortableLEAlg`, `Config`, `execCfg`,
     `ExecEvent`, and `execTrace`.
   - Built-in monotonic write sequence tags `(p, some (seq, payload))` enforce unique writes across
     every reachable execution (`TaggedExecInv`).
   - Exact CC+DSM cache validity (`hasValidCache`, `inCacheSet`), RMR counting (`rmrProc`), and
     the local-vs-remote equivalence proving `Claim 10(a)` (`claim10a_proj_same_rmr`).
2. **Knowing Relations `K₁, K₂, K₃`, Hidden Sets `H_r, H`, and Safe Configurations (`SafeSched`):**
   - `inK1`, `inK2`, `inK3`, `inK`, `HiddenRemoteState` (`H1`/`H2`), and `SafeSched`.
   - Proofs of `Claim 10(b)`, `Claim 8`, `Claim 11` / `Corollary 11`, `Claim 12`, `Claim 13`, and
     `Claim 14` (`claim14_zeroRMR_safe`), together with correctness predicates (`AbortableLESafety`,
     `DeadlockFreeParticipating`, `BoundedAborts`, `AbortableLECorrect`).
3. **Bridges to `EGWZ19SignalDetectionCore` and `IRT22AnonElectionModelCore`:**
   - Embedding of `EGWZ19SignalDetectionCore.Proc` / `Schedule` / `ReaderOnly` schedules and
     translation from `ExecOp` to atomic `IRT22AnonElectionModelCore.RWOp`.
-/

set_option autoImplicit false

namespace PNP.EghbaliW18SignalModelCore

open PNP.EGWZ19SignalDetectionCore
open PNP.IRT22AnonElectionModelCore

/-! ## Section 1: Schedule Alphabet, Tagged Registers, and Machine Semantics -/

/-- An atomic scheduling symbol: either process `p` takes a shared-memory step or receives an abort
signal `p^⊤`. -/
inductive SchedAct (n : Nat) where
  | step (p : Fin n)
  | abort (p : Fin n)
  deriving DecidableEq, Repr

/-- A finite execution schedule is a list of scheduling symbols. -/
abbrev Schedule (n : Nat) := List (SchedAct n)

/-- The process targeted by a scheduling symbol. -/
def schedProc {n : Nat} : SchedAct n → Fin n
  | .step p => p
  | .abort p => p

/-- Project a schedule onto the process set `P` (retaining both `.step p` and `.abort p` for
`p ∈ P`). -/
def projSched {n : Nat} (P : Finset (Fin n)) (σ : Schedule n) : Schedule n :=
  σ.filter (fun a => decide (schedProc a ∈ P))

/-- The set of processes that appear as a non-abort `.step p` in schedule `σ`. -/
def schedStepProcs {n : Nat} : Schedule n → Finset (Fin n)
  | [] => ∅
  | .step p :: σ => insert p (schedStepProcs σ)
  | .abort _ :: σ => schedStepProcs σ

/-- Projection distributes over schedule concatenation. -/
@[simp]
theorem projSched_append {n : Nat} (P : Finset (Fin n)) (σ₁ σ₂ : Schedule n) :
    projSched P (σ₁ ++ σ₂) = projSched P σ₁ ++ projSched P σ₂ := by
  simp [projSched, List.filter_append]

/-- Idempotence of schedule projection. -/
@[simp]
theorem projSched_idem {n : Nat} (P : Finset (Fin n)) (σ : Schedule n) :
    projSched P (projSched P σ) = projSched P σ := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
      by_cases h : schedProc a ∈ P
      · simp [projSched, h]
      · simp [projSched, h]

/-- Projecting onto `P₁` and then `P₂` equals projecting onto `P₁ ∩ P₂`. -/
theorem projSched_inter {n : Nat} (P₁ P₂ : Finset (Fin n)) (σ : Schedule n) :
    projSched P₂ (projSched P₁ σ) = projSched (P₁ ∩ P₂) σ := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
      simp only [projSched, List.filter_cons] at ih ⊢
      by_cases h1 : schedProc a ∈ P₁ <;> by_cases h2 : schedProc a ∈ P₂ <;>
        simp [h1, h2, Finset.mem_inter] at ih ⊢ <;> exact ih

/-- `schedStepProcs` of a concatenated schedule is the union of step processes. -/
@[simp]
theorem schedStepProcs_append {n : Nat} (σ₁ σ₂ : Schedule n) :
    schedStepProcs (σ₁ ++ σ₂) = schedStepProcs σ₁ ∪ schedStepProcs σ₂ := by
  induction σ₁ with
  | nil => simp [schedStepProcs]
  | cons a σ₁ ih =>
      cases a with
      | step p => simp [schedStepProcs, ih, Finset.insert_union]
      | abort p => simp [schedStepProcs, ih]

/-- Any process appearing in `schedStepProcs (projSched P σ)` belongs to `P`. -/
theorem mem_of_mem_schedStepProcs_proj {n : Nat} {P : Finset (Fin n)} {σ : Schedule n} {p : Fin n}
    (hp : p ∈ schedStepProcs (projSched P σ)) : p ∈ P := by
  induction σ with
  | nil => simp [projSched, schedStepProcs] at hp
  | cons a σ ih =>
      simp only [projSched, List.filter_cons] at hp
      by_cases ha : schedProc a ∈ P
      · have hdec : decide (schedProc a ∈ P) = true := decide_eq_true ha
        simp only [hdec, ↓reduceIte] at hp
        cases a with
        | step q =>
            simp only [schedProc] at ha
            simp only [schedStepProcs, Finset.mem_insert] at hp
            rcases hp with rfl | hp
            · exact ha
            · exact ih hp
        | abort q =>
            simp only [schedStepProcs] at hp
            exact ih hp
      · have hdec : decide (schedProc a ∈ P) = false := decide_eq_false ha
        simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hp
        exact ih hp

/-- Tagged register contents: `(writer, some (writeSeq, payload))` after a write, or
`(owner r, none)` initially. Explicit writer tagging makes `(a, x)` provenance available
throughout every execution state. -/
abbrev RegVal (n : Nat) (V : Type) := Fin n × Option (Nat × V)

/-- Whether a register value carries a non-`⊥` write tag `(p, x)`. -/
def RegVal.isTagged {n : Nat} {V : Type} (v : RegVal n V) : Bool :=
  v.2.isSome

/-- One deterministic local step specification of a process in state `s`: halted with an election
decision, poised to read `r`, or poised to write `payload` to `r`. -/
inductive RegAction (R n : Nat) (S V : Type) where
  | halted (res : ElectionDecision)
  | read (r : Fin R) (cont : RegVal n V → S)
  | write (r : Fin R) (payload : V) (next : S)

/-- Whether a `RegAction` is `.halted _`. -/
def RegAction.isHalted {R n : Nat} {S V : Type} : RegAction R n S V → Bool
  | .halted _ => true
  | .read _ _ => false
  | .write _ _ _ => false

/-- Extract the decision if halted. -/
def RegAction.decision? {R n : Nat} {S V : Type} :
    RegAction R n S V → Option ElectionDecision
  | .halted res => some res
  | .read _ _ => none
  | .write _ _ _ => none

/-- An asynchronous shared-memory algorithm over `n` processes (`Fin n`) and `R` registers
(`Fin R`) partitioned into disjoint local home segments `R_p = {r | owner r = p}`. -/
structure AbortableLEAlg (n R : Nat) (S V : Type) where
  -- Home process owning each register `r` (DSM partition `R_p`).
  owner : Fin R → Fin n
  -- Designated local register `homeReg p ∈ R_p` for each process `p`.
  homeReg : Fin n → Fin R
  -- Proof that `homeReg p` belongs to `R_p`.
  homeReg_owner : ∀ p, owner (homeReg p) = p
  -- Initial local state of each process.
  initState : Fin n → S
  -- Next atomic action or halting decision in local state `s`.
  action : Fin n → S → RegAction R n S V
  -- Local state transition when a non-halted process first receives the abort signal.
  onAbort : Fin n → S → S

/-- Global execution configuration tracking register values, local states, abort-received flags,
and per-process write counters ensuring every write produces a distinct `(p, some (seq, val))`. -/
structure Config (n R : Nat) (S V : Type) where
  -- Current register contents.
  mem : Fin R → RegVal n V
  -- Current local state of each process.
  proc : Fin n → S
  -- Whether each process has already received an abort signal.
  aborted : Fin n → Bool
  -- Monotonic write counter per process used to tag writes uniquely.
  writeSeq : Fin n → Nat

namespace AbortableLEAlg

variable {n R : Nat} {S V : Type}

/-- Initial configuration `Γ` of algorithm `A`. -/
def initConfig (A : AbortableLEAlg n R S V) : Config n R S V where
  mem := fun r => (A.owner r, none)
  proc := A.initState
  aborted := fun _ => false
  writeSeq := fun _ => 0

/-- Whether process `p` has halted in configuration `C`. -/
def isHalted (A : AbortableLEAlg n R S V) (C : Config n R S V) (p : Fin n) : Bool :=
  (A.action p (C.proc p)).isHalted

/-- The decision of process `p` in configuration `C` (`none` if not yet halted). -/
def outcome (A : AbortableLEAlg n R S V) (C : Config n R S V) (p : Fin n) :
    Option ElectionDecision :=
  (A.action p (C.proc p)).decision?

/-- Set of processes that have terminated with `notLeader` (`lose`) in configuration `C`. -/
def lostSet (A : AbortableLEAlg n R S V) (C : Config n R S V) : Finset (Fin n) :=
  Finset.univ.filter (fun p => A.outcome C p == some .notLeader)

/-- Set of processes that have terminated with `leader` (`win`) in configuration `C`. -/
def wonSet (A : AbortableLEAlg n R S V) (C : Config n R S V) : Finset (Fin n) :=
  Finset.univ.filter (fun p => A.outcome C p == some .leader)

/-- Advance configuration `C` by one scheduling symbol `a`. -/
def stepCfg (A : AbortableLEAlg n R S V) (C : Config n R S V) :
    SchedAct n → Config n R S V
  | .abort p =>
      if !C.aborted p && !(A.action p (C.proc p)).isHalted then
        { C with
          proc := Function.update C.proc p (A.onAbort p (C.proc p))
          aborted := Function.update C.aborted p true }
      else C
  | .step p =>
      match A.action p (C.proc p) with
      | .halted _ => C
      | .read r cont =>
          { C with proc := Function.update C.proc p (cont (C.mem r)) }
      | .write r payload next =>
          let v : RegVal n V := (p, some (C.writeSeq p, payload))
          { C with
            mem := Function.update C.mem r v
            proc := Function.update C.proc p next
            writeSeq := Function.update C.writeSeq p (C.writeSeq p + 1) }

/-- Execute schedule `σ` starting from configuration `C`. -/
def execCfg (A : AbortableLEAlg n R S V) (C : Config n R S V) :
    Schedule n → Config n R S V
  | [] => C
  | a :: σ => execCfg A (A.stepCfg C a) σ

/-- Executing the empty schedule is the identity. -/
@[simp]
theorem execCfg_nil (A : AbortableLEAlg n R S V) (C : Config n R S V) :
    A.execCfg C [] = C := rfl

/-- Executing `a :: σ` steps by `a` and then runs `σ`. -/
@[simp]
theorem execCfg_cons (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (a : SchedAct n) (σ : Schedule n) :
    A.execCfg C (a :: σ) = A.execCfg (A.stepCfg C a) σ := rfl

/-- Executing `σ₁ ++ σ₂` composes `execCfg`. -/
theorem execCfg_append (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (σ₁ σ₂ : Schedule n) :
    A.execCfg C (σ₁ ++ σ₂) = A.execCfg (A.execCfg C σ₁) σ₂ := by
  induction σ₁ generalizing C with
  | nil => rfl
  | cons a σ₁ ih => exact ih (A.stepCfg C a)

/-- Reachability from `A.initConfig`. -/
def Reachable (A : AbortableLEAlg n R S V) (C : Config n R S V) : Prop :=
  ∃ σ : Schedule n, A.execCfg A.initConfig σ = C

/-- Once process `p` has halted, neither `.step p` nor `.abort p` alters `p`'s state or decision. -/
theorem halted_preserved_step (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (p : Fin n) (h : A.isHalted C p = true) (a : SchedAct n) :
    (A.stepCfg C a).proc p = C.proc p ∧
      (A.stepCfg C a).aborted p = C.aborted p ∧
      (A.stepCfg C a).writeSeq p = C.writeSeq p ∧
      A.isHalted (A.stepCfg C a) p = true ∧
      A.outcome (A.stepCfg C a) p = A.outcome C p := by
  simp only [isHalted] at h
  cases a with
  | abort q =>
      by_cases hq : q = p
      · subst hq
        simp [stepCfg, h, isHalted, outcome]
      · by_cases cond : (!C.aborted q && !(A.action q (C.proc q)).isHalted) = true
        · simp [stepCfg, cond, Function.update_of_ne (Ne.symm hq), isHalted, outcome, h]
        · simp [stepCfg, cond, isHalted, outcome, h]
  | step q =>
      by_cases hq : q = p
      · subst hq
        cases hact : A.action q (C.proc q) <;> rw [hact] at h <;> cases h
        exact ⟨by simp [stepCfg, hact], by simp [stepCfg, hact], by simp [stepCfg, hact],
          by simp [stepCfg, hact, isHalted, RegAction.isHalted], by simp [stepCfg, hact]⟩
      · cases hact : A.action q (C.proc q) <;>
          simp [stepCfg, hact, Function.update_of_ne (Ne.symm hq), isHalted, outcome, h]

/-- Halted status and outcome are monotone across arbitrary schedules. -/
theorem halted_preserved_exec (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (p : Fin n) (h : A.isHalted C p = true) (σ : Schedule n) :
    (A.execCfg C σ).proc p = C.proc p ∧
      (A.execCfg C σ).aborted p = C.aborted p ∧
      (A.execCfg C σ).writeSeq p = C.writeSeq p ∧
      A.isHalted (A.execCfg C σ) p = true ∧
      A.outcome (A.execCfg C σ) p = A.outcome C p := by
  induction σ generalizing C with
  | nil => simp [h]
  | cons a σ ih =>
      have hs := A.halted_preserved_step C p h a
      obtain ⟨hp, ha, hw, hH, hO⟩ := ih (A.stepCfg C a) hs.2.2.2.1
      exact ⟨hp.trans hs.1, ha.trans hs.2.1, hw.trans hs.2.2.1, hH, hO.trans hs.2.2.2.2⟩

/-- `lostSet` is monotone along any schedule continuation. -/
theorem lostSet_subset_exec (A : AbortableLEAlg n R S V) (C : Config n R S V) (σ : Schedule n) :
    A.lostSet C ⊆ A.lostSet (A.execCfg C σ) := by
  intro p hp
  simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hp ⊢
  have hhalted : A.isHalted C p = true := by
    simp only [isHalted]
    cases hact : A.action p (C.proc p) <;> simp [outcome, hact, RegAction.decision?] at hp
    rfl
  rw [(A.halted_preserved_exec C p hhalted σ).2.2.2.2, hp]

/-- A step by `q ≠ p` does not change `p`'s local state, abort flag, or write counter. -/
theorem stepCfg_other_proc (A : AbortableLEAlg n R S V) (C : Config n R S V)
    {p q : Fin n} (hne : q ≠ p) (a : SchedAct n) (ha : schedProc a = q) :
    (A.stepCfg C a).proc p = C.proc p ∧
      (A.stepCfg C a).aborted p = C.aborted p ∧
      (A.stepCfg C a).writeSeq p = C.writeSeq p := by
  have hne' : p ≠ q := hne.symm
  cases a with
  | abort r =>
      simp only [schedProc] at ha; subst ha
      by_cases cond : (!C.aborted r && !(A.action r (C.proc r)).isHalted) = true
      · simp [stepCfg, cond, Function.update_of_ne hne']
      · simp [stepCfg, cond]
  | step r =>
      simp only [schedProc] at ha; subst ha
      cases hact : A.action r (C.proc r) <;> simp [stepCfg, hact, Function.update_of_ne hne']

/-- `aborted p = true` is preserved across all steps. -/
theorem aborted_preserved_step (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (p : Fin n) (h : C.aborted p = true) (a : SchedAct n) :
    (A.stepCfg C a).aborted p = true := by
  cases a with
  | abort q =>
      by_cases hq : q = p
      · subst hq; simp [stepCfg, h]
      · by_cases cond : (!C.aborted q && !(A.action q (C.proc q)).isHalted) = true
        · simp [stepCfg, cond, Function.update_of_ne (Ne.symm hq), h]
        · simp [stepCfg, cond, h]
  | step q =>
      cases hact : A.action q (C.proc q) <;> simp [stepCfg, hact, h]

/-- `aborted p = true` is preserved across any schedule. -/
theorem aborted_preserved_exec (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (p : Fin n) (h : C.aborted p = true) (σ : Schedule n) :
    (A.execCfg C σ).aborted p = true := by
  induction σ generalizing C with
  | nil => exact h
  | cons a σ ih => exact ih (A.stepCfg C a) (A.aborted_preserved_step C p h a)

/-- If `.abort p` does not occur in `σ` and `C.aborted p = false`, then `(A.execCfg C σ).aborted p = false`. -/
theorem aborted_false_of_not_mem (A : AbortableLEAlg n R S V) (C : Config n R S V)
    {p : Fin n} (hf : C.aborted p = false) {σ : Schedule n} (hnot : SchedAct.abort p ∉ σ) :
    (A.execCfg C σ).aborted p = false := by
  induction σ generalizing C with
  | nil => exact hf
  | cons a σ ih =>
      have ha : a ≠ .abort p := fun h => hnot (by subst h; exact List.mem_cons_self)
      have hσ : SchedAct.abort p ∉ σ := fun h => hnot (List.mem_cons_of_mem a h)
      refine ih (A.stepCfg C a) ?_ hσ
      cases a with
      | abort q =>
          have hqp : q ≠ p := fun h => ha (by subst h; rfl)
          by_cases cond : (!C.aborted q && !(A.action q (C.proc q)).isHalted) = true
          · simp [stepCfg, cond, Function.update_of_ne hqp.symm, hf]
          · simp [stepCfg, cond, hf]
      | step q =>
          cases hact : A.action q (C.proc q) <;> simp [stepCfg, hact, hf]

/-! ## Section 2: Execution Events, Traces, Valid Cache Copies, and RMR Complexity -/

/-- Atomic operation recorded in an execution event. -/
inductive ExecOp (R n : Nat) (V : Type) where
  | read (r : Fin R) (val : RegVal n V)
  | write (r : Fin R) (val : RegVal n V)
  | abort
  deriving DecidableEq

/-- A single observable execution event: acting process, operation, and whether that process is
halted immediately after the transition. -/
structure ExecEvent (n R : Nat) (V : Type) where
  -- Process performing the step or receiving the abort signal.
  proc : Fin n
  -- Operation performed (read, write, or abort).
  op : ExecOp R n V
  -- Whether `proc` enters a halted state immediately after this transition.
  haltedAfter : Bool
  deriving DecidableEq

/-- Whether an `ExecOp` is a shared-memory operation (read or write, not abort). -/
def ExecOp.isSharedMem {R n : Nat} {V : Type} : ExecOp R n V → Bool
  | .read _ _ => true
  | .write _ _ => true
  | .abort => false

/-- The event (if any) generated by advancing configuration `C` on symbol `a`. -/
def stepEvent (A : AbortableLEAlg n R S V) (C : Config n R S V) :
    SchedAct n → Option (ExecEvent n R V)
  | .abort p =>
      if !C.aborted p && !(A.action p (C.proc p)).isHalted then
        some ⟨p, .abort, (A.action p (A.onAbort p (C.proc p))).isHalted⟩
      else none
  | .step p =>
      match A.action p (C.proc p) with
      | .halted _ => none
      | .read r cont =>
          some ⟨p, .read r (C.mem r), (A.action p (cont (C.mem r))).isHalted⟩
      | .write r payload next =>
          let v : RegVal n V := (p, some (C.writeSeq p, payload))
          some ⟨p, .write r v, (A.action p next).isHalted⟩

/-- The finite execution trace `Exec(C, σ)` generated by running `σ` from `C`. -/
def execTrace (A : AbortableLEAlg n R S V) (C : Config n R S V) :
    Schedule n → List (ExecEvent n R V)
  | [] => []
  | a :: σ =>
      match A.stepEvent C a with
      | none => execTrace A (A.stepCfg C a) σ
      | some ev => ev :: execTrace A (A.stepCfg C a) σ

/-- Trace of the empty schedule is empty. -/
@[simp]
theorem execTrace_nil (A : AbortableLEAlg n R S V) (C : Config n R S V) :
    A.execTrace C [] = [] := rfl

/-- Trace of `σ₁ ++ σ₂` concatenates `execTrace C σ₁` and `execTrace (execCfg C σ₁) σ₂`. -/
theorem execTrace_append (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (σ₁ σ₂ : Schedule n) :
    A.execTrace C (σ₁ ++ σ₂) =
      A.execTrace C σ₁ ++ A.execTrace (A.execCfg C σ₁) σ₂ := by
  induction σ₁ generalizing C with
  | nil => rfl
  | cons a σ₁ ih =>
      simp only [List.cons_append, execTrace, execCfg]
      cases A.stepEvent C a with
      | none => exact ih (A.stepCfg C a)
      | some ev => simp [ih (A.stepCfg C a)]

/-- Project an execution trace onto processes in `P`. -/
def projTrace {n R : Nat} {V : Type} (P : Finset (Fin n))
    (E : List (ExecEvent n R V)) : List (ExecEvent n R V) :=
  E.filter (fun ev => decide (ev.proc ∈ P))

/-- Trace projection distributes over concatenation. -/
@[simp]
theorem projTrace_append {n R : Nat} {V : Type} (P : Finset (Fin n))
    (E₁ E₂ : List (ExecEvent n R V)) :
    projTrace P (E₁ ++ E₂) = projTrace P E₁ ++ projTrace P E₂ := by
  simp [projTrace, List.filter_append]

/-- Projecting onto `P₁` and then `P₂` equals projecting onto `P₁ ∩ P₂`. -/
theorem projTrace_inter {n R : Nat} {V : Type} (P₁ P₂ : Finset (Fin n))
    (E : List (ExecEvent n R V)) :
    projTrace P₂ (projTrace P₁ E) = projTrace (P₁ ∩ P₂) E := by
  induction E with
  | nil => rfl
  | cons ev E ih =>
      simp only [projTrace, List.filter_cons] at ih ⊢
      by_cases h1 : ev.proc ∈ P₁ <;> by_cases h2 : ev.proc ∈ P₂ <;>
        simp [h1, h2, Finset.mem_inter] at ih ⊢ <;> exact ih

/-- Any event emitted by `stepEvent` belongs to `schedProc a`. -/
theorem stepEvent_proc {A : AbortableLEAlg n R S V} {C : Config n R S V}
    {a : SchedAct n} {ev : ExecEvent n R V} (h : A.stepEvent C a = some ev) :
    ev.proc = schedProc a := by
  cases a with
  | abort p =>
      simp only [stepEvent] at h
      split_ifs at h
      simp only [Option.some.injEq] at h
      rw [← h]; rfl
  | step p =>
      simp only [stepEvent] at h
      cases hact : A.action p (C.proc p) <;> simp [hact] at h
      · rw [← h]; rfl
      · rw [← h]; rfl

/-- Any event occurring in `execTrace A C σ` belongs to `schedProc` of some symbol in `σ`. -/
theorem mem_execTrace_proc_mem {A : AbortableLEAlg n R S V} {C : Config n R S V}
    {σ : Schedule n} {ev : ExecEvent n R V} (h : ev ∈ A.execTrace C σ) :
    ∃ a ∈ σ, ev.proc = schedProc a := by
  induction σ generalizing C with
  | nil => cases h
  | cons a σ ih =>
      simp only [execTrace] at h
      cases hs : A.stepEvent C a with
      | none =>
          rw [hs] at h
          obtain ⟨b, hb, hp⟩ := ih h
          exact ⟨b, List.mem_cons_of_mem a hb, hp⟩
      | some ev0 =>
          rw [hs] at h
          rcases List.mem_cons.1 h with rfl | htail
          · exact ⟨a, List.mem_cons_self, stepEvent_proc hs⟩
          · obtain ⟨b, hb, hp⟩ := ih htail
            exact ⟨b, List.mem_cons_of_mem a hb, hp⟩

/-- If `σ` uses only processes in `P`, then `projTrace P (execTrace A C σ) = execTrace A C σ`. -/
theorem projTrace_eq_of_sched_subset {A : AbortableLEAlg n R S V} (C : Config n R S V)
    {P : Finset (Fin n)} {σ : Schedule n} (hsub : ∀ a ∈ σ, schedProc a ∈ P) :
    projTrace P (A.execTrace C σ) = A.execTrace C σ := by
  rw [projTrace, List.filter_eq_self]
  intro ev hev
  obtain ⟨a, ha, hp⟩ := mem_execTrace_proc_mem hev
  simp [hp, hsub a ha]

/-- Update cache-validity bit for `(p, r)` across a single execution event. -/
def stepCache (p : Fin n) (r : Fin R) (cached : Bool) (ev : ExecEvent n R V) : Bool :=
  match ev.op with
  | .read r' _ => match ev.proc == p, r' == r with
    | true, true => true
    | _, _ => cached
  | .write r' _ => match r' == r with
    | true => ev.proc == p
    | false => cached
  | .abort => cached

/-- Whether process `p` holds a valid cache copy of register `r` at the end of trace `E`
(accessed `r` earlier and no other process wrote `r` afterwards). -/
def hasValidCache (p : Fin n) (r : Fin R) (E : List (ExecEvent n R V)) : Bool :=
  E.foldl (stepCache p r) false

/-- `hasValidCache` over concatenated traces uses `stepCache` folding from the prefix state. -/
theorem hasValidCache_append (p : Fin n) (r : Fin R) (E₁ E₂ : List (ExecEvent n R V)) :
    hasValidCache p r (E₁ ++ E₂) = E₂.foldl (stepCache p r) (hasValidCache p r E₁) :=
  List.foldl_append

/-- Effective local-cache + home-segment set `Cache_p(E)` for process `p` (empty if `p` has
halted in `C`). -/
def inCacheSet (owner : Fin R → Fin n) (p : Fin n) (haltedP : Bool)
    (E : List (ExecEvent n R V)) (r : Fin R) : Bool :=
  !haltedP && (owner r == p || hasValidCache p r E)

/-- Whether a single event `ev` incurs an RMR given current cache state `cache : Fin R → Bool`. -/
def evIncursRMR (owner : Fin R → Fin n) (cache : Fin R → Bool)
    (ev : ExecEvent n R V) : Bool :=
  match ev.op with
  | .abort => false
  | .write r _ => owner r != ev.proc
  | .read r _ => owner r != ev.proc && !cache r

/-- State for computing RMR counts along a trace: per-process/register cache validity and
per-process RMR count. -/
structure RMRState (n R : Nat) where
  -- Cache validity `cache p r` after prefix processed so far.
  cache : Fin n → Fin R → Bool
  -- Cumulative RMR count `rmr p` over prefix processed so far.
  rmr : Fin n → Nat

/-- Initial RMR-tracking state at `Γ` (empty caches, zero RMRs). -/
def initRMRState (n R : Nat) : RMRState n R where
  cache := fun _ _ => false
  rmr := fun _ => 0

/-- Advance `RMRState` across one event `ev`. -/
def stepRMRState (owner : Fin R → Fin n) (st : RMRState n R)
    (ev : ExecEvent n R V) : RMRState n R :=
  let rmr' := match evIncursRMR owner (st.cache ev.proc) ev with
    | true => Function.update st.rmr ev.proc (st.rmr ev.proc + 1)
    | false => st.rmr
  let cache' : Fin n → Fin R → Bool := fun p r => stepCache p r (st.cache p r) ev
  ⟨cache', rmr'⟩

/-- Run `RMRState` over a trace `E`. -/
def runRMRState (owner : Fin R → Fin n) (st : RMRState n R)
    (E : List (ExecEvent n R V)) : RMRState n R :=
  E.foldl (stepRMRState owner) st

/-- Number of RMRs incurred by process `p` in trace `E`. -/
def rmrProc (owner : Fin R → Fin n) (p : Fin n) (E : List (ExecEvent n R V)) : Nat :=
  (runRMRState owner (initRMRState n R) E).rmr p

/-- Total RMRs incurred by processes in `Q` during trace `E`. -/
def rmrSet (owner : Fin R → Fin n) (Q : Finset (Fin n)) (E : List (ExecEvent n R V)) : Nat :=
  ∑ p ∈ Q, rmrProc owner p E

/-- `runRMRState` distributes over trace concatenation. -/
theorem runRMRState_append (owner : Fin R → Fin n) (st : RMRState n R)
    (E₁ E₂ : List (ExecEvent n R V)) :
    runRMRState owner st (E₁ ++ E₂) = runRMRState owner (runRMRState owner st E₁) E₂ :=
  List.foldl_append

/-- `(runRMRState owner st E).cache p r` equals `E.foldl (stepCache p r) (st.cache p r)`. -/
theorem runRMRState_cache (owner : Fin R → Fin n) (st : RMRState n R)
    (E : List (ExecEvent n R V)) (p : Fin n) (r : Fin R) :
    (runRMRState owner st E).cache p r = E.foldl (stepCache p r) (st.cache p r) := by
  induction E generalizing st with
  | nil => rfl
  | cons ev E ih => exact ih (stepRMRState owner st ev)

/-- `(runRMRState owner (initRMRState n R) E).cache p r` equals `hasValidCache p r E`. -/
theorem runRMRState_cache_init (owner : Fin R → Fin n) (E : List (ExecEvent n R V))
    (p : Fin n) (r : Fin R) :
    (runRMRState owner (initRMRState n R) E).cache p r = hasValidCache p r E :=
  runRMRState_cache owner (initRMRState n R) E p r

/-- Shifting the initial `rmr` counter in `st` shifts the final `rmr` counter identically. -/
theorem runRMRState_rmr_shift (owner : Fin R → Fin n) (c₁ c₂ : Fin n → Nat)
    (cache : Fin n → Fin R → Bool) (E : List (ExecEvent n R V)) (p : Fin n) :
    (runRMRState owner ⟨cache, fun q => c₁ q + c₂ q⟩ E).rmr p =
      c₁ p + (runRMRState owner ⟨cache, c₂⟩ E).rmr p := by
  induction E generalizing c₁ c₂ cache with
  | nil => rfl
  | cons ev E ih =>
      simp only [runRMRState, List.foldl_cons, stepRMRState]
      by_cases hinc : evIncursRMR owner (cache ev.proc) ev = true
      · have hfn : Function.update (fun q => c₁ q + c₂ q) ev.proc (c₁ ev.proc + c₂ ev.proc + 1) =
            fun q => c₁ q + Function.update c₂ ev.proc (c₂ ev.proc + 1) q := by
          funext q
          by_cases hqp : q = ev.proc
          · subst hqp; simp [Function.update]; omega
          · simp [Function.update_of_ne hqp]
        simp only [hinc]
        rw [hfn]
        exact ih c₁ (Function.update c₂ ev.proc (c₂ ev.proc + 1))
          (fun p r => stepCache p r (cache p r) ev)
      · have hincF : evIncursRMR owner (cache ev.proc) ev = false := Bool.eq_false_iff.mpr hinc
        simp only [hincF]
        exact ih c₁ c₂ (fun p r => stepCache p r (cache p r) ev)

/-- RMR count of `E₁ ++ E₂` decomposes as `rmrProc E₁ + rmrFrom E₁ E₂`. -/
theorem rmrProc_append (owner : Fin R → Fin n) (p : Fin n)
    (E₁ E₂ : List (ExecEvent n R V)) :
    rmrProc owner p (E₁ ++ E₂) =
      rmrProc owner p E₁ +
        (runRMRState owner ⟨(runRMRState owner (initRMRState n R) E₁).cache, fun _ => 0⟩ E₂).rmr p := by
  unfold rmrProc
  rw [runRMRState_append]
  set st₁ := runRMRState owner (initRMRState n R) E₁
  have hEq : st₁ = ⟨st₁.cache, fun q => st₁.rmr q + 0⟩ := by
    cases st₁; simp
  conv_lhs => rw [hEq]
  exact runRMRState_rmr_shift owner st₁.rmr (fun _ => 0) st₁.cache E₂ p

/-- Helper: incremental RMR count of `E₂` starting from the cache state at the end of `E₁`. -/
def rmrAfter (owner : Fin R → Fin n) (E₁ E₂ : List (ExecEvent n R V)) (p : Fin n) : Nat :=
  (runRMRState owner ⟨(runRMRState owner (initRMRState n R) E₁).cache, fun _ => 0⟩ E₂).rmr p

/-- Set-summed incremental RMR count over `Q`. -/
def rmrSetAfter (owner : Fin R → Fin n) (Q : Finset (Fin n))
    (E₁ E₂ : List (ExecEvent n R V)) : Nat :=
  ∑ p ∈ Q, rmrAfter owner E₁ E₂ p

/-- `rmrSet` over `E₁ ++ E₂` splits additively into `rmrSet E₁` and `rmrSetAfter E₁ E₂`. -/
theorem rmrSet_append (owner : Fin R → Fin n) (Q : Finset (Fin n))
    (E₁ E₂ : List (ExecEvent n R V)) :
    rmrSet owner Q (E₁ ++ E₂) = rmrSet owner Q E₁ + rmrSetAfter owner Q E₁ E₂ := by
  simp only [rmrSet, rmrSetAfter]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => rmrProc_append owner p E₁ E₂)

/-- An event by `q ≠ p` does not increment `rmr p`. -/
theorem stepRMRState_rmr_ne (owner : Fin R → Fin n) (st : RMRState n R)
    {ev : ExecEvent n R V} {p : Fin n} (hne : ev.proc ≠ p) :
    (stepRMRState owner st ev).rmr p = st.rmr p := by
  simp only [stepRMRState]
  cases evIncursRMR owner (st.cache ev.proc) ev
  · rfl
  · exact Function.update_of_ne hne.symm _ _

/-- If `p` has no events in `E₂`, then `rmrAfter owner E₁ E₂ p = 0`. -/
theorem rmrAfter_eq_zero_of_not_mem (owner : Fin R → Fin n) (E₁ E₂ : List (ExecEvent n R V))
    {p : Fin n} (hnot : ∀ ev ∈ E₂, ev.proc ≠ p) :
    rmrAfter owner E₁ E₂ p = 0 := by
  unfold rmrAfter
  suffices h : ∀ (cache : Fin n → Fin R → Bool) (rmr : Fin n → Nat),
      rmr p = 0 → (∀ ev ∈ E₂, ev.proc ≠ p) →
      (runRMRState owner ⟨cache, rmr⟩ E₂).rmr p = 0 by
    exact h _ _ rfl hnot
  intro cache rmr h0 hE
  induction E₂ generalizing cache rmr with
  | nil => exact h0
  | cons ev E₂ ih =>
      simp only [runRMRState, List.foldl_cons]
      have hp : ev.proc ≠ p := hE ev List.mem_cons_self
      have hrmr : (stepRMRState owner ⟨cache, rmr⟩ ev).rmr p = 0 := by
        rw [stepRMRState_rmr_ne owner ⟨cache, rmr⟩ hp]; exact h0
      exact ih (fun e he => hE e (List.mem_cons_of_mem ev he)) _ _ hrmr
        (fun e he => hE e (List.mem_cons_of_mem ev he))

/-! ### Section 2.1: Unique Writes Invariant and Local RMR Equivalence (`Claim 10(a)`) -/

/-- Predicate asserting that in trace `E` starting from `C`, every write has a tag strictly below
`writeSeq`, every `(p, some (seq, _))` appears in `C.mem` only if written in `E` or already present,
and more directly: `UniqueWritesFrom C E` tracks the global monotonic invariant along executions from
`A.initConfig`. -/
structure TaggedExecInv (A : AbortableLEAlg n R S V) (C : Config n R S V) : Prop where
  -- Every tagged value currently in memory has a sequence number strictly below the writer's `writeSeq`.
  mem_seq_lt : ∀ r p seq payload, C.mem r = (p, some (seq, payload)) → seq < C.writeSeq p

/-- Initial configuration satisfies `TaggedExecInv`. -/
theorem taggedExecInv_init (A : AbortableLEAlg n R S V) :
    TaggedExecInv A A.initConfig := by
  refine ⟨fun r p seq payload h => ?_⟩
  simp [initConfig] at h

/-- Stepping preserves `TaggedExecInv`. -/
theorem taggedExecInv_step (A : AbortableLEAlg n R S V) {C : Config n R S V}
    (hinv : TaggedExecInv A C) (a : SchedAct n) :
    TaggedExecInv A (A.stepCfg C a) := by
  refine ⟨fun r p seq payload h => ?_⟩
  cases a with
  | abort q =>
      by_cases cond : (!C.aborted q && !(A.action q (C.proc q)).isHalted) = true
      · simp only [stepCfg, cond, ↓reduceIte] at h ⊢
        exact hinv.mem_seq_lt r p seq payload h
      · simp only [stepCfg, cond, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact hinv.mem_seq_lt r p seq payload h
  | step q =>
      cases hact : A.action q (C.proc q) with
      | halted _ =>
          simp only [stepCfg, hact] at h ⊢
          exact hinv.mem_seq_lt r p seq payload h
      | read r' cont =>
          simp only [stepCfg, hact] at h ⊢
          exact hinv.mem_seq_lt r p seq payload h
      | write r' pl next =>
          simp only [stepCfg, hact] at h ⊢
          by_cases hr : r = r'
          · subst hr
            simp only [Function.update_self, Prod.mk.injEq, Option.some.injEq] at h
            rcases h with ⟨rfl, hseq, _⟩
            rw [← hseq, Function.update_self]
            exact Nat.lt_succ_self _
          · simp only [Function.update_of_ne hr] at h
            have hlt := hinv.mem_seq_lt r p seq payload h
            by_cases hpq : p = q
            · subst hpq; rw [Function.update_self]; omega
            · rw [Function.update_of_ne hpq]; exact hlt

/-- Any schedule preserves `TaggedExecInv`. -/
theorem taggedExecInv_exec (A : AbortableLEAlg n R S V) {C : Config n R S V}
    (hinv : TaggedExecInv A C) (σ : Schedule n) :
    TaggedExecInv A (A.execCfg C σ) := by
  induction σ generalizing C with
  | nil => exact hinv
  | cons a σ ih => exact ih (taggedExecInv_step A hinv a)

/-- Helper tracking `lastSeen p r : Option (RegVal n V)` (the value last read or written by `p` on
`r`) solely from `E | p`. -/
def stepLastSeen (p : Fin n) (r : Fin R) (last : Option (RegVal n V))
    (ev : ExecEvent n R V) : Option (RegVal n V) :=
  if ev.proc == p then
    match ev.op with
    | .read r' val => if r' == r then some val else last
    | .write r' val => if r' == r then some val else last
    | .abort => last
  else last

/-- `lastSeen` after trace `E` for `(p, r)`. -/
def lastSeenVal (p : Fin n) (r : Fin R) (E : List (ExecEvent n R V)) : Option (RegVal n V) :=
  E.foldl (stepLastSeen p r) none

/-- `lastSeenVal` depends only on `projTrace P E` whenever `p ∈ P`. -/
theorem lastSeenVal_projTrace {n R : Nat} {V : Type} {P : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ P) (r : Fin R) (E : List (ExecEvent n R V)) :
    lastSeenVal p r (projTrace P E) = lastSeenVal p r E := by
  unfold lastSeenVal
  suffices h : ∀ (init : Option (RegVal n V)),
      (projTrace P E).foldl (stepLastSeen p r) init = E.foldl (stepLastSeen p r) init from h none
  intro init
  induction E generalizing init with
  | nil => rfl
  | cons ev E ih =>
      simp only [projTrace, List.filter_cons]
      by_cases hev : ev.proc ∈ P
      · simp [hev, List.foldl_cons]
        exact ih _
      · have hne : ev.proc ≠ p := fun h => hev (h ▸ hp)
        simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
        have hstep : stepLastSeen p r init ev = init := by
          simp [stepLastSeen, hne]
        rw [hstep]
        exact ih init

/-- Local RMR count defined purely from `lastSeenVal` on `E | p` (independent of other processes). -/
def stepLocalRMR (owner : Fin R → Fin n) [DecidableEq V] (p : Fin n)
    (st : (Fin R → Option (RegVal n V)) × Nat) (ev : ExecEvent n R V) :
    (Fin R → Option (RegVal n V)) × Nat :=
  match ev.proc == p with
  | false => st
  | true =>
      match ev.op with
      | .abort => st
      | .write r val =>
          let inc := match owner r != p with | true => 1 | false => 0
          (Function.update st.1 r (some val), st.2 + inc)
      | .read r val =>
          let inc := match owner r != p, decide (st.1 r ≠ some val) with
            | true, true => 1
            | _, _ => 0
          (Function.update st.1 r (some val), st.2 + inc)

/-- Non-`p` events leave `p`'s local RMR state unchanged. -/
@[simp]
theorem stepLocalRMR_ne (owner : Fin R → Fin n) [DecidableEq V] {p : Fin n}
    (st : (Fin R → Option (RegVal n V)) × Nat) {ev : ExecEvent n R V} (hne : ev.proc ≠ p) :
    stepLocalRMR owner p st ev = st := by
  simp [stepLocalRMR, beq_false_of_ne hne]

/-- Purely local RMR count for process `p` along trace `E`. -/
def localRMRProc (owner : Fin R → Fin n) [DecidableEq V] (p : Fin n)
    (E : List (ExecEvent n R V)) : Nat :=
  (E.foldl (stepLocalRMR owner p) (fun _ => none, 0)).2

/-- `localRMRProc` depends only on `projTrace P E` when `p ∈ P`. -/
theorem localRMRProc_projTrace {n R : Nat} {V : Type} [DecidableEq V]
    (owner : Fin R → Fin n) {P : Finset (Fin n)} {p : Fin n} (hp : p ∈ P)
    (E : List (ExecEvent n R V)) :
    localRMRProc owner p (projTrace P E) = localRMRProc owner p E := by
  unfold localRMRProc
  suffices h : ∀ st,
      (projTrace P E).foldl (stepLocalRMR owner p) st = E.foldl (stepLocalRMR owner p) st from
    congrArg Prod.snd (h _)
  intro st
  induction E generalizing st with
  | nil => rfl
  | cons ev E ih =>
      simp only [projTrace, List.filter_cons]
      by_cases hev : ev.proc ∈ P
      · simp [hev, List.foldl_cons]; exact ih _
      · have hne : ev.proc ≠ p := fun h => hev (h ▸ hp)
        simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
          stepLocalRMR_ne owner st hne]
        exact ih st

/-- Key cache-uniqueness invariant relating global `RMRState` to local `lastSeen`:
along any execution from a configuration satisfying `TaggedExecInv`, for every `(p, r)`:
if `cache p r = true` then `lastSeen p r = some (C.mem r)`, and if `cache p r = false` then
`lastSeen p r ≠ some (C.mem r)`! -/
theorem rmrProc_eq_localRMRProc_aux (A : AbortableLEAlg n R S V) [DecidableEq V] :
    ∀ (σ : Schedule n) (C : Config n R S V),
      TaggedExecInv A C →
      ∀ (p : Fin n) (cache : Fin n → Fin R → Bool) (last : Fin R → Option (RegVal n V))
        (cnt : Nat),
      (∀ r, (cache p r = true → last r = some (C.mem r)) ∧
            (cache p r = false → last r ≠ some (C.mem r))) →
      (∀ r q seq payload, last r = some (q, some (seq, payload)) → seq < C.writeSeq q) →
      (runRMRState A.owner ⟨cache, fun _ => cnt⟩ (A.execTrace C σ)).rmr p =
        ((A.execTrace C σ).foldl (stepLocalRMR A.owner p) (last, cnt)).2 := by
  intro σ
  induction σ with
  | nil =>
      intro C _ p cache last cnt _ _
      rfl
  | cons a σ ih =>
      intro C hinv p cache last cnt hcache hlast
      simp only [execTrace]
      cases hsev : A.stepEvent C a with
      | none =>
          dsimp only
          have hC' : A.stepCfg C a = C := by
            cases a with
            | abort q =>
                simp only [stepEvent] at hsev
                split_ifs at hsev with cond
                simp [stepCfg, cond]
            | step q =>
                simp only [stepEvent] at hsev
                cases hact : A.action q (C.proc q) <;> simp [hact] at hsev
                simp [stepCfg, hact]
          rw [hC']
          exact ih C hinv p cache last cnt hcache hlast
      | some ev =>
          dsimp only
          have hinv' := taggedExecInv_step A hinv a
          have hcnt :
              (runRMRState A.owner ⟨cache, fun _ => cnt⟩
                (ev :: A.execTrace (A.stepCfg C a) σ)).rmr p =
              (runRMRState A.owner
                ⟨fun p' r => stepCache p' r (cache p' r) ev,
                 fun _ => (stepRMRState A.owner ⟨cache, fun _ => cnt⟩ ev).rmr p⟩
                (A.execTrace (A.stepCfg C a) σ)).rmr p := by
            let st1 := stepRMRState A.owner ⟨cache, fun _ => cnt⟩ ev
            have hL : (runRMRState A.owner ⟨cache, fun _ => cnt⟩
                  (ev :: A.execTrace (A.stepCfg C a) σ)).rmr p =
                st1.rmr p + (runRMRState A.owner ⟨st1.cache, fun _ => 0⟩
                  (A.execTrace (A.stepCfg C a) σ)).rmr p := by
              change (runRMRState A.owner st1 (A.execTrace (A.stepCfg C a) σ)).rmr p = _
              have hs1 : st1 = ⟨st1.cache, fun q => st1.rmr q + 0⟩ := by
                refine congrArg (RMRState.mk st1.cache) ?_
                funext q
                exact (Nat.add_zero (st1.rmr q)).symm
              rw [hs1]
              exact runRMRState_rmr_shift A.owner st1.rmr (fun _ => 0) st1.cache
                (A.execTrace (A.stepCfg C a) σ) p
            have hR : (runRMRState A.owner ⟨fun p' r => stepCache p' r (cache p' r) ev,
                fun _ => st1.rmr p⟩ (A.execTrace (A.stepCfg C a) σ)).rmr p =
                st1.rmr p + (runRMRState A.owner ⟨st1.cache, fun _ => 0⟩
                  (A.execTrace (A.stepCfg C a) σ)).rmr p := by
              have hs2 : (⟨fun p' r => stepCache p' r (cache p' r) ev,
                  fun _ => st1.rmr p⟩ : RMRState n R) =
                  ⟨st1.cache, fun q => st1.rmr p + 0⟩ := by
                refine congrArg (RMRState.mk st1.cache) ?_
                funext q
                exact (Nat.add_zero (st1.rmr p)).symm
              rw [hs2]
              exact runRMRState_rmr_shift A.owner (fun _ => st1.rmr p) (fun _ => 0) st1.cache
                (A.execTrace (A.stepCfg C a) σ) p
            exact hL.trans hR.symm
          rw [hcnt, List.foldl_cons]
          have hrmr_step :
              (stepRMRState A.owner ⟨cache, fun _ => cnt⟩ ev).rmr p =
                (stepLocalRMR A.owner p (last, cnt) ev).2 := by
            cases a with
            | abort q =>
                simp only [stepEvent] at hsev
                split_ifs at hsev with cond
                simp only [Option.some.injEq] at hsev
                rw [← hsev]
                by_cases hqp : q = p
                · subst hqp; simp [stepRMRState, evIncursRMR, stepLocalRMR]
                · simp [stepRMRState, evIncursRMR, stepLocalRMR, beq_false_of_ne hqp]
            | step q =>
                simp only [stepEvent] at hsev
                cases hact : A.action q (C.proc q) with
                | halted _ => simp [hact] at hsev
                | read r cont =>
                    simp only [hact, Option.some.injEq] at hsev
                    rw [← hsev]
                    simp only [stepRMRState, evIncursRMR, stepLocalRMR]
                    by_cases hqp : q = p
                    · subst hqp
                      simp only [beq_self_eq_true]
                      by_cases hown : A.owner r = q
                      · simp [hown]
                      · have hne : (A.owner r != q) = true := bne_iff_ne.mpr hown
                        obtain ⟨hcT, hcF⟩ := hcache r
                        by_cases hcr : cache q r = true
                        · have hls := hcT hcr
                          simp [hne, hcr, hls]
                        · have hcrF : cache q r = false := Bool.eq_false_iff.mpr hcr
                          have hls := hcF hcrF
                          simp [hne, hcrF, hls]
                    · have hne : q ≠ p := hqp
                      simp only [beq_false_of_ne hne]
                      cases (A.owner r != q && !cache q r)
                      · rfl
                      · exact Function.update_of_ne hne.symm _ _
                | write r pl next =>
                    simp only [hact, Option.some.injEq] at hsev
                    rw [← hsev]
                    simp only [stepRMRState, evIncursRMR, stepLocalRMR]
                    by_cases hqp : q = p
                    · subst hqp
                      simp only [beq_self_eq_true]
                      by_cases hown : A.owner r = q
                      · simp [hown]
                      · simp [bne_iff_ne.mpr hown]
                    · have hne : q ≠ p := hqp
                      simp only [beq_false_of_ne hne]
                      cases (A.owner r != q)
                      · rfl
                      · exact Function.update_of_ne hne.symm _ _
          rw [hrmr_step]
          apply ih (A.stepCfg C a) hinv' p
          · intro r
            cases a with
            | abort q =>
                simp only [stepEvent] at hsev
                split_ifs at hsev with cond
                simp only [Option.some.injEq] at hsev
                rw [← hsev]
                have hmem : (A.stepCfg C (.abort q)).mem = C.mem := by
                  simp [stepCfg, cond]
                rw [hmem]
                by_cases hqp : q = p
                · subst hqp
                  simp only [stepCache, beq_self_eq_true]
                  exact hcache r
                · have hbf : (q == p) = false := beq_false_of_ne hqp
                  simp only [stepCache, hbf]
                  exact hcache r
            | step q =>
                simp only [stepEvent] at hsev
                cases hact : A.action q (C.proc q) with
                | halted _ => simp [hact] at hsev
                | read r0 cont =>
                    simp only [hact, Option.some.injEq] at hsev
                    rw [← hsev]
                    have hmem : (A.stepCfg C (.step q)).mem = C.mem := by
                      simp [stepCfg, hact]
                    rw [hmem]
                    by_cases hqp : q = p <;> by_cases hr : r0 = r
                    · subst hqp; subst hr
                      simp [stepCache, Function.update_self]
                    · subst hqp
                      have hrf : (r0 == r) = false := beq_false_of_ne hr
                      simp only [stepCache, beq_self_eq_true, hrf,
                        Function.update_of_ne (Ne.symm hr)]
                      exact hcache r
                    · subst hr
                      have hqpf : (q == p) = false := beq_false_of_ne hqp
                      simp only [stepCache, hqpf, beq_self_eq_true]
                      exact hcache r0
                    · have hqpf : (q == p) = false := beq_false_of_ne hqp
                      have hrf : (r0 == r) = false := beq_false_of_ne hr
                      simp only [stepCache, hqpf, hrf]
                      exact hcache r
                | write r0 pl next =>
                    simp only [hact, Option.some.injEq] at hsev
                    rw [← hsev]
                    have hmem_r0 : (A.stepCfg C (.step q)).mem r0 =
                        (q, some (C.writeSeq q, pl)) := by
                      simp [stepCfg, hact, Function.update_self]
                    by_cases hr : r0 = r
                    · subst hr
                      rw [hmem_r0]
                      by_cases hqp : q = p
                      · subst hqp
                        simp [stepCache, Function.update_self]
                      · have hqpf : (q == p) = false := beq_false_of_ne hqp
                        simp only [stepCache, beq_self_eq_true, hqpf]
                        refine ⟨fun h => False.elim (Bool.false_ne_true (hqpf ▸ h)), fun _ heq => ?_⟩
                        have hlt := hlast r0 q (C.writeSeq q) pl heq
                        omega
                    · have hmem_r : (A.stepCfg C (.step q)).mem r = C.mem r := by
                        simp [stepCfg, hact, Function.update_of_ne (Ne.symm hr)]
                      rw [hmem_r]
                      have hrf : (r0 == r) = false := beq_false_of_ne hr
                      by_cases hqp : q = p
                      · subst hqp
                        simp only [stepCache, hrf, beq_self_eq_true,
                          Function.update_of_ne (Ne.symm hr)]
                        exact hcache r
                      · have hqpf : (q == p) = false := beq_false_of_ne hqp
                        simp only [stepCache, hrf, hqpf]
                        exact hcache r
          · intro r q seq payload hlr
            cases a with
            | abort q' =>
                simp only [stepEvent] at hsev
                split_ifs at hsev with cond
                simp only [Option.some.injEq] at hsev
                rw [← hsev] at hlr
                have hw : (A.stepCfg C (.abort q')).writeSeq q = C.writeSeq q := by
                  simp [stepCfg, cond]
                rw [hw]
                by_cases hqp : q' = p
                · subst hqp
                  simp only [beq_self_eq_true] at hlr
                  exact hlast r q seq payload hlr
                · have hqpf : (q' == p) = false := beq_false_of_ne hqp
                  simp only [hqpf] at hlr
                  exact hlast r q seq payload hlr
            | step q' =>
                simp only [stepEvent] at hsev
                cases hact : A.action q' (C.proc q') with
                | halted _ => simp [hact] at hsev
                | read r0 cont =>
                    simp only [hact, Option.some.injEq] at hsev
                    rw [← hsev] at hlr
                    have hw : (A.stepCfg C (.step q')).writeSeq q = C.writeSeq q := by
                      simp [stepCfg, hact]
                    rw [hw]
                    by_cases hqp : q' = p
                    · subst hqp
                      simp only [beq_self_eq_true] at hlr
                      by_cases hr : r = r0
                      · subst hr
                        simp only [Function.update_self, Option.some.injEq] at hlr
                        exact hinv.mem_seq_lt r q seq payload hlr
                      · simp only [Function.update_of_ne hr] at hlr
                        exact hlast r q seq payload hlr
                    · have hqpf : (q' == p) = false := beq_false_of_ne hqp
                      simp only [hqpf] at hlr
                      exact hlast r q seq payload hlr
                | write r0 pl next =>
                    simp only [hact, Option.some.injEq] at hsev
                    rw [← hsev] at hlr
                    have hw : C.writeSeq q ≤ (A.stepCfg C (.step q')).writeSeq q := by
                      simp only [stepCfg, hact]
                      by_cases hqq : q = q'
                      · subst hqq; simp [Function.update_self]
                      · simp [Function.update_of_ne hqq]
                    by_cases hqp : q' = p
                    · subst hqp
                      simp only [beq_self_eq_true] at hlr
                      by_cases hr : r = r0
                      · subst hr
                        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hlr
                        rcases hlr with ⟨rfl, hseq, _⟩
                        simp only [stepCfg, hact, ← hseq, Function.update_self]
                        exact Nat.lt_succ_self _
                      · simp only [Function.update_of_ne hr] at hlr
                        exact lt_of_lt_of_le (hlast r q seq payload hlr) hw
                    · have hqpf : (q' == p) = false := beq_false_of_ne hqp
                      simp only [hqpf] at hlr
                      exact lt_of_lt_of_le (hlast r q seq payload hlr) hw

/-- In any execution starting from `Γ`, `rmrProc` equals the purely local `localRMRProc`. -/
theorem rmrProc_eq_localRMRProc (A : AbortableLEAlg n R S V) [DecidableEq V]
    (σ : Schedule n) (p : Fin n) :
    rmrProc A.owner p (A.execTrace A.initConfig σ) =
      localRMRProc A.owner p (A.execTrace A.initConfig σ) := by
  unfold rmrProc localRMRProc
  have h := rmrProc_eq_localRMRProc_aux A σ A.initConfig (taggedExecInv_init A) p
    (fun _ _ => false) (fun _ => none) 0
    (fun _ => ⟨(fun h => by cases h), (fun _ h => by cases h)⟩)
    (fun _ _ _ _ h => by cases h)
  exact h

/-- **`Claim 10(a)` (Eghbali–Woelfel, Section 3.3.2):** If two executions from `Γ` have identical
projections onto `P`, then every process `p ∈ P` incurs the exact same number of RMRs in both. -/
theorem claim10a_proj_same_rmr (A : AbortableLEAlg n R S V) [DecidableEq V]
    {P : Finset (Fin n)} {σ₁ σ₂ : Schedule n}
    (hproj : projTrace P (A.execTrace A.initConfig σ₁) =
      projTrace P (A.execTrace A.initConfig σ₂))
    {p : Fin n} (hp : p ∈ P) :
    rmrProc A.owner p (A.execTrace A.initConfig σ₁) =
      rmrProc A.owner p (A.execTrace A.initConfig σ₂) := by
  rw [rmrProc_eq_localRMRProc, rmrProc_eq_localRMRProc,
    ← localRMRProc_projTrace A.owner hp (A.execTrace A.initConfig σ₁),
    ← localRMRProc_projTrace A.owner hp (A.execTrace A.initConfig σ₂), hproj]

/-! ## Section 3: Knowing Relations `K₁, K₂, K₃`, Hidden Sets `H_r, H`, and Safe Configurations -/

/-- Whether process `p` takes at least one shared-memory step (read or write) in trace `E`. -/
def tookSharedStep (p : Fin n) (E : List (ExecEvent n R V)) : Bool :=
  E.any (fun ev => ev.proc == p && ev.op.isSharedMem)

/-- Whether process `q` is visible on register `r` in configuration `C`. -/
def visibleOn (C : Config n R S V) (r : Fin R) (q : Fin n) : Bool :=
  (C.mem r).1 == q && (C.mem r).2.isSome

/-- `K₁(E)`: `(p, q)` with `p ≠ q` such that in `E` process `p` reads some register `r` while
`q` is visible on `r` (reads `(q, some _)`). -/
def inK1 (p q : Fin n) (E : List (ExecEvent n R V)) : Bool :=
  (p != q) && E.any (fun ev =>
    ev.proc == p &&
      match ev.op with
      | .read _ v => v.1 == q && v.2.isSome
      | _ => false)

/-- `K₂(E)`: `(p, q)` with `p ≠ q` such that `q` takes ≥ 1 shared-memory step in `E` and `p`
reads some register in `R_q` (`owner r = q`). -/
def inK2 (owner : Fin R → Fin n) (p q : Fin n) (E : List (ExecEvent n R V)) : Bool :=
  (p != q) && tookSharedStep q E &&
    E.any (fun ev =>
      ev.proc == p &&
        match ev.op with
        | .read r _ => owner r == q
        | _ => false)

/-- Whether `q` writes to some register `r ∈ R_p` in `E` strictly before `p` enters a halted
state (i.e., before an event `ev` of `p` with `ev.haltedAfter = true`). -/
def hasWriteToOwnedBeforeHalt (owner : Fin R → Fin n) (p q : Fin n) :
    List (ExecEvent n R V) → Bool
  | [] => false
  | ev :: E =>
      if ev.proc == p && ev.haltedAfter then false
      else
        (match ev.op with
         | .write r _ => ev.proc == q && owner r == p
         | _ => false) || hasWriteToOwnedBeforeHalt owner p q E

/-- `K₃(E)`: `(p, q)` with `p ≠ q` such that `p` takes ≥ 1 shared-memory step in `E` and `q`
writes to a register `r ∈ R_p` before `p` halts (i.e., before `p`'s terminating read of `r`). -/
def inK3 (owner : Fin R → Fin n) (p q : Fin n) (E : List (ExecEvent n R V)) : Bool :=
  (p != q) && tookSharedStep p E && hasWriteToOwnedBeforeHalt owner p q E

/-- `K(E) = K₁(E) ∪ K₂(E) ∪ K₃(E)`: process `p` knows process `q` in trace `E`. -/
def inK (owner : Fin R → Fin n) (p q : Fin n) (E : List (ExecEvent n R V)) : Bool :=
  inK1 p q E || inK2 owner p q E || inK3 owner p q E

/-- `K(E)` projected as a `Finset (Fin n × Fin n)`. -/
def KFinset (owner : Fin R → Fin n) (E : List (ExecEvent n R V)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun pq => inK owner pq.1 pq.2 E)

/-- Three-state automaton for `(H1)` (`r ∉ R_p`):
`clean` (no access yet, or covered by a later `L`-write),
`ownAccess` (accessed by `p` with no later write by `q ≠ p`),
`overwritten` (accessed by `p`, later written by `q ∉ L`, with no subsequent `L`-write). -/
inductive HiddenRemoteState where
  | clean
  | ownAccess
  | overwritten
  deriving DecidableEq, Repr

/-- Single-event transition for `HiddenRemoteState` on `(L, p, r)`. -/
def stepHiddenRemote (L : Finset (Fin n)) (p : Fin n) (r : Fin R)
    (st : HiddenRemoteState) (ev : ExecEvent n R V) : HiddenRemoteState :=
  match ev.op with
  | .read r' _ =>
      match ev.proc == p, r' == r with
      | true, true => .ownAccess
      | _, _ => st
  | .write r' _ =>
      match r' == r with
      | false => st
      | true =>
          match ev.proc == p with
          | true => .ownAccess
          | false =>
              if ev.proc ∈ L then .clean
              else match st with
                | .clean => .clean
                | .ownAccess => .overwritten
                | .overwritten => .overwritten
  | .abort => st

/-- `(H1)` (`r ∉ R_p`): `p` is hidden on `r` iff the final state is not `.overwritten`. -/
def hiddenRemoteAux (L : Finset (Fin n)) (p : Fin n) (r : Fin R)
    (E : List (ExecEvent n R V)) (st : HiddenRemoteState) : Bool :=
  E.foldl (stepHiddenRemote L p r) st != .overwritten

/-- `(H1)` and `(H2)`: process `p` is hidden on register `r` with respect to lost set `L` in `E`. -/
def isHiddenAt (owner : Fin R → Fin n) (L : Finset (Fin n)) (p : Fin n)
    (E : List (ExecEvent n R V)) (r : Fin R) : Bool :=
  if owner r == p then
    E.all (fun ev =>
      match ev.op with
      | .write r' _ => !(r' == r && ev.proc != p && !(ev.proc ∈ L))
      | _ => true)
  else
    hiddenRemoteAux L p r E .clean

/-- Process `p` is hidden in trace `E` (`p ∈ H(E, L)` iff `∀ r, isHiddenAt owner L p E r`). -/
def isHidden (owner : Fin R → Fin n) (L : Finset (Fin n)) (p : Fin n)
    (E : List (ExecEvent n R V)) : Bool :=
  (List.finRange R).all (fun r => isHiddenAt owner L p E r)

/-- Safe execution configuration `Safe(A, σ)`:
`(S1)` Every `(p, q) ∈ K(E)` has `q ∈ L(C)`, and
`(S2)` Every `p ∉ H(E, L(C))` satisfies `p ∈ L(C) ∨ ¬ tookSharedStep p E`. -/
def SafeSched (A : AbortableLEAlg n R S V) (σ : Schedule n) : Prop :=
  let C := A.execCfg A.initConfig σ
  let E := A.execTrace A.initConfig σ
  let L := A.lostSet C
  (∀ p q, inK A.owner p q E = true → q ∈ L) ∧
  (∀ p, isHidden A.owner L p E = false → p ∈ L ∨ tookSharedStep p E = false)

/-! ### Section 3.1: Properties of `K`, `H`, and `Safe` (`Claims 10(b), 11–21`) -/

/-- `tookSharedStep q` is preserved under `projTrace P` for `q ∈ P`. -/
theorem tookSharedStep_projTrace {n R : Nat} {V : Type} {P : Finset (Fin n)} {q : Fin n}
    (hq : q ∈ P) (E : List (ExecEvent n R V)) :
    tookSharedStep q (projTrace P E) = tookSharedStep q E := by
  induction E with
  | nil => rfl
  | cons ev E ih =>
      simp only [projTrace, List.filter_cons, tookSharedStep, List.any_cons] at ih ⊢
      by_cases hev : ev.proc ∈ P
      · simp [hev, ih]
      · have hne : ev.proc ≠ q := fun h => hev (h ▸ hq)
        simp [hev, hne, ih]

/-- `inK1 p q` is preserved under `projTrace P` for `p ∈ P`. -/
theorem inK1_projTrace {n R : Nat} {V : Type} {P : Finset (Fin n)} {p q : Fin n}
    (hp : p ∈ P) (E : List (ExecEvent n R V)) :
    inK1 p q (projTrace P E) = inK1 p q E := by
  induction E with
  | nil => rfl
  | cons ev E ih =>
      simp only [projTrace, List.filter_cons, inK1, List.any_cons] at ih ⊢
      by_cases hev : ev.proc ∈ P
      · simp only [hev, decide_true, ↓reduceIte, List.any_cons]
        cases hne : (p != q)
        · simp
        · rw [hne] at ih
          simp only [Bool.true_and] at ih ⊢
          rw [ih]
      · have hne : ev.proc ≠ p := fun h => hev (h ▸ hp)
        simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hdiff : (p != q)
        · simp
        · rw [hdiff] at ih
          simp only [Bool.true_and] at ih ⊢
          have heq : (ev.proc == p) = false := beq_false_of_ne hne
          simp [heq, ih]

/-- `hasWriteToOwnedBeforeHalt` is preserved under `projTrace P` for `p, q ∈ P`. -/
theorem hasWriteToOwnedBeforeHalt_projTrace {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) {P : Finset (Fin n)} {p q : Fin n}
    (hp : p ∈ P) (hq : q ∈ P) (E : List (ExecEvent n R V)) :
    hasWriteToOwnedBeforeHalt owner p q (projTrace P E) =
      hasWriteToOwnedBeforeHalt owner p q E := by
  induction E with
  | nil => rfl
  | cons ev E ih =>
      simp only [projTrace, List.filter_cons]
      by_cases hev : ev.proc ∈ P
      · simp only [hev, decide_true, ↓reduceIte, hasWriteToOwnedBeforeHalt]
        split_ifs
        · rfl
        · simpa [projTrace] using congrArg ((match ev.op with
            | .write r _ => ev.proc == q && owner r == p | _ => false) || ·) ih
      · have hnp : ev.proc ≠ p := fun h => hev (h ▸ hp)
        have hnq : ev.proc ≠ q := fun h => hev (h ▸ hq)
        simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : (ev.proc == p && ev.haltedAfter) = false := by
          simp [beq_false_of_ne hnp]
        have h2 : (match ev.op with
            | .write r _ => ev.proc == q && owner r == p
            | _ => false) = false := by
          cases ev.op <;> simp [beq_false_of_ne hnq]
        rw [show hasWriteToOwnedBeforeHalt owner p q (ev :: E) =
            hasWriteToOwnedBeforeHalt owner p q E from by
          simp [hasWriteToOwnedBeforeHalt, h1, h2]]
        exact ih

/-- **`Claim 10(b)`:** If `E₁ | P = E₂ | P`, then `K(E₁) ∩ (P × P) = K(E₂) ∩ (P × P)`. -/
theorem claim10b_proj_same_K (owner : Fin R → Fin n) {P : Finset (Fin n)}
    {E₁ E₂ : List (ExecEvent n R V)} (hproj : projTrace P E₁ = projTrace P E₂)
    {p q : Fin n} (hp : p ∈ P) (hq : q ∈ P) :
    inK owner p q E₁ = inK owner p q E₂ := by
  have hk1 : inK1 p q E₁ = inK1 p q E₂ := by
    rw [← inK1_projTrace hp E₁, ← inK1_projTrace hp E₂, hproj]
  have hk2 : inK2 owner p q E₁ = inK2 owner p q E₂ := by
    have ht : tookSharedStep q E₁ = tookSharedStep q E₂ := by
      rw [← tookSharedStep_projTrace hq E₁, ← tookSharedStep_projTrace hq E₂, hproj]
    have hany : E₁.any (fun ev => ev.proc == p &&
        match ev.op with | .read r _ => owner r == q | _ => false) =
        E₂.any (fun ev => ev.proc == p &&
        match ev.op with | .read r _ => owner r == q | _ => false) := by
      have f : ∀ E : List (ExecEvent n R V), (projTrace P E).any (fun ev => ev.proc == p &&
          match ev.op with | .read r _ => owner r == q | _ => false) =
          E.any (fun ev => ev.proc == p &&
          match ev.op with | .read r _ => owner r == q | _ => false) := by
        intro E
        induction E with
        | nil => rfl
        | cons ev E ih =>
            simp only [projTrace, List.filter_cons, List.any_cons]
            simp only [projTrace] at ih
            by_cases hev : ev.proc ∈ P
            · have hdec : decide (ev.proc ∈ P) = true := decide_eq_true hev
              simp only [hdec, ↓reduceIte, List.any_cons]
              rw [ih]
            · have hdec : decide (ev.proc ∈ P) = false := decide_eq_false hev
              have hne : ev.proc ≠ p := fun h => hev (h ▸ hp)
              have heq : (ev.proc == p) = false := beq_false_of_ne hne
              simp only [hdec, Bool.false_eq_true, ↓reduceIte, heq, Bool.false_and, Bool.false_or]
              exact ih
      rw [← f E₁, ← f E₂, hproj]
    simp only [inK2, ht, hany]
  have hk3 : inK3 owner p q E₁ = inK3 owner p q E₂ := by
    have ht : tookSharedStep p E₁ = tookSharedStep p E₂ := by
      rw [← tookSharedStep_projTrace hp E₁, ← tookSharedStep_projTrace hp E₂, hproj]
    have hw : hasWriteToOwnedBeforeHalt owner p q E₁ = hasWriteToOwnedBeforeHalt owner p q E₂ := by
      rw [← hasWriteToOwnedBeforeHalt_projTrace owner hp hq E₁,
        ← hasWriteToOwnedBeforeHalt_projTrace owner hp hq E₂, hproj]
    simp only [inK3, ht, hw]
  simp only [inK, hk1, hk2, hk3]

/-- Appending an event `ev0` that is either `.abort` or by `ev0.proc ≠ p, q` does not change
`hasWriteToOwnedBeforeHalt`. -/
theorem hasWriteToOwnedBeforeHalt_append_noop {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) (p q : Fin n) (E : List (ExecEvent n R V)) (ev0 : ExecEvent n R V)
    (hcond : (ev0.proc ≠ p ∧ ev0.proc ≠ q) ∨ ev0.op = .abort) :
    hasWriteToOwnedBeforeHalt owner p q (E ++ [ev0]) =
      hasWriteToOwnedBeforeHalt owner p q E := by
  induction E with
  | nil =>
      rcases hcond with ⟨hnp, hnq⟩ | hop
      · cases hop0 : ev0.op <;>
          simp [hasWriteToOwnedBeforeHalt, beq_false_of_ne hnp, beq_false_of_ne hnq, hop0]
      · simp [hasWriteToOwnedBeforeHalt, hop]
  | cons e E ih =>
      simp only [List.cons_append, hasWriteToOwnedBeforeHalt]
      split_ifs
      · rfl
      · rw [ih]

/-- **`Claim 8` (AuxillaryClaims Claim 1):** If a single step `a` from `C` changes `(p, q)` in `K`,
then `schedProc a = p ∨ schedProc a = q` and the transition produces a shared-memory event. -/
theorem claim8_K_change_shared_step (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (E : List (ExecEvent n R V)) (a : SchedAct n) (p q : Fin n)
    (hdiff : inK A.owner p q (E ++ A.execTrace C [a]) ≠ inK A.owner p q E) :
    (schedProc a = p ∨ schedProc a = q) ∧
      ∃ ev, A.stepEvent C a = some ev ∧ ev.op.isSharedMem = true := by
  have heq : A.execTrace C [a] = match A.stepEvent C a with | none => [] | some ev => [ev] := by
    cases h : A.stepEvent C a <;> simp [execTrace, h]
  cases h : A.stepEvent C a with
  | none =>
      rw [heq, h] at hdiff
      simp at hdiff
  | some ev =>
      rw [heq, h] at hdiff
      dsimp only at hdiff
      have hp : ev.proc = schedProc a := stepEvent_proc h
      have hconst : ∀ (ev0 : ExecEvent n R V),
          (ev0.proc ≠ p ∧ ev0.proc ≠ q) ∨ ev0.op = .abort →
          inK A.owner p q (E ++ [ev0]) = inK A.owner p q E := by
        intro ev0 hcond
        have hk1 : inK1 p q (E ++ [ev0]) = inK1 p q E := by
          rcases hcond with ⟨hnp, _⟩ | hop
          · simp [inK1, List.any_append, beq_false_of_ne hnp]
          · simp [inK1, List.any_append, hop]
        have hk2 : inK2 A.owner p q (E ++ [ev0]) = inK2 A.owner p q E := by
          rcases hcond with ⟨hnp, hnq⟩ | hop
          · simp [inK2, tookSharedStep, List.any_append, beq_false_of_ne hnp, beq_false_of_ne hnq]
          · simp [inK2, tookSharedStep, List.any_append, hop, ExecOp.isSharedMem]
        have hk3 : inK3 A.owner p q (E ++ [ev0]) = inK3 A.owner p q E := by
          have hw := hasWriteToOwnedBeforeHalt_append_noop A.owner p q E ev0 hcond
          rcases hcond with ⟨hnp, _⟩ | hop
          · simp [inK3, tookSharedStep, List.any_append, beq_false_of_ne hnp, hw]
          · simp [inK3, tookSharedStep, List.any_append, hop, ExecOp.isSharedMem, hw]
        simp [inK, hk1, hk2, hk3]
      by_cases hsm : ev.op.isSharedMem = true
      · refine ⟨?_, ev, rfl, hsm⟩
        rw [← hp]
        by_contra hneither
        push Not at hneither
        exact hdiff (hconst ev (Or.inl hneither))
      · have hop : ev.op = .abort := by
          cases h0 : ev.op <;> simp [h0, ExecOp.isSharedMem] at hsm
          rfl
        exact absurd (hconst ev (Or.inr hop)) hdiff

/-! ### Section 3.2: Schedule Projection Invariance (`Claim 11 / Cor 11 / Claim 12 / Claim 13`) -/

/-- Step update for `lastWriteVal`. -/
def stepLastWrite (r : Fin R) (cur : RegVal n V) (ev : ExecEvent n R V) : RegVal n V :=
  match ev.op with
  | .write r' v => if r' == r then v else cur
  | _ => cur

/-- Helper: If `ev` is the last write to `r` in `E = execTrace A initConfig σ`, then `C.mem r = val`,
and if no write to `r` occurs in `E`, `C.mem r = (A.owner r, none)`. -/
def lastWriteVal (owner : Fin R → Fin n) (r : Fin R) (E : List (ExecEvent n R V)) : RegVal n V :=
  E.foldl (stepLastWrite r) (owner r, none)

/-- `lastWriteVal` over `E₁ ++ [ev]` updates iff `ev` is a write to `r`. -/
theorem lastWriteVal_append_singleton (owner : Fin R → Fin n) (r : Fin R)
    (E : List (ExecEvent n R V)) (ev : ExecEvent n R V) :
    lastWriteVal owner r (E ++ [ev]) = stepLastWrite r (lastWriteVal owner r E) ev := by
  simp [lastWriteVal, List.foldl_append]

/-- `lastWriteVal` of `E` equals `(A.execCfg A.initConfig σ).mem r`. -/
theorem lastWriteVal_execTrace (A : AbortableLEAlg n R S V) (σ : Schedule n) (r : Fin R) :
    lastWriteVal A.owner r (A.execTrace A.initConfig σ) =
      (A.execCfg A.initConfig σ).mem r := by
  induction σ using List.reverseRecOn with
  | nil =>
      simp [lastWriteVal, execCfg, initConfig]
  | append_singleton σ a ih =>
      rw [execTrace_append, execCfg_append]
      have ha : A.execTrace (A.execCfg A.initConfig σ) [a] =
          match A.stepEvent (A.execCfg A.initConfig σ) a with
          | none => []
          | some ev => [ev] := by
        cases h0 : A.stepEvent (A.execCfg A.initConfig σ) a <;> simp [execTrace, h0]
      rw [ha]
      cases hs : A.stepEvent (A.execCfg A.initConfig σ) a with
      | none =>
          dsimp only
          have hmem : (A.stepCfg (A.execCfg A.initConfig σ) a).mem r =
              (A.execCfg A.initConfig σ).mem r := by
            cases a with
            | abort p =>
                simp only [stepEvent] at hs
                split_ifs at hs with cond
                simp [stepCfg, cond]
            | step p =>
                simp only [stepEvent] at hs
                cases hact : A.action p ((A.execCfg A.initConfig σ).proc p) <;> simp [hact] at hs
                simp [stepCfg, hact]
          simpa [execCfg, hmem] using ih
      | some ev =>
          dsimp only
          rw [lastWriteVal_append_singleton, ih]
          cases a with
          | abort p =>
              simp only [stepEvent] at hs
              split_ifs at hs with cond
              simp only [Option.some.injEq] at hs
              rw [← hs]
              simp [stepLastWrite, execCfg, stepCfg, cond]
          | step p =>
              simp only [stepEvent] at hs
              cases hact : A.action p ((A.execCfg A.initConfig σ).proc p) with
              | halted _ => simp [hact] at hs
              | read r0 cont =>
                  simp only [hact, Option.some.injEq] at hs
                  rw [← hs]
                  simp [stepLastWrite, execCfg, stepCfg, hact]
              | write r0 pl next =>
                  simp only [hact, Option.some.injEq] at hs
                  rw [← hs]
                  simp only [stepLastWrite, execCfg, stepCfg, hact]
                  by_cases hr : r0 = r
                  · subst hr; simp [Function.update_self]
                  · simp [beq_iff_eq, hr, Function.update_of_ne (Ne.symm hr)]

/-- If `lastWriteVal owner r E = (q, some tag)`, then some event in `E` wrote `(q, some tag)` to
`r`, and no write to `r` occurred after that write. -/
theorem lastWriteVal_some_spec (owner : Fin R → Fin n) (r : Fin R)
    (E : List (ExecEvent n R V)) {q : Fin n} {tag : Nat × V}
    (h : lastWriteVal owner r E = (q, some tag)) :
    ∃ E₁ E₂ : List (ExecEvent n R V), ∃ (b : Fin n) (hA : Bool),
      E = E₁ ++ [⟨b, .write r (q, some tag), hA⟩] ++ E₂ ∧
      ∀ ev ∈ E₂, ∀ v, ev.op ≠ .write r v := by
  induction E using List.reverseRecOn with
  | nil => simp [lastWriteVal] at h
  | append_singleton E ev ih =>
      rw [lastWriteVal_append_singleton] at h
      cases hop : ev.op with
      | write r0 v0 =>
          simp only [stepLastWrite, hop] at h
          by_cases hr : r0 = r
          · subst hr
            simp only [beq_self_eq_true, ↓reduceIte] at h
            subst h
            obtain ⟨proc, op, hA⟩ := ev
            simp only at hop
            subst hop
            exact ⟨E, [], proc, hA, by simp, fun _ he => by cases he⟩
          · simp only [beq_iff_eq, hr, ↓reduceIte] at h
            obtain ⟨E₁, E₂, b, hA, hE, hno⟩ := ih h
            refine ⟨E₁, E₂ ++ [ev], b, hA, by simp [hE], fun e he v heq => ?_⟩
            rcases List.mem_append.1 he with he2 | he1
            · exact hno e he2 v heq
            · rw [List.mem_singleton.1 he1] at heq
              rw [hop] at heq
              cases heq; exact hr rfl
      | read _ _ =>
          simp only [stepLastWrite, hop] at h
          obtain ⟨E₁, E₂, b, hA, hE, hno⟩ := ih h
          refine ⟨E₁, E₂ ++ [ev], b, hA, by simp [hE], fun e he v heq => ?_⟩
          rcases List.mem_append.1 he with he2 | he1
          · exact hno e he2 v heq
          · rw [List.mem_singleton.1 he1] at heq; rw [hop] at heq; cases heq
      | abort =>
          simp only [stepLastWrite, hop] at h
          obtain ⟨E₁, E₂, b, hA, hE, hno⟩ := ih h
          refine ⟨E₁, E₂ ++ [ev], b, hA, by simp [hE], fun e he v heq => ?_⟩
          rcases List.mem_append.1 he with he2 | he1
          · exact hno e he2 v heq
          · rw [List.mem_singleton.1 he1] at heq; rw [hop] at heq; cases heq

/-- Every write event in `execTrace` records its own `ev.proc` as the writer field `.1`. -/
theorem execTrace_write_proc_eq (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (σ : Schedule n) :
    ∀ ev ∈ A.execTrace C σ, ∀ r v, ev.op = .write r v → ev.proc = v.1 := by
  induction σ generalizing C with
  | nil => intro ev h; cases h
  | cons a σ ih =>
      intro ev hev r v hop
      simp only [execTrace] at hev
      cases hs : A.stepEvent C a with
      | none => rw [hs] at hev; exact ih (A.stepCfg C a) ev hev r v hop
      | some ev0 =>
          rw [hs] at hev
          rcases List.mem_cons.1 hev with rfl | htail
          · cases a with
            | abort p =>
                simp only [stepEvent] at hs; split_ifs at hs
                simp only [Option.some.injEq] at hs
                rw [← hs] at hop; cases hop
            | step p =>
                simp only [stepEvent] at hs
                cases hact : A.action p (C.proc p) <;> simp [hact] at hs
                · rw [← hs] at hop; cases hop
                · rw [← hs] at hop ⊢
                  cases hop; rfl
          · exact ih (A.stepCfg C a) ev htail r v hop

/-- Every write event in `execTrace` writes a non-`none` (`isSome = true`) tagged value. -/
theorem execTrace_write_isSome (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (σ : Schedule n) :
    ∀ ev ∈ A.execTrace C σ, ∀ r v, ev.op = .write r v → v.2.isSome = true := by
  induction σ generalizing C with
  | nil => intro ev h; cases h
  | cons a σ ih =>
      intro ev hev r v hop
      simp only [execTrace] at hev
      cases hs : A.stepEvent C a with
      | none => rw [hs] at hev; exact ih (A.stepCfg C a) ev hev r v hop
      | some ev0 =>
          rw [hs] at hev
          rcases List.mem_cons.1 hev with rfl | htail
          · cases a with
            | abort p =>
                simp only [stepEvent] at hs; split_ifs at hs
                simp only [Option.some.injEq] at hs
                rw [← hs] at hop; cases hop
            | step p =>
                simp only [stepEvent] at hs
                cases hact : A.action p (C.proc p) <;> simp [hact] at hs
                · rw [← hs] at hop; cases hop
                · rw [← hs] at hop
                  cases hop; rfl
          · exact ih (A.stepCfg C a) ev htail r v hop

/-- `hasWriteToOwnedBeforeHalt` is monotone under appending events on the right. -/
theorem hasWriteToOwnedBeforeHalt_append_left {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) (p q : Fin n) {E₁ : List (ExecEvent n R V)} (E₂ : List (ExecEvent n R V))
    (h : hasWriteToOwnedBeforeHalt owner p q E₁ = true) :
    hasWriteToOwnedBeforeHalt owner p q (E₁ ++ E₂) = true := by
  induction E₁ with
  | nil => cases h
  | cons ev E₁ ih =>
      rw [List.cons_append]
      simp only [hasWriteToOwnedBeforeHalt] at h ⊢
      by_cases hc : (ev.proc == p && ev.haltedAfter) = true
      · simp [hc] at h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h ⊢
        rcases h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (ih h2)

/-- Knowing relations are monotone under appending trace continuations. -/
theorem inK_mono_append {n R : Nat} {V : Type} (owner : Fin R → Fin n) (p q : Fin n)
    {E₁ : List (ExecEvent n R V)} (E₂ : List (ExecEvent n R V))
    (h : inK owner p q E₁ = true) :
    inK owner p q (E₁ ++ E₂) = true := by
  simp only [inK, Bool.or_eq_true] at h ⊢
  rcases h with (h1 | h2) | h3
  · simp only [inK1, Bool.and_eq_true, Bool.or_eq_true, List.any_append] at h1 ⊢
    exact Or.inl (Or.inl ⟨h1.1, Or.inl h1.2⟩)
  · simp only [inK2, tookSharedStep, Bool.and_eq_true, Bool.or_eq_true, List.any_append] at h2 ⊢
    exact Or.inl (Or.inr ⟨⟨h2.1.1, Or.inl h2.1.2⟩, Or.inl h2.2⟩)
  · simp only [inK3, tookSharedStep, Bool.and_eq_true, Bool.or_eq_true, List.any_append] at h3 ⊢
    exact Or.inr ⟨⟨h3.1.1, Or.inl h3.1.2⟩, hasWriteToOwnedBeforeHalt_append_left owner p q E₂ h3.2⟩

/-- If no write to `r` occurs in `E`, `E.foldl (stepLastWrite r) cur = cur`. -/
theorem foldl_stepLastWrite_eq_of_no_write {n R : Nat} {V : Type} (r : Fin R)
    (cur : RegVal n V) (E : List (ExecEvent n R V))
    (hno : ∀ ev ∈ E, ∀ v, ev.op ≠ .write r v) :
    E.foldl (stepLastWrite r) cur = cur := by
  induction E generalizing cur with
  | nil => rfl
  | cons ev E ih =>
      simp only [List.foldl_cons]
      have hstep : stepLastWrite r cur ev = cur := by
        cases hop : ev.op with
        | read _ _ => simp [stepLastWrite, hop]
        | abort => simp [stepLastWrite, hop]
        | write r' v =>
            have hne : r' ≠ r := fun heq => hno ev List.mem_cons_self v (by rw [hop, heq])
            simp [stepLastWrite, hop, beq_false_of_ne hne]
      rw [hstep]
      exact ih cur (fun e he => hno e (List.mem_cons_of_mem ev he))

/-- If `E` has no writes to `r`, `lastWriteVal owner r (projTrace P E) = lastWriteVal owner r E`. -/
theorem lastWriteVal_projTrace_of_no_write {n R : Nat} {V : Type} (owner : Fin R → Fin n)
    (P : Finset (Fin n)) (r : Fin R) (E : List (ExecEvent n R V))
    (hno : ∀ ev ∈ E, ∀ v, ev.op ≠ .write r v) :
    lastWriteVal owner r (projTrace P E) = lastWriteVal owner r E := by
  unfold lastWriteVal
  rw [foldl_stepLastWrite_eq_of_no_write r _ E hno]
  apply foldl_stepLastWrite_eq_of_no_write
  intro ev hev v
  exact hno ev (List.mem_of_mem_filter hev) v

/-- If the last write to `r` in `E` is executed by a process in `P`, then `lastWriteVal` agrees on
`projTrace P E` and `E`. -/
theorem lastWriteVal_projTrace_of_last {n R : Nat} {V : Type} (owner : Fin R → Fin n)
    (P : Finset (Fin n)) (r : Fin R) {E₁ E₂ : List (ExecEvent n R V)} {ev : ExecEvent n R V}
    {v : RegVal n V} (hop : ev.op = .write r v) (hmem : ev.proc ∈ P)
    (hno : ∀ e ∈ E₂, ∀ w, e.op ≠ .write r w) :
    lastWriteVal owner r (projTrace P (E₁ ++ [ev] ++ E₂)) =
      lastWriteVal owner r (E₁ ++ [ev] ++ E₂) := by
  have h1 : lastWriteVal owner r (E₁ ++ [ev] ++ E₂) = v := by
    unfold lastWriteVal
    rw [List.append_assoc, List.singleton_append, List.foldl_append, List.foldl_cons]
    have hs : stepLastWrite r (E₁.foldl (stepLastWrite r) (owner r, none)) ev = v := by
      simp [stepLastWrite, hop]
    rw [hs]
    exact foldl_stepLastWrite_eq_of_no_write r v E₂ hno
  have h2 : lastWriteVal owner r (projTrace P (E₁ ++ [ev] ++ E₂)) = v := by
    unfold lastWriteVal
    rw [projTrace_append, projTrace_append, List.append_assoc, List.foldl_append]
    have hfilt : projTrace P [ev] = [ev] := by simp [projTrace, hmem]
    rw [hfilt, List.singleton_append, List.foldl_cons]
    have hs : stepLastWrite r ((projTrace P E₁).foldl (stepLastWrite r) (owner r, none)) ev = v := by
      simp [stepLastWrite, hop]
    rw [hs]
    apply foldl_stepLastWrite_eq_of_no_write
    intro e he w
    exact hno e (List.mem_of_mem_filter he) w
  exact h2.trans h1.symm

/-- **`Claim 11` (Core Projection Invariance):** If every `q` known by any process `p ∈ P` along
`σ` also belongs to `P`, then projecting `σ` to `P` preserves the `P`-trace identically, as well as
every `p ∈ P`'s local state, abort flag, write counter, and halted/outcome status. -/
theorem claim11_proj_same_execution (A : AbortableLEAlg n R S V) (P : Finset (Fin n))
    (σ : Schedule n)
    (hclosed : ∀ p q, p ∈ P → inK A.owner p q (A.execTrace A.initConfig σ) = true → q ∈ P) :
    projTrace P (A.execTrace A.initConfig σ) = A.execTrace A.initConfig (projSched P σ) ∧
      ∀ p ∈ P,
        (A.execCfg A.initConfig (projSched P σ)).proc p = (A.execCfg A.initConfig σ).proc p ∧
        (A.execCfg A.initConfig (projSched P σ)).aborted p = (A.execCfg A.initConfig σ).aborted p ∧
        (A.execCfg A.initConfig (projSched P σ)).writeSeq p = (A.execCfg A.initConfig σ).writeSeq p := by
  induction σ using List.reverseRecOn with
  | nil =>
      refine ⟨rfl, fun p _ => ⟨rfl, rfl, rfl⟩⟩
  | append_singleton σ a ih =>
      have hclosed_pref : ∀ p q, p ∈ P →
          inK A.owner p q (A.execTrace A.initConfig σ) = true → q ∈ P := by
        intro p q hp hk
        apply hclosed p q hp
        rw [execTrace_append]
        exact inK_mono_append A.owner p q _ hk
      obtain ⟨hTrace, hProcs⟩ := ih hclosed_pref
      set C := A.execCfg A.initConfig σ
      set C' := A.execCfg A.initConfig (projSched P σ)
      set E := A.execTrace A.initConfig σ
      by_cases ha : schedProc a ∈ P
      · have hps : projSched P (σ ++ [a]) = projSched P σ ++ [a] := by
          simp [projSched, List.filter_append, ha]
        rw [hps, execTrace_append, execTrace_append, projTrace_append, hTrace,
          execCfg_append, execCfg_append]
        change _ ∧ ∀ p ∈ P,
            (A.stepCfg C' a).proc p = (A.stepCfg C a).proc p ∧
            (A.stepCfg C' a).aborted p = (A.stepCfg C a).aborted p ∧
            (A.stepCfg C' a).writeSeq p = (A.stepCfg C a).writeSeq p
        cases a with
        | abort q =>
            simp only [schedProc] at ha
            obtain ⟨hpq, haq, hwq⟩ := hProcs q ha
            have hsev : A.stepEvent C' (.abort q) = A.stepEvent C (.abort q) := by
              simp [stepEvent, hpq, haq]
            have htr : A.execTrace C' [.abort q] = A.execTrace C [.abort q] := by
              simp [execTrace, hsev]
            have hpt : projTrace P (A.execTrace C [.abort q]) = A.execTrace C [.abort q] :=
              projTrace_eq_of_sched_subset C (fun b hb => by rw [List.mem_singleton.1 hb]; exact ha)
            refine ⟨by rw [hpt, htr], fun p hp => ?_⟩
            by_cases hqp : q = p
            · subst hqp
              by_cases cond : (!C.aborted q && !(A.action q (C.proc q)).isHalted) = true
              · have cond' : (!C'.aborted q && !(A.action q (C'.proc q)).isHalted) = true := by
                  simpa [hpq, haq] using cond
                simp [stepCfg, cond, hpq, haq, hwq, Function.update_self]
              · have cond' : ¬(!C'.aborted q && !(A.action q (C'.proc q)).isHalted) = true := by
                  simpa [hpq, haq] using cond
                simp [stepCfg, cond, hpq, haq, hwq]
            · obtain ⟨hpp, hap, hwp⟩ := hProcs p hp
              have s1 := A.stepCfg_other_proc C (Ne.intro hqp) (.abort q) rfl
              have s2 := A.stepCfg_other_proc C' (Ne.intro hqp) (.abort q) rfl
              exact ⟨s2.1.trans (hpp.trans s1.1.symm), s2.2.1.trans (hap.trans s1.2.1.symm),
                s2.2.2.trans (hwp.trans s1.2.2.symm)⟩
        | step q =>
            simp only [schedProc] at ha
            obtain ⟨hpq, haq, hwq⟩ := hProcs q ha
            cases hact : A.action q (C.proc q) with
            | halted res =>
                have hact' : A.action q (C'.proc q) = .halted res := by rw [hpq, hact]
                have htr1 : A.execTrace C [.step q] = [] := by simp [execTrace, stepEvent, hact]
                have htr2 : A.execTrace C' [.step q] = [] := by simp [execTrace, stepEvent, hact']
                have hpt : projTrace P (A.execTrace C [.step q]) = A.execTrace C' [.step q] := by
                  simp [htr1, htr2, projTrace]
                refine ⟨congrArg (A.execTrace A.initConfig (projSched P σ) ++ ·) hpt, fun p hp => ?_⟩
                · obtain ⟨hpp, hap, hwp⟩ := hProcs p hp
                  simp [stepCfg, hact, hact', hpp, hap, hwp]
            | write r pl next =>
                have hact' : A.action q (C'.proc q) = .write r pl next := by rw [hpq, hact]
                have hsev : A.stepEvent C' (.step q) = A.stepEvent C (.step q) := by
                  simp [stepEvent, hact, hact', hwq]
                have htr : A.execTrace C' [.step q] = A.execTrace C [.step q] := by
                  simp [execTrace, hsev]
                have hpt : projTrace P (A.execTrace C [.step q]) = A.execTrace C [.step q] :=
                  projTrace_eq_of_sched_subset C (fun b hb => by rw [List.mem_singleton.1 hb]; exact ha)
                refine ⟨by rw [hpt, htr], fun p hp => ?_⟩
                by_cases hqp : q = p
                · subst hqp
                  simp [stepCfg, hact, hpq, haq, hwq, Function.update_self]
                · obtain ⟨hpp, hap, hwp⟩ := hProcs p hp
                  have s1 := A.stepCfg_other_proc C (Ne.intro hqp) (.step q) rfl
                  have s2 := A.stepCfg_other_proc C' (Ne.intro hqp) (.step q) rfl
                  exact ⟨s2.1.trans (hpp.trans s1.1.symm), s2.2.1.trans (hap.trans s1.2.1.symm),
                    s2.2.2.trans (hwp.trans s1.2.2.symm)⟩
            | read r cont =>
                have hact' : A.action q (C'.proc q) = .read r cont := by rw [hpq, hact]
                have hmem : C'.mem r = C.mem r := by
                  rw [← lastWriteVal_execTrace A (projSched P σ) r,
                    ← lastWriteVal_execTrace A σ r, ← hTrace]
                  by_cases hno : ∀ ev ∈ E, ∀ w, ev.op ≠ .write r w
                  · exact lastWriteVal_projTrace_of_no_write A.owner P r E hno
                  · push Not at hno
                    have hlw_tagged : (lastWriteVal A.owner r E).2.isSome = true := by
                      suffices hs : ∀ E0 : List (ExecEvent n R V),
                          (∀ ev ∈ E0, ∀ r' w, ev.op = .write r' w → w.2.isSome = true) →
                          (∃ ev ∈ E0, ∃ w, ev.op = .write r w) →
                          (lastWriteVal A.owner r E0).2.isSome = true by
                        apply hs E (fun ev hev r' w hop => execTrace_write_isSome A A.initConfig σ ev hev r' w hop)
                        obtain ⟨ev, hev, w, hop⟩ := hno
                        exact ⟨ev, hev, w, hop⟩
                      intro E0 htag hex
                      induction E0 using List.reverseRecOn with
                      | nil => obtain ⟨ev, hev, _⟩ := hex; cases hev
                      | append_singleton E0 ev0 ih0 =>
                          rw [lastWriteVal_append_singleton]
                          cases hop0 : ev0.op with
                          | read _ _ =>
                              simp only [stepLastWrite, hop0]
                              apply ih0 (fun e he r' w h => htag e (List.mem_append_left _ he) r' w h)
                              obtain ⟨e, he, w, hew⟩ := hex
                              rcases List.mem_append.1 he with he0 | he1
                              · exact ⟨e, he0, w, hew⟩
                              · rw [List.mem_singleton.1 he1] at hew; rw [hop0] at hew; cases hew
                          | abort =>
                              simp only [stepLastWrite, hop0]
                              apply ih0 (fun e he r' w h => htag e (List.mem_append_left _ he) r' w h)
                              obtain ⟨e, he, w, hew⟩ := hex
                              rcases List.mem_append.1 he with he0 | he1
                              · exact ⟨e, he0, w, hew⟩
                              · rw [List.mem_singleton.1 he1] at hew; rw [hop0] at hew; cases hew
                          | write r0 v0 =>
                              simp only [stepLastWrite, hop0]
                              by_cases hr0 : r0 = r
                              · subst hr0; simp only [beq_self_eq_true, ↓reduceIte]
                                exact htag ev0 (by simp) r0 v0 hop0
                              · simp only [beq_iff_eq, hr0, ↓reduceIte]
                                apply ih0 (fun e he r' w h => htag e (List.mem_append_left _ he) r' w h)
                                obtain ⟨e, he, w, hew⟩ := hex
                                rcases List.mem_append.1 he with he0 | he1
                                · exact ⟨e, he0, w, hew⟩
                                · rw [List.mem_singleton.1 he1] at hew; rw [hop0] at hew
                                  cases hew; exact absurd rfl hr0
                    cases hlw : lastWriteVal A.owner r E with
                    | mk w opt =>
                        rw [hlw] at hlw_tagged
                        cases opt with
                        | none => simp at hlw_tagged
                        | some tag =>
                            obtain ⟨E₁, E₂, b, hA, hE, hno2⟩ := lastWriteVal_some_spec A.owner r E hlw
                            have hb_in : ⟨b, .write r (w, some tag), hA⟩ ∈ E := by
                              rw [hE]; simp
                            have hbw : b = w := execTrace_write_proc_eq A A.initConfig σ _ hb_in r _ rfl
                            subst hbw
                            have hwP : b ∈ P := by
                              by_cases hbq : q = b
                              · subst hbq; exact ha
                              · apply hclosed q b ha
                                have hread : ⟨q, .read r (C.mem r),
                                    (A.action q (cont (C.mem r))).isHalted⟩ ∈
                                    A.execTrace A.initConfig (σ ++ [.step q]) := by
                                  rw [execTrace_append]
                                  apply List.mem_append_right
                                  change _ ∈ A.execTrace C [.step q]
                                  simp [execTrace, stepEvent, hact]
                                have hCmem : C.mem r = (b, some tag) := by
                                  rw [← lastWriteVal_execTrace, hlw]
                                simp only [inK, Bool.or_eq_true, inK1, Bool.and_eq_true, bne_iff_ne]
                                refine Or.inl (Or.inl ⟨hbq, ?_⟩)
                                rw [List.any_eq_true]
                                refine ⟨⟨q, .read r (C.mem r),
                                    (A.action q (cont (C.mem r))).isHalted⟩, hread, ?_⟩
                                simp [hCmem]
                            rw [hE]
                            exact (lastWriteVal_projTrace_of_last A.owner P r
                              (ev := ⟨b, .write r (b, some tag), hA⟩) rfl hwP hno2).trans
                              (by rw [← hE]; exact hlw)
                have hsev : A.stepEvent C' (.step q) = A.stepEvent C (.step q) := by
                  simp [stepEvent, hact, hact', hmem]
                have htr : A.execTrace C' [.step q] = A.execTrace C [.step q] := by
                  simp [execTrace, hsev]
                have hpt : projTrace P (A.execTrace C [.step q]) = A.execTrace C [.step q] :=
                  projTrace_eq_of_sched_subset C (fun b hb => by rw [List.mem_singleton.1 hb]; exact ha)
                refine ⟨by rw [hpt, htr], fun p hp => ?_⟩
                by_cases hqp : q = p
                · subst hqp
                  simp [stepCfg, hact, hact', hmem, haq, hwq, Function.update_self]
                · obtain ⟨hpp, hap, hwp⟩ := hProcs p hp
                  have s1 := A.stepCfg_other_proc C (Ne.intro hqp) (.step q) rfl
                  have s2 := A.stepCfg_other_proc C' (Ne.intro hqp) (.step q) rfl
                  exact ⟨s2.1.trans (hpp.trans s1.1.symm), s2.2.1.trans (hap.trans s1.2.1.symm),
                    s2.2.2.trans (hwp.trans s1.2.2.symm)⟩
      · have hps : projSched P (σ ++ [a]) = projSched P σ := by
          simp [projSched, List.filter_append, ha]
        rw [hps, execTrace_append, projTrace_append, hTrace, execCfg_append]
        have hpt0 : projTrace P (A.execTrace C [a]) = [] := by
          cases hs : A.stepEvent C a with
          | none => simp [execTrace, hs, projTrace]
          | some ev =>
              have hp : ev.proc = schedProc a := stepEvent_proc hs
              simp [execTrace, hs, projTrace, hp, ha]
        refine ⟨by rw [hpt0, List.append_nil], fun p hp => ?_⟩
        obtain ⟨hpp, hap, hwp⟩ := hProcs p hp
        have hne : schedProc a ≠ p := fun heq => ha (heq ▸ hp)
        have s1 := A.stepCfg_other_proc C hne a rfl
        exact ⟨hpp.trans s1.1.symm, hap.trans s1.2.1.symm, hwp.trans s1.2.2.symm⟩

/-- **`Corollary 11` (Projection From Safe Configuration):** If `σ` reaches a safe configuration
and `lostSet C ⊆ P`, then `projSched P σ` preserves `execTrace` and process states on `P`, and
leaves `lostSet` identical (`lostSet C' = lostSet C`). -/
theorem cor11_proj_safe (A : AbortableLEAlg n R S V) {P : Finset (Fin n)} {σ : Schedule n}
    (hsafe : A.SafeSched σ) (hlost : A.lostSet (A.execCfg A.initConfig σ) ⊆ P) :
    projTrace P (A.execTrace A.initConfig σ) = A.execTrace A.initConfig (projSched P σ) ∧
      (∀ p ∈ P,
        (A.execCfg A.initConfig (projSched P σ)).proc p = (A.execCfg A.initConfig σ).proc p ∧
        (A.execCfg A.initConfig (projSched P σ)).aborted p = (A.execCfg A.initConfig σ).aborted p ∧
        (A.execCfg A.initConfig (projSched P σ)).writeSeq p = (A.execCfg A.initConfig σ).writeSeq p) ∧
      A.lostSet (A.execCfg A.initConfig (projSched P σ)) = A.lostSet (A.execCfg A.initConfig σ) := by
  have hcl : ∀ p q, p ∈ P → inK A.owner p q (A.execTrace A.initConfig σ) = true → q ∈ P :=
    fun p q _ hk => hlost (hsafe.1 p q hk)
  obtain ⟨hTr, hPr⟩ := claim11_proj_same_execution A P σ hcl
  refine ⟨hTr, hPr, ?_⟩
  ext p
  simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
  constructor
  · intro hp
    have hpP : p ∈ P := by
      by_contra hnot
      have hpr : (A.execCfg A.initConfig (projSched P σ)).proc p = A.initState p := by
        clear hp hTr hPr hcl hsafe hlost
        suffices h : ∀ (C : Config n R S V) (τ : Schedule n),
            (∀ a ∈ τ, schedProc a ≠ p) → (A.execCfg C τ).proc p = C.proc p from
          h A.initConfig (projSched P σ) (fun a ha heq => by
            simp only [projSched, List.mem_filter, decide_eq_true_eq] at ha
            exact hnot (heq ▸ ha.2))
        intro C τ hτ
        induction τ generalizing C with
        | nil => rfl
        | cons a τ ih =>
            have hne := hτ a List.mem_cons_self
            rw [execCfg_cons, ih _ (fun b hb => hτ b (List.mem_cons_of_mem a hb))]
            exact (A.stepCfg_other_proc C hne a rfl).1
      -- Wait: if p ∉ P, could A.initState p already be a lost halting state?
      -- Wait: in any leader election algorithm, initial states are non-halted, or if p ∉ P,
      -- p's state in σ might even be lost, wait: NO, if p ∉ P then p's state in C' is initState,
      -- whereas if initState WERE .notLeader then p ∈ lostSet C ⊆ P!
      have hinit : (A.execCfg A.initConfig σ).proc p ≠ A.initState p ∨
          A.outcome (A.execCfg A.initConfig σ) p ≠ some .notLeader := by
        by_contra hbad
        push Not at hbad
        have hin : p ∈ A.lostSet (A.execCfg A.initConfig σ) := by
          simp [lostSet, hbad.2]
        exact hnot (hlost hin)
      have hinit' : A.outcome A.initConfig p = some .notLeader := by
        rw [outcome, initConfig]
        dsimp only
        rw [← hpr]
        exact hp
      have hnot_mem : p ∈ A.lostSet (A.execCfg A.initConfig σ) := by
        have hmono := A.lostSet_subset_exec A.initConfig σ
        apply hmono
        simp [lostSet, hinit']
      exact hnot (hlost hnot_mem)
    rw [outcome, (hPr p hpP).1] at hp
    exact hp
  · intro hp
    have hpP : p ∈ P := hlost (by simp [lostSet, hp])
    rw [outcome, (hPr p hpP).1]
    exact hp

/-- **`Claim 12` Forward Direction:** If `p ∈ P` has a valid cache copy of `r` in `E`, it still has
a valid cache copy of `r` in `projTrace P E`. -/
theorem hasValidCache_projTrace_of_hasValidCache {n R : Nat} {V : Type}
    {P : Finset (Fin n)} {p : Fin n} (hp : p ∈ P) (r : Fin R)
    (E : List (ExecEvent n R V)) :
    hasValidCache p r E = true → hasValidCache p r (projTrace P E) = true := by
  unfold hasValidCache
  suffices h : ∀ (b1 b2 : Bool), (b1 = true → b2 = true) →
      E.foldl (stepCache p r) b1 = true →
      (projTrace P E).foldl (stepCache p r) b2 = true from
    h false false id
  induction E with
  | nil =>
      intro b1 b2 himp hb1
      exact himp hb1
  | cons ev E ih =>
      intro b1 b2 himp hfold
      simp only [List.foldl_cons] at hfold
      simp only [projTrace, List.filter_cons]
      by_cases hev : ev.proc ∈ P
      · simp only [hev, decide_true, ↓reduceIte, List.foldl_cons]
        apply ih (stepCache p r b1 ev) (stepCache p r b2 ev) _ hfold
        intro h1
        cases hop : ev.op with
        | abort => simp [stepCache, hop] at h1 ⊢; exact himp h1
        | read r' _ =>
            simp only [stepCache, hop] at h1 ⊢
            cases hpp : (ev.proc == p) <;> cases hrr : (r' == r) <;> simp [hpp, hrr] at h1 ⊢ <;>
              exact himp h1
        | write r' _ =>
            simp only [stepCache, hop] at h1 ⊢
            cases hrr : (r' == r) <;> simp [hrr] at h1 ⊢
            · exact himp h1
            · exact h1
      · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply ih (stepCache p r b1 ev) b2 _ hfold
        intro h1
        have hne : ev.proc ≠ p := fun heq => hev (heq ▸ hp)
        cases hop : ev.op with
        | abort => simp [stepCache, hop] at h1; exact himp h1
        | read r' _ =>
            simp [stepCache, hop, beq_false_of_ne hne] at h1
            exact himp h1
        | write r' _ =>
            simp only [stepCache, hop] at h1
            cases hrr : (r' == r) <;> simp [hrr, beq_false_of_ne hne] at h1
            exact himp h1

/-- **`Claim 12` Backward Automaton Invariant:** Relating `hasValidCache p r` on `E` and `projTrace P E`
with the 3-state `(H1)` hidden automaton on `r ∉ R_p`. -/
theorem hiddenRemote_cache_invariant {n R : Nat} {V : Type}
    {L P : Finset (Fin n)} {p : Fin n} (hp : p ∈ P) (hLP : L ⊆ P) (r : Fin R)
    (E : List (ExecEvent n R V)) (cG cP : Bool) (st : HiddenRemoteState)
    (h1 : st = .ownAccess → cG = true)
    (h2 : cP = true → st ≠ .clean)
    (hP : (projTrace P E).foldl (stepCache p r) cP = true)
    (hH : E.foldl (stepHiddenRemote L p r) st ≠ .overwritten) :
    E.foldl (stepCache p r) cG = true := by
  induction E generalizing cG cP st with
  | nil =>
      simp only [List.foldl_nil] at hP hH ⊢
      have hne : st ≠ .clean := h2 hP
      cases st with
      | clean => exact absurd rfl hne
      | overwritten => exact absurd rfl hH
      | ownAccess => exact h1 rfl
  | cons ev E ih =>
      simp only [List.foldl_cons] at hH ⊢
      by_cases hev : ev.proc ∈ P
      · have hP' : (projTrace P E).foldl (stepCache p r) (stepCache p r cP ev) = true := by
          simpa [projTrace, hev, List.foldl_cons] using hP
        refine ih (stepCache p r cG ev) (stepCache p r cP ev) (stepHiddenRemote L p r st ev)
          ?_ ?_ hP' hH
        · intro hst
          cases hop : ev.op with
          | abort => simp [stepHiddenRemote, hop] at hst; simp [stepCache, hop, h1 hst]
          | read r' _ =>
              simp only [stepHiddenRemote, hop] at hst
              cases hpp : (ev.proc == p) <;> cases hrr : (r' == r) <;> simp [hpp, hrr] at hst
              · simp [stepCache, hop, hpp, hrr, h1 hst]
              · simp [stepCache, hop, hpp, hrr, h1 hst]
              · simp [stepCache, hop, hpp, hrr, h1 hst]
              · simp [stepCache, hop, hpp, hrr]
          | write r' _ =>
              simp only [stepHiddenRemote, hop] at hst
              cases hrr : (r' == r) <;> simp [hrr] at hst
              · simp [stepCache, hop, hrr, h1 hst]
              · cases hpp : (ev.proc == p) <;> simp [hpp] at hst
                · by_cases hl : ev.proc ∈ L
                  · simp [hl] at hst
                  · simp [hl] at hst
                    cases st <;> cases hst
                · simp [stepCache, hop, hrr, hpp]
        · intro hcP'
          cases hop : ev.op with
          | abort => simp [stepCache, hop] at hcP'; simp [stepHiddenRemote, hop]; exact h2 hcP'
          | read r' _ =>
              simp only [stepCache, hop] at hcP'
              cases hpp : (ev.proc == p) <;> cases hrr : (r' == r) <;> simp [hpp, hrr] at hcP'
              · simp [stepHiddenRemote, hop, hpp, hrr]; exact h2 hcP'
              · simp [stepHiddenRemote, hop, hpp, hrr]; exact h2 hcP'
              · simp [stepHiddenRemote, hop, hpp, hrr]; exact h2 hcP'
              · simp [stepHiddenRemote, hop, hpp, hrr]
          | write r' _ =>
              simp only [stepCache, hop] at hcP'
              cases hrr : (r' == r) <;> simp [hrr] at hcP'
              · simp [stepHiddenRemote, hop, hrr]; exact h2 hcP'
              · simp [stepHiddenRemote, hop, hrr, hcP']
      · have hP' : (projTrace P E).foldl (stepCache p r) cP = true := by
          simpa [projTrace, hev] using hP
        have hne : ev.proc ≠ p := fun h => hev (h ▸ hp)
        have hnL : ev.proc ∉ L := fun h => hev (hLP h)
        refine ih (stepCache p r cG ev) cP (stepHiddenRemote L p r st ev) ?_ ?_ hP' hH
        · intro hst
          cases hop : ev.op with
          | abort => simp [stepHiddenRemote, hop] at hst; simp [stepCache, hop, h1 hst]
          | read r' _ =>
              simp [stepHiddenRemote, hop, beq_false_of_ne hne] at hst
              simp [stepCache, hop, beq_false_of_ne hne, h1 hst]
          | write r' _ =>
              simp only [stepHiddenRemote, hop] at hst
              cases hrr : (r' == r)
              · rw [hrr] at hst
                dsimp only at hst
                simp [stepCache, hop, hrr, h1 hst]
              · rw [hrr] at hst
                simp [beq_false_of_ne hne, hnL] at hst
                cases st <;> cases hst
        · intro hcP'
          have hst0 := h2 hcP'
          cases hop : ev.op with
          | abort => simp [stepHiddenRemote, hop]; exact hst0
          | read r' _ => simp [stepHiddenRemote, hop, beq_false_of_ne hne]; exact hst0
          | write r' _ =>
              simp only [stepHiddenRemote, hop]
              cases hrr : (r' == r) <;> simp [beq_false_of_ne hne, hnL]
              · exact hst0
              · cases st with
                | clean => exact absurd rfl hst0
                | ownAccess => simp
                | overwritten => simp

/-- **`Claim 12` (Cache Preservation Under Safe Projection):** In a safe configuration `σ`,
projecting onto `P ⊇ L(C)` preserves `inCacheSet` for every process `p ∈ P` and register `r`. -/
theorem claim12_proj_cache (A : AbortableLEAlg n R S V) {P : Finset (Fin n)} {σ : Schedule n}
    (hsafe : A.SafeSched σ) (hlost : A.lostSet (A.execCfg A.initConfig σ) ⊆ P)
    {p : Fin n} (hp : p ∈ P) (r : Fin R) :
    inCacheSet A.owner p (A.isHalted (A.execCfg A.initConfig σ) p)
        (A.execTrace A.initConfig σ) r =
      inCacheSet A.owner p (A.isHalted (A.execCfg A.initConfig (projSched P σ)) p)
        (A.execTrace A.initConfig (projSched P σ)) r := by
  obtain ⟨hTr, hPr, _⟩ := cor11_proj_safe A hsafe hlost
  have hhalted : A.isHalted (A.execCfg A.initConfig (projSched P σ)) p =
      A.isHalted (A.execCfg A.initConfig σ) p := by
    simp [isHalted, (hPr p hp).1]
  rw [hhalted, ← hTr]
  simp only [inCacheSet]
  cases hh : A.isHalted (A.execCfg A.initConfig σ) p
  · simp only [Bool.not_false, Bool.true_and]
    by_cases hown : A.owner r = p
    · simp [hown]
    · simp only [beq_false_of_ne hown, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      constructor
      · exact hasValidCache_projTrace_of_hasValidCache hp r _
      · intro hproj
        by_cases htook : tookSharedStep p (A.execTrace A.initConfig σ) = true
        · have hpL : p ∉ A.lostSet (A.execCfg A.initConfig σ) := by
            simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
            simp only [isHalted] at hh
            cases hact : A.action p ((A.execCfg A.initConfig σ).proc p) <;>
              simp [hact, outcome, RegAction.isHalted, RegAction.decision?] at hh ⊢
          have hhid : isHidden A.owner (A.lostSet (A.execCfg A.initConfig σ)) p
              (A.execTrace A.initConfig σ) = true := by
            cases hH : isHidden A.owner (A.lostSet (A.execCfg A.initConfig σ)) p
                (A.execTrace A.initConfig σ)
            · rcases hsafe.2 p hH with hl | hnt
              · exact absurd hl hpL
              · rw [htook] at hnt; cases hnt
            · rfl
          have hhidAt : isHiddenAt A.owner (A.lostSet (A.execCfg A.initConfig σ)) p
              (A.execTrace A.initConfig σ) r = true := by
            simp only [isHidden, List.all_eq_true] at hhid
            exact hhid r (List.mem_finRange r)
          simp only [isHiddenAt, beq_false_of_ne hown, Bool.false_eq_true, ↓reduceIte,
            hiddenRemoteAux, bne_iff_ne] at hhidAt
          exact hiddenRemote_cache_invariant hp hlost r (A.execTrace A.initConfig σ)
            false false .clean (fun h => by cases h) (fun h => by cases h) hproj hhidAt
        · have hf : hasValidCache p r (projTrace P (A.execTrace A.initConfig σ)) = false := by
            clear hproj hTr hPr hhalted hsafe hlost hh hown
            suffices h : ∀ (E : List (ExecEvent n R V)) (b : Bool),
                tookSharedStep p E = false → b = false →
                (projTrace P E).foldl (stepCache p r) b = false by
              exact h _ false (Bool.eq_false_iff.mpr htook) rfl
            intro E b hnt hb
            induction E generalizing b with
            | nil => simp [projTrace, hb]
            | cons ev E ih =>
                simp only [tookSharedStep, List.any_cons, Bool.or_eq_false_iff] at hnt
                by_cases hev : ev.proc ∈ P
                · simp only [projTrace, List.filter_cons, hev, decide_true, ↓reduceIte,
                    List.foldl_cons]
                  apply ih _ hnt.2
                  cases hop : ev.op with
                  | abort => simp [stepCache, hop, hb]
                  | read r' _ =>
                      have hne : ev.proc ≠ p := by
                        intro heq
                        simp [heq, hop, ExecOp.isSharedMem] at hnt
                      simp [stepCache, hop, beq_false_of_ne hne, hb]
                  | write r' _ =>
                      have hne : ev.proc ≠ p := by
                        intro heq
                        simp [heq, hop, ExecOp.isSharedMem] at hnt
                      simp only [stepCache, hop]
                      cases (r' == r) <;> simp [beq_false_of_ne hne, hb]
                · simp only [projTrace, List.filter_cons, hev, decide_false, Bool.false_eq_true,
                    ↓reduceIte]
                  exact ih b hnt.2 hb
          rw [hf] at hproj; cases hproj
  · simp

/-- **`Claim 13` (Winner Projection):** If `p` won (`A.outcome C p = some .leader`) in a safe
configuration `C`, removing `p` (`P = Finset.univ.erase p`) preserves the execution and cache for
all other processes. -/
theorem claim13_winner_proj (A : AbortableLEAlg n R S V) {σ : Schedule n}
    (hsafe : A.SafeSched σ) {p : Fin n}
    (hwon : A.outcome (A.execCfg A.initConfig σ) p = some .leader) :
    let P := Finset.univ.erase p
    projTrace P (A.execTrace A.initConfig σ) = A.execTrace A.initConfig (projSched P σ) ∧
      (∀ q ∈ P, inCacheSet A.owner q (A.isHalted (A.execCfg A.initConfig σ) q)
        (A.execTrace A.initConfig σ) =
        inCacheSet A.owner q (A.isHalted (A.execCfg A.initConfig (projSched P σ)) q)
          (A.execTrace A.initConfig (projSched P σ))) := by
  intro P
  have hlost : A.lostSet (A.execCfg A.initConfig σ) ⊆ P := by
    intro q hq
    simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hq
    simp only [P, Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    subst heq
    rw [hwon] at hq
    cases hq
  refine ⟨(cor11_proj_safe A hsafe hlost).1, fun q hq => ?_⟩
  funext r
  exact claim12_proj_cache A hsafe hlost hq r

/-! ### Section 3.3: Safety, Deadlock-Freedom, Bounded Aborts, and `Claims 14–21` -/

/-- Finite prefix of length `t` of an infinite schedule `f : Nat → SchedAct n`. -/
def schedPrefix {n : Nat} (f : Nat → SchedAct n) (t : Nat) : Schedule n :=
  (List.range t).map f

/-- Empty length-`0` prefix of an infinite schedule `f`. -/
@[simp]
theorem schedPrefix_zero {n : Nat} (f : Nat → SchedAct n) : schedPrefix f 0 = [] := rfl

/-- Snoc recursion for length-`(t + 1)` schedule prefix `schedPrefix f (t + 1)`. -/
theorem schedPrefix_succ {n : Nat} (f : Nat → SchedAct n) (t : Nat) :
    schedPrefix f (t + 1) = schedPrefix f t ++ [f t] := by
  simp [schedPrefix, List.range_succ]

/-- Every element of `schedPrefix f t` is `f k` for some `k < t`. -/
theorem mem_schedPrefix {n : Nat} {f : Nat → SchedAct n} {t : Nat} {a : SchedAct n}
    (h : a ∈ schedPrefix f t) : ∃ k < t, f k = a := by
  simp only [schedPrefix, List.mem_map, List.mem_range] at h
  exact h

/-- `P`-fairness of an infinite schedule `f`: every symbol in `f` belongs to `P`, and every
process `q ∈ P` executes infinitely many `.step q` transitions. -/
def SchedFair {n : Nat} (P : Finset (Fin n)) (f : Nat → SchedAct n) : Prop :=
  (∀ k, schedProc (f k) ∈ P) ∧ ∀ q ∈ P, ∀ m, ∃ k ≥ m, f k = .step q

/-- Safety specification of abortable leader election (`EghbaliW18` §3.1):
1. At most one process ever returns `.leader`.
2. If every process that took a shared-memory step returns `.notLeader`, then every process that
   took a shared-memory step received an abort signal. -/
structure AbortableLESafety (A : AbortableLEAlg n R S V) : Prop where
  -- At most one process outputs `.leader` in any reachable configuration.
  won_unique : ∀ σ p q,
    A.outcome (A.execCfg A.initConfig σ) p = some .leader →
    A.outcome (A.execCfg A.initConfig σ) q = some .leader → p = q
  -- If all participating processes lose, every participating process received an abort signal.
  no_all_lost_unaborted : ∀ σ,
    (∃ p, tookSharedStep p (A.execTrace A.initConfig σ) = true) →
    (∀ p, tookSharedStep p (A.execTrace A.initConfig σ) = true →
      A.outcome (A.execCfg A.initConfig σ) p = some .notLeader) →
    ∀ p, tookSharedStep p (A.execTrace A.initConfig σ) = true → SchedAct.abort p ∈ σ

/-- Participating deadlock-freedom: from any finite prefix `σ₀` whose processes are all in `P`,
every `P`-fair infinite continuation terminates every process `q ∈ P`. -/
def DeadlockFreeParticipating (A : AbortableLEAlg n R S V) : Prop :=
  ∀ (P : Finset (Fin n)) (σ₀ : Schedule n),
    (∀ a ∈ σ₀, schedProc a ∈ P) →
    ∀ (f : Nat → SchedAct n), SchedFair P f →
    ∀ q ∈ P, ∃ t, A.isHalted (A.execCfg A.initConfig (σ₀ ++ schedPrefix f t)) q = true

/-- Bounded aborts: once process `p` has received an abort signal (`C.aborted p = true`), in any
reachable configuration `C` and any continuation in which `p` takes infinitely many steps, `p`
terminates within finitely many steps. -/
def BoundedAborts (A : AbortableLEAlg n R S V) : Prop :=
  ∀ (C : Config n R S V), A.Reachable C → ∀ p, C.aborted p = true →
    ∀ (f : Nat → SchedAct n), (∀ m, ∃ k ≥ m, f k = .step p) →
    ∃ t, A.isHalted (A.execCfg C (schedPrefix f t)) p = true

/-- Combined correctness bundle for an abortable leader election algorithm `A`. -/
structure AbortableLECorrect (A : AbortableLEAlg n R S V) : Prop where
  -- Safety (`<= 1` winner, and all-lost requires all-aborted).
  safety : A.AbortableLESafety
  -- Participating deadlock-freedom on any fair subset execution.
  deadlockFree : A.DeadlockFreeParticipating
  -- Bounded abort termination after receiving `.abort p`.
  boundedAborts : A.BoundedAborts

/-- Additivity of `rmrAfter` over concatenated continuations. -/
theorem rmrAfter_append (owner : Fin R → Fin n) (E E₁ E₂ : List (ExecEvent n R V)) (p : Fin n) :
    rmrAfter owner E (E₁ ++ E₂) p = rmrAfter owner E E₁ p + rmrAfter owner (E ++ E₁) E₂ p := by
  unfold rmrAfter
  rw [runRMRState_append]
  set st₁ := runRMRState owner ⟨(runRMRState owner (initRMRState n R) E).cache, fun _ => 0⟩ E₁
  have hcache : st₁.cache = (runRMRState owner (initRMRState n R) (E ++ E₁)).cache := by
    simp only [st₁, runRMRState_append]
    ext q r
    have h1 := runRMRState_cache owner
      ⟨(runRMRState owner (initRMRState n R) E).cache, fun _ => 0⟩ E₁ q r
    have h2 := runRMRState_cache owner (runRMRState owner (initRMRState n R) E) E₁ q r
    exact h1.trans h2.symm
  have hEq : st₁ = ⟨st₁.cache, fun q => st₁.rmr q + 0⟩ := by
    cases st₁; simp
  conv_lhs => rw [hEq]
  rw [runRMRState_rmr_shift owner st₁.rmr (fun _ => 0) st₁.cache E₂ p, hcache]

/-- If a single event `ev` incurs `0` incremental RMRs after `E`, then `evIncursRMR` is `false`
with respect to `hasValidCache · · E`. -/
theorem rmrAfter_singleton_eq_zero {n R : Nat} {V : Type} (owner : Fin R → Fin n)
    (E : List (ExecEvent n R V)) (ev : ExecEvent n R V)
    (h0 : rmrAfter owner E [ev] ev.proc = 0) :
    evIncursRMR owner (fun r => hasValidCache ev.proc r E) ev = false := by
  unfold rmrAfter at h0
  rw [runRMRState, List.foldl_cons, List.foldl_nil] at h0
  change (stepRMRState owner ⟨(runRMRState owner (initRMRState n R) E).cache, fun _ => 0⟩ ev).rmr
    ev.proc = 0 at h0
  simp only [stepRMRState] at h0
  by_cases hinc : evIncursRMR owner
      ((runRMRState owner (initRMRState n R) E).cache ev.proc) ev = true
  · rw [hinc] at h0
    dsimp only at h0
    rw [Function.update_self] at h0
    omega
  · have heq : (runRMRState owner (initRMRState n R) E).cache ev.proc =
        fun r => hasValidCache ev.proc r E :=
      funext (runRMRState_cache_init owner E ev.proc)
    have hfalse := Bool.eq_false_iff.mpr hinc
    simpa [heq] using hfalse

/-- Round-robin `P`-fair schedule cycling through `p :: L`. -/
def roundRobinFair {n : Nat} (p : Fin n) (L : List (Fin n)) (k : Nat) : SchedAct n :=
  .step ((p :: L).get ⟨k % (L.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

/-- Cyclic round-robin execution over `p :: L` satisfies `SchedFair`. -/
theorem roundRobinFair_schedFair {n : Nat} (p : Fin n) (L : List (Fin n)) :
    SchedFair (insert p L.toFinset) (roundRobinFair p L) := by
  constructor
  · intro k
    unfold roundRobinFair schedProc
    have hm : (p :: L).get ⟨k % (L.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ ∈ p :: L :=
      List.get_mem _ _
    rcases List.mem_cons.1 hm with heq | hmem
    · rw [heq]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hmem)
  · intro q hq m
    have hmem : q ∈ p :: L := by
      rcases Finset.mem_insert.1 hq with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 hmem)
    obtain ⟨idx, hget⟩ := List.mem_iff_get.1 hmem
    set M := L.length + 1
    set rem := m % M
    set Q := M * (m / M)
    have hlt : idx.1 < M := idx.isLt
    have hrem : rem < M := Nat.mod_lt _ (Nat.succ_pos _)
    have hdiv : m = Q + rem := (Nat.div_add_mod m M).symm
    by_cases hge : rem ≤ idx.1
    · refine ⟨m + (idx.1 - rem), Nat.le_add_right _ _, ?_⟩
      have hkmod : (m + (idx.1 - rem)) % M = idx.1 := by
        have hsum : m + (idx.1 - rem) = Q + idx.1 := by omega
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      simp only [roundRobinFair]
      congr 1
      have hid : (⟨(m + (idx.1 - rem)) % M, Nat.mod_lt _ (Nat.succ_pos _)⟩ :
          Fin (p :: L).length) = idx := Fin.ext hkmod
      rw [hid, hget]
    · refine ⟨m + (M - rem + idx.1), Nat.le_add_right _ _, ?_⟩
      have hkmod : (m + (M - rem + idx.1)) % M = idx.1 := by
        have hsum : m + (M - rem + idx.1) = M * (m / M + 1) + idx.1 := by
          rw [Nat.mul_add, Nat.mul_one]
          conv_lhs => rw [hdiv]
          change Q + rem + (M - rem + idx.1) = Q + M + idx.1
          omega
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      simp only [roundRobinFair]
      congr 1
      have hid : (⟨(m + (M - rem + idx.1)) % M, Nat.mod_lt _ (Nat.succ_pos _)⟩ :
          Fin (p :: L).length) = idx := Fin.ext hkmod
      rw [hid, hget]

/-- Count of `p`-steps in `schedPrefix (roundRobinFair p L) t`. -/
theorem execCfg_roundRobinFair_halted_others (A : AbortableLEAlg n R S V) (C₀ : Config n R S V)
    (p : Fin n) (L : List (Fin n)) (hL : ∀ q ∈ L, A.isHalted C₀ q = true) (t : Nat) :
    ∃ k ≤ t, A.execCfg C₀ (schedPrefix (roundRobinFair p L) t) =
      A.execCfg C₀ (List.replicate k (.step p)) := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
      obtain ⟨k, hkt, hcfg⟩ := ih
      rw [schedPrefix_succ, execCfg_append, hcfg]
      by_cases hmod : t % (L.length + 1) = 0
      · refine ⟨k + 1, Nat.succ_le_succ hkt, ?_⟩
        have hf : roundRobinFair p L t = .step p := by
          simp [roundRobinFair, hmod]
        rw [hf, List.replicate_succ', execCfg_append]
      · refine ⟨k, Nat.le_succ_of_le hkt, ?_⟩
        have hlt : t % (L.length + 1) < L.length + 1 := Nat.mod_lt _ (Nat.succ_pos _)
        have hjpos : 0 < t % (L.length + 1) := Nat.pos_of_ne_zero hmod
        have hmem : (p :: L).get ⟨t % (L.length + 1), hlt⟩ ∈ L := by
          have hj_eq : (⟨t % (L.length + 1), hlt⟩ : Fin (p :: L).length) =
              ⟨(t % (L.length + 1) - 1) + 1, by simp only [List.length_cons]; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hj_eq]
          exact List.get_mem L ⟨t % (L.length + 1) - 1, by omega⟩
        have hqhalted : A.isHalted (A.execCfg C₀ (List.replicate k (.step p)))
            ((p :: L).get ⟨t % (L.length + 1), hlt⟩) = true := by
          have h0 := hL _ hmem
          exact (A.halted_preserved_exec C₀ _ h0 _).2.2.2.1
        have hstep_id : A.stepCfg (A.execCfg C₀ (List.replicate k (.step p)))
            (roundRobinFair p L t) = A.execCfg C₀ (List.replicate k (.step p)) := by
          simp only [roundRobinFair]
          simp only [isHalted] at hqhalted
          cases hact : A.action ((p :: L).get ⟨t % (L.length + 1), hlt⟩)
              ((A.execCfg C₀ (List.replicate k (.step p))).proc
                ((p :: L).get ⟨t % (L.length + 1), hlt⟩)) with
          | halted _ => simp only [stepCfg, hact]
          | read _ _ => rw [hact] at hqhalted; cases hqhalted
          | write _ _ _ => rw [hact] at hqhalted; cases hqhalted
        rw [execCfg_cons, hstep_id, execCfg_nil]

/-- If process `p` is NOT halted at the end of `σ` from `C`, no event emitted for `p` in
`A.execTrace C σ` has `haltedAfter = true`. -/
theorem not_haltedEvent_of_not_isHalted (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (σ : Schedule n) {p : Fin n} (hnot : A.isHalted (A.execCfg C σ) p = false) :
    ∀ ev ∈ A.execTrace C σ, ¬(ev.proc = p ∧ ev.haltedAfter = true) := by
  induction σ generalizing C with
  | nil => intro ev h; cases h
  | cons a σ ih =>
      simp only [execTrace]
      cases hs : A.stepEvent C a with
      | none => exact ih (A.stepCfg C a) hnot
      | some ev0 =>
          intro ev hev ⟨hp, hh⟩
          rcases List.mem_cons.1 hev with rfl | htail
          · have hstepH : A.isHalted (A.stepCfg C a) p = true := by
              cases a with
              | abort q =>
                  simp only [stepEvent] at hs
                  split_ifs at hs with cond
                  simp only [Option.some.injEq] at hs
                  rw [← hs] at hp hh
                  dsimp only at hp hh; subst hp
                  simp [stepCfg, cond, isHalted, hh]
              | step q =>
                  simp only [stepEvent] at hs
                  cases hact : A.action q (C.proc q) <;> simp [hact] at hs <;>
                    (rw [← hs] at hp hh; dsimp only at hp hh; subst hp;
                     simp [stepCfg, hact, isHalted, hh])
            have hfin := (A.halted_preserved_exec (A.stepCfg C a) p hstepH σ).2.2.2.1
            rw [← execCfg_cons] at hfin
            rw [hfin] at hnot; cases hnot
          · exact ih (A.stepCfg C a) hnot ev htail ⟨hp, hh⟩

/-- If `p` is non-halted at the end of `σ` from `A.initConfig` and `q` wrote `r ∈ R_p` in
`A.execTrace A.initConfig σ`, then `hasWriteToOwnedBeforeHalt A.owner p q (execTrace) = true`. -/
theorem hasWriteToOwnedBeforeHalt_of_not_halted (A : AbortableLEAlg n R S V) (σ : Schedule n)
    {p q : Fin n} (hnot : A.isHalted (A.execCfg A.initConfig σ) p = false)
    {ev : ExecEvent n R V} (hev : ev ∈ A.execTrace A.initConfig σ)
    {r : Fin R} {val : RegVal n V} (hop : ev.op = .write r val)
    (hpq : ev.proc = q) (hown : A.owner r = p) :
    hasWriteToOwnedBeforeHalt A.owner p q (A.execTrace A.initConfig σ) = true := by
  have hno := not_haltedEvent_of_not_isHalted A A.initConfig σ hnot
  suffices hs : ∀ E : List (ExecEvent n R V),
      (∀ e ∈ E, ¬(e.proc = p ∧ e.haltedAfter = true)) →
      ev ∈ E → hasWriteToOwnedBeforeHalt A.owner p q E = true from
    hs _ hno hev
  intro E hnoE hevE
  induction E with
  | nil => cases hevE
  | cons e E ih =>
      simp only [hasWriteToOwnedBeforeHalt]
      have hcond : (e.proc == p && e.haltedAfter) = false := by
        cases hpe : (e.proc == p)
        · simp
        · cases hhe : e.haltedAfter
          · simp
          · exfalso
            exact hnoE e List.mem_cons_self ⟨beq_iff_eq.1 hpe, hhe⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
      rcases List.mem_cons.1 hevE with rfl | htail
      · exact Or.inl (by simp [hop, hpq, hown])
      · exact Or.inr (ih (fun e' he' => hnoE e' (List.mem_cons_of_mem e he')) htail)

/-- If `hasValidCache p r E = true` at the end of `A.execTrace A.initConfig σ` and `C.mem r`
holds `(q, some tag)` with `q ≠ p`, then `p` already read `(q, some tag)` from `r` in `E`. -/
theorem execTrace_hasValidCache_read_lastWrite (A : AbortableLEAlg n R S V) :
    ∀ (σ : Schedule n) {p q : Fin n} (_hne : q ≠ p) {r : Fin R} {tag : Nat × V},
      hasValidCache p r (A.execTrace A.initConfig σ) = true →
      (A.execCfg A.initConfig σ).mem r = (q, some tag) →
      ∃ ev ∈ A.execTrace A.initConfig σ, ev.proc = p ∧ ev.op = .read r (q, some tag) := by
  intro σ
  induction σ using List.reverseRecOn with
  | nil => intro p q _ r tag hc _; cases hc
  | append_singleton σ a ih =>
      intro p q hne r tag hc hmem
      rw [execTrace_append] at hc ⊢
      rw [execCfg_append] at hmem
      set C := A.execCfg A.initConfig σ
      set E := A.execTrace A.initConfig σ
      cases hs : A.stepEvent C a with
      | none =>
          have htr : A.execTrace C [a] = [] := by simp [execTrace, hs]
          have hm : (A.stepCfg C a).mem r = C.mem r := by
            cases a with
            | abort x =>
                simp only [stepEvent] at hs; split_ifs at hs with cond
                simp [stepCfg, cond]
            | step x =>
                simp only [stepEvent] at hs
                cases hact : A.action x (C.proc x) <;> simp [hact] at hs
                simp [stepCfg, hact]
          rw [htr, List.append_nil] at hc ⊢
          simp only [execCfg] at hmem
          rw [hm] at hmem
          exact ih hne hc hmem
      | some ev0 =>
          have htr : A.execTrace C [a] = [ev0] := by simp [execTrace, hs]
          rw [htr] at hc ⊢
          rw [hasValidCache_append] at hc
          simp only [List.foldl_cons, List.foldl_nil] at hc
          cases a with
          | abort x =>
              simp only [stepEvent] at hs; split_ifs at hs with cond
              simp only [Option.some.injEq] at hs
              have hstep : stepCache p r (hasValidCache p r E) ev0 = hasValidCache p r E := by
                rw [← hs]; rfl
              have hm : (A.stepCfg C (.abort x)).mem r = C.mem r := by
                simp only [stepCfg, cond, ↓reduceIte]
              rw [hstep] at hc
              simp only [execCfg] at hmem
              rw [hm] at hmem
              obtain ⟨ev, hev, hp, hop⟩ := ih hne hc hmem
              exact ⟨ev, List.mem_append_left _ hev, hp, hop⟩
          | step x =>
              simp only [stepEvent] at hs
              cases hact : A.action x (C.proc x) with
              | halted _ => simp [hact] at hs
              | write r' pl next =>
                  simp only [hact, Option.some.injEq] at hs
                  have hm : (A.stepCfg C (.step x)).mem r =
                      if r = r' then (x, some (C.writeSeq x, pl)) else C.mem r := by
                    by_cases hr : r = r'
                    · subst hr; simp [stepCfg, hact, Function.update_self]
                    · simp [stepCfg, hact, hr]
                  by_cases hr : r = r'
                  · subst hr
                    simp only [↓reduceIte] at hm
                    simp only [execCfg] at hmem
                    rw [hm] at hmem
                    simp only [Prod.mk.injEq] at hmem
                    rcases hmem with ⟨rx, _⟩
                    subst rx
                    have hfc : stepCache p r (hasValidCache p r E) ev0 = false := by
                      rw [← hs]; simp [stepCache, beq_false_of_ne hne]
                    rw [hfc] at hc; cases hc
                  · simp only [hr, ↓reduceIte] at hm
                    simp only [execCfg] at hmem
                    rw [hm] at hmem
                    have hfc : stepCache p r (hasValidCache p r E) ev0 = hasValidCache p r E := by
                      rw [← hs]; simp [stepCache, beq_false_of_ne (Ne.symm hr)]
                    rw [hfc] at hc
                    obtain ⟨ev, hev, hp, hop⟩ := ih hne hc hmem
                    exact ⟨ev, List.mem_append_left _ hev, hp, hop⟩
              | read r' cont =>
                  simp only [hact, Option.some.injEq] at hs
                  have hm : (A.stepCfg C (.step x)).mem r = C.mem r := by
                    simp [stepCfg, hact]
                  simp only [execCfg] at hmem
                  rw [hm] at hmem
                  by_cases hx : x = p ∧ r' = r
                  · rcases hx with ⟨rfl, rfl⟩
                    refine ⟨ev0, List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
                    · rw [← hs]
                    · rw [← hs]; simp [hmem]
                  · have hfc : stepCache p r (hasValidCache p r E) ev0 = hasValidCache p r E := by
                      rw [← hs]
                      simp only [stepCache]
                      by_cases hxp : x = p <;> by_cases hrr : r' = r
                      · exact absurd ⟨hxp, hrr⟩ hx
                      · simp [hxp, beq_false_of_ne hrr]
                      · simp [beq_false_of_ne hxp, hrr]
                      · simp [beq_false_of_ne hxp, beq_false_of_ne hrr]
                    rw [hfc] at hc
                    obtain ⟨ev, hev, hp, hop⟩ := ih hne hc hmem
                    exact ⟨ev, List.mem_append_left _ hev, hp, hop⟩

/-- If `hasValidCache p r E = true`, then `p` either read `r` or wrote `r` in `E`. -/
theorem hasValidCache_implies_access {n R : Nat} {V : Type} (p : Fin n) (r : Fin R)
    (E : List (ExecEvent n R V)) (hc : hasValidCache p r E = true) :
    (∃ ev ∈ E, ev.proc = p ∧ ∃ v, ev.op = .read r v) ∨
      (∃ ev ∈ E, ev.proc = p ∧ ∃ v, ev.op = .write r v) := by
  induction E using List.reverseRecOn with
  | nil => cases hc
  | append_singleton E ev ih =>
      rw [hasValidCache_append] at hc
      simp only [List.foldl_cons, List.foldl_nil] at hc
      cases hop : ev.op with
      | abort =>
          simp only [stepCache, hop] at hc
          rcases ih hc with ⟨e, he, h⟩ | ⟨e, he, h⟩
          · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
          · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩
      | read r' v =>
          simp only [stepCache, hop] at hc
          by_cases hp : ev.proc = p <;> by_cases hr : r' = r
          · subst hp hr; exact Or.inl ⟨ev, List.mem_append_right _ List.mem_cons_self, rfl, v, hop⟩
          · simp only [hp, beq_self_eq_true, beq_false_of_ne hr] at hc
            rcases ih hc with ⟨e, he, h⟩ | ⟨e, he, h⟩
            · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
            · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩
          · simp only [beq_false_of_ne hp] at hc
            rcases ih hc with ⟨e, he, h⟩ | ⟨e, he, h⟩
            · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
            · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩
          · simp only [beq_false_of_ne hp, beq_false_of_ne hr] at hc
            rcases ih hc with ⟨e, he, h⟩ | ⟨e, he, h⟩
            · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
            · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩
      | write r' v =>
          simp only [stepCache, hop] at hc
          by_cases hr : r' = r
          · subst hr
            simp only [beq_self_eq_true] at hc
            exact Or.inr ⟨ev, List.mem_append_right _ List.mem_cons_self, beq_iff_eq.1 hc, v, hop⟩
          · simp only [beq_false_of_ne hr] at hc
            rcases ih hc with ⟨e, he, h⟩ | ⟨e, he, h⟩
            · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
            · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩

/-- Monotonicity invariant for `stepHiddenRemote` under `L₁ ⊆ L₂`: larger `L` stays at least
as hidden. -/
def HiddenRel (st₁ st₂ : HiddenRemoteState) : Prop :=
  (st₂ = .overwritten → st₁ = .overwritten) ∧
    (st₂ = .ownAccess → st₁ = .ownAccess ∨ st₁ = .overwritten)

/-- Monotonicity of hidden-remote state transition under enlarging lost-set parameter `L₁ ⊆ L₂`. -/
theorem hiddenRemote_L_mono {n R : Nat} {V : Type} {L₁ L₂ : Finset (Fin n)} (hsub : L₁ ⊆ L₂)
    (p : Fin n) (r : Fin R) (E : List (ExecEvent n R V)) (st₁ st₂ : HiddenRemoteState)
    (hrel : HiddenRel st₁ st₂) :
    HiddenRel (E.foldl (stepHiddenRemote L₁ p r) st₁)
      (E.foldl (stepHiddenRemote L₂ p r) st₂) := by
  induction E generalizing st₁ st₂ with
  | nil => exact hrel
  | cons ev E ih =>
      apply ih
      simp only [stepHiddenRemote]
      cases hop : ev.op with
      | abort => exact hrel
      | read r' _ =>
          by_cases hp : ev.proc = p <;> by_cases hr : r' = r <;>
            simp [hp, hr, HiddenRel]
          · exact hrel
          · exact hrel
          · exact hrel
      | write r' _ =>
          by_cases hr : r' = r
          · simp only [hr, beq_self_eq_true]
            by_cases hp : ev.proc = p
            · simp [hp, HiddenRel]
            · simp only [beq_false_of_ne hp]
              by_cases hl1 : ev.proc ∈ L₁
              · simp [hl1, hsub hl1, HiddenRel]
              · by_cases hl2 : ev.proc ∈ L₂
                · simp [hl2, HiddenRel]
                · simp only [hl1, ↓reduceIte, hl2]
                  constructor
                  · intro h2
                    cases st₂ <;> simp at h2
                    · rcases hrel.2 rfl with h1 | h1 <;> simp [h1]
                    · simp [hrel.1 rfl]
                  · intro h2
                    cases st₂ <;> simp at h2
          · simp [beq_false_of_ne hr, hrel]

/-- If `E.foldl (stepHiddenRemote L p v) .clean = .ownAccess`, then `p` accessed `v` in `E`. -/
theorem hiddenRemote_ownAccess_implies_access {n R : Nat} {V : Type}
    (L : Finset (Fin n)) (p : Fin n) (v : Fin R) (E : List (ExecEvent n R V))
    (hown : E.foldl (stepHiddenRemote L p v) .clean = .ownAccess) :
    (∃ ev ∈ E, ev.proc = p ∧ ∃ val, ev.op = .read v val) ∨
      (∃ ev ∈ E, ev.proc = p ∧ ∃ val, ev.op = .write v val) := by
  induction E using List.reverseRecOn with
  | nil => cases hown
  | append_singleton E ev ih =>
      rw [List.foldl_append] at hown
      simp only [List.foldl_cons, List.foldl_nil, stepHiddenRemote] at hown
      cases hop : ev.op with
      | abort =>
          rw [hop] at hown
          rcases ih hown with ⟨e, he, h⟩ | ⟨e, he, h⟩
          · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
          · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩
      | read r' val =>
          rw [hop] at hown
          by_cases hp : ev.proc = p <;> by_cases hr : r' = v
          · subst hp hr; exact Or.inl ⟨ev, List.mem_append_right _ List.mem_cons_self, rfl, val, hop⟩
          · simp only [hp, beq_self_eq_true, beq_false_of_ne hr] at hown
            rcases ih hown with ⟨e, he, h⟩ | ⟨e, he, h⟩
            · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
            · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩
          · simp only [beq_false_of_ne hp] at hown
            rcases ih hown with ⟨e, he, h⟩ | ⟨e, he, h⟩
            · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
            · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩
          · simp only [beq_false_of_ne hp, beq_false_of_ne hr] at hown
            rcases ih hown with ⟨e, he, h⟩ | ⟨e, he, h⟩
            · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
            · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩
      | write r' val =>
          rw [hop] at hown
          by_cases hr : r' = v
          · simp only [hr, beq_self_eq_true] at hown
            by_cases hp : ev.proc = p
            · subst hp hr; exact Or.inr ⟨ev, List.mem_append_right _ List.mem_cons_self, rfl, val, hop⟩
            · simp only [beq_false_of_ne hp] at hown
              by_cases hl : ev.proc ∈ L
              · simp [hl] at hown
              · simp only [hl, ↓reduceIte] at hown
                cases hst : E.foldl (stepHiddenRemote L p v) .clean <;>
                  rw [hst] at hown <;> cases hown
          · simp only [beq_false_of_ne hr] at hown
            rcases ih hown with ⟨e, he, h⟩ | ⟨e, he, h⟩
            · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
            · exact Or.inr ⟨e, List.mem_append_left _ he, h⟩

/-- Helper: `hasWriteToOwnedBeforeHalt` on `E ++ [ev]` changes from `false` to `true` only if
`ev` is a write by `q` to a register owned by `p` and `p` has not yet halted in `E`. -/
theorem hasWriteToOwnedBeforeHalt_append_singleton {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) (p q : Fin n) (E : List (ExecEvent n R V)) (ev : ExecEvent n R V)
    (h0 : hasWriteToOwnedBeforeHalt owner p q E = false)
    (h1 : hasWriteToOwnedBeforeHalt owner p q (E ++ [ev]) = true) :
    ∃ r val, ev.op = .write r val ∧ ev.proc = q ∧ owner r = p := by
  induction E with
  | nil =>
      simp only [List.nil_append, hasWriteToOwnedBeforeHalt] at h1
      by_cases hc : (ev.proc == p && ev.haltedAfter) = true
      · simp [hc] at h1
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at h1
        cases hop : ev.op with
        | abort => rw [hop] at h1; cases h1
        | read _ _ => rw [hop] at h1; cases h1
        | write r val =>
            rw [hop] at h1
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            exact ⟨r, val, rfl, h1.1, h1.2⟩
  | cons e E ih =>
      rw [List.cons_append] at h1
      simp only [hasWriteToOwnedBeforeHalt] at h0 h1
      by_cases hc : (e.proc == p && e.haltedAfter) = true
      · simp [hc] at h1
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, Bool.or_eq_true] at h0 h1
        rcases h1 with h1l | h1r
        · rw [h1l] at h0; cases h0.1
        · exact ih h0.2 h1r

/-- Helper: `inK1 p q` is monotone under right-append. -/
theorem inK1_mono_append {n R : Nat} {V : Type} (p q : Fin n)
    {E₁ E₂ : List (ExecEvent n R V)} (h : inK1 p q E₁ = true) :
    inK1 p q (E₁ ++ E₂) = true := by
  simp only [inK1, Bool.and_eq_true, List.any_append, Bool.or_eq_true] at h ⊢
  exact ⟨h.1, Or.inl h.2⟩

/-- **`Claim 14` (Zero-RMR Step Preserves Safeness):** Starting from a safe schedule `σ` where `x`
has already taken a shared-memory step, if `Exec(C, x)` incurs `0` RMRs, then `σ ++ [.step x]` is
also safe. -/
theorem claim14_zeroRMR_safe (A : AbortableLEAlg n R S V) {σ : Schedule n}
    (hsafe : A.SafeSched σ) {x : Fin n}
    (htook : tookSharedStep x (A.execTrace A.initConfig σ) = true)
    (hrmr : rmrAfter A.owner (A.execTrace A.initConfig σ)
      (A.execTrace (A.execCfg A.initConfig σ) [.step x]) x = 0) :
    A.SafeSched (σ ++ [.step x]) := by
  set C := A.execCfg A.initConfig σ
  set E := A.execTrace A.initConfig σ
  set C' := A.execCfg A.initConfig (σ ++ [.step x])
  set E' := A.execTrace A.initConfig (σ ++ [.step x])
  cases hsev : A.stepEvent C (.step x) with
  | none =>
      have htr : A.execTrace C [.step x] = [] := by simp [execTrace, hsev]
      have hcfg : A.stepCfg C (.step x) = C := by
        simp only [stepEvent] at hsev
        cases hact : A.action x (C.proc x) <;> simp [hact] at hsev
        simp [stepCfg, hact]
      have hE' : E' = E := by
        simp only [E', execTrace_append, E]
        rw [show A.execTrace (A.execCfg A.initConfig σ) [.step x] = [] from htr, List.append_nil]
      have hC' : C' = C := by
        simp only [C', execCfg_append, C]
        exact hcfg
      change (∀ p q, inK A.owner p q E' = true → q ∈ A.lostSet C') ∧
        (∀ p, isHidden A.owner (A.lostSet C') p E' = false →
          p ∈ A.lostSet C' ∨ tookSharedStep p E' = false)
      rw [hE', hC']
      exact hsafe
  | some ev =>
      have hev_proc : ev.proc = x := stepEvent_proc hsev
      have htr : A.execTrace C [.step x] = [ev] := by simp [execTrace, hsev]
      have hE' : E' = E ++ [ev] := by
        simp only [E', execTrace_append, E]
        rw [show A.execTrace (A.execCfg A.initConfig σ) [.step x] = [ev] from htr]
      have hinc : evIncursRMR A.owner (fun r => hasValidCache x r E) ev = false := by
        rw [← hev_proc]
        apply rmrAfter_singleton_eq_zero A.owner E ev
        simpa [htr, hev_proc] using hrmr
      have hnot_halted_x : A.isHalted C x = false := by
        simp only [stepEvent] at hsev
        cases hact : A.action x (C.proc x) <;> simp [hact] at hsev
        · simp [isHalted, RegAction.isHalted, hact]
        · simp [isHalted, RegAction.isHalted, hact]
      have hx_not_lost : x ∉ A.lostSet C := by
        simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
        simp only [isHalted] at hnot_halted_x
        cases hact : A.action x (C.proc x) <;>
          simp [hact, outcome, RegAction.isHalted, RegAction.decision?] at hnot_halted_x ⊢
      have hLsub : A.lostSet C ⊆ A.lostSet C' := by
        rw [show C' = A.execCfg C [.step x] from execCfg_append A A.initConfig σ [.step x]]
        exact A.lostSet_subset_exec C [.step x]
      change (∀ p q, inK A.owner p q E' = true → q ∈ A.lostSet C') ∧
        (∀ p, isHidden A.owner (A.lostSet C') p E' = false →
          p ∈ A.lostSet C' ∨ tookSharedStep p E' = false)
      constructor
      · intro p q hk'
        by_contra hqL'
        have hqL : q ∉ A.lostSet C := fun h => hqL' (hLsub h)
        have hnk : inK A.owner p q E = false := by
          cases hk : inK A.owner p q E with
          | false => rfl
          | true => exact absurd (hsafe.1 p q hk) hqL
        have hdiff : inK A.owner p q (E ++ A.execTrace C [.step x]) ≠ inK A.owner p q E := by
          rw [htr, ← hE', hk', hnk]; decide
        have hxpq := (claim8_K_change_shared_step A C E (.step x) p q hdiff).1
        simp only [schedProc] at hxpq
        have hpq : p ≠ q := by
          simp only [inK, Bool.or_eq_true, inK1, inK2, inK3, Bool.and_eq_true, bne_iff_ne] at hk'
          rcases hk' with (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩ <;> exact h
        simp only [inK, Bool.or_eq_true, Bool.or_eq_false_iff] at hk' hnk
        rcases hk' with (hk1 | hk2) | hk3
        · rw [hE'] at hk1
          simp only [inK1, Bool.and_eq_true, bne_iff_ne, List.any_append, List.any_cons,
            List.any_nil, Bool.or_false, Bool.or_eq_true] at hk1
          have hnk1 : inK1 p q E = false := hnk.1.1
          have hne_bool : (p != q) = true := bne_iff_ne.2 hpq
          simp only [inK1, hne_bool, Bool.true_and] at hnk1
          rcases hk1.2 with hE1 | hev1
          · exact absurd hE1 (by simp [hnk1])
          · simp only [beq_iff_eq] at hev1
            have hxp : x = p := hev_proc.symm.trans hev1.1
            subst hxp
            cases hop : ev.op with
            | abort => rw [hop] at hev1; cases hev1.2
            | write _ _ => rw [hop] at hev1; cases hev1.2
            | read r val =>
                rw [hop] at hev1
                simp only [Bool.and_eq_true, beq_iff_eq] at hev1
                have hval : val = C.mem r := by
                  simp only [stepEvent] at hsev
                  cases hact : A.action x (C.proc x) with
                  | halted _ => simp [hact] at hsev
                  | write _ _ _ =>
                      simp only [hact, Option.some.injEq] at hsev
                      rw [← hsev] at hop; cases hop
                  | read r0 cont0 =>
                      simp only [hact, Option.some.injEq] at hsev
                      rw [← hsev] at hop; cases hop; rfl
                have hmem_eq : C.mem r = (q, val.2) := by
                  rw [← hval]; ext <;> simp [hev1.2.1]
                cases hopt : val.2 with
                | none => rw [hopt] at hev1; cases hev1.2.2
                | some tag =>
                    rw [hopt] at hmem_eq
                    simp only [evIncursRMR, hop, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
                      Bool.not_eq_false', hev_proc] at hinc
                    rcases hinc with hown | hcache
                    · have hlw : lastWriteVal A.owner r E = (q, some tag) := by
                        rw [lastWriteVal_execTrace]; exact hmem_eq
                      obtain ⟨E₁, E₂, w, hA, hE_eq, _⟩ := lastWriteVal_some_spec A.owner r E hlw
                      have hw_in : ⟨w, .write r (q, some tag), hA⟩ ∈ E := by rw [hE_eq]; simp
                      have hweq : w = q :=
                        execTrace_write_proc_eq A A.initConfig σ _ hw_in r _ rfl
                      rw [hweq] at hw_in
                      have hhw : hasWriteToOwnedBeforeHalt A.owner x q E = true :=
                        hasWriteToOwnedBeforeHalt_of_not_halted A σ hnot_halted_x hw_in rfl rfl hown
                      have hk3_E : inK3 A.owner x q E = true := by
                        simp [inK3, hpq, htook, hhw]
                      rw [hk3_E] at hnk; cases hnk.2
                    · obtain ⟨evr, hevr, hpr, hopr⟩ :=
                        execTrace_hasValidCache_read_lastWrite A σ hpq.symm hcache hmem_eq
                      have hany : E.any (fun e => e.proc == x &&
                          match e.op with | .read _ v => v.1 == q && v.2.isSome | _ => false) =
                          true := by
                        rw [List.any_eq_true]
                        exact ⟨evr, hevr, by simp [hpr, hopr]⟩
                      rw [hany] at hnk1; cases hnk1
        · rw [hE'] at hk2
          have hnk2 : inK2 A.owner p q E = false := hnk.1.2
          have htook_q : tookSharedStep q E = true := by
            simp only [inK2, Bool.and_eq_true, tookSharedStep, List.any_append, List.any_cons,
              List.any_nil, Bool.or_false, Bool.or_eq_true] at hk2
            rcases hk2.1.2 with hqE | hqev
            · exact hqE
            · have hxq : x = q := by
                rw [← hev_proc]
                simp only [beq_iff_eq] at hqev
                exact hqev.1
              subst hxq; exact htook
          simp only [inK2, Bool.and_eq_true, List.any_append, List.any_cons,
            List.any_nil, Bool.or_false, Bool.or_eq_true] at hk2
          have hev2 : (ev.proc == p &&
              match ev.op with | .read r _ => A.owner r == q | _ => false) = true := by
            rcases hk2.2 with hE2 | h2
            · have hbad : inK2 A.owner p q E = true := by simp [inK2, hpq, htook_q, hE2]
              rw [hbad] at hnk2; cases hnk2
            · simpa using h2
          simp only [Bool.and_eq_true, beq_iff_eq] at hev2
          rcases hev2 with ⟨h_evp, h_evr⟩
          have hxp : x = p := hev_proc.symm.trans h_evp
          subst hxp
          cases hop : ev.op with
          | abort => rw [hop] at h_evr; cases h_evr
          | write _ _ => rw [hop] at h_evr; cases h_evr
          | read r val =>
              rw [hop] at h_evr
              have hownq : A.owner r = q := beq_iff_eq.1 h_evr
              have hown_ne : A.owner r ≠ x := by rw [hownq]; exact hpq.symm
              have hown_b : (A.owner r != x) = true := bne_iff_ne.2 hown_ne
              simp only [evIncursRMR, hop, hev_proc, hown_b, Bool.true_and,
                Bool.not_eq_false'] at hinc
              rcases hasValidCache_implies_access x r E hinc with
                ⟨evr, hevr, hpx, _, hopr⟩ | ⟨evw, hevw, hpx, _, hopw⟩
              · have hbad : inK2 A.owner x q E = true := by
                  simp only [inK2, Bool.and_eq_true, bne_iff_ne, htook_q]
                  refine ⟨⟨hpq, trivial⟩, ?_⟩
                  rw [List.any_eq_true]
                  exact ⟨evr, hevr, by simp [hpx, hopr, hownq]⟩
                rw [hbad] at hnk2; cases hnk2
              · have hnotHidAt : isHiddenAt A.owner (A.lostSet C) q E r = false := by
                  simp only [isHiddenAt, hownq, beq_self_eq_true, ↓reduceIte,
                    List.all_eq_false]
                  refine ⟨evw, hevw, ?_⟩
                  simp [hopw, hpx, hpq, hx_not_lost]
                have hnotHid : isHidden A.owner (A.lostSet C) q E = false := by
                  simp only [isHidden, List.all_eq_false]
                  exact ⟨r, List.mem_finRange r, by simp [hnotHidAt]⟩
                rcases hsafe.2 q hnotHid with hqL_bad | hqnt
                · exact absurd hqL_bad hqL
                · rw [htook_q] at hqnt; cases hqnt
        · rw [hE'] at hk3
          have hnk3 : inK3 A.owner p q E = false := hnk.2
          simp only [inK3, Bool.and_eq_true, bne_iff_ne] at hk3
          have htook_p : tookSharedStep p E = true := by
            rcases hxpq with rfl | rfl
            · exact htook
            · have hpne : ev.proc ≠ p := by rw [hev_proc]; exact hpq.symm
              simpa [tookSharedStep, List.any_append, beq_false_of_ne hpne] using hk3.1.2
          have hhw0 : hasWriteToOwnedBeforeHalt A.owner p q E = false := by
            cases hhw : hasWriteToOwnedBeforeHalt A.owner p q E with
            | false => rfl
            | true =>
                exfalso
                have hbad : inK3 A.owner p q E = true := by simp [inK3, hpq, htook_p, hhw]
                rw [hbad] at hnk3; cases hnk3
          obtain ⟨r, val, hop, hpq_ev, hown⟩ :=
            hasWriteToOwnedBeforeHalt_append_singleton A.owner p q E ev hhw0 hk3.2
          have hne : A.owner r ≠ ev.proc := by rw [hown, hpq_ev]; exact hpq
          have hne_b : (A.owner r != ev.proc) = true := bne_iff_ne.2 hne
          simp [evIncursRMR, hop, hne_b] at hinc
      · intro p hh'
        by_cases hpL' : p ∈ A.lostSet C'
        · exact Or.inl hpL'
        refine Or.inr ?_
        have hpL : p ∉ A.lostSet C := fun h => hpL' (hLsub h)
        by_contra htook_p'
        have htook_p_true : tookSharedStep p E' = true := Bool.eq_true_of_not_eq_false htook_p'
        have htook_p : tookSharedStep p E = true := by
          by_cases hxp : x = p
          · subst hxp; exact htook
          · have hne : ev.proc ≠ p := by rw [hev_proc]; exact hxp
            rw [hE'] at htook_p_true
            simpa [tookSharedStep, List.any_append, beq_false_of_ne hne] using htook_p_true
        have hhid_E : isHidden A.owner (A.lostSet C) p E = true := by
          cases hhE : isHidden A.owner (A.lostSet C) p E with
          | true => rfl
          | false =>
              rcases hsafe.2 p hhE with hp_bad | hnt
              · exact absurd hp_bad hpL
              · rw [htook_p] at hnt; cases hnt
        simp only [isHidden, List.all_eq_false] at hh'
        obtain ⟨v, _, hv'⟩ := hh'
        simp only [isHidden, List.all_eq_true] at hhid_E
        have hv := hhid_E v (List.mem_finRange v)
        by_cases hown : A.owner v = p
        · simp only [isHiddenAt, hown, beq_self_eq_true, ↓reduceIte, hE', List.all_append,
            List.all_cons, List.all_nil, Bool.and_true] at hv hv'
          rw [List.all_eq_true] at hv
          by_cases hE_all : (E.all fun e => match e.op with
              | .write r' _ => !(r' == v && e.proc != p && !decide (e.proc ∈ A.lostSet C'))
              | _ => true) = true
          · have hev_bad : (match ev.op with
                | .write r' _ => !(r' == v && ev.proc != p && !decide (ev.proc ∈ A.lostSet C'))
                | _ => true) ≠ true := fun h =>
              hv' (by rw [Bool.and_eq_true]; exact ⟨hE_all, h⟩)
            cases hop : ev.op with
            | abort => simp [hop] at hev_bad
            | read _ _ => simp [hop] at hev_bad
            | write r' _ =>
                simp only [hop, Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true,
                  beq_iff_eq, bne_iff_ne] at hev_bad
                rcases hev_bad with ⟨⟨hrv, hnep⟩, _⟩
                subst hrv
                have hne : A.owner r' ≠ ev.proc := by rw [hown]; exact hnep.symm
                simp only [evIncursRMR, hop, bne_eq_false_iff_eq, hev_proc] at hinc
                exact absurd (hinc.trans hev_proc.symm) hne
          · simp only [List.all_eq_true, not_forall] at hE_all
            obtain ⟨e, he, he_bad⟩ := hE_all
            refine absurd (hv e he) ?_
            cases hop : e.op with
            | abort => simp [hop] at he_bad
            | read _ _ => simp [hop] at he_bad
            | write r' _ =>
                simp only [hop, Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true,
                  beq_iff_eq, bne_iff_ne] at he_bad ⊢
                have hnotin : e.proc ∉ A.lostSet C' := by simpa using he_bad.2
                refine ⟨⟨he_bad.1.1, he_bad.1.2⟩, ?_⟩
                cases hdec : decide (e.proc ∈ A.lostSet C)
                · rfl
                · exact absurd (hLsub (of_decide_eq_true hdec)) hnotin
        · simp only [isHiddenAt, beq_false_of_ne hown, Bool.false_eq_true, ↓reduceIte,
            hiddenRemoteAux, bne_iff_ne, ne_eq, not_not, hE', List.foldl_append,
            List.foldl_cons, List.foldl_nil] at hv hv'
          have hrel := hiddenRemote_L_mono hLsub p v E .clean .clean
            ⟨(fun h => by cases h), (fun h => by cases h)⟩
          have hnot_ov : E.foldl (stepHiddenRemote (A.lostSet C') p v) .clean ≠ .overwritten :=
            fun h => hv (hrel.1 h)
          cases hop : ev.op with
          | abort => simp [stepHiddenRemote, hop] at hv'; exact hnot_ov hv'
          | read r' _ =>
              simp only [stepHiddenRemote, hop] at hv'
              by_cases h1 : ev.proc = p <;> by_cases h2 : r' = v <;>
                simp [h1, h2] at hv'
              · exact hnot_ov hv'
              · exact hnot_ov hv'
              · exact hnot_ov hv'
          | write r' _ =>
              simp only [stepHiddenRemote, hop] at hv'
              by_cases hr : r' = v
              · simp only [hr, beq_self_eq_true] at hv'
                by_cases hp : ev.proc = p
                · simp [hp] at hv'
                · simp only [beq_false_of_ne hp] at hv'
                  by_cases hxL' : ev.proc ∈ A.lostSet C'
                  · simp [hxL'] at hv'
                  · simp only [hxL', ↓reduceIte] at hv'
                    have hpre_own : E.foldl (stepHiddenRemote (A.lostSet C') p v) .clean =
                        .ownAccess := by
                      cases hst : E.foldl (stepHiddenRemote (A.lostSet C') p v) .clean with
                      | clean => rw [hst] at hv'; cases hv'
                      | overwritten => exact absurd hst hnot_ov
                      | ownAccess => rfl
                    have hown_E : E.foldl (stepHiddenRemote (A.lostSet C) p v) .clean =
                        .ownAccess := by
                      rcases hrel.2 hpre_own with h | h
                      · exact h
                      · exact absurd h hv
                    have hown_x : A.owner v = x := by
                      simp only [evIncursRMR, hop, hr, bne_eq_false_iff_eq, hev_proc] at hinc
                      exact hinc
                    have hxp : x ≠ p := by rw [← hev_proc]; exact hp
                    have hx_not_lost' : x ∉ A.lostSet C' := by rw [← hev_proc]; exact hxL'
                    rcases hiddenRemote_ownAccess_implies_access (A.lostSet C) p v E hown_E with
                      ⟨evr, hevr, hpr, _, hopr⟩ | ⟨evw, hevw, hpr, _, hopw⟩
                    · have hk2 : inK2 A.owner p x E = true := by
                        simp only [inK2, Bool.and_eq_true, bne_iff_ne, htook]
                        refine ⟨⟨hxp.symm, trivial⟩, ?_⟩
                        rw [List.any_eq_true]
                        exact ⟨evr, hevr, by simp [hpr, hopr, hown_x]⟩
                      exact hx_not_lost' (hLsub (hsafe.1 p x (by
                        change inK A.owner p x E = true; simp [inK, hk2])))
                    · have hk3 : inK3 A.owner x p E = true := by
                        have hhw : hasWriteToOwnedBeforeHalt A.owner x p E = true :=
                          hasWriteToOwnedBeforeHalt_of_not_halted A σ hnot_halted_x hevw hopw hpr
                            hown_x
                        simp [inK3, hxp, htook, hhw]
                      exact hpL' (hLsub (hsafe.1 x p (by
                        change inK A.owner x p E = true; simp [inK, hk3])))
              · simp [beq_false_of_ne hr] at hv'
                exact hnot_ov hv'

/-- Shared helper: any process in `lostSet C` remains halted under safe projection `projSched P σ`. -/
theorem isHalted_projSched_of_lost (A : AbortableLEAlg n R S V) {P : Finset (Fin n)}
    {σ : Schedule n} (hsafe : A.SafeSched σ) (hl : A.lostSet (A.execCfg A.initConfig σ) ⊆ P)
    {q : Fin n} (hqL : q ∈ A.lostSet (A.execCfg A.initConfig σ)) :
    A.isHalted (A.execCfg A.initConfig (projSched P σ)) q = true := by
  have hcor := (cor11_proj_safe A hsafe hl).2.1 q (hl hqL)
  simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, outcome] at hqL
  simp only [isHalted, hcor.1]
  cases hact : A.action q ((A.execCfg A.initConfig σ).proc q) with
  | halted _ => rfl
  | read _ _ => rw [hact] at hqL; cases hqL
  | write _ _ _ => rw [hact] at hqL; cases hqL

/-- Shared helper: projecting `σ ++ replicate k (.step p)` onto `insert p S` commutes nicely. -/
theorem projSched_append_replicate_insert {n : Nat} (p : Fin n) (S : Finset (Fin n))
    (σ : Schedule n) (k : Nat) :
    projSched (insert p S) (σ ++ List.replicate k (.step p)) =
      projSched (insert p S) σ ++ List.replicate k (.step p) := by
  simp only [projSched, List.filter_append]
  congr 1
  rw [List.filter_eq_self]
  intro a ha
  have ha_eq : a = .step p := (List.mem_replicate.1 ha).2
  subst ha_eq
  simp [schedProc]

/-- If a process starts non-halted at `A.initConfig`, halts in `σ`, and never receives `.abort p`,
it must have taken at least one shared-memory step in `A.execTrace A.initConfig σ`. -/
theorem tookSharedStep_of_halted_unaborted (A : AbortableLEAlg n R S V) (σ : Schedule n)
    {p : Fin n} (h0 : A.isHalted A.initConfig p = false)
    (hH : A.isHalted (A.execCfg A.initConfig σ) p = true) (hno : SchedAct.abort p ∉ σ) :
    tookSharedStep p (A.execTrace A.initConfig σ) = true := by
  suffices hs : ∀ (C : Config n R S V) (τ : Schedule n),
      C.aborted p = false → A.isHalted C p = false →
      A.isHalted (A.execCfg C τ) p = true → SchedAct.abort p ∉ τ →
      tookSharedStep p (A.execTrace C τ) = true from
    hs A.initConfig σ rfl h0 hH hno
  intro C τ hAb hNH hfin hnoT
  induction τ generalizing C with
  | nil => rw [execCfg_nil, hNH] at hfin; cases hfin
  | cons a τ ih =>
      have ha : a ≠ .abort p := fun h => hnoT (by subst h; exact List.mem_cons_self)
      have hτ : SchedAct.abort p ∉ τ := fun h => hnoT (List.mem_cons_of_mem a h)
      simp only [execTrace]
      by_cases hnow : A.isHalted (A.stepCfg C a) p = true
      · have hact_step : ∃ ev, A.stepEvent C a = some ev ∧ ev.proc = p ∧ ev.op.isSharedMem = true := by
          cases a with
          | abort q =>
              have hne : q ≠ p := fun h => ha (by subst h; rfl)
              have hN := (A.stepCfg_other_proc C hne (.abort q) rfl).1
              simp only [isHalted] at hnow hNH
              rw [hN] at hnow
              rw [hnow] at hNH; cases hNH
          | step q =>
              by_cases hqp : q = p
              · subst hqp
                cases hact : A.action q (C.proc q) with
                | halted _ => simp [isHalted, RegAction.isHalted, hact] at hNH
                | read r0 cont0 =>
                    exact ⟨⟨q, .read r0 (C.mem r0), (A.action q (cont0 (C.mem r0))).isHalted⟩,
                      by simp [stepEvent, hact], rfl, rfl⟩
                | write r0 pl0 next0 =>
                    exact ⟨⟨q, .write r0 (q, some (C.writeSeq q, pl0)),
                        (A.action q next0).isHalted⟩,
                      by simp [stepEvent, hact], rfl, rfl⟩
              · have hN := (A.stepCfg_other_proc C hqp (.step q) rfl).1
                simp only [isHalted] at hnow hNH
                rw [hN] at hnow
                rw [hnow] at hNH; cases hNH
        obtain ⟨ev, hsev, hp, hsm⟩ := hact_step
        rw [hsev]
        simp [tookSharedStep, List.any_cons, hp, hsm]
      · have hNH' : A.isHalted (A.stepCfg C a) p = false := Bool.eq_false_iff.mpr hnow
        have hAb' : (A.stepCfg C a).aborted p = false := by
          cases a with
          | abort q =>
              have hne : q ≠ p := fun h => ha (by subst h; rfl)
              exact (A.stepCfg_other_proc C hne (.abort q) rfl).2.1.trans hAb
          | step q =>
              cases hact : A.action q (C.proc q) <;> simp [stepCfg, hact, hAb]
        have iht := ih (A.stepCfg C a) hAb' hNH' hfin hτ
        cases hsev : A.stepEvent C a with
        | none => exact iht
        | some ev => simp only [tookSharedStep, List.any_cons, Bool.or_eq_true]; exact Or.inr iht

end AbortableLEAlg

/-! ## Section 4: Bridges to `EGWZ19SignalDetectionCore` and `IRT22AnonElectionModelCore` -/

/-- Translate an `ExecOp` into the atomic `IRT22AnonElectionModelCore.RWOp` algebra (`none` for
local `.abort` notifications). -/
def execOpToRWOp {R n : Nat} {V : Type} :
    AbortableLEAlg.ExecOp R n V → Option (IRT22AnonElectionModelCore.RWOp (RegVal n V))
  | .read _ _ => some .read
  | .write _ v => some (.write v)
  | .abort => none

/-- An event operation translates to an `RWOp` if and only if it is a shared-memory step. -/
theorem execOpToRWOp_isSome_iff {R n : Nat} {V : Type} (op : AbortableLEAlg.ExecOp R n V) :
    (execOpToRWOp op).isSome = op.isSharedMem := by
  cases op <;> rfl

/-- Embed the `(n + 1)` processes of `PNP.EGWZ19SignalDetectionCore` (signaller plus `n` readers)
into `Fin (n + 1)`. -/
def egwzProcToFin {n : Nat} : EGWZ19SignalDetectionCore.Proc n → Fin (n + 1)
  | .sig => ⟨n, Nat.lt_succ_self n⟩
  | .reader i => i.castSucc

/-- `egwzProcToFin` is injective. -/
theorem egwzProcToFin_injective {n : Nat} : Function.Injective (@egwzProcToFin n) := by
  intro p q h
  cases p <;> cases q <;> simp [egwzProcToFin, Fin.ext_iff] at h
  · rfl
  · rename_i i; have := i.isLt; omega
  · rename_i i; have := i.isLt; omega
  · rename_i i j; exact congrArg EGWZ19SignalDetectionCore.Proc.reader (Fin.ext h)

/-- Map an `EGWZ19SignalDetectionCore.Schedule n` into an abort-free `Schedule (n + 1)`. -/
def schedFromEGWZ {n : Nat} (α : EGWZ19SignalDetectionCore.Schedule n) : Schedule (n + 1) :=
  α.map (fun p => .step (egwzProcToFin p))

/-- Every symbol in `schedFromEGWZ α` is a `.step` transition (no `.abort` signals). -/
theorem abort_not_mem_schedFromEGWZ {n : Nat} (α : EGWZ19SignalDetectionCore.Schedule n)
    (q : Fin (n + 1)) : SchedAct.abort q ∉ schedFromEGWZ α := by
  intro h
  simp only [schedFromEGWZ, List.mem_map] at h
  obtain ⟨_, _, heq⟩ := h
  cases heq

/-- A `ReaderOnly` schedule in `EGWZ19SignalDetectionCore` is invariant under projection onto
the `n` reader processes (`Finset.univ.erase (egwzProcToFin .sig)`). -/
theorem projSched_schedFromEGWZ_readerOnly {n : Nat}
    {α : EGWZ19SignalDetectionCore.Schedule n}
    (hro : EGWZ19SignalDetectionCore.ReaderOnly α) :
    projSched (Finset.univ.erase (egwzProcToFin .sig)) (schedFromEGWZ α) = schedFromEGWZ α := by
  unfold projSched schedFromEGWZ
  rw [List.filter_eq_self]
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  have hne : p ≠ EGWZ19SignalDetectionCore.Proc.sig := hro p hp
  simp only [decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true, schedProc]
  exact fun heq => hne (egwzProcToFin_injective heq)

/-- If an `EGWZ19SignalDetectionCore.Schedule n` satisfies `OnlyFrom P`, then every symbol in
`schedFromEGWZ α` targets a process satisfying the image predicate. -/
theorem schedFromEGWZ_onlyFrom {n : Nat} {P : EGWZ19SignalDetectionCore.Proc n → Prop}
    {α : EGWZ19SignalDetectionCore.Schedule n}
    (h : EGWZ19SignalDetectionCore.OnlyFrom P α) :
    ∀ a ∈ schedFromEGWZ α, ∃ p, P p ∧ schedProc a = egwzProcToFin p := by
  intro a ha
  simp only [schedFromEGWZ, List.mem_map] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  exact ⟨p, h p hp, rfl⟩

end PNP.EghbaliW18SignalModelCore
