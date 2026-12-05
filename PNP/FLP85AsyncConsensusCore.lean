/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Basic

/-!
# Asynchronous Message-Passing Consensus Model & Commutativity (FLP 1985 Core)

This module formalizes the asynchronous message-passing consensus model of
Michael J. Fischer, Nancy A. Lynch, and Michael S. Paterson (*Impossibility of distributed
consensus with one faulty process*, *Journal of the ACM* **32**(2):374–382, April 1985,
`doi:10.1145/3149.214121`), together with **FLP Lemma 1** (exact commutativity of
disjoint-process schedules).

## Main Definitions

- `ConsensusProtocol N State Msg`: A deterministic asynchronous message-passing consensus
  protocol on `N` processes (`Fin N`), with binary initial inputs, arbitrary local state type
  `State`, message alphabet `Msg`, and atomic transition function returning a new local state,
  an optional write-once decision value, and a finite list of outgoing `(recipient, msg)` pairs.
- `Config N State Msg`: Global system configuration consisting of per-process local states,
  write-once decision registers `decided : Fin N → Option Bool`, and an unbounded asynchronous
  message buffer `buf : Multiset (Fin N × Msg)`.
- `Event N Msg` and `Schedule N Msg`: Atomic receive-compute-send events `(p, m?)` (receiving a
  pending message `some m` addressed to `p`, or polling the empty/null message `none`) and finite
  event sequences.
- `Applicable`, `stepConfig`, `ApplicableSched`, `applySched`, `ReachableFrom`, `Reachable`:
  Exact operational semantics with structural write-once decision monotonicity.
- `Agreement`, `Nontrivial`, `Valid`, `PartiallyCorrect`: Safety and nontriviality conditions.
- `ValidRun`, `NonFaulty`, `ZeroFaulty`, `AtMostOneFaulty`, `MsgFair`, `MultiplicityMsgFair`,
  `AdmissibleRun`, `ZeroFaultyAdmissibleRun`, `DecidingRun`, `TotalCorrect`,
  `ZeroFaultTotalCorrect`: Infinite-run fairness and crash-resilient termination specifications.
- `AgreeExcept`: Process-indistinguishability relation preserved by `p`-free schedules.

## Main Theorems

- `commute_event_event`: Two applicable events at distinct processes commute and preserve each
  other's applicability.
- `commute_event_sched`: An applicable event at process `p` commutes with any applicable
  `p`-free schedule.
- `flp85_lemma1_commutativity` (**FLP Lemma 1**): Any two applicable schedules `σ₁, σ₂` whose
  participating process sets are disjoint commute identically:
  `applySched P C (σ₁ ++ σ₂) = applySched P C (σ₂ ++ σ₁)`.
-/

namespace PNP.FLP85AsyncConsensusCore

/-! ## Section 1: Protocols, Configurations, Events, and Operational Semantics -/

/-- A deterministic asynchronous message-passing consensus protocol on `N` processes (`Fin N`).
Each process starts in `init p (inp p)` with an undecided write-once register (`none`), and on
each atomic step `step p st dec msg` reads its local state `st`, current decision register `dec`,
and either a received message `some m` or the null poll `none`, producing a next local state, an
optional decision proposal (committed only if `dec = none`), and a finite list of outgoing
`(recipient, message)` pairs appended to the asynchronous multiset buffer. -/
structure ConsensusProtocol (N : ℕ) (State Msg : Type) where
  -- Initial local state of process `p` given its binary input `Bool`.
  init : Fin N → Bool → State
  -- Atomic transition of process `p` on `(localState, currentDecision, receivedMsg?)`.
  step : Fin N → State → Option Bool → Option Msg → State × Option Bool × List (Fin N × Msg)

/-- A global configuration of an `N`-process asynchronous consensus system: each process holds
a local state and a write-once binary decision register, and the network holds an unbounded
asynchronous multiset of in-flight `(recipient, message)` pairs. -/
@[ext]
structure Config (N : ℕ) (State Msg : Type) where
  -- Per-process local state map.
  state : Fin N → State
  -- Per-process write-once decision register (`none` = undecided, `some b` = decided `b`).
  decided : Fin N → Option Bool
  -- Unbounded asynchronous message buffer as a multiset of `(recipient, message)` pairs.
  buf : Multiset (Fin N × Msg)

/-- An atomic event `e = (proc, msg)` in an asynchronous execution: process `proc` either receives
a pending message `some m` addressed to it, or takes a null-receive step `none`. -/
structure Event (N : ℕ) (Msg : Type) where
  -- The process executing the atomic step.
  proc : Fin N
  -- The delivered message (`some m`), or the null message (`none`).
  msg : Option Msg
  deriving DecidableEq

/-- A finite schedule is a list of atomic events executed sequentially. -/
abbrev Schedule (N : ℕ) (Msg : Type) := List (Event N Msg)

/-- Write-once register combinator: once a decision `some b` is recorded, subsequent proposals
cannot overwrite it. -/
def writeOnce (old proposed : Option Bool) : Option Bool :=
  match old with
  | some b => some b
  | none => proposed

/-- A write-once register holding `some b` stays `some b` regardless of any proposal. -/
@[simp]
theorem writeOnce_some (b : Bool) (proposed : Option Bool) :
    writeOnce (some b) proposed = some b := rfl

/-- An undecided write-once register adopts the proposed value. -/
@[simp]
theorem writeOnce_none (proposed : Option Bool) :
    writeOnce none proposed = proposed := rfl

/-- The initial configuration of protocol `P` on binary input assignment `inp : Fin N → Bool`:
every process starts in `P.init p (inp p)`, every decision register is `none`, and the message
buffer is empty. -/
def initConfig {N : ℕ} {State Msg : Type}
    (P : ConsensusProtocol N State Msg) (inp : Fin N → Bool) : Config N State Msg where
  state := fun p => P.init p (inp p)
  decided := fun _ => none
  buf := 0

/-- An event `e = (p, m?)` is applicable to configuration `C` iff either `m? = none` (null polls
are always enabled) or `(p, m)` is currently present in the message buffer `C.buf`. -/
def Applicable {N : ℕ} {State Msg : Type}
    (C : Config N State Msg) (e : Event N Msg) : Prop :=
  match e.msg with
  | none => True
  | some m => (e.proc, m) ∈ C.buf

/-- A null-message event is unconditionally applicable to every configuration. -/
@[simp]
theorem applicable_none {N : ℕ} {State Msg : Type}
    (C : Config N State Msg) (p : Fin N) :
    Applicable C ⟨p, none⟩ := trivial

/-- A non-null receive event `⟨p, some m⟩` is applicable iff `(p, m) ∈ C.buf`. -/
@[simp]
theorem applicable_some_iff {N : ℕ} {State Msg : Type}
    (C : Config N State Msg) (p : Fin N) (m : Msg) :
    Applicable C ⟨p, some m⟩ ↔ (p, m) ∈ C.buf := Iff.rfl

/-- Remove the consumed message (if any) from the message buffer. -/
def consumeMsg {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (buf : Multiset (Fin N × Msg)) (e : Event N Msg) : Multiset (Fin N × Msg) :=
  match e.msg with
  | none => buf
  | some m => buf.erase (e.proc, m)

/-- Apply a single atomic event `e` to configuration `C` under protocol `P`. -/
def stepConfig {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) (e : Event N Msg) :
    Config N State Msg :=
  let res := P.step e.proc (C.state e.proc) (C.decided e.proc) e.msg
  { state := Function.update C.state e.proc res.1
    decided := Function.update C.decided e.proc (writeOnce (C.decided e.proc) res.2.1)
    buf := consumeMsg C.buf e + Multiset.ofList res.2.2 }

/-- A step at process `e.proc` does not modify the local state of any distinct process `q`. -/
theorem stepConfig_state_ne {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) (e : Event N Msg)
    {q : Fin N} (hq : q ≠ e.proc) :
    (stepConfig P C e).state q = C.state q := by
  simp [stepConfig, Function.update_of_ne hq]

/-- A step at process `e.proc` does not modify the decision register of any distinct process `q`. -/
theorem stepConfig_decided_ne {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) (e : Event N Msg)
    {q : Fin N} (hq : q ≠ e.proc) :
    (stepConfig P C e).decided q = C.decided q := by
  simp [stepConfig, Function.update_of_ne hq]

/-- Write-once decision monotonicity across a single step: once `C.decided q = some b`, every
successor configuration retains `decided q = some b`. -/
theorem stepConfig_decided_mono {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) (e : Event N Msg)
    {q : Fin N} {b : Bool} (hdec : C.decided q = some b) :
    (stepConfig P C e).decided q = some b := by
  by_cases hq : q = e.proc
  · subst hq
    simp [stepConfig, hdec]
  · simp [stepConfig, Function.update_of_ne hq, hdec]

/-- Apply a finite schedule `σ` sequentially to configuration `C`. -/
def applySched {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) :
    Schedule N Msg → Config N State Msg
  | [] => C
  | e :: σ => applySched P (stepConfig P C e) σ

/-- A finite schedule `σ` is applicable to `C` iff each event is applicable to the intermediate
configuration immediately preceding it. -/
def ApplicableSched {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) :
    Config N State Msg → Schedule N Msg → Prop
  | _, [] => True
  | C, e :: σ => Applicable C e ∧ ApplicableSched P (stepConfig P C e) σ

/-- Applying the empty schedule returns the same configuration. -/
@[simp]
theorem applySched_nil {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) :
    applySched P C [] = C := rfl

/-- Applying a cons schedule steps once and continues with the tail. -/
@[simp]
theorem applySched_cons {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    (e : Event N Msg) (σ : Schedule N Msg) :
    applySched P C (e :: σ) = applySched P (stepConfig P C e) σ := rfl

/-- Applying a concatenated schedule equals applying the first then the second. -/
theorem applySched_append {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    (σ₁ σ₂ : Schedule N Msg) :
    applySched P C (σ₁ ++ σ₂) = applySched P (applySched P C σ₁) σ₂ := by
  induction σ₁ generalizing C with
  | nil => rfl
  | cons e σ₁ ih => exact ih (stepConfig P C e)

/-- The empty schedule is always applicable. -/
@[simp]
theorem applicableSched_nil {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) :
    ApplicableSched P C [] := trivial

/-- Applicability of a cons schedule decomposes into head applicability and tail applicability. -/
@[simp]
theorem applicableSched_cons {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    (e : Event N Msg) (σ : Schedule N Msg) :
    ApplicableSched P C (e :: σ) ↔ Applicable C e ∧ ApplicableSched P (stepConfig P C e) σ :=
  Iff.rfl

/-- Applicability of a concatenated schedule decomposes into applicability of `σ₁` from `C`
and applicability of `σ₂` from `applySched P C σ₁`. -/
theorem applicableSched_append {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    (σ₁ σ₂ : Schedule N Msg) :
    ApplicableSched P C (σ₁ ++ σ₂) ↔
      ApplicableSched P C σ₁ ∧ ApplicableSched P (applySched P C σ₁) σ₂ := by
  induction σ₁ generalizing C with
  | nil => simp
  | cons e σ₁ ih =>
    simp only [List.cons_append, applicableSched_cons, applySched_cons, ih, and_assoc]

/-- Any prefix of an applicable schedule is applicable. -/
theorem applicableSched_take {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    (σ : Schedule N Msg) (k : ℕ) (h : ApplicableSched P C σ) :
    ApplicableSched P C (σ.take k) := by
  have hsplit : σ = σ.take k ++ σ.drop k := (List.take_append_drop k σ).symm
  rw [hsplit, applicableSched_append] at h
  exact h.1

/-- Write-once decision monotonicity across any finite schedule. -/
theorem applySched_decided_mono {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) (σ : Schedule N Msg)
    {q : Fin N} {b : Bool} (hdec : C.decided q = some b) :
    (applySched P C σ).decided q = some b := by
  induction σ generalizing C with
  | nil => exact hdec
  | cons e σ ih => exact ih (stepConfig P C e) (stepConfig_decided_mono P C e hdec)

/-- A schedule `σ` is `p`-free if no event in `σ` is executed by process `p`. -/
def ProcFree {N : ℕ} {Msg : Type} (p : Fin N) (σ : Schedule N Msg) : Prop :=
  ∀ e ∈ σ, e.proc ≠ p

/-- A `p`-free schedule leaves process `p`'s local state unchanged. -/
theorem applySched_state_of_procFree {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) (σ : Schedule N Msg)
    {p : Fin N} (hfree : ProcFree p σ) :
    (applySched P C σ).state p = C.state p := by
  induction σ generalizing C with
  | nil => rfl
  | cons e σ ih =>
    have hne : p ≠ e.proc := Ne.symm (hfree e (List.mem_cons_self ..))
    have htail : ProcFree p σ := fun e' he' => hfree e' (List.mem_cons_of_mem e he')
    rw [applySched_cons, ih (stepConfig P C e) htail, stepConfig_state_ne P C e hne]

/-- A `p`-free schedule leaves process `p`'s decision register unchanged. -/
theorem applySched_decided_of_procFree {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) (σ : Schedule N Msg)
    {p : Fin N} (hfree : ProcFree p σ) :
    (applySched P C σ).decided p = C.decided p := by
  induction σ generalizing C with
  | nil => rfl
  | cons e σ ih =>
    have hne : p ≠ e.proc := Ne.symm (hfree e (List.mem_cons_self ..))
    have htail : ProcFree p σ := fun e' he' => hfree e' (List.mem_cons_of_mem e he')
    rw [applySched_cons, ih (stepConfig P C e) htail, stepConfig_decided_ne P C e hne]

/-- Executing a distinct event `e' ≠ e` preserves the applicability of `e`. -/
theorem applicable_stepConfig_of_ne {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) {e e' : Event N Msg}
    (hne : e' ≠ e) (happ : Applicable C e) :
    Applicable (stepConfig P C e') e := by
  cases he : e with
  | mk p m? =>
    cases m? with
    | none => exact trivial
    | some m =>
      rw [he] at happ hne
      simp only [Applicable] at happ ⊢
      simp only [stepConfig]
      apply Multiset.mem_add.mpr
      left
      cases he' : e' with
      | mk p' m'? =>
        cases m'? with
        | none => exact happ
        | some m' =>
          simp only [consumeMsg]
          have hpair : (p, m) ≠ (p', m') := by
            intro hEq
            apply hne
            rw [he']
            cases hEq
            rfl
          exact (Multiset.mem_erase_of_ne hpair).mpr happ

/-- Executing an `e`-free schedule preserves the applicability of `e`. -/
theorem applicable_of_event_free {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    (σ : Schedule N Msg) {e : Event N Msg}
    (hfree : e ∉ σ) (happ : Applicable C e) :
    Applicable (applySched P C σ) e := by
  induction σ generalizing C with
  | nil => exact happ
  | cons e' σ ih =>
    have hne : e' ≠ e := fun h => hfree (h ▸ List.mem_cons_self ..)
    have htail : e ∉ σ := fun h => hfree (List.mem_cons_of_mem e' h)
    exact ih (stepConfig P C e') htail (applicable_stepConfig_of_ne P C hne happ)

/-! ## Section 2: Reachability, Decisions, Correctness, and Admissible Runs -/

/-- `C'` is reachable from `C` if some finite applicable schedule carries `C` to `C'`. -/
def ReachableFrom {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C C' : Config N State Msg) : Prop :=
  ∃ σ : Schedule N Msg, ApplicableSched P C σ ∧ applySched P C σ = C'

/-- A configuration `C` is reachable (accessible) if it is reachable from some initial
configuration `initConfig P inp`. -/
def Reachable {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) : Prop :=
  ∃ inp : Fin N → Bool, ReachableFrom P (initConfig P inp) C

/-- Every configuration is reachable from itself via the empty schedule. -/
theorem reachableFrom_refl {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) :
    ReachableFrom P C C :=
  ⟨[], trivial, rfl⟩

/-- Every single applicable step yields a configuration reachable from `C`. -/
theorem reachableFrom_step {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {C : Config N State Msg} {e : Event N Msg}
    (happ : Applicable C e) :
    ReachableFrom P C (stepConfig P C e) :=
  ⟨[e], ⟨happ, trivial⟩, rfl⟩

/-- Reachability between configurations is transitive. -/
theorem reachableFrom_trans {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {C₁ C₂ C₃ : Config N State Msg}
    (h₁ : ReachableFrom P C₁ C₂) (h₂ : ReachableFrom P C₂ C₃) :
    ReachableFrom P C₁ C₃ := by
  rcases h₁ with ⟨σ₁, hσ₁, rfl⟩
  rcases h₂ with ⟨σ₂, hσ₂, rfl⟩
  exact ⟨σ₁ ++ σ₂, (applicableSched_append P C₁ σ₁ σ₂).mpr ⟨hσ₁, hσ₂⟩, applySched_append P C₁ σ₁ σ₂⟩

/-- Every initial configuration is reachable. -/
theorem reachable_init {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (inp : Fin N → Bool) :
    Reachable P (initConfig P inp) :=
  ⟨inp, reachableFrom_refl P _⟩

/-- Any configuration reachable from a reachable configuration is reachable. -/
theorem reachable_trans {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {C C' : Config N State Msg}
    (hC : Reachable P C) (hCC' : ReachableFrom P C C') :
    Reachable P C' := by
  rcases hC with ⟨inp, hinp⟩
  exact ⟨inp, reachableFrom_trans P hinp hCC'⟩

/-- Configuration `C` has decision value `b` if at least one process has written `some b` to its
decision register. -/
def HasDecision {N : ℕ} {State Msg : Type}
    (C : Config N State Msg) (b : Bool) : Prop :=
  ∃ p : Fin N, C.decided p = some b

/-- Having decision value `b` is monotone across single steps. -/
theorem hasDecision_stepConfig_mono {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {C : Config N State Msg} (e : Event N Msg) {b : Bool}
    (h : HasDecision C b) :
    HasDecision (stepConfig P C e) b := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, stepConfig_decided_mono P C e hp⟩

/-- Having decision value `b` is monotone across finite schedules. -/
theorem hasDecision_applySched_mono {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {C : Config N State Msg} (σ : Schedule N Msg) {b : Bool}
    (h : HasDecision C b) :
    HasDecision (applySched P C σ) b := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, applySched_decided_mono P C σ hp⟩

/-- Having decision value `b` is preserved along reachability. -/
theorem hasDecision_reachableFrom_mono {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {C C' : Config N State Msg} {b : Bool}
    (hreach : ReachableFrom P C C') (h : HasDecision C b) :
    HasDecision C' b := by
  rcases hreach with ⟨σ, _, rfl⟩
  exact hasDecision_applySched_mono P σ h

/-- **Agreement (FLP 1985):** No reachable configuration has two distinct decision values. -/
def Agreement {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) : Prop :=
  ∀ C : Config N State Msg, Reachable P C →
    ∀ b₁ b₂ : Bool, HasDecision C b₁ → HasDecision C b₂ → b₁ = b₂

/-- **Nontriviality (FLP 1985):** Both binary values `false` and `true` are reachable decision
values from some initial configurations. -/
def Nontrivial {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) : Prop :=
  ∀ b : Bool, ∃ C : Config N State Msg, Reachable P C ∧ HasDecision C b

/-- **Validity (Unanimous-Input Safety):** Starting from a unanimous initial configuration where
every process receives input `b`, only `b` can ever be decided. -/
def Valid {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) : Prop :=
  ∀ (b : Bool) (C : Config N State Msg),
    ReachableFrom P (initConfig P (fun _ => b)) C →
    ∀ b' : Bool, HasDecision C b' → b' = b

/-- **Partial Correctness (FLP 1985):** Agreement together with Nontriviality. -/
def PartiallyCorrect {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) : Prop :=
  Agreement P ∧ Nontrivial P

/-- The finite prefix schedule consisting of the first `t` events of an infinite run `ρ`. -/
def runSched {N : ℕ} {Msg : Type} (ρ : ℕ → Event N Msg) (t : ℕ) : Schedule N Msg :=
  List.ofFn fun i : Fin t => ρ i.val

/-- The configuration reached after `t` steps of an infinite run `ρ` starting from `C₀`. -/
def runConfig {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (ρ : ℕ → Event N Msg) : ℕ → Config N State Msg
  | 0 => C₀
  | t + 1 => stepConfig P (runConfig P C₀ ρ t) (ρ t)

/-- `runSched ρ (t + 1)` appends the `t`-th event to `runSched ρ t`. -/
theorem runSched_succ {N : ℕ} {Msg : Type} (ρ : ℕ → Event N Msg) (t : ℕ) :
    runSched ρ (t + 1) = runSched ρ t ++ [ρ t] := by
  unfold runSched
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

/-- `runConfig P C₀ ρ t` coincides with applying the finite prefix schedule `runSched ρ t`. -/
theorem runConfig_eq_applySched {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (ρ : ℕ → Event N Msg) (t : ℕ) :
    runConfig P C₀ ρ t = applySched P C₀ (runSched ρ t) := by
  induction t with
  | zero => simp [runConfig, runSched]
  | succ t ih =>
    rw [runConfig, ih, runSched_succ, applySched_append]
    rfl

/-- An infinite run `ρ` from `C₀` is valid if every event `ρ t` is applicable to `runConfig P C₀ ρ t`. -/
def ValidRun {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (ρ : ℕ → Event N Msg) : Prop :=
  ∀ t : ℕ, Applicable (runConfig P C₀ ρ t) (ρ t)

/-- Every finite prefix schedule of a valid run is applicable. -/
theorem validRun_applicableSched {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {C₀ : Config N State Msg} {ρ : ℕ → Event N Msg}
    (hvalid : ValidRun P C₀ ρ) (t : ℕ) :
    ApplicableSched P C₀ (runSched ρ t) := by
  induction t with
  | zero => simp [runSched]
  | succ t ih =>
    rw [runSched_succ, applicableSched_append]
    refine ⟨ih, ?_⟩
    rw [← runConfig_eq_applySched]
    exact ⟨hvalid t, trivial⟩

/-- Every configuration along a valid run from `C₀` is reachable from `C₀`. -/
theorem validRun_reachableFrom {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {C₀ : Config N State Msg} {ρ : ℕ → Event N Msg}
    (hvalid : ValidRun P C₀ ρ) (t : ℕ) :
    ReachableFrom P C₀ (runConfig P C₀ ρ t) :=
  ⟨runSched ρ t, validRun_applicableSched P hvalid t, (runConfig_eq_applySched P C₀ ρ t).symm⟩

/-- Process `p` is non-faulty in infinite run `ρ` iff it executes infinitely many steps. -/
def NonFaulty {N : ℕ} {Msg : Type} (ρ : ℕ → Event N Msg) (p : Fin N) : Prop :=
  ∀ t : ℕ, ∃ t' : ℕ, t ≤ t' ∧ (ρ t').proc = p

/-- Every process is non-faulty (zero crash faults). -/
def ZeroFaulty {N : ℕ} {Msg : Type} (ρ : ℕ → Event N Msg) : Prop :=
  ∀ p : Fin N, NonFaulty ρ p

/-- At most one process is faulty (all processes except possibly one `f` take infinitely many
steps). -/
def AtMostOneFaulty {N : ℕ} {Msg : Type} (ρ : ℕ → Event N Msg) : Prop :=
  ∃ f : Fin N, ∀ p : Fin N, p ≠ f → NonFaulty ρ p

/-- When `0 < N`, any zero-faulty run has at most one faulty process. -/
theorem zeroFaulty_implies_atMostOneFaulty {N : ℕ} {Msg : Type}
    (hN : 0 < N) {ρ : ℕ → Event N Msg} (hz : ZeroFaulty ρ) :
    AtMostOneFaulty ρ :=
  ⟨⟨0, hN⟩, fun p _ => hz p⟩

/-- Standard message-delivery fairness: every message `(p, m)` present in the buffer at time `t`
for a non-faulty process `p` is eventually delivered by some event `ρ t' = ⟨p, some m⟩` with
`t' ≥ t`. -/
def MsgFair {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (ρ : ℕ → Event N Msg) : Prop :=
  ∀ (t : ℕ) (p : Fin N) (m : Msg),
    NonFaulty ρ p → (p, m) ∈ (runConfig P C₀ ρ t).buf →
    ∃ t' : ℕ, t ≤ t' ∧ ρ t' = ⟨p, some m⟩

/-- Stronger multiplicity-preserving message-delivery fairness: if `k` copies of `(p, m)` are in
the buffer at time `t` and `p` is non-faulty, then some finite horizon `T ≥ t` contains at least
`k` receive events `⟨p, some m⟩` in `[t, T)`. -/
def MultiplicityMsgFair {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (ρ : ℕ → Event N Msg) : Prop :=
  ∀ (t : ℕ) (p : Fin N) (m : Msg),
    NonFaulty ρ p →
    ∃ T : ℕ, t ≤ T ∧
      (runConfig P C₀ ρ t).buf.count (p, m) ≤
        ((List.range (T - t)).filter (fun k => decide (ρ (t + k) = ⟨p, some m⟩))).length

/-- Multiplicity-preserving message fairness implies standard message fairness. -/
theorem multiplicityMsgFair_implies_msgFair {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} {C₀ : Config N State Msg} {ρ : ℕ → Event N Msg}
    (hmf : MultiplicityMsgFair P C₀ ρ) :
    MsgFair P C₀ ρ := by
  intro t p m hnf hmem
  rcases hmf t p m hnf with ⟨T, _, hcount⟩
  have hpos : 0 < (runConfig P C₀ ρ t).buf.count (p, m) := Multiset.count_pos.mpr hmem
  have hlen : 0 < ((List.range (T - t)).filter (fun k => decide (ρ (t + k) = ⟨p, some m⟩))).length :=
    Nat.lt_of_lt_of_le hpos hcount
  have hne : (List.range (T - t)).filter (fun k => decide (ρ (t + k) = ⟨p, some m⟩)) ≠ [] :=
    List.ne_nil_of_length_pos hlen
  rcases List.exists_mem_of_ne_nil _ hne with ⟨k, hk⟩
  rw [List.mem_filter] at hk
  exact ⟨t + k, Nat.le_add_right t k, of_decide_eq_true hk.2⟩

/-- **Admissible Run (FLP 1985):** A valid infinite run with at most one crash-faulty process in
which every message addressed to a non-faulty process is eventually delivered. -/
def AdmissibleRun {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (ρ : ℕ → Event N Msg) : Prop :=
  ValidRun P C₀ ρ ∧ AtMostOneFaulty ρ ∧ MsgFair P C₀ ρ

/-- A zero-faulty admissible run: valid, all processes non-faulty, and multiplicity-fair message
delivery. -/
def ZeroFaultyAdmissibleRun {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (ρ : ℕ → Event N Msg) : Prop :=
  ValidRun P C₀ ρ ∧ ZeroFaulty ρ ∧ MultiplicityMsgFair P C₀ ρ

/-- When `0 < N`, every zero-faulty admissible run is an admissible run. -/
theorem zeroFaultyAdmissibleRun_implies_admissible {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (hN : 0 < N) {P : ConsensusProtocol N State Msg} {C₀ : Config N State Msg}
    {ρ : ℕ → Event N Msg} (hz : ZeroFaultyAdmissibleRun P C₀ ρ) :
    AdmissibleRun P C₀ ρ :=
  ⟨hz.1, zeroFaulty_implies_atMostOneFaulty hN hz.2.1,
    multiplicityMsgFair_implies_msgFair hz.2.2⟩

/-- A run `ρ` from `C₀` is deciding if some configuration along `ρ` has a decision value. -/
def DecidingRun {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (ρ : ℕ → Event N Msg) : Prop :=
  ∃ (t : ℕ) (b : Bool), HasDecision (runConfig P C₀ ρ t) b

/-- **1-Crash-Resilient Termination (`TotalCorrect`, FLP 1985):** Every admissible run starting
from any initial configuration reaches a deciding configuration. -/
def TotalCorrect {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) : Prop :=
  ∀ (inp : Fin N → Bool) (ρ : ℕ → Event N Msg),
    AdmissibleRun P (initConfig P inp) ρ → DecidingRun P (initConfig P inp) ρ

/-- **0-Fault Termination (`ZeroFaultTotalCorrect`):** Every zero-faulty admissible run starting
from any initial configuration reaches a deciding configuration. -/
def ZeroFaultTotalCorrect {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) : Prop :=
  ∀ (inp : Fin N → Bool) (ρ : ℕ → Event N Msg),
    ZeroFaultyAdmissibleRun P (initConfig P inp) ρ → DecidingRun P (initConfig P inp) ρ

/-! ## Section 3: Process Indistinguishability (`AgreeExcept`) -/

/-- Two configurations `C₁, C₂` agree off process `p` if every process `q ≠ p` has identical
local state and decision register, and the global message buffers coincide. -/
def AgreeExcept {N : ℕ} {State Msg : Type}
    (p : Fin N) (C₁ C₂ : Config N State Msg) : Prop :=
  (∀ q : Fin N, q ≠ p → C₁.state q = C₂.state q) ∧
  (∀ q : Fin N, q ≠ p → C₁.decided q = C₂.decided q) ∧
  C₁.buf = C₂.buf

/-- If `C₁` and `C₂` agree off `p` and `e.proc ≠ p`, then `e` has the same applicability in `C₁`
and `C₂`. -/
theorem applicable_agreeExcept {N : ℕ} {State Msg : Type}
    {p : Fin N} {C₁ C₂ : Config N State Msg} (h : AgreeExcept p C₁ C₂) (e : Event N Msg) :
    Applicable C₁ e ↔ Applicable C₂ e := by
  cases e with
  | mk q m? =>
    cases m? with
    | none => exact Iff.rfl
    | some m => simp [Applicable, h.2.2]

/-- A single step by any process `e.proc ≠ p` preserves `AgreeExcept p`. -/
theorem stepConfig_agreeExcept {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {p : Fin N} {C₁ C₂ : Config N State Msg}
    (h : AgreeExcept p C₁ C₂) {e : Event N Msg} (hne : e.proc ≠ p) :
    AgreeExcept p (stepConfig P C₁ e) (stepConfig P C₂ e) := by
  have hst : C₁.state e.proc = C₂.state e.proc := h.1 e.proc hne
  have hdec : C₁.decided e.proc = C₂.decided e.proc := h.2.1 e.proc hne
  have hbuf : C₁.buf = C₂.buf := h.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    by_cases hqe : q = e.proc
    · subst hqe
      simp [stepConfig, hst, hdec]
    · simp [stepConfig, Function.update_of_ne hqe, h.1 q hq]
  · intro q hq
    by_cases hqe : q = e.proc
    · subst hqe
      simp [stepConfig, hst, hdec]
    · simp [stepConfig, Function.update_of_ne hqe, h.2.1 q hq]
  · simp [stepConfig, hst, hdec, hbuf]

/-- Any `p`-free schedule has identical applicability on configurations agreeing off `p`, and
preserves `AgreeExcept p`. -/
theorem applySched_agreeExcept {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {p : Fin N} {C₁ C₂ : Config N State Msg}
    (h : AgreeExcept p C₁ C₂) (σ : Schedule N Msg) (hfree : ProcFree p σ) :
    (ApplicableSched P C₁ σ ↔ ApplicableSched P C₂ σ) ∧
      AgreeExcept p (applySched P C₁ σ) (applySched P C₂ σ) := by
  induction σ generalizing C₁ C₂ with
  | nil => exact ⟨Iff.rfl, h⟩
  | cons e σ ih =>
    have hne : e.proc ≠ p := hfree e (List.mem_cons_self ..)
    have htail : ProcFree p σ := fun e' he' => hfree e' (List.mem_cons_of_mem e he')
    have hstep : AgreeExcept p (stepConfig P C₁ e) (stepConfig P C₂ e) :=
      stepConfig_agreeExcept P h hne
    have hrec := ih hstep htail
    refine ⟨?_, hrec.2⟩
    simp only [applicableSched_cons, applicable_agreeExcept h e, hrec.1]

/-! ## Section 4: FLP Lemma 1 — Exact Commutativity of Disjoint-Process Schedules -/

/-- Two schedules `σ₁, σ₂` have disjoint participating processes if every event in `σ₁` runs at a
different process from every event in `σ₂`. -/
def DisjointProcs {N : ℕ} {Msg : Type} (σ₁ σ₂ : Schedule N Msg) : Prop :=
  ∀ e₁ ∈ σ₁, ∀ e₂ ∈ σ₂, e₁.proc ≠ e₂.proc

/-- Helper lemma: erasing a message from `buf + out` when the message already lies in `buf`
reduces to erasing it from `buf` before adding `out`. -/
private theorem consumeMsg_add_left {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (buf out : Multiset (Fin N × Msg)) (e : Event N Msg)
    (happ : match e.msg with | none => True | some m => (e.proc, m) ∈ buf) :
    consumeMsg (buf + out) e = consumeMsg buf e + out := by
  cases e with
  | mk p m? =>
    cases m? with
    | none => rfl
    | some m =>
      simp only [consumeMsg]
      exact Multiset.erase_add_left_pos out happ

/-- Helper lemma: consuming two messages addressed to distinct processes commutes on any buffer. -/
private theorem consumeMsg_comm {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (buf : Multiset (Fin N × Msg)) (e₁ e₂ : Event N Msg) :
    consumeMsg (consumeMsg buf e₁) e₂ = consumeMsg (consumeMsg buf e₂) e₁ := by
  cases e₁ with
  | mk p₁ m₁? =>
    cases e₂ with
    | mk p₂ m₂? =>
      cases m₁? <;> cases m₂? <;> simp [consumeMsg, Multiset.erase_comm]

/-- Helper lemma: if `e₂` is applicable in `buf` and `e₁.proc ≠ e₂.proc`, then `e₂` remains
applicable in `consumeMsg buf e₁`. -/
private theorem mem_consumeMsg_of_proc_ne {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (buf : Multiset (Fin N × Msg)) {e₁ e₂ : Event N Msg} (hne : e₁.proc ≠ e₂.proc)
    (happ₂ : match e₂.msg with | none => True | some m => (e₂.proc, m) ∈ buf) :
    match e₂.msg with | none => True | some m => (e₂.proc, m) ∈ consumeMsg buf e₁ := by
  cases e₁ with
  | mk p₁ m₁? =>
    cases e₂ with
    | mk p₂ m₂? =>
      cases m₂? with
      | none => exact trivial
      | some m₂ =>
        cases m₁? with
        | none => exact happ₂
        | some m₁ =>
          simp only [consumeMsg]
          have hpair : (p₂, m₂) ≠ (p₁, m₁) := by
            intro hEq
            apply hne
            cases hEq
            rfl
          exact (Multiset.mem_erase_of_ne hpair).mpr happ₂

/-- **Single-Event Commutativity:** If two events `e₁, e₂` at distinct processes are both
applicable to `C`, then each remains applicable after the other and executing them in either order
produces the exact same configuration. -/
theorem commute_event_event {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    {e₁ e₂ : Event N Msg} (hne : e₁.proc ≠ e₂.proc)
    (happ₁ : Applicable C e₁) (happ₂ : Applicable C e₂) :
    Applicable (stepConfig P C e₁) e₂ ∧
    Applicable (stepConfig P C e₂) e₁ ∧
    stepConfig P (stepConfig P C e₁) e₂ = stepConfig P (stepConfig P C e₂) e₁ := by
  have hne_event₁₂ : e₁ ≠ e₂ := fun h => hne (congrArg Event.proc h)
  have hne_event₂₁ : e₂ ≠ e₁ := Ne.symm hne_event₁₂
  refine ⟨applicable_stepConfig_of_ne P C hne_event₁₂ happ₂,
    applicable_stepConfig_of_ne P C hne_event₂₁ happ₁, ?_⟩
  apply Config.ext
  · -- Local states agree by `Function.update_comm`.
    funext q
    simp only [stepConfig, Function.update_of_ne (Ne.symm hne), Function.update_of_ne hne]
    rw [Function.update_comm hne]
  · -- Decision registers agree by `Function.update_comm`.
    funext q
    simp only [stepConfig, Function.update_of_ne (Ne.symm hne), Function.update_of_ne hne]
    rw [Function.update_comm hne]
  · -- Message buffers agree by `consumeMsg_add_left`, `consumeMsg_comm`, and multiset add_comm.
    simp only [stepConfig, Function.update_of_ne (Ne.symm hne), Function.update_of_ne hne]
    have hmem₂ : match e₂.msg with | none => True | some m => (e₂.proc, m) ∈ consumeMsg C.buf e₁ :=
      mem_consumeMsg_of_proc_ne C.buf hne happ₂
    have hmem₁ : match e₁.msg with | none => True | some m => (e₁.proc, m) ∈ consumeMsg C.buf e₂ :=
      mem_consumeMsg_of_proc_ne C.buf (Ne.symm hne) happ₁
    rw [consumeMsg_add_left (consumeMsg C.buf e₁) _ e₂ hmem₂,
        consumeMsg_add_left (consumeMsg C.buf e₂) _ e₁ hmem₁,
        consumeMsg_comm C.buf e₁ e₂, Multiset.add_assoc, Multiset.add_comm (Multiset.ofList _),
        ← Multiset.add_assoc]

/-- **Event–Schedule Commutativity:** An applicable event `e` at process `e.proc` commutes with
any applicable `e.proc`-free schedule `σ`, preserving applicability in both orders. -/
theorem commute_event_sched {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    {e : Event N Msg} (σ : Schedule N Msg)
    (hfree : ProcFree e.proc σ)
    (happe : Applicable C e) (happσ : ApplicableSched P C σ) :
    ApplicableSched P (stepConfig P C e) σ ∧
    Applicable (applySched P C σ) e ∧
    applySched P (stepConfig P C e) σ = stepConfig P (applySched P C σ) e := by
  induction σ generalizing C with
  | nil =>
    exact ⟨trivial, happe, rfl⟩
  | cons e' σ ih =>
    have hne : e.proc ≠ e'.proc := Ne.symm (hfree e' (List.mem_cons_self ..))
    have htail : ProcFree e.proc σ := fun x hx => hfree x (List.mem_cons_of_mem e' hx)
    rcases happσ with ⟨happe', happσ'⟩
    rcases commute_event_event P C hne happe happe' with ⟨happ_e'_after_e, happ_e_after_e', hcomm⟩
    rcases ih (stepConfig P C e') htail happ_e_after_e' happσ' with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [applicableSched_cons]
      exact ⟨happ_e'_after_e, hcomm ▸ h1⟩
    · simpa [applySched_cons] using h2
    · simp only [applySched_cons, hcomm, h3]

/-- **FLP Lemma 1 (Commutativity of Disjoint-Process Schedules, Fischer–Lynch–Paterson 1985):**
If finite schedules `σ₁` and `σ₂` are both applicable to configuration `C` and involve disjoint
sets of processes (`DisjointProcs σ₁ σ₂`), then both `σ₁ ++ σ₂` and `σ₂ ++ σ₁` are applicable to
`C` and yield the exact same resulting configuration. -/
theorem flp85_lemma1_commutativity {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    (σ₁ σ₂ : Schedule N Msg)
    (hdisj : DisjointProcs σ₁ σ₂)
    (h₁ : ApplicableSched P C σ₁) (h₂ : ApplicableSched P C σ₂) :
    ApplicableSched P C (σ₁ ++ σ₂) ∧
    ApplicableSched P C (σ₂ ++ σ₁) ∧
    applySched P C (σ₁ ++ σ₂) = applySched P C (σ₂ ++ σ₁) := by
  induction σ₁ generalizing C with
  | nil =>
    simp [h₂]
  | cons e σ₁ ih =>
    rcases h₁ with ⟨happe, happσ₁⟩
    have hfree_e : ProcFree e.proc σ₂ :=
      fun e₂ he₂ => Ne.symm (hdisj e (List.mem_cons_self ..) e₂ he₂)
    have hdisj_tail : DisjointProcs σ₁ σ₂ :=
      fun e₁ he₁ e₂ he₂ => hdisj e₁ (List.mem_cons_of_mem e he₁) e₂ he₂
    rcases commute_event_sched P C σ₂ hfree_e happe h₂ with ⟨hσ₂_after_e, he_after_σ₂, hcomm⟩
    rcases ih (stepConfig P C e) hdisj_tail happσ₁ hσ₂_after_e with ⟨h12, h21, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨happe, h12⟩
    · rw [applicableSched_append]
      refine ⟨h₂, ?_⟩
      rw [applicableSched_cons]
      refine ⟨he_after_σ₂, ?_⟩
      rw [← hcomm]
      exact ((applicableSched_append P (stepConfig P C e) σ₂ σ₁).mp h21).2
    · simp only [List.cons_append, applySched_cons, heq, applySched_append, hcomm]

end PNP.FLP85AsyncConsensusCore
