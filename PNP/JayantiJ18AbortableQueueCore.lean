/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AspnesHT18AbortableLockCore
import PNP.EghbaliW18SignalModelCore
import PNP.EGWZ19SignalDetectionCore

/-!
# Deterministic Abortable Queue Lock Core Model and Space Complexity (Jayanti–Jayanti 2018/2021)

Core operational semantics, shared-memory object accounting, CC cache tracking, DSM partition
accounting, and `O(n)` allocate-on-use space bound (`Theorem 5.1`) for the deterministic
`Fetch&Store`-only abortable mutual exclusion algorithm from:
- Prasad Jayanti and Siddhartha Jayanti,
  *Constant Amortized RMR Complexity Deterministic Abortable Mutual Exclusion Algorithm for CC and
  DSM Models*, `arXiv:1809.04561v1 [cs.DC]` (2018), *PODC 2019*
  (`doi:10.1145/3293611.3331592`), *ACM TOPC* 8(1), 2021 (`doi:10.1145/3490559`).

## Main Components

1. **Shared Objects and Node Value Domain (`NodeAddr`, `JJ18Obj`, `NodeVal`, `PC`):**
   - `n + 1` shared node words (`sentinel` plus `node_p` for each `p : Fin n`), `n` Boolean
     busy-wait variables `go_p`, and `1` shared `tail` register, giving `2 * n + 2` shared
     objects (`fintype_card_jj18Obj`).
   - Exact 11-line program counter `PC` covering Remainder/Try (`1..6`), Critical/Exit (`7..8`),
     and Abort (`9..11`).
2. **Algorithm 1 Operational Semantics over `EghbaliW18SignalModelCore.SchedAct`:**
   - Exact atomic `Fetch&Store` and read/write transitions (`stepProc`, `stepAct`, `execCfg`) with
     abort signal delivery (`SchedAct.abort p`), jumping to Abort after Lines `3, 4, 5, 6` and
     sidestepping CS from Line `9` directly to Line `7` when observing `token`.
   - Exact Cache-Coherent (CC) cache validity (`cached`) and arbitrary valid Distributed Shared
     Memory (DSM) partition ownership (`ValidDsmOwner`, `defaultDsmOwner`).
3. **Cross-Paper Bridges and `Theorem 5.1` (`2n + 2` Space Complexity):**
   - Extraction of `AspnesHT18AbortableLockCore.SharedStep` histories (`execSharedSteps`) proving
     `allocateOnUpdateSpace ≤ allocateOnUseSpace ≤ 2 * n + 2` (`theorem_5_1_space_bound`).
   - Schedule projection and last-occurrence helpers over `EghbaliW18SignalModelCore.projSched`,
     `schedStepProcs`, and `EGWZ19SignalDetectionCore.exists_last_mem_split`.
-/

set_option autoImplicit false

namespace PNP.JayantiJ18AbortableQueueCore

open PNP.AspnesHT18AbortableLockCore
open PNP.EghbaliW18SignalModelCore
open PNP.EGWZ19SignalDetectionCore (exists_last_mem_split)

/-! ## Section 1: Shared Objects, Node Values, Program Counters, and Configurations -/

/-- Shared node addresses in Algorithm 1: the initial `sentinel` node plus one node `procNode p`
allocated per participating process `p : Fin n`, totaling `n + 1` nodes. -/
inductive NodeAddr (n : Nat) where
  | sentinel
  | procNode (p : Fin n)
  deriving DecidableEq, Repr

/-- Equivalence between `NodeAddr n` and `Option (Fin n)`. -/
def nodeAddrEquivOption (n : Nat) : NodeAddr n ≃ Option (Fin n) where
  toFun := fun
    | .sentinel => none
    | .procNode p => some p
  invFun := fun
    | none => .sentinel
    | some p => .procNode p
  left_inv := fun a => by cases a <;> rfl
  right_inv := fun o => by cases o <;> rfl

/-- Finite type instance for `NodeAddr n`. -/
instance instFintypeNodeAddr (n : Nat) : Fintype (NodeAddr n) :=
  Fintype.ofEquiv (Option (Fin n)) (nodeAddrEquivOption n).symm

/-- Exact count of shared nodes in Algorithm 1: `n + 1`. -/
theorem fintype_card_nodeAddr (n : Nat) : Fintype.card (NodeAddr n) = n + 1 := by
  rw [Fintype.card_congr (nodeAddrEquivOption n)]
  simp [Fintype.card_option, Fintype.card_fin]

/-- Explicit list of all `n + 1` shared node addresses. -/
def allNodeAddrs (n : Nat) : List (NodeAddr n) :=
  .sentinel :: (List.finRange n).map NodeAddr.procNode

/-- Every `NodeAddr n` occurs in `allNodeAddrs n`. -/
theorem mem_allNodeAddrs {n : Nat} (a : NodeAddr n) : a ∈ allNodeAddrs n := by
  cases a with
  | sentinel => exact List.mem_cons_self
  | procNode p =>
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩)

/-- Shared memory objects accessed by Algorithm 1: `tail`, the `n + 1` shared queue nodes, and the
`n` per-process Boolean spin variables `go_p`. -/
inductive JJ18Obj (n : Nat) where
  | tail
  | node (a : NodeAddr n)
  | go (p : Fin n)
  deriving DecidableEq, Repr

/-- Equivalence between `JJ18Obj n` and `Option (NodeAddr n ⊕ Fin n)`. -/
def jj18ObjEquiv (n : Nat) : JJ18Obj n ≃ Option (NodeAddr n ⊕ Fin n) where
  toFun := fun
    | .tail => none
    | .node a => some (.inl a)
    | .go p => some (.inr p)
  invFun := fun
    | none => .tail
    | some (.inl a) => .node a
    | some (.inr p) => .go p
  left_inv := fun o => by cases o <;> rfl
  right_inv := fun x => by
    cases x with
    | none => rfl
    | some s => cases s <;> rfl

/-- Finite type instance for `JJ18Obj n`. -/
instance instFintypeJJ18Obj (n : Nat) : Fintype (JJ18Obj n) :=
  Fintype.ofEquiv (Option (NodeAddr n ⊕ Fin n)) (jj18ObjEquiv n).symm

/-- Exact count of shared objects in Algorithm 1: `1 + (n + 1) + n = 2 * n + 2`. -/
theorem fintype_card_jj18Obj (n : Nat) : Fintype.card (JJ18Obj n) = 2 * n + 2 := by
  rw [Fintype.card_congr (jj18ObjEquiv n)]
  simp [Fintype.card_option, Fintype.card_sum, fintype_card_nodeAddr, Fintype.card_fin]
  omega

/-- Values storable in a shared node word or local return variable `v_p`: `nil`, `token`, a shared
node address, or the address `&go_p` of a process's Boolean spin variable. -/
inductive NodeVal (n : Nat) where
  | nil
  | token
  | nodeAddr (a : NodeAddr n)
  | goAddr (p : Fin n)
  deriving DecidableEq, Repr

/-- Program counter labels corresponding to the 11 numbered shared-memory lines of Algorithm 1.
Line 1 is the Remainder / Try entry point, Lines 2–6 are the Try doorway and waiting room,
Line 7 is Critical Section / Exit entry, Line 8 is Exit wake-up, and Lines 9–11 are Abort. -/
inductive PC where
  | line1
  | line2
  | line3
  | line4
  | line5
  | line6
  | line7
  | line8
  | line9
  | line10
  | line11
  deriving DecidableEq, Repr

/-- Numeric line index `1..11` of a program counter value. -/
def PC.toNat : PC → Nat
  | .line1 => 1
  | .line2 => 2
  | .line3 => 3
  | .line4 => 4
  | .line5 => 5
  | .line6 => 6
  | .line7 => 7
  | .line8 => 8
  | .line9 => 9
  | .line10 => 10
  | .line11 => 11

/-- Predicate for the Try waiting room (`PC ∈ {3, 4, 5, 6}`). -/
def PC.inWaitRoom : PC → Bool
  | .line3 | .line4 | .line5 | .line6 => true
  | _ => false

/-- Predicate for the Try waiting room or CS/Exit entry (`PC ∈ {3, 4, 5, 6, 7}`). -/
def PC.inWaitOrCS : PC → Bool
  | .line3 | .line4 | .line5 | .line6 | .line7 => true
  | _ => false

/-- Predicate for active queue-body lines (`PC ∈ {3, 4, 5, 6, 7, 9, 10}`) in invariant `I_7`. -/
def PC.inQueueActive : PC → Bool
  | .line3 | .line4 | .line5 | .line6 | .line7 | .line9 | .line10 => true
  | _ => false

/-- Predicate for Try-section lines outside Remainder (`PC ∈ {2, 3, 4, 5, 6}`) where an abort
signal from the environment is latched. -/
def PC.inTryPostLine1 : PC → Bool
  | .line2 | .line3 | .line4 | .line5 | .line6 => true
  | _ => false

/-- Predicate for the while-loop lines (`PC ∈ {4, 5, 6}`) with non-positive amortized RMR cost. -/
def PC.inWhileLoop : PC → Bool
  | .line4 | .line5 | .line6 => true
  | _ => false

/-- Global configuration of Algorithm 1 for `n` processes, combining shared memory (`tail`,
`nodeVal`, `go`), per-process local variables (`pc`, `mynode`, `pred`, `v`, `abortFlag`),
CC cache validity of `go_p` in `p`'s local cache (`cached`), and first-join tracking (`joined`). -/
structure JJ18Cfg (n : Nat) where
  -- Shared `tail` register holding the address of the last node in the queue.
  tail : NodeAddr n
  -- Contents of each shared node word (`sentinel` and `procNode p`).
  nodeVal : NodeAddr n → NodeVal n
  -- Shared Boolean spin variable `go_p` for each process `p`.
  go : Fin n → Bool
  -- Current program counter of each process `p`.
  pc : Fin n → PC
  -- Local variable `mynode_p` holding the address of the node currently owned by `p`.
  mynode : Fin n → NodeAddr n
  -- Local variable `pred_p` holding the address of `p`'s predecessor node.
  pred : Fin n → NodeAddr n
  -- Local variable `v_p` holding the last FAS return value of `p`.
  v : Fin n → NodeVal n
  -- Latched abort signal received from the environment while `p` is in Try.
  abortFlag : Fin n → Bool
  -- Whether `go_p` currently resides in `p`'s local cache in the CC model.
  cached : Fin n → Bool
  -- Whether process `p` has executed at least one step (joined the protocol).
  joined : Fin n → Bool

/-- Decidable equality for `JJ18Cfg n`, implemented directly via `allNodeAddrs` and `Fin`
quantification so concrete configurations reduce quickly under `decide`. -/
instance instDecidableEqJJ18Cfg (n : Nat) : DecidableEq (JJ18Cfg n) := fun c1 c2 =>
  let hEq :
      (c1.tail = c2.tail ∧
        (∀ a ∈ allNodeAddrs n, c1.nodeVal a = c2.nodeVal a) ∧
        (∀ p : Fin n, c1.go p = c2.go p) ∧
        (∀ p : Fin n, c1.pc p = c2.pc p) ∧
        (∀ p : Fin n, c1.mynode p = c2.mynode p) ∧
        (∀ p : Fin n, c1.pred p = c2.pred p) ∧
        (∀ p : Fin n, c1.v p = c2.v p) ∧
        (∀ p : Fin n, c1.abortFlag p = c2.abortFlag p) ∧
        (∀ p : Fin n, c1.cached p = c2.cached p) ∧
        (∀ p : Fin n, c1.joined p = c2.joined p)) ↔ c1 = c2 := by
    constructor
    · rintro ⟨ht, hnv, hgo, hpc, hmn, hpr, hv, hab, hca, hjo⟩
      rcases c1 with ⟨t1, nv1, go1, pc1, mn1, pr1, v1, af1, ca1, jo1⟩
      rcases c2 with ⟨t2, nv2, go2, pc2, mn2, pr2, v2, af2, ca2, jo2⟩
      simp only at ht hnv hgo hpc hmn hpr hv hab hca hjo
      have hnv' : nv1 = nv2 := funext fun a => hnv a (mem_allNodeAddrs a)
      have hgo' : go1 = go2 := funext hgo
      have hpc' : pc1 = pc2 := funext hpc
      have hmn' : mn1 = mn2 := funext hmn
      have hpr' : pr1 = pr2 := funext hpr
      have hv' : v1 = v2 := funext hv
      have hab' : af1 = af2 := funext hab
      have hca' : ca1 = ca2 := funext hca
      have hjo' : jo1 = jo2 := funext hjo
      subst ht hnv' hgo' hpc' hmn' hpr' hv' hab' hca' hjo'
      rfl
    · rintro rfl
      exact ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  decidable_of_iff _ hEq

/-- Initial configuration of Algorithm 1: `sentinel` holds `token`, `tail = &sentinel`,
each `node_p = nil`, `go_p = false`, `pc_p = line1`, `mynode_p = pred_p = &node_p`,
`v_p = nil`, `abortFlag_p = false`, `cached_p = false`, and `joined_p = false`. -/
def initCfg (n : Nat) : JJ18Cfg n where
  tail := .sentinel
  nodeVal := fun
    | .sentinel => .token
    | .procNode _ => .nil
  go := fun _ => false
  pc := fun _ => .line1
  mynode := fun p => .procNode p
  pred := fun p => .procNode p
  v := fun _ => .nil
  abortFlag := fun _ => false
  cached := fun _ => false
  joined := fun _ => false

/-! ## Section 2: DSM Partition Ownership and Step Events -/

/-- A DSM memory partition assigns each shared object to the local memory of an optional owner
process. A partition is valid for Algorithm 1 iff every `go_p` resides in `p`'s own partition. -/
def ValidDsmOwner {n : Nat} (owner : JJ18Obj n → Option (Fin n)) : Prop :=
  ∀ p : Fin n, owner (.go p) = some p

/-- Concrete DSM partition assigning `go_p` and `node_p` to process `p`'s local partition, and
`sentinel` and `tail` to process `0` when `0 < n` (or unowned when `n = 0`). Every shared variable
resides permanently in a real processor's partition whenever `0 < n`. -/
def defaultDsmOwner (n : Nat) : JJ18Obj n → Option (Fin n)
  | .go p => some p
  | .node (.procNode p) => some p
  | .node .sentinel => if h : 0 < n then some ⟨0, h⟩ else none
  | .tail => if h : 0 < n then some ⟨0, h⟩ else none

/-- `defaultDsmOwner n` satisfies `ValidDsmOwner`. -/
theorem defaultDsmOwner_valid (n : Nat) : ValidDsmOwner (defaultDsmOwner n) :=
  fun _ => rfl

/-- DSM RMR cost of process `p` accessing object `obj` under partition `owner`: `0` if `obj`
resides in `p`'s partition (`owner obj = some p`), and `1` otherwise. -/
def dsmAccessCost {n : Nat} (owner : JJ18Obj n → Option (Fin n))
    (p : Fin n) (obj : JJ18Obj n) : Nat :=
  if owner obj = some p then 0 else 1

/-- Any DSM access by `p` on `go_p` costs `0` RMRs under any valid DSM partition. -/
theorem dsmAccessCost_go_self {n : Nat} {owner : JJ18Obj n → Option (Fin n)}
    (hvalid : ValidDsmOwner owner) (p : Fin n) :
    dsmAccessCost owner p (.go p) = 0 := by
  simp [dsmAccessCost, hvalid p]

/-- Any DSM access costs at most `1` RMR. -/
theorem dsmAccessCost_le_one {n : Nat} (owner : JJ18Obj n → Option (Fin n))
    (p : Fin n) (obj : JJ18Obj n) :
    dsmAccessCost owner p obj ≤ 1 := by
  unfold dsmAccessCost
  split_ifs <;> omega

/-- High-level diagnostic classification of an atomic step for attempt/CS/exit/abort tracking. -/
inductive StepEvent (n : Nat) where
  | startAttempt (p : Fin n)
  | finishDoorway (p : Fin n)
  | enterCS (p : Fin n)
  | abortToExit (p : Fin n)
  | completeExit (p : Fin n)
  | completeAbort (p : Fin n)
  | abortSignal (p : Fin n)
  | internalStep (p : Fin n)
  deriving DecidableEq, Repr

/-- Complete output of a single atomic scheduling action in Algorithm 1: next configuration,
optional shared-memory step (present on every `.step p`, absent on `.abort p`), CC RMR cost,
whether an attempt was initiated (`pc p = line1`), whether CS was entered, and event tag. -/
structure StepOutcome (n : Nat) where
  -- Configuration immediately after the action.
  cfg' : JJ18Cfg n
  -- Shared-memory operation performed, if any (`none` for environment abort signals).
  sharedStep : Option (SharedStep (Fin n) (JJ18Obj n))
  -- Real CC RMR cost incurred by this action (`0` or `1`).
  ccCost : Nat
  -- Whether this action initiated a new attempt (i.e., `.step p` at Line 1).
  startedAttempt : Bool
  -- Whether this action moved `p` into the critical section (Lines 3 or 6 observing `token`
  -- without aborting).
  enteredCS : Bool
  -- High-level event classification.
  event : StepEvent n

/-- DSM RMR cost of a `StepOutcome` under partition `owner`. -/
def StepOutcome.dsmCost {n : Nat} (owner : JJ18Obj n → Option (Fin n))
    (out : StepOutcome n) : Nat :=
  match out.sharedStep with
  | none => 0
  | some s => dsmAccessCost owner s.proc s.obj

/-! ## Section 3: Exact 11-Line Algorithm 1 Operational Semantics -/

/-- Shared body of Lines `3` and `6` of Algorithm 1: atomically performs
`v_p ← FAS(*pred_p, &go_p)`, then applies the local while-loop check (`token → 7`,
`nodeAddr prev → pred_p := prev; 6`, `{nil, &go_p} → 4`), diverting to Line `9` (or Line `7`
on `token`) if `abortFlag p = true`. -/
def stepFASPred {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) : StepOutcome n :=
  let pAddr := cfg.pred p
  let oldVal := cfg.nodeVal pAddr
  let nodeVal' := Function.update cfg.nodeVal pAddr (.goAddr p)
  let v' := Function.update cfg.v p oldVal
  let af' := Function.update cfg.abortFlag p false
  let joined' := Function.update cfg.joined p true
  match oldVal with
  | .token =>
    { cfg' := { cfg with
        nodeVal := nodeVal'
        v := v'
        pc := Function.update cfg.pc p .line7
        abortFlag := af'
        joined := joined' }
      sharedStep := some ⟨p, .node pAddr, .update⟩
      ccCost := 1
      startedAttempt := false
      enteredCS := !cfg.abortFlag p
      event := if cfg.abortFlag p then .abortToExit p else .enterCS p }
  | .nodeAddr prevAddr =>
    let nextPC : PC := if cfg.abortFlag p then .line9 else .line6
    { cfg' := { cfg with
        nodeVal := nodeVal'
        v := v'
        pred := Function.update cfg.pred p prevAddr
        pc := Function.update cfg.pc p nextPC
        abortFlag := af'
        joined := joined' }
      sharedStep := some ⟨p, .node pAddr, .update⟩
      ccCost := 1
      startedAttempt := false
      enteredCS := false
      event := .internalStep p }
  | .nil =>
    let nextPC : PC := if cfg.abortFlag p then .line9 else .line4
    { cfg' := { cfg with
        nodeVal := nodeVal'
        v := v'
        pc := Function.update cfg.pc p nextPC
        abortFlag := af'
        joined := joined' }
      sharedStep := some ⟨p, .node pAddr, .update⟩
      ccCost := 1
      startedAttempt := false
      enteredCS := false
      event := .internalStep p }
  | .goAddr q =>
    let nextPC : PC :=
      if cfg.abortFlag p then .line9 else if q = p then .line4 else .line6
    { cfg' := { cfg with
        nodeVal := nodeVal'
        v := v'
        pc := Function.update cfg.pc p nextPC
        abortFlag := af'
        joined := joined' }
      sharedStep := some ⟨p, .node pAddr, .update⟩
      ccCost := 1
      startedAttempt := false
      enteredCS := false
      event := .internalStep p }

/-- Execute one atomic step of process `p` from configuration `cfg` according to Algorithm 1.
Lines `1..11` execute their exact shared-memory instruction and associated local actions atomically;
if `abortFlag p` is latched at Lines `3, 4, 5, 6`, `p` jumps to Line `9` (or Line `7` if Line `3`
or `6` observed `token`), clearing `abortFlag p`. -/
def stepProc {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) : StepOutcome n :=
  let joined' := Function.update cfg.joined p true
  match cfg.pc p with
  | .line1 =>
    -- Line 1: `if FAS(*mynode_p, nil) ≠ pred_p then goto 2 else goto 3`
    let addr := cfg.mynode p
    let oldVal := cfg.nodeVal addr
    let nextPC : PC := if oldVal ≠ .nodeAddr (cfg.pred p) then .line2 else .line3
    { cfg' := { cfg with
        nodeVal := Function.update cfg.nodeVal addr .nil
        pc := Function.update cfg.pc p nextPC
        joined := joined' }
      sharedStep := some ⟨p, .node addr, .update⟩
      ccCost := 1
      startedAttempt := true
      enteredCS := false
      event := .startAttempt p }
  | .line2 =>
    -- Line 2: `pred_p ← FAS(tail, mynode_p); goto 3`
    { cfg' := { cfg with
        tail := cfg.mynode p
        pred := Function.update cfg.pred p cfg.tail
        pc := Function.update cfg.pc p .line3
        joined := joined' }
      sharedStep := some ⟨p, .tail, .update⟩
      ccCost := 1
      startedAttempt := false
      enteredCS := false
      event := .finishDoorway p }
  | .line3 => stepFASPred cfg p
  | .line4 =>
    -- Line 4: `wait till go_p = true` (read `go_p`, bringing `go_p` into `p`'s cache in CC)
    let cost : Nat := if cfg.cached p then 0 else 1
    let nextPC : PC :=
      if cfg.abortFlag p then .line9 else if cfg.go p then .line5 else .line4
    { cfg' := { cfg with
        pc := Function.update cfg.pc p nextPC
        abortFlag := Function.update cfg.abortFlag p false
        cached := Function.update cfg.cached p true
        joined := joined' }
      sharedStep := some ⟨p, .go p, .read⟩
      ccCost := cost
      startedAttempt := false
      enteredCS := false
      event := .internalStep p }
  | .line5 =>
    -- Line 5: `go_p ← false` (write `go_p`, invalidating `go_p` in all caches in CC)
    let nextPC : PC := if cfg.abortFlag p then .line9 else .line6
    { cfg' := { cfg with
        go := Function.update cfg.go p false
        pc := Function.update cfg.pc p nextPC
        abortFlag := Function.update cfg.abortFlag p false
        cached := Function.update cfg.cached p false
        joined := joined' }
      sharedStep := some ⟨p, .go p, .update⟩
      ccCost := 1
      startedAttempt := false
      enteredCS := false
      event := .internalStep p }
  | .line6 => stepFASPred cfg p
  | .line7 =>
    -- Line 7: `v_p ← FAS(*mynode_p, token); mynode_p ← pred_p; if v_p ≠ nil then 8 else 1`
    let mAddr := cfg.mynode p
    let oldVal := cfg.nodeVal mAddr
    let nextPC : PC := if oldVal ≠ .nil then .line8 else .line1
    { cfg' := { cfg with
        nodeVal := Function.update cfg.nodeVal mAddr .token
        mynode := Function.update cfg.mynode p (cfg.pred p)
        v := Function.update cfg.v p oldVal
        pc := Function.update cfg.pc p nextPC
        abortFlag := Function.update cfg.abortFlag p false
        joined := joined' }
      sharedStep := some ⟨p, .node mAddr, .update⟩
      ccCost := 1
      startedAttempt := false
      enteredCS := false
      event := if oldVal ≠ .nil then .internalStep p else .completeExit p }
  | .line8 =>
    -- Line 8: `*v_p ← true; goto 1` (by `I_11`, `v_p = &go_q` for some `q`)
    match cfg.v p with
    | .goAddr q =>
      { cfg' := { cfg with
          go := Function.update cfg.go q true
          cached := Function.update cfg.cached q false
          pc := Function.update cfg.pc p .line1
          abortFlag := Function.update cfg.abortFlag p false
          joined := joined' }
        sharedStep := some ⟨p, .go q, .update⟩
        ccCost := 1
        startedAttempt := false
        enteredCS := false
        event := .completeExit p }
    | _ =>
      { cfg' := { cfg with
          pc := Function.update cfg.pc p .line1
          abortFlag := Function.update cfg.abortFlag p false
          joined := joined' }
        sharedStep := some ⟨p, .go p, .update⟩
        ccCost := 1
        startedAttempt := false
        enteredCS := false
        event := .completeExit p }
  | .line9 =>
    -- Line 9: `v_p ← FAS(*pred_p, nil); if v_p = token then 7 else ... goto 10`
    let pAddr := cfg.pred p
    let oldVal := cfg.nodeVal pAddr
    let nodeVal' := Function.update cfg.nodeVal pAddr .nil
    let v' := Function.update cfg.v p oldVal
    let af' := Function.update cfg.abortFlag p false
    match oldVal with
    | .token =>
      { cfg' := { cfg with
          nodeVal := nodeVal'
          v := v'
          pc := Function.update cfg.pc p .line7
          abortFlag := af'
          joined := joined' }
        sharedStep := some ⟨p, .node pAddr, .update⟩
        ccCost := 1
        startedAttempt := false
        enteredCS := false
        event := .abortToExit p }
    | .nodeAddr prevAddr =>
      { cfg' := { cfg with
          nodeVal := nodeVal'
          v := v'
          pred := Function.update cfg.pred p prevAddr
          pc := Function.update cfg.pc p .line10
          abortFlag := af'
          joined := joined' }
        sharedStep := some ⟨p, .node pAddr, .update⟩
        ccCost := 1
        startedAttempt := false
        enteredCS := false
        event := .internalStep p }
    | _ =>
      { cfg' := { cfg with
          nodeVal := nodeVal'
          v := v'
          pc := Function.update cfg.pc p .line10
          abortFlag := af'
          joined := joined' }
        sharedStep := some ⟨p, .node pAddr, .update⟩
        ccCost := 1
        startedAttempt := false
        enteredCS := false
        event := .internalStep p }
  | .line10 =>
    -- Line 10: `if (v_p ← FAS(*mynode_p, pred_p)) ≠ nil then goto 11 else goto 1`
    let mAddr := cfg.mynode p
    let oldVal := cfg.nodeVal mAddr
    let nextPC : PC := if oldVal ≠ .nil then .line11 else .line1
    { cfg' := { cfg with
        nodeVal := Function.update cfg.nodeVal mAddr (.nodeAddr (cfg.pred p))
        v := Function.update cfg.v p oldVal
        pc := Function.update cfg.pc p nextPC
        abortFlag := Function.update cfg.abortFlag p false
        joined := joined' }
      sharedStep := some ⟨p, .node mAddr, .update⟩
      ccCost := 1
      startedAttempt := false
      enteredCS := false
      event := if oldVal ≠ .nil then .internalStep p else .completeAbort p }
  | .line11 =>
    -- Line 11: `*v_p ← true; goto 1` (by `I_11`, `v_p = &go_q` for some `q`)
    match cfg.v p with
    | .goAddr q =>
      { cfg' := { cfg with
          go := Function.update cfg.go q true
          cached := Function.update cfg.cached q false
          pc := Function.update cfg.pc p .line1
          abortFlag := Function.update cfg.abortFlag p false
          joined := joined' }
        sharedStep := some ⟨p, .go q, .update⟩
        ccCost := 1
        startedAttempt := false
        enteredCS := false
        event := .completeAbort p }
    | _ =>
      { cfg' := { cfg with
          pc := Function.update cfg.pc p .line1
          abortFlag := Function.update cfg.abortFlag p false
          joined := joined' }
        sharedStep := some ⟨p, .go p, .update⟩
        ccCost := 1
        startedAttempt := false
        enteredCS := false
        event := .completeAbort p }

/-- Execute one scheduling action from `EghbaliW18SignalModelCore.SchedAct n`:
- `.step p` executes one atomic step of `p` via `stepProc`;
- `.abort p` delivers an abort signal to `p`, latching `abortFlag p := true` whenever `p` is in
  the Try section outside Remainder (`PC ∈ {2, 3, 4, 5, 6}`) with `0` shared operations and `0`
  RMRs. -/
def stepAct {n : Nat} (cfg : JJ18Cfg n) : SchedAct n → StepOutcome n
  | .step p => stepProc cfg p
  | .abort p =>
    let af' := if (cfg.pc p).inTryPostLine1 then Function.update cfg.abortFlag p true
      else cfg.abortFlag
    { cfg' := { cfg with abortFlag := af' }
      sharedStep := none
      ccCost := 0
      startedAttempt := false
      enteredCS := false
      event := .abortSignal p }

/-- Execute a finite schedule `σ : Schedule n` starting from configuration `cfg`. -/
def execCfg {n : Nat} (cfg : JJ18Cfg n) : Schedule n → JJ18Cfg n
  | [] => cfg
  | a :: σ => execCfg (stepAct cfg a).cfg' σ

/-- Extract the `AspnesHT18AbortableLockCore.SharedStep` history of schedule `σ` from `cfg`. -/
def execSharedSteps {n : Nat} (cfg : JJ18Cfg n) : Schedule n → List (SharedStep (Fin n) (JJ18Obj n))
  | [] => []
  | a :: σ =>
    let out := stepAct cfg a
    match out.sharedStep with
    | none => execSharedSteps out.cfg' σ
    | some s => s :: execSharedSteps out.cfg' σ

/-- Extract the high-level `StepEvent` trace of schedule `σ` from `cfg`. -/
def execEvents {n : Nat} (cfg : JJ18Cfg n) : Schedule n → List (StepEvent n)
  | [] => []
  | a :: σ =>
    let out := stepAct cfg a
    out.event :: execEvents out.cfg' σ

/-- Total CC RMRs incurred during schedule `σ` starting from `cfg`. -/
def totalRMR_CC_from {n : Nat} (cfg : JJ18Cfg n) : Schedule n → Nat
  | [] => 0
  | a :: σ =>
    let out := stepAct cfg a
    out.ccCost + totalRMR_CC_from out.cfg' σ

/-- Total DSM RMRs incurred during schedule `σ` starting from `cfg` under partition `owner`. -/
def totalRMR_DSM_from {n : Nat} (owner : JJ18Obj n → Option (Fin n))
    (cfg : JJ18Cfg n) : Schedule n → Nat
  | [] => 0
  | a :: σ =>
    let out := stepAct cfg a
    out.dsmCost owner + totalRMR_DSM_from owner out.cfg' σ

/-- Total number of attempts initiated (executions of Line 1) during schedule `σ` from `cfg`. -/
def totalAttempts_from {n : Nat} (cfg : JJ18Cfg n) : Schedule n → Nat
  | [] => 0
  | a :: σ =>
    let out := stepAct cfg a
    (if out.startedAttempt then 1 else 0) + totalAttempts_from out.cfg' σ

/-- Total CC RMRs of schedule `σ` starting from `initCfg n`. -/
def totalRMR_CC {n : Nat} (σ : Schedule n) : Nat :=
  totalRMR_CC_from (initCfg n) σ

/-- Total DSM RMRs of schedule `σ` starting from `initCfg n` under partition `owner`. -/
def totalRMR_DSM {n : Nat} (owner : JJ18Obj n → Option (Fin n)) (σ : Schedule n) : Nat :=
  totalRMR_DSM_from owner (initCfg n) σ

/-- Total attempts initiated during schedule `σ` starting from `initCfg n`. -/
def totalAttempts {n : Nat} (σ : Schedule n) : Nat :=
  totalAttempts_from (initCfg n) σ

/-- Reachability predicate: `cfg` is reachable from `initCfg n` by some finite schedule `σ`. -/
def Reachable {n : Nat} (cfg : JJ18Cfg n) : Prop :=
  ∃ σ : Schedule n, execCfg (initCfg n) σ = cfg

/-- A schedule is abort-free if it contains no `.abort p` environment signals. -/
def AbortFree {n : Nat} (σ : Schedule n) : Prop :=
  ∀ a ∈ σ, ∀ p : Fin n, a ≠ .abort p

/-- Count of `.step p` actions taken by process `p` in schedule `σ`, expressed directly through
`EghbaliW18SignalModelCore.projSched`. -/
def procStepCount {n : Nat} (p : Fin n) (σ : Schedule n) : Nat :=
  ((projSched {p} σ).filter (fun a => decide (a = .step p))).length

/-- Number of processes that have joined the protocol in configuration `cfg`. -/
def joinedCount {n : Nat} (cfg : JJ18Cfg n) : Nat :=
  (Finset.univ.filter (fun p : Fin n => cfg.joined p = true)).card

/-! ## Section 4: Concatenation, Projection, and Schedule Decomposition Lemmas -/

/-- `execCfg` distributes over schedule concatenation. -/
@[simp]
theorem execCfg_append {n : Nat} (cfg : JJ18Cfg n) (σ₁ σ₂ : Schedule n) :
    execCfg cfg (σ₁ ++ σ₂) = execCfg (execCfg cfg σ₁) σ₂ := by
  induction σ₁ generalizing cfg with
  | nil => rfl
  | cons a σ₁ ih => exact ih (stepAct cfg a).cfg'

/-- `execSharedSteps` distributes over schedule concatenation. -/
@[simp]
theorem execSharedSteps_append {n : Nat} (cfg : JJ18Cfg n) (σ₁ σ₂ : Schedule n) :
    execSharedSteps cfg (σ₁ ++ σ₂) =
      execSharedSteps cfg σ₁ ++ execSharedSteps (execCfg cfg σ₁) σ₂ := by
  induction σ₁ generalizing cfg with
  | nil => rfl
  | cons a σ₁ ih =>
    simp only [List.cons_append, execSharedSteps, execCfg]
    cases h : (stepAct cfg a).sharedStep with
    | none => exact ih (stepAct cfg a).cfg'
    | some s => simp [ih (stepAct cfg a).cfg']

/-- `execEvents` distributes over schedule concatenation. -/
@[simp]
theorem execEvents_append {n : Nat} (cfg : JJ18Cfg n) (σ₁ σ₂ : Schedule n) :
    execEvents cfg (σ₁ ++ σ₂) =
      execEvents cfg σ₁ ++ execEvents (execCfg cfg σ₁) σ₂ := by
  induction σ₁ generalizing cfg with
  | nil => rfl
  | cons a σ₁ ih => simp [execEvents, execCfg, ih]

/-- `totalRMR_CC_from` is additive over schedule concatenation. -/
@[simp]
theorem totalRMR_CC_from_append {n : Nat} (cfg : JJ18Cfg n) (σ₁ σ₂ : Schedule n) :
    totalRMR_CC_from cfg (σ₁ ++ σ₂) =
      totalRMR_CC_from cfg σ₁ + totalRMR_CC_from (execCfg cfg σ₁) σ₂ := by
  induction σ₁ generalizing cfg with
  | nil => simp [totalRMR_CC_from, execCfg]
  | cons a σ₁ ih =>
    simp [totalRMR_CC_from, execCfg, ih, Nat.add_assoc]

/-- `totalRMR_DSM_from` is additive over schedule concatenation. -/
@[simp]
theorem totalRMR_DSM_from_append {n : Nat} (owner : JJ18Obj n → Option (Fin n))
    (cfg : JJ18Cfg n) (σ₁ σ₂ : Schedule n) :
    totalRMR_DSM_from owner cfg (σ₁ ++ σ₂) =
      totalRMR_DSM_from owner cfg σ₁ + totalRMR_DSM_from owner (execCfg cfg σ₁) σ₂ := by
  induction σ₁ generalizing cfg with
  | nil => simp [totalRMR_DSM_from, execCfg]
  | cons a σ₁ ih =>
    simp [totalRMR_DSM_from, execCfg, ih, Nat.add_assoc]

/-- `totalAttempts_from` is additive over schedule concatenation. -/
@[simp]
theorem totalAttempts_from_append {n : Nat} (cfg : JJ18Cfg n) (σ₁ σ₂ : Schedule n) :
    totalAttempts_from cfg (σ₁ ++ σ₂) =
      totalAttempts_from cfg σ₁ + totalAttempts_from (execCfg cfg σ₁) σ₂ := by
  induction σ₁ generalizing cfg with
  | nil => simp [totalAttempts_from, execCfg]
  | cons a σ₁ ih =>
    simp [totalAttempts_from, execCfg, ih, Nat.add_assoc]

/-- The initial configuration is reachable. -/
theorem reachable_init (n : Nat) : Reachable (initCfg n) :=
  ⟨[], rfl⟩

/-- Reachability is closed under a single scheduling action. -/
theorem Reachable.step {n : Nat} {cfg : JJ18Cfg n} (h : Reachable cfg) (a : SchedAct n) :
    Reachable (stepAct cfg a).cfg' := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ ++ [a], ?_⟩
  simp [execCfg]

/-- Reachability is closed under arbitrary finite schedule suffixes. -/
theorem Reachable.exec {n : Nat} {cfg : JJ18Cfg n} (h : Reachable cfg) (σ : Schedule n) :
    Reachable (execCfg cfg σ) := by
  obtain ⟨σ₀, rfl⟩ := h
  exact ⟨σ₀ ++ σ, execCfg_append (initCfg n) σ₀ σ⟩

/-- Helper: `stepFASPred cfg q` leaves every local variable of `p ≠ q` unchanged. -/
theorem stepFASPred_other_locals {n : Nat} (cfg : JJ18Cfg n) {p q : Fin n} (hne : q ≠ p) :
    let cfg' := (stepFASPred cfg q).cfg'
    cfg'.pc p = cfg.pc p ∧
      cfg'.mynode p = cfg.mynode p ∧
      cfg'.pred p = cfg.pred p ∧
      cfg'.v p = cfg.v p ∧
      cfg'.abortFlag p = cfg.abortFlag p ∧
      cfg'.joined p = cfg.joined p := by
  have hne' : p ≠ q := hne.symm
  dsimp only [stepFASPred]
  cases cfg.nodeVal (cfg.pred q) <;> simp [hne']

/-- Every step by a process `q ≠ p` leaves `p`'s program counter, `mynode`, `pred`, `v`,
`abortFlag`, and `joined` state unchanged. -/
theorem stepProc_other_locals {n : Nat} (cfg : JJ18Cfg n) {p q : Fin n} (hne : q ≠ p) :
    let cfg' := (stepProc cfg q).cfg'
    cfg'.pc p = cfg.pc p ∧
      cfg'.mynode p = cfg.mynode p ∧
      cfg'.pred p = cfg.pred p ∧
      cfg'.v p = cfg.v p ∧
      cfg'.abortFlag p = cfg.abortFlag p ∧
      cfg'.joined p = cfg.joined p := by
  have hne' : p ≠ q := hne.symm
  dsimp only [stepProc]
  cases cfg.pc q
  · simp [hne']
  · simp [hne']
  · exact stepFASPred_other_locals cfg hne
  · simp [hne']
  · simp [hne']
  · exact stepFASPred_other_locals cfg hne
  · simp [hne']
  · cases cfg.v q <;> simp [hne']
  · cases cfg.nodeVal (cfg.pred q) <;> simp [hne']
  · simp [hne']
  · cases cfg.v q <;> simp [hne']

/-- An abort signal to `q ≠ p` leaves all local fields of `p` unchanged. -/
theorem stepAct_abort_other {n : Nat} (cfg : JJ18Cfg n) {p q : Fin n} (hne : q ≠ p) :
    let cfg' := (stepAct cfg (.abort q)).cfg'
    cfg'.pc p = cfg.pc p ∧
      cfg'.mynode p = cfg.mynode p ∧
      cfg'.pred p = cfg.pred p ∧
      cfg'.v p = cfg.v p ∧
      cfg'.abortFlag p = cfg.abortFlag p ∧
      cfg'.joined p = cfg.joined p := by
  have hne' : p ≠ q := hne.symm
  dsimp only [stepAct]
  cases (cfg.pc q).inTryPostLine1 <;> simp [hne']

/-- If `p ∉ schedStepProcs σ` (using `EghbaliW18SignalModelCore.schedStepProcs`), then `p`'s
program counter, `mynode`, `pred`, `v`, and `joined` status are unchanged across `σ`. -/
theorem execCfg_unchanged_of_not_mem_schedStepProcs {n : Nat} (cfg : JJ18Cfg n)
    (σ : Schedule n) {p : Fin n} (hp : p ∉ schedStepProcs σ) :
    (execCfg cfg σ).pc p = cfg.pc p ∧
      (execCfg cfg σ).mynode p = cfg.mynode p ∧
      (execCfg cfg σ).pred p = cfg.pred p ∧
      (execCfg cfg σ).v p = cfg.v p ∧
      (execCfg cfg σ).joined p = cfg.joined p := by
  induction σ generalizing cfg with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons a σ ih =>
    cases a with
    | step q =>
      simp only [schedStepProcs, Finset.mem_insert, not_or] at hp
      have hne : q ≠ p := fun h => hp.1 h.symm
      have hloc := stepProc_other_locals cfg hne
      have hrec := ih (stepProc cfg q).cfg' hp.2
      exact ⟨hrec.1.trans hloc.1, hrec.2.1.trans hloc.2.1, hrec.2.2.1.trans hloc.2.2.1,
        hrec.2.2.2.1.trans hloc.2.2.2.1, hrec.2.2.2.2.trans hloc.2.2.2.2.2⟩
    | abort q =>
      simp only [schedStepProcs] at hp
      have hrec := ih (stepAct cfg (.abort q)).cfg' hp
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩

/-- `procStepCount` on `[]` is `0`. -/
@[simp]
theorem procStepCount_nil {n : Nat} (p : Fin n) : procStepCount p [] = 0 := rfl

/-- `procStepCount` on `a :: σ` increments by `1` iff `a = .step p`. -/
theorem procStepCount_cons {n : Nat} (p : Fin n) (a : SchedAct n) (σ : Schedule n) :
    procStepCount p (a :: σ) = (if a = .step p then 1 else 0) + procStepCount p σ := by
  unfold procStepCount projSched
  cases a with
  | step q =>
    by_cases h : q = p
    · subst h
      simp [schedProc]
      omega
    · simp [schedProc, h]
  | abort q =>
    by_cases h : q = p
    · subst h
      simp [schedProc]
    · simp [schedProc, h]

/-- `procStepCount` is additive over schedule concatenation. -/
@[simp]
theorem procStepCount_append {n : Nat} (p : Fin n) (σ₁ σ₂ : Schedule n) :
    procStepCount p (σ₁ ++ σ₂) = procStepCount p σ₁ + procStepCount p σ₂ := by
  unfold procStepCount
  rw [projSched_append, List.filter_append, List.length_append]

/-- Every process with `procStepCount p σ > 0` has a last `.step p` occurrence in `σ`, obtained
directly from `EGWZ19SignalDetectionCore.exists_last_mem_split`. -/
theorem exists_last_step_split {n : Nat} {p : Fin n} {σ : Schedule n}
    (hpos : 0 < procStepCount p σ) :
    ∃ σ₁ σ₂ : Schedule n, σ = σ₁ ++ [.step p] ++ σ₂ ∧ p ∉ schedStepProcs σ₂ := by
  have hmem : (.step p : SchedAct n) ∈ σ := by
    induction σ with
    | nil => simp [procStepCount_nil] at hpos
    | cons a σ ih =>
      rw [procStepCount_cons] at hpos
      by_cases ha : a = .step p
      · subst ha; exact List.mem_cons_self
      · simp [ha] at hpos
        exact List.mem_cons_of_mem _ (ih hpos)
  obtain ⟨σ₁, σ₂, hEq, hnot⟩ := exists_last_mem_split hmem
  refine ⟨σ₁, σ₂, hEq, ?_⟩
  intro hp
  apply hnot
  clear hEq hnot hmem hpos σ₁ σ
  induction σ₂ with
  | nil => simp [schedStepProcs] at hp
  | cons a t ih =>
    cases a with
    | step q =>
      simp only [schedStepProcs, Finset.mem_insert] at hp
      rcases hp with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ht)
    | abort q =>
      simp only [schedStepProcs] at hp
      exact List.mem_cons_of_mem _ (ih hp)

/-- `joinedCount` is bounded above by the number of processes `n`. -/
theorem joinedCount_le_n {n : Nat} (cfg : JJ18Cfg n) : joinedCount cfg ≤ n := by
  unfold joinedCount
  calc (Finset.univ.filter (fun p : Fin n => cfg.joined p = true)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- In the initial configuration, `joinedCount (initCfg n) = 0`. -/
@[simp]
theorem joinedCount_init (n : Nat) : joinedCount (initCfg n) = 0 := by
  simp [joinedCount, initCfg]

/-- Helper: `stepFASPred cfg p` sets `joined` to `Function.update cfg.joined p true`. -/
theorem stepFASPred_joined {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) :
    (stepFASPred cfg p).cfg'.joined = Function.update cfg.joined p true := by
  dsimp only [stepFASPred]
  cases cfg.nodeVal (cfg.pred p) <;> rfl

/-- Stepping process `p` sets `joined` to `Function.update cfg.joined p true`. -/
theorem stepProc_joined {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) :
    (stepProc cfg p).cfg'.joined = Function.update cfg.joined p true := by
  dsimp only [stepProc]
  cases cfg.pc p
  · rfl
  · rfl
  · exact stepFASPred_joined cfg p
  · rfl
  · rfl
  · exact stepFASPred_joined cfg p
  · rfl
  · cases cfg.v p <;> rfl
  · cases cfg.nodeVal (cfg.pred p) <;> rfl
  · rfl
  · cases cfg.v p <;> rfl

/-- Stepping process `p` increases `joinedCount` by `1` if `cfg.joined p = false`, and leaves it
unchanged if `cfg.joined p = true`. -/
theorem joinedCount_stepProc {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) :
    joinedCount (stepProc cfg p).cfg' =
      joinedCount cfg + if cfg.joined p = true then 0 else 1 := by
  unfold joinedCount
  rw [stepProc_joined]
  have hset :
      Finset.univ.filter (fun q : Fin n => Function.update cfg.joined p true q = true) =
        insert p (Finset.univ.filter (fun q : Fin n => cfg.joined q = true)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp]
  rw [hset]
  by_cases hj : cfg.joined p = true
  · have hmem : p ∈ Finset.univ.filter (fun q : Fin n => cfg.joined q = true) := by
      simp [hj]
    rw [Finset.insert_eq_of_mem hmem]
    simp [hj]
  · have hnot : p ∉ Finset.univ.filter (fun q : Fin n => cfg.joined q = true) := by
      simp [hj]
    rw [Finset.card_insert_of_notMem hnot]
    simp [hj]

/-- An abort signal does not change `joinedCount`. -/
@[simp]
theorem joinedCount_abort {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) :
    joinedCount (stepAct cfg (.abort p)).cfg' = joinedCount cfg := by
  rfl

/-- Every `stepProc cfg q` records a `SharedStep` whose acting process is `q`. -/
theorem stepProc_sharedStep_proc {n : Nat} (cfg : JJ18Cfg n) (q : Fin n)
    {s : SharedStep (Fin n) (JJ18Obj n)} (hs : (stepProc cfg q).sharedStep = some s) :
    s.proc = q := by
  dsimp only [stepProc, stepFASPred] at hs
  cases hpc : cfg.pc q <;> rw [hpc] at hs
  · simp at hs; rw [← hs]
  · simp at hs; rw [← hs]
  · cases hval : cfg.nodeVal (cfg.pred q) <;> rw [hval] at hs <;> (simp at hs; rw [← hs])
  · simp at hs; rw [← hs]
  · simp at hs; rw [← hs]
  · cases hval : cfg.nodeVal (cfg.pred q) <;> rw [hval] at hs <;> (simp at hs; rw [← hs])
  · simp at hs; rw [← hs]
  · cases hv : cfg.v q <;> rw [hv] at hs <;> (simp at hs; rw [← hs])
  · cases hval : cfg.nodeVal (cfg.pred q) <;> rw [hval] at hs <;> (simp at hs; rw [← hs])
  · simp at hs; rw [← hs]
  · cases hv : cfg.v q <;> rw [hv] at hs <;> (simp at hs; rw [← hs])

/-! ## Section 5: `Theorem 5.1` (`2n + 2` Allocate-On-Use Space Complexity) -/

/-- **Theorem 5.1 (Allocate-On-Use Space Complexity, Section 5):** Every finite execution of
Algorithm 1 accesses at most `2 * n + 2` distinct shared objects (`tail`, `sentinel`, `node_p`,
and `go_p` for `p : Fin n`), and updates at most as many. -/
theorem theorem_5_1_space_bound {n : Nat} (cfg : JJ18Cfg n) (σ : Schedule n) :
    allocateOnUpdateSpace (execSharedSteps cfg σ) ≤
      allocateOnUseSpace (execSharedSteps cfg σ) ∧
    allocateOnUseSpace (execSharedSteps cfg σ) ≤ 2 * n + 2 := by
  refine ⟨allocateOnUpdateSpace_le_allocateOnUseSpace _, ?_⟩
  calc allocateOnUseSpace (execSharedSteps cfg σ)
      ≤ Fintype.card (JJ18Obj n) := allocateOnUseSpace_le_fintype_card _
    _ = 2 * n + 2 := fintype_card_jj18Obj n

/-- Subadditivity of allocate-on-use space across concatenated Algorithm 1 schedules, derived
directly from `AspnesHT18AbortableLockCore.allocateOnUseSpace_append_le`. -/
theorem jj18_allocateOnUseSpace_append_le {n : Nat} (cfg : JJ18Cfg n) (σ₁ σ₂ : Schedule n) :
    allocateOnUseSpace (execSharedSteps cfg (σ₁ ++ σ₂)) ≤
      allocateOnUseSpace (execSharedSteps cfg σ₁) +
        allocateOnUseSpace (execSharedSteps (execCfg cfg σ₁) σ₂) := by
  rw [execSharedSteps_append]
  exact allocateOnUseSpace_append_le _ _

/-- Every shared step recorded in `execSharedSteps` belongs to a process that appears in
`schedStepProcs σ`. -/
theorem proc_mem_schedStepProcs_of_mem_execSharedSteps {n : Nat} (cfg : JJ18Cfg n)
    (σ : Schedule n) {s : SharedStep (Fin n) (JJ18Obj n)}
    (hs : s ∈ execSharedSteps cfg σ) :
    s.proc ∈ schedStepProcs σ := by
  induction σ generalizing cfg with
  | nil => simp [execSharedSteps] at hs
  | cons a σ ih =>
    cases a with
    | abort q =>
      simp only [execSharedSteps, stepAct] at hs
      exact ih _ hs
    | step q =>
      simp only [execSharedSteps, stepAct] at hs
      cases hsh : (stepProc cfg q).sharedStep with
      | none =>
        rw [hsh] at hs
        simp only [schedStepProcs, Finset.mem_insert]
        exact Or.inr (ih _ hs)
      | some s' =>
        rw [hsh] at hs
        simp only [List.mem_cons] at hs
        simp only [schedStepProcs, Finset.mem_insert]
        rcases hs with rfl | htail
        · exact Or.inl (stepProc_sharedStep_proc cfg q hsh)
        · exact Or.inr (ih _ htail)

end PNP.JayantiJ18AbortableQueueCore
