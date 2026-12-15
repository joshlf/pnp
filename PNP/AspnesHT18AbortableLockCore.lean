/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GM07SuccinctCellProbeCore
import PNP.Moore56SequentialMachineCore
import PNP.IRT22AnonElectionModelCore

/-!
# Allocate-On-Use Space Model and Monte Carlo `Lock(Γ)` Core (Aspnes–Haeupler–Tong–Woelfel, DISC 2018)

Core formalization of the per-execution allocate-on-use / allocate-on-update space complexity model
and the randomized `O(log n)`-register mutual exclusion algorithm `Lock(Γ)` from:
- James Aspnes, Bernhard Haeupler, Alexander Tong, and Philipp Woelfel,
  *Allocate-On-Use Space Complexity of Shared-Memory Algorithms*,
  32nd International Symposium on Distributed Computing (*DISC 2018*),
  LIPIcs Vol. 121, Art. 8, pp. 8:1–8:17, `doi:10.4230/LIPIcs.DISC.2018.8`.

## Main Components

1. **Allocate-On-Use vs. Allocate-On-Update Space Complexity (Sections 1.1, 2, 5):**
   - `SharedStep`: atomic asynchronous shared-memory step tagged with process, object, and operation
     kind (`OpKind.read` vs. `OpKind.update`).
   - `allocateOnUseSpace` (Definition 1): cardinality of the set of distinct objects accessed by at
     least one operation in execution `H`.
   - `allocateOnUpdateSpace` (Section 5): cardinality of the set of distinct objects receiving at
     least one update operation in `H`, always bounded above by `allocateOnUseSpace`.
2. **Operational Semantics of `Lock(Γ)` (`Figure 1`, Section 4.1):**
   - Explicit split lines `5/6` (`LockPC.line6`) separating the line-5 read of `S_{i_p} = 1` from
     the line-6 jump `i_p := 0`, together with persistent per-process sequence numbers `(some p, seq)`
     preventing ABA on auxiliary register `A` even under concurrent `unlock()` calls.
   - Atomic Cache-Coherent (CC) remote memory reference (RMR) cache tracking (`cacheValid`) and
     per-step diagnostic events (`StepEvent`).
3. **Cross-Domain Anchor Bridges:**
   - `GM07SuccinctCellProbeCore`: extracting `SharedStep` read paths from `CellProbeTree` so
     allocate-on-use space equals `(T.probedCells mem).card ≤ t` while allocate-on-update is `0`.
   - `Moore56SequentialMachineCore`: realizing `Lock(Γ)` as a `MooreMach` over `(Fin n × Bool)`
     transitions tracking critical-section occupancy vectors.
   - `IRT22AnonElectionModelCore`: extracting `SharedStep` executions from `AnonRWAlgo` schedules
     with `allocateOnUseSpace ≤ m`.
-/

set_option autoImplicit false

namespace PNP.AspnesHT18AbortableLockCore

open PNP.GM07SuccinctCellProbeCore
open PNP.Moore56SequentialMachineCore
open PNP.IRT22AnonElectionModelCore

/-! ## Section 1: Allocate-On-Use and Allocate-On-Update Space Complexity -/

/-- Classification of an atomic shared-object operation into a read-only operation (which cannot
change object state) or an update operation (which counts toward allocate-on-update space even if
its application happens not to alter state). -/
inductive OpKind
  | read
  | update
  deriving DecidableEq, Repr

/-- An atomic step in an asynchronous shared-memory execution, recording the stepping process,
the accessed shared object identifier, and whether the operation is a read or an update. -/
structure SharedStep (Proc Obj : Type) where
  -- Process executing the atomic step.
  proc : Proc
  -- Shared object accessed by the step.
  obj : Obj
  -- Whether the operation is a read or an update.
  kind : OpKind
  deriving DecidableEq, Repr

/-- The finite set of distinct shared objects accessed at least once in execution `H`. -/
def accessedObjs {Proc Obj : Type} [DecidableEq Obj] :
    List (SharedStep Proc Obj) → Finset Obj
  | [] => ∅
  | s :: H => insert s.obj (accessedObjs H)

/-- The finite set of distinct shared objects receiving at least one update in execution `H`. -/
def updatedObjs {Proc Obj : Type} [DecidableEq Obj] :
    List (SharedStep Proc Obj) → Finset Obj
  | [] => ∅
  | s :: H =>
      match s.kind with
      | .read => updatedObjs H
      | .update => insert s.obj (updatedObjs H)

/-- **Definition 1 (Section 2):** The allocate-on-use space complexity of an execution `H` is the
number of distinct shared objects on which `H` performs at least one operation. -/
def allocateOnUseSpace {Proc Obj : Type} [DecidableEq Obj]
    (H : List (SharedStep Proc Obj)) : Nat :=
  (accessedObjs H).card

/-- **Section 5 Allocate-On-Update Measure:** The allocate-on-update space complexity of an
execution `H` is the number of distinct shared objects on which `H` performs at least one update
operation. -/
def allocateOnUpdateSpace {Proc Obj : Type} [DecidableEq Obj]
    (H : List (SharedStep Proc Obj)) : Nat :=
  (updatedObjs H).card

/-- Membership characterization for `accessedObjs`. -/
theorem mem_accessedObjs_iff {Proc Obj : Type} [DecidableEq Obj]
    (H : List (SharedStep Proc Obj)) (o : Obj) :
    o ∈ accessedObjs H ↔ ∃ s ∈ H, s.obj = o := by
  induction H with
  | nil => simp [accessedObjs]
  | cons a H ih =>
    simp only [accessedObjs, Finset.mem_insert, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨s, Or.inr hs, rfl⟩
    · rintro ⟨s, rfl | hs, hobj⟩
      · exact Or.inl hobj.symm
      · exact Or.inr ⟨s, hs, hobj⟩

/-- Membership characterization for `updatedObjs`. -/
theorem mem_updatedObjs_iff {Proc Obj : Type} [DecidableEq Obj]
    (H : List (SharedStep Proc Obj)) (o : Obj) :
    o ∈ updatedObjs H ↔ ∃ s ∈ H, s.obj = o ∧ s.kind = .update := by
  induction H with
  | nil => simp [updatedObjs]
  | cons a H ih =>
    cases hk : a.kind with
    | read =>
      simp only [updatedObjs, hk, List.mem_cons, ih]
      constructor
      · rintro ⟨s, hs, hobj, hkind⟩
        exact ⟨s, Or.inr hs, hobj, hkind⟩
      · rintro ⟨s, rfl | hs, hobj, hkind⟩
        · simp [hk] at hkind
        · exact ⟨s, hs, hobj, hkind⟩
    | update =>
      simp only [updatedObjs, hk, Finset.mem_insert, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨s, hs, hobj, hkind⟩)
        · exact ⟨a, Or.inl rfl, rfl, hk⟩
        · exact ⟨s, Or.inr hs, hobj, hkind⟩
      · rintro ⟨s, rfl | hs, hobj, _⟩
        · exact Or.inl hobj.symm
        · exact Or.inr ⟨s, hs, hobj, by assumption⟩

/-- Every updated object is also accessed. -/
theorem updatedObjs_subset_accessedObjs {Proc Obj : Type} [DecidableEq Obj]
    (H : List (SharedStep Proc Obj)) : updatedObjs H ⊆ accessedObjs H := by
  intro o ho
  rw [mem_updatedObjs_iff] at ho
  rw [mem_accessedObjs_iff]
  obtain ⟨s, hs, hobj, _⟩ := ho
  exact ⟨s, hs, hobj⟩

/-- Allocate-on-update space never exceeds allocate-on-use space. -/
theorem allocateOnUpdateSpace_le_allocateOnUseSpace {Proc Obj : Type} [DecidableEq Obj]
    (H : List (SharedStep Proc Obj)) :
    allocateOnUpdateSpace H ≤ allocateOnUseSpace H :=
  Finset.card_le_card (updatedObjs_subset_accessedObjs H)

/-- A read-only execution incurs zero allocate-on-update space. -/
theorem allocateOnUpdateSpace_eq_zero_of_all_read {Proc Obj : Type} [DecidableEq Obj]
    (H : List (SharedStep Proc Obj)) (hread : ∀ s ∈ H, s.kind = .read) :
    allocateOnUpdateSpace H = 0 := by
  unfold allocateOnUpdateSpace
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro o ho
  rw [mem_updatedObjs_iff] at ho
  obtain ⟨s, hs, _, hk⟩ := ho
  have hr := hread s hs
  rw [hr] at hk
  cases hk

/-- `accessedObjs` distributes over list concatenation as `Finset.union`. -/
theorem accessedObjs_append {Proc Obj : Type} [DecidableEq Obj]
    (H₁ H₂ : List (SharedStep Proc Obj)) :
    accessedObjs (H₁ ++ H₂) = accessedObjs H₁ ∪ accessedObjs H₂ := by
  induction H₁ with
  | nil => simp [accessedObjs]
  | cons a H₁ ih => simp [accessedObjs, ih, Finset.insert_union]

/-- `updatedObjs` distributes over list concatenation as `Finset.union`. -/
theorem updatedObjs_append {Proc Obj : Type} [DecidableEq Obj]
    (H₁ H₂ : List (SharedStep Proc Obj)) :
    updatedObjs (H₁ ++ H₂) = updatedObjs H₁ ∪ updatedObjs H₂ := by
  induction H₁ with
  | nil => simp [updatedObjs]
  | cons a H₁ ih =>
    cases hk : a.kind <;> simp [updatedObjs, hk, ih, Finset.insert_union]

/-- Allocate-on-use space is subadditive under execution concatenation. -/
theorem allocateOnUseSpace_append_le {Proc Obj : Type} [DecidableEq Obj]
    (H₁ H₂ : List (SharedStep Proc Obj)) :
    allocateOnUseSpace (H₁ ++ H₂) ≤ allocateOnUseSpace H₁ + allocateOnUseSpace H₂ := by
  unfold allocateOnUseSpace
  rw [accessedObjs_append]
  exact Finset.card_union_le _ _

/-- Allocate-on-use space is monotone under execution prefixes. -/
theorem allocateOnUseSpace_prefix_le {Proc Obj : Type} [DecidableEq Obj]
    (H₁ H₂ : List (SharedStep Proc Obj)) :
    allocateOnUseSpace H₁ ≤ allocateOnUseSpace (H₁ ++ H₂) := by
  unfold allocateOnUseSpace
  rw [accessedObjs_append]
  exact Finset.card_le_card Finset.subset_union_left

/-- Allocate-on-update space is monotone under execution prefixes. -/
theorem allocateOnUpdateSpace_prefix_le {Proc Obj : Type} [DecidableEq Obj]
    (H₁ H₂ : List (SharedStep Proc Obj)) :
    allocateOnUpdateSpace H₁ ≤ allocateOnUpdateSpace (H₁ ++ H₂) := by
  unfold allocateOnUpdateSpace
  rw [updatedObjs_append]
  exact Finset.card_le_card Finset.subset_union_left

/-- Over a finite object domain `Obj`, allocate-on-use space is bounded by `Fintype.card Obj`. -/
theorem allocateOnUseSpace_le_fintype_card {Proc Obj : Type} [DecidableEq Obj] [Fintype Obj]
    (H : List (SharedStep Proc Obj)) :
    allocateOnUseSpace H ≤ Fintype.card Obj :=
  Finset.card_le_univ (accessedObjs H)

/-! ## Section 2: `Lock(Γ)` State Machine, Split Lines `5/6`, and CC RMR Semantics -/

/-- Shared register identifiers for `Lock(Γ)`: the `Γ` Boolean ladder registers `S_0, ..., S_{Γ-1}`
plus the monotone sequence register `A`. -/
inductive LockReg (Γ : Nat)
  | sReg (j : Fin Γ)
  | aReg
  deriving DecidableEq, Repr

/-- Equivalence between `LockReg Γ` and `Option (Fin Γ)`. -/
def lockRegEquivOption (Γ : Nat) : LockReg Γ ≃ Option (Fin Γ) where
  toFun := fun
    | .sReg j => some j
    | .aReg => none
  invFun := fun
    | some j => .sReg j
    | none => .aReg
  left_inv := fun r => by cases r <;> rfl
  right_inv := fun o => by cases o <;> rfl

/-- Finite type instance for `LockReg Γ`, giving `Γ + 1` shared registers. -/
instance instFintypeLockReg (Γ : Nat) : Fintype (LockReg Γ) :=
  Fintype.ofEquiv (Option (Fin Γ)) (lockRegEquivOption Γ).symm

/-- Exact shared-register count of `Lock(Γ)`: `Γ` Boolean ladder registers plus `A`. -/
theorem fintype_card_lockReg (Γ : Nat) : Fintype.card (LockReg Γ) = Γ + 1 := by
  rw [Fintype.card_congr (lockRegEquivOption Γ)]
  simp [Fintype.card_option, Fintype.card_fin]

/-- Value stored in shared register `A`: an optional writer identifier paired with a per-writer
monotone sequence counter, initialized to `(none, 0)` so no written value repeats. -/
structure AVal (n : Nat) where
  -- Process identity of the last `unlock()` writer, or `none` initially.
  owner : Option (Fin n)
  -- Strictly positive per-writer sequence number on every write.
  seq : Nat
  deriving DecidableEq, Repr

/-- Initial value `(⊥, 0)` of register `A` in `Lock(Γ)`. -/
def initAVal (n : Nat) : AVal n :=
  ⟨none, 0⟩

/-- Program-counter locations of a process executing `Lock(Γ)` (`Figure 1`), explicitly splitting
the line-5 read `S_i = 1` from the line-6 local reset `i := 0` (`LockPC.line6`). -/
inductive LockPC
  | remainder
  | chooseRnd
  | line6
  | waitA12
  | checkS013
  | spinA14
  | cs
  | unlockLoop
  | unlockWriteA
  deriving DecidableEq, Repr

/-- Local state of one process executing `Lock(Γ)`. -/
structure ProcState (n : Nat) where
  -- Current program-counter location in `Lock(Γ)`.
  pc : LockPC
  -- Local rung index `i_p` (in `{0, ..., Γ}`).
  i : Nat
  -- Whether lines 12–14 (or line 6) were entered via a line-5 read of `1`.
  fromLine6 : Bool
  -- Local snapshot `a_p` read from register `A` in line 12.
  aLocal : AVal n
  -- Persistent per-process write counter incremented at line 22 (`seq` in Figure 1).
  seq : Nat
  deriving DecidableEq, Repr

/-- Initial local state of a process poised in the remainder section to begin `lock()`. -/
def initProcState (n : Nat) : ProcState n :=
  ⟨.remainder, 0, false, initAVal n, 0⟩

/-- Global configuration of `n`-process `Lock(Γ)` including cache-coherent validity bits. -/
structure LockCfg (n Γ : Nat) where
  -- Boolean ladder registers `S_0, ..., S_{Γ-1}`, initially all `false`.
  S : Fin Γ → Bool
  -- Auxiliary register `A`, initially `(none, 0)`.
  A : AVal n
  -- Local states of all `n` processes.
  proc : Fin n → ProcState n
  -- Cache-coherent valid bits: `cacheValid p r = true` iff `p` holds a valid copy of `r`.
  cacheValid : Fin n → LockReg Γ → Bool

/-- Initial global configuration `C_0` of `Lock(Γ)`. -/
def initLockCfg (n Γ : Nat) : LockCfg n Γ where
  S := fun _ => false
  A := initAVal n
  proc := fun _ => initProcState n
  cacheValid := fun _ _ => false

/-- Predicate asserting that process `p` is currently in the critical section (`cs`). -/
def inCS {n Γ : Nat} (cfg : LockCfg n Γ) (p : Fin n) : Bool :=
  decide ((cfg.proc p).pc = .cs)

/-- Exact line classification of an atomic `Lock(Γ)` step for RMR and potential accounting. -/
inductive LockLine
  | l1_startLock
  | l3_readS0HitOrMiss
  | l5_readS1
  | l6_jump
  | l9_writeS1
  | l12_readA
  | l13_readS0
  | l14_spinA
  | l18_startUnlock
  | l20_clearS
  | l22_writeA
  deriving DecidableEq, Repr

/-- Diagnostic summary of a single atomic step of `Lock(Γ)`. -/
structure StepEvent (n Γ : Nat) where
  -- Process scheduled on this step.
  proc : Fin n
  -- Line executed by the scheduled process.
  line : LockLine
  -- Whether this step incurred a cache-coherent RMR.
  rmr : Bool
  -- Shared register touched on this step, if any.
  regOpt : Option (LockReg Γ)
  -- Whether the shared step was a write (false for reads or local steps).
  isWrite : Bool
  -- If this step incurred an RMR reading `0` from `S_j`, records `some j`.
  readZeroS_RMR : Option (Fin Γ)
  -- If this step read `0` from `S_j` in line 5 (with `j > 0`) and incurred an RMR.
  readZeroS5Pos_RMR : Bool
  -- If this step read `1` in line 5 (`l5_readS1`).
  readOneS5 : Bool
  -- If this step wrote `1` to `S_j` in line 9 when `S_j` was `0`.
  writeOnZero9 : Bool
  -- If this step wrote `1` to `S_j` in line 9 when `S_j` was `1`.
  writeOnOne9 : Bool
  -- Whether `S_0` was cleared to `false` in line 20.
  s0Cleared : Bool
  -- Whether `A` was written in line 22.
  aWritten : Bool
  -- Whether a `lock()` call was invoked (`remainder -> chooseRnd` or `cs`).
  lockInvoked : Bool
  -- Whether a `lock()` call completed (`chooseRnd -> cs`).
  lockCompleted : Bool
  -- Whether an `unlock()` call completed (`unlockWriteA -> remainder`).
  unlockCompleted : Bool
  -- Whether this step exited lines 12–14 having entered through line 6 (Case 3).
  case3Exit : Bool
  deriving DecidableEq, Repr

/-- Default silent `StepEvent` helper for constructing local/memory step records cleanly. -/
def mkStepEvent {n Γ : Nat} (p : Fin n) (line : LockLine) : StepEvent n Γ where
  proc := p
  line := line
  rmr := false
  regOpt := none
  isWrite := false
  readZeroS_RMR := none
  readZeroS5Pos_RMR := false
  readOneS5 := false
  writeOnZero9 := false
  writeOnOne9 := false
  s0Cleared := false
  aWritten := false
  lockInvoked := false
  lockCompleted := false
  unlockCompleted := false
  case3Exit := false

/-- Cache-coherent update on reading register `r` by process `p`: incurs an RMR iff
`cacheValid p r = false`, and marks `p`'s cache copy of `r` valid. -/
def ccRead {n Γ : Nat} (cv : Fin n → LockReg Γ → Bool) (p : Fin n) (r : LockReg Γ) :
    (Fin n → LockReg Γ → Bool) × Bool :=
  let isRMR := !(cv p r)
  let cv' := fun q r' => if q = p ∧ r' = r then true else cv q r'
  (cv', isRMR)

/-- Cache-coherent update on writing register `r`: always incurs an RMR and invalidates every
process's cached copy of `r`. -/
def ccWrite {n Γ : Nat} (cv : Fin n → LockReg Γ → Bool) (r : LockReg Γ) :
    Fin n → LockReg Γ → Bool :=
  fun q r' => if r' = r then false else cv q r'

/-- Execute one atomic step of process `p` in `Lock(Γ)` using Boolean coin `rnd` (`true = W`,
`false = R`, consumed only when `p` is at `LockPC.chooseRnd`). -/
def stepLock {n Γ : Nat} (cfg : LockCfg n Γ) (p : Fin n) (rnd : Bool) :
    LockCfg n Γ × StepEvent n Γ :=
  let st := cfg.proc p
  match st.pc with
  | .remainder =>
    if _hΓ : 0 < Γ then
      let st' : ProcState n := ⟨.chooseRnd, 0, false, st.aLocal, st.seq⟩
      let ev := { mkStepEvent p .l1_startLock with lockInvoked := true }
      ({ cfg with proc := Function.update cfg.proc p st' }, ev)
    else
      let st' : ProcState n := ⟨.cs, 0, false, st.aLocal, st.seq⟩
      let ev := { mkStepEvent p .l1_startLock with
        lockInvoked := true, lockCompleted := true }
      ({ cfg with proc := Function.update cfg.proc p st' }, ev)
  | .chooseRnd =>
    if hi : st.i < Γ then
      let j : Fin Γ := ⟨st.i, hi⟩
      let reg : LockReg Γ := .sReg j
      if rnd then
        -- Coin `W`: write `S_i := 1` (line 9) and increment `i`.
        let oldVal := cfg.S j
        let S' := Function.update cfg.S j true
        let cv' := ccWrite cfg.cacheValid reg
        let nextPC : LockPC := if st.i + 1 = Γ then .cs else .chooseRnd
        let st' : ProcState n := ⟨nextPC, st.i + 1, false, st.aLocal, st.seq⟩
        let ev := { mkStepEvent p .l9_writeS1 with
          rmr := true
          regOpt := some reg
          isWrite := true
          writeOnZero9 := !oldVal
          writeOnOne9 := oldVal
          lockCompleted := decide (st.i + 1 = Γ) }
        ({ cfg with S := S', proc := Function.update cfg.proc p st', cacheValid := cv' }, ev)
      else
        -- Coin `R`: read `S_i` (line 5).
        let (cv', isRMR) := ccRead cfg.cacheValid p reg
        if cfg.S j then
          -- Line 5 read `1`: move to split `line 6` before setting `i := 0`.
          let st' : ProcState n := ⟨.line6, st.i, true, st.aLocal, st.seq⟩
          let ev := { mkStepEvent p .l5_readS1 with
            rmr := isRMR
            regOpt := some reg
            readOneS5 := true }
          ({ cfg with proc := Function.update cfg.proc p st', cacheValid := cv' }, ev)
        else
          -- Line 5 read `0`: enter line 12 if `i = 0`, else repeat line 3.
          let nextPC : LockPC := if st.i = 0 then .waitA12 else .chooseRnd
          let st' : ProcState n := ⟨nextPC, st.i, false, st.aLocal, st.seq⟩
          let ev : StepEvent n Γ := { @mkStepEvent n Γ p .l3_readS0HitOrMiss with
            rmr := isRMR
            regOpt := some reg
            readZeroS_RMR := if isRMR then some j else none
            readZeroS5Pos_RMR := isRMR && decide (0 < st.i) }
          ({ cfg with proc := Function.update cfg.proc p st', cacheValid := cv' }, ev)
    else
      -- Defensive no-op if called out of invariant (`st.i ≥ Γ` at `chooseRnd`).
      (cfg, mkStepEvent p .l1_startLock)
  | .line6 =>
    -- Split line 6: reset `i := 0` and enter line 12 with `fromLine6 = true`.
    let st' : ProcState n := ⟨.waitA12, 0, true, st.aLocal, st.seq⟩
    ( { cfg with proc := Function.update cfg.proc p st' }, mkStepEvent p .l6_jump )
  | .waitA12 =>
    -- Line 12: read `a := A` and proceed to line 13.
    let (cv', isRMR) := ccRead cfg.cacheValid p .aReg
    let st' : ProcState n := ⟨.checkS013, 0, st.fromLine6, cfg.A, st.seq⟩
    let ev := { mkStepEvent p .l12_readA with rmr := isRMR, regOpt := some .aReg }
    ({ cfg with proc := Function.update cfg.proc p st', cacheValid := cv' }, ev)
  | .checkS013 =>
    -- Line 13: read `S_0`; if `1`, spin in line 14; if `0`, return to line 3.
    if hΓ : 0 < Γ then
      let j0 : Fin Γ := ⟨0, hΓ⟩
      let reg : LockReg Γ := .sReg j0
      let (cv', isRMR) := ccRead cfg.cacheValid p reg
      if cfg.S j0 then
        let st' : ProcState n := ⟨.spinA14, 0, st.fromLine6, st.aLocal, st.seq⟩
        let ev := { mkStepEvent p .l13_readS0 with rmr := isRMR, regOpt := some reg }
        ({ cfg with proc := Function.update cfg.proc p st', cacheValid := cv' }, ev)
      else
        let st' : ProcState n := ⟨.chooseRnd, 0, false, st.aLocal, st.seq⟩
        let ev : StepEvent n Γ := { @mkStepEvent n Γ p .l13_readS0 with
          rmr := isRMR
          regOpt := some reg
          readZeroS_RMR := if isRMR then some j0 else none
          case3Exit := st.fromLine6 }
        ({ cfg with proc := Function.update cfg.proc p st', cacheValid := cv' }, ev)
    else
      let st' : ProcState n := ⟨.cs, 0, false, st.aLocal, st.seq⟩
      ({ cfg with proc := Function.update cfg.proc p st' }, mkStepEvent p .l13_readS0)
  | .spinA14 =>
    -- Line 14: spin while `A = a`.
    let (cv', isRMR) := ccRead cfg.cacheValid p .aReg
    if cfg.A = st.aLocal then
      let ev := { mkStepEvent p .l14_spinA with rmr := isRMR, regOpt := some .aReg }
      ({ cfg with cacheValid := cv' }, ev)
    else
      let st' : ProcState n := ⟨.chooseRnd, 0, false, st.aLocal, st.seq⟩
      let ev := { mkStepEvent p .l14_spinA with
        rmr := isRMR, regOpt := some .aReg, case3Exit := st.fromLine6 }
      ({ cfg with proc := Function.update cfg.proc p st', cacheValid := cv' }, ev)
  | .cs =>
    -- Line 18: exit CS and start `unlock()` with `i := Γ`.
    let nextPC : LockPC := if 0 < Γ then .unlockLoop else .unlockWriteA
    let st' : ProcState n := ⟨nextPC, Γ, false, st.aLocal, st.seq⟩
    ({ cfg with proc := Function.update cfg.proc p st' }, mkStepEvent p .l18_startUnlock)
  | .unlockLoop =>
    -- Line 20: clear `S_{i-1} := 0`, decrement `i := i - 1`.
    if hi : 0 < st.i ∧ st.i - 1 < Γ then
      let j : Fin Γ := ⟨st.i - 1, hi.2⟩
      let reg : LockReg Γ := .sReg j
      let S' := Function.update cfg.S j false
      let cv' := ccWrite cfg.cacheValid reg
      let nextPC : LockPC := if st.i - 1 = 0 then .unlockWriteA else .unlockLoop
      let st' : ProcState n := ⟨nextPC, st.i - 1, false, st.aLocal, st.seq⟩
      let ev := { mkStepEvent p .l20_clearS with
        rmr := true
        regOpt := some reg
        isWrite := true
        s0Cleared := decide (st.i - 1 = 0) }
      ({ cfg with S := S', proc := Function.update cfg.proc p st', cacheValid := cv' }, ev)
    else
      let st' : ProcState n := ⟨.unlockWriteA, 0, false, st.aLocal, st.seq⟩
      ({ cfg with proc := Function.update cfg.proc p st' }, mkStepEvent p .l20_clearS)
  | .unlockWriteA =>
    -- Line 22: write `(some p, seq + 1)` to `A`, increment `seq`, return to `remainder`.
    let newSeq := st.seq + 1
    let newA : AVal n := ⟨some p, newSeq⟩
    let cv' := ccWrite cfg.cacheValid .aReg
    let st' : ProcState n := ⟨.remainder, 0, false, st.aLocal, newSeq⟩
    let ev := { mkStepEvent p .l22_writeA with
      rmr := true
      regOpt := some .aReg
      isWrite := true
      aWritten := true
      unlockCompleted := true }
    ({ cfg with A := newA, proc := Function.update cfg.proc p st', cacheValid := cv' }, ev)

/-- Execute a finite list of `(process, coin)` steps on `Lock(Γ)`, returning the final
configuration and the chronologically ordered trace of `StepEvent`s. -/
def runLockList {n Γ : Nat} :
    LockCfg n Γ → List (Fin n × Bool) → LockCfg n Γ × List (StepEvent n Γ)
  | cfg, [] => (cfg, [])
  | cfg, (p, rnd) :: rest =>
      let (cfg1, ev) := stepLock cfg p rnd
      let (cfgF, evs) := runLockList cfg1 rest
      (cfgF, ev :: evs)

/-- Configuration reached after executing `tr` from `initLockCfg n Γ`. -/
def execLockCfg {n Γ : Nat} (tr : List (Fin n × Bool)) : LockCfg n Γ :=
  (runLockList (initLockCfg n Γ) tr).1

/-- Step-event trace produced by executing `tr` from `initLockCfg n Γ`. -/
def execLockEvents {n Γ : Nat} (tr : List (Fin n × Bool)) : List (StepEvent n Γ) :=
  (runLockList (initLockCfg n Γ) tr).2

/-- A configuration `cfg` is reachable if some finite `(Fin n × Bool)` schedule leads to `cfg`
from `initLockCfg n Γ`. -/
def LockReachable {n Γ : Nat} (cfg : LockCfg n Γ) : Prop :=
  ∃ tr : List (Fin n × Bool), execLockCfg tr = cfg

/-- Initial configuration is reachable. -/
theorem LockReachable.init (n Γ : Nat) : LockReachable (initLockCfg n Γ) :=
  ⟨[], rfl⟩

/-- `runLockList` splits cleanly over schedule concatenation. -/
theorem runLockList_append {n Γ : Nat} (cfg : LockCfg n Γ)
    (t₁ t₂ : List (Fin n × Bool)) :
    runLockList cfg (t₁ ++ t₂) =
      let r₁ := runLockList cfg t₁
      let r₂ := runLockList r₁.1 t₂
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction t₁ generalizing cfg with
  | nil => simp [runLockList]
  | cons hd t₁ ih =>
    simp only [List.cons_append, runLockList]
    rw [ih (stepLock cfg hd.1 hd.2).1]

/-- Stepping from a reachable configuration preserves `LockReachable`. -/
theorem LockReachable.step {n Γ : Nat} {cfg : LockCfg n Γ}
    (h : LockReachable cfg) (p : Fin n) (rnd : Bool) :
    LockReachable (stepLock cfg p rnd).1 := by
  obtain ⟨tr, rfl⟩ := h
  refine ⟨tr ++ [(p, rnd)], ?_⟩
  simp [execLockCfg, runLockList_append, runLockList]

/-- Total number of cache-coherent RMRs recorded in an event trace. -/
def traceTotalRMR {n Γ : Nat} (evs : List (StepEvent n Γ)) : Nat :=
  evs.countP (fun ev => ev.rmr)

/-- Number of completed `lock()` calls (entries to `cs`) in an event trace. -/
def traceCompletedLocks {n Γ : Nat} (evs : List (StepEvent n Γ)) : Nat :=
  evs.countP (fun ev => ev.lockCompleted)

/-- Number of invoked `lock()` calls in an event trace. -/
def traceInvokedLocks {n Γ : Nat} (evs : List (StepEvent n Γ)) : Nat :=
  evs.countP (fun ev => ev.lockInvoked)

/-- Number of completed `unlock()` calls (`line 22`) in an event trace. -/
def traceCompletedUnlocks {n Γ : Nat} (evs : List (StepEvent n Γ)) : Nat :=
  evs.countP (fun ev => ev.unlockCompleted)

/-- Convert a `Lock(Γ)` `StepEvent` trace into `SharedStep` operations over `LockReg Γ`. -/
def eventsToSharedSteps {n Γ : Nat} :
    List (StepEvent n Γ) → List (SharedStep (Fin n) (LockReg Γ))
  | [] => []
  | ev :: evs =>
      match ev.regOpt with
      | none => eventsToSharedSteps evs
      | some r =>
          ⟨ev.proc, r, if ev.isWrite then .update else .read⟩ :: eventsToSharedSteps evs

/-- Any `Lock(Γ)` execution uses allocate-on-use space at most `Γ + 1` registers. -/
theorem lock_allocateOnUseSpace_le {n Γ : Nat} (evs : List (StepEvent n Γ)) :
    allocateOnUseSpace (eventsToSharedSteps evs) ≤ Γ + 1 := by
  simpa [fintype_card_lockReg Γ] using
    allocateOnUseSpace_le_fintype_card (eventsToSharedSteps evs)

/-! ## Section 3: Cross-Domain Bridges (`GM07`, `Moore56`, `IRT22`) -/

/-- Extract the exact sequence of read operations performed by a `GM07` adaptive cell-probe
decision tree `T` on memory `mem`. -/
def cellProbePathSteps {s : Nat} {W A : Type} :
    CellProbeTree s W A → (Fin s → W) → List (SharedStep Unit (Fin s))
  | .leaf _, _ => []
  | .branch c next, mem => ⟨(), c, .read⟩ :: cellProbePathSteps (next (mem c)) mem

/-- **GM07 Bridge (Accessed Set):** The allocate-on-use object set of `cellProbePathSteps T mem`
equals `T.probedCells mem` exactly. -/
theorem cellProbePathSteps_accessedObjs {s : Nat} {W A : Type}
    (T : CellProbeTree s W A) (mem : Fin s → W) :
    accessedObjs (cellProbePathSteps T mem) = T.probedCells mem := by
  induction T with
  | leaf _ => rfl
  | branch c next ih =>
    simp [cellProbePathSteps, accessedObjs, CellProbeTree.probedCells, ih (mem c)]

/-- **GM07 Bridge (Space Bounds):** A depth-`≤ t` `CellProbeTree` incurs allocate-on-use space
`≤ t` and allocate-on-update space `0`. -/
theorem cellProbePathSteps_space_bounds {s : Nat} {W A : Type}
    {T : CellProbeTree s W A} {t : Nat} (h : T.HasDepthLe t) (mem : Fin s → W) :
    allocateOnUseSpace (cellProbePathSteps T mem) ≤ t ∧
    allocateOnUpdateSpace (cellProbePathSteps T mem) = 0 := by
  refine ⟨?_, ?_⟩
  · unfold allocateOnUseSpace
    rw [cellProbePathSteps_accessedObjs]
    exact T.probedCells_card_le h mem
  · refine allocateOnUpdateSpace_eq_zero_of_all_read _ (fun st hst => ?_)
    clear h
    induction T with
    | leaf _ => simp [cellProbePathSteps] at hst
    | branch c next ih =>
      simp only [cellProbePathSteps, List.mem_cons] at hst
      rcases hst with rfl | htail
      · rfl
      · exact ih (mem c) htail

/-- **Moore56 Bridge:** View `Lock(Γ)` as a `MooreMach` whose input symbols are `(p, rnd)` pairs
and whose output vector reports critical-section occupancy `inCS cfg`. -/
def lockTraceMoore (n Γ : Nat) :
    MooreMach (LockCfg n Γ) (Fin n × Bool) (Fin n → Bool) where
  step cfg inp := (stepLock cfg inp.1 inp.2).1
  out cfg := inCS cfg

/-- Running `lockTraceMoore` along a trace `tr` equals `runLockList`'s final configuration. -/
theorem lockTraceMoore_run_eq {n Γ : Nat} (cfg : LockCfg n Γ) (tr : List (Fin n × Bool)) :
    (lockTraceMoore n Γ).run cfg tr = (runLockList cfg tr).1 := by
  induction tr generalizing cfg with
  | nil => rfl
  | cons hd tr ih => exact ih (stepLock cfg hd.1 hd.2).1

/-- The final symbol of `(lockTraceMoore n Γ).outTrace cfg tr` equals `inCS` at the final state. -/
theorem lockTraceMoore_outTrace_last {n Γ : Nat} (cfg : LockCfg n Γ)
    (tr : List (Fin n × Bool)) :
    ((lockTraceMoore n Γ).outTrace cfg tr).getLast
      ((lockTraceMoore n Γ).outTrace_ne_nil cfg tr) =
      inCS (runLockList cfg tr).1 := by
  rw [MooreMach.getLast_outTrace, lockTraceMoore_run_eq]
  rfl

/-- Extract the `SharedStep` trace of an `IRT22` anonymous RW algorithm `A` under register
permutations `perms` from configuration `cfg` along schedule list `w`. -/
def rwExecToSharedSteps {n m : Nat} {S V : Type} (A : AnonRWAlgo m S V)
    (perms : MemPerms n m) : SysCfg n m S V → List (Fin n) → List (SharedStep (Fin n) (Fin m))
  | _, [] => []
  | cfg, p :: w =>
      let cfg' := stepRWCfg A perms cfg p
      match A.step (cfg.proc p) with
      | .done _ => rwExecToSharedSteps A perms cfg' w
      | .localStep _ => rwExecToSharedSteps A perms cfg' w
      | .memOp reg op _ =>
          let kind : OpKind := match op with | .read => .read | .write _ => .update
          ⟨p, perms p reg, kind⟩ :: rwExecToSharedSteps A perms cfg' w

/-- **IRT22 Bridge:** Any finite execution of an `AnonRWAlgo` over `m` registers incurs
allocate-on-update space at most allocate-on-use space, which is bounded by `m`. -/
theorem rwExecToSharedSteps_space_le {n m : Nat} {S V : Type} (A : AnonRWAlgo m S V)
    (perms : MemPerms n m) (cfg : SysCfg n m S V) (w : List (Fin n)) :
    allocateOnUpdateSpace (rwExecToSharedSteps A perms cfg w) ≤
      allocateOnUseSpace (rwExecToSharedSteps A perms cfg w) ∧
    allocateOnUseSpace (rwExecToSharedSteps A perms cfg w) ≤ m := by
  refine ⟨allocateOnUpdateSpace_le_allocateOnUseSpace _, ?_⟩
  simpa [Fintype.card_fin] using
    allocateOnUseSpace_le_fintype_card (rwExecToSharedSteps A perms cfg w)

/-- **IRT22 + Moore56 Combined Bridge:** Running `rwExecToSharedSteps` aligns step-for-step with
`symMooreMach (A.toSymRMWAlgo n) perms` over finite schedules. -/
theorem rwExec_moore_alignment {n m : Nat} {S V : Type} [DecidableEq V]
    (A : AnonRWAlgo m S V) (perms : MemPerms n m) (cfg : SysCfg n m S V) (w : List (Fin n)) :
    ((symMooreMach (A.toSymRMWAlgo n) perms).run cfg w) =
      runSymList (A.toSymRMWAlgo n) perms cfg w :=
  (runSymList_eq_mooreMach_run (A.toSymRMWAlgo n) perms cfg w).symm

end PNP.AspnesHT18AbortableLockCore
