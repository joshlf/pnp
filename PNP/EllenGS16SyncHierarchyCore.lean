/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens23SwapModelCore
import PNP.HelmiHPW11TimestampModelCore
import PNP.FLP85AsyncConsensusCore

/-!
# Space-Complexity Hierarchy Core for Multiprocessor Synchronization (Ellen–Gelashvili–Shavit–Zhu 2016/2020)

This module formalizes Sections 1–3 of Faith Ellen, Rati Gelashvili, Nir Shavit, and Leqi Zhu,
*"A Complexity-Based Hierarchy for Multiprocessor Synchronization"* (`PODC 2016`,
`doi:10.1145/2933057.2933113`; *Distributed Computing* **33**:21–37, 2020,
`doi:10.1007/s00446-019-00361-3`; `arXiv:1607.06139v2`), grounded in `PNP.Ovens23SwapModelCore`,
`PNP.HelmiHPW11TimestampModelCore`, and `PNP.FLP85AsyncConsensusCore` (while Sections 4–9 live in
`PNP.EllenGS16MaxRegAndIncTheorem`, `PNP.EllenGS16BufferPackingBoundsTheorem`, and
`PNP.EllenGS16SwapAndUnboundedTasTheorem`):

1. **Uniform Instruction Sets, Consensus Specifications, and `MultiAssignSys` (`Section 1`):**
   - `SolvesOFConsensus` (obstruction-free `m`-valued consensus, bridging to
     `DetAlgo.SolvesOFBinaryConsensus` and `FLP85AsyncConsensusCore.writeOnce`), `WaitFreeBounded`,
     `WaitFree`, and `IsAnonymousDetAlgo`.
   - Uniform `ObjSpec` instantiations for all instruction families in Table 1: arithmetic (`readMul`,
     `readAdd`, `readSetBit`), max-registers, increment / fetch-and-increment, `ℓ`-buffers,
     readable swap, and test-and-set / single-bit registers.
   - Standalone `MultiAssignSys` (`MultiAssignAlgo`) for Section 7 atomic multi-location
     `ℓ-buffer-write` steps (`Ovens23.DetAlgo` steps access at most one shared object).
2. **Collapse of Herlihy's Consensus Hierarchy (`Section 2`, Introduction + `[EllenGS16-E9]`):**
   - Wait-free `n`-consensus on a single `{FAA(2), TAS()}` location vs impossibility of wait-free
     `3`-consensus on arbitrary combinations of `{read, FAA(2)}` or `{read, TAS()}`.
   - Counterexample showing the published `{read, decrement, multiply(n)}` protocol deadlocks when
     processes read `0` (`[EllenGS16-E9]`), together with the repaired `≤ 0` decision rule solving
     wait-free `n`-consensus on one location and pairwise subset impossibilities.
3. **Arithmetic Instructions (`Section 3`, `Lemmas 3.1–3.2`, `Theorem 3.3`):**
   - Unbounded and `{0, …, 3n - 1}`-bounded `m`-component racing counters solving obstruction-free
     `m`-consensus, and `1`-location implementations from `{read, multiply}`, `{read, add}`, and
     `{read, set-bit}` (`SP = 1`).
-/

set_option autoImplicit false

namespace PNP.EllenGS16SyncHierarchyCore

open PNP.Ovens23SwapModelCore
open PNP.HelmiHPW11TimestampModelCore
open PNP.FLP85AsyncConsensusCore

/-! ## Section 1: Consensus Specifications, Uniform `ObjSpec`s, and `MultiAssignSys` -/

section ModelAndSpecs

/-- Obstruction-free `Val`-valued consensus for deterministic algorithms: exact `1`-agreement,
strong validity (every decided value is some process's input), and obstruction-free termination. -/
abbrev SolvesOFConsensus {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} [DecidableEq Val] (A : DetAlgo n numObj obj Val Val) : Prop :=
  A.SolvesOFKSetAgreement 1

/-- Every obstruction-free `Val`-valued consensus algorithm satisfies pairwise agreement across all
reachable configurations. -/
theorem pairwiseAgreement_of_solvesOFConsensus {n numObj : ℕ}
    {obj : Fin numObj → ObjSpec} {Val : Type} [DecidableEq Val]
    {A : DetAlgo n numObj obj Val Val} (h : SolvesOFConsensus A)
    {C : DetConfig A} (hC : A.Reachable C) {p q : Fin n} {u v : Val}
    (hp : A.decided (C.procState p) = some u) (hq : A.decided (C.procState q) = some v) :
    u = v := by
  rcases hC with ⟨inp, α, rfl⟩
  have hcard := h.agreement inp α
  by_contra hne
  have hsub : ({u, v} : Finset Val) ⊆ A.decidedSet (A.exec (A.initConfig inp) α) := by
    intro x hx
    rw [A.mem_decidedSet_iff]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨p, hp⟩
    · rcases Finset.mem_singleton.1 hx with rfl
      exact ⟨q, hq⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h2
  omega

/-- For binary consensus (`Val = Bool`), `SolvesOFConsensus` is equivalent to
`DetAlgo.SolvesOFBinaryConsensus`. -/
theorem solvesOFConsensus_iff_binary {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) :
    SolvesOFConsensus A ↔ A.SolvesOFBinaryConsensus := by
  constructor
  · intro h
    exact
      { agreement := DetAlgo.binaryAgreement_of_kAgreement_one h.agreement
        validity := h.validity
        obstructionFree := h.obstructionFree }
  · intro h
    refine
      { agreement := fun inp α => ?_
        validity := h.validity
        obstructionFree := h.obstructionFree }
    by_cases hne : (A.decidedSet (A.exec (A.initConfig inp) α)).Nonempty
    · obtain ⟨u, hu⟩ := hne
      have hsub : A.decidedSet (A.exec (A.initConfig inp) α) ⊆ {u} := by
        intro v hv
        rw [Finset.mem_singleton]
        rw [A.mem_decidedSet_iff] at hu hv
        obtain ⟨p, hp⟩ := hu
        obtain ⟨q, hq⟩ := hv
        exact h.agreement (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ q p v u hq hp
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp

/-- Wait-free termination for a deterministic algorithm `A` within a uniform step bound `B` per
process: from any initial configuration, once process `p` has taken at least `B` steps in schedule
`α`, `p` has decided. -/
def WaitFreeBounded {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (B : ℕ) : Prop :=
  ∀ (inp : Fin n → InVal) (α : List (Fin n)) (p : Fin n),
    B ≤ α.count p → (A.decided ((A.exec (A.initConfig inp) α).procState p)).isSome

/-- Wait-free termination (`∃ B, WaitFreeBounded A B`) for a deterministic algorithm `A`. -/
def WaitFree {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) : Prop :=
  ∃ B : ℕ, WaitFreeBounded A B

/-- Any `DetAlgo` satisfying `WaitFreeBounded A B` is `ObstructionFree`. -/
theorem obstructionFree_of_waitFreeBounded {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} {A : DetAlgo n numObj obj InVal OutVal} {B : ℕ}
    (hwf : WaitFreeBounded A B) : A.ObstructionFree := by
  intro C hC p
  rcases hC with ⟨inp, α, rfl⟩
  refine ⟨B, ?_⟩
  rw [← A.exec_append]
  apply hwf inp (α ++ List.replicate B p) p
  rw [List.count_append, List.count_replicate]
  simp

/-- A deterministic algorithm is anonymous when every process shares identical initial state maps,
next-action selectors, and local/object transition functions independent of process ID. -/
structure IsAnonymousDetAlgo {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) : Prop where
  -- Initial local state depends only on input value, not process ID.
  initState_anon : ∀ p q v, A.initState p v = A.initState q v
  -- Poised action depends only on local state, not process ID.
  nextAct_anon : ∀ p q s, A.nextAct p s = A.nextAct q s
  -- Local step depends only on local state, not process ID.
  stepLocal_anon : ∀ p q s, A.stepLocal p s = A.stepLocal q s
  -- Object-response transition depends only on state, object, and response, not process ID.
  stepObj_anon : ∀ p q s o r, A.stepObj p s o r = A.stepObj q s o r

/-- Operations supported by `{read(), multiply(x)}` over `ℕ`, initialized to `1`. -/
inductive ReadMulOp where
  | read : ReadMulOp
  | mul (x : ℕ) : ReadMulOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), multiply(x)}` initialized to `1`. -/
@[reducible] def readMulObjSpec : ObjSpec where
  Dom := ℕ
  init := 1
  Op := ReadMulOp
  Resp := ℕ
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .mul x => (old * x, 0)

/-- Operations supported by `{read(), add(x)}` over `ℤ`. -/
inductive ReadAddOp where
  | read : ReadAddOp
  | add (x : ℤ) : ReadAddOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), add(x)}` initialized to `0 : ℤ`. -/
@[reducible] def readAddObjSpec : ObjSpec where
  Dom := ℤ
  init := 0
  Op := ReadAddOp
  Resp := ℤ
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .add x => (old + x, 0)

/-- Operations supported by `{read(), set-bit(k)}` over a set of bit indices `Finset ℕ`. -/
inductive ReadSetBitOp where
  | read : ReadSetBitOp
  | setBit (k : ℕ) : ReadSetBitOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), set-bit(k)}` initialized to the empty bitset `∅`. -/
@[reducible] def readSetBitObjSpec : ObjSpec where
  Dom := Finset ℕ
  init := ∅
  Op := ReadSetBitOp
  Resp := Finset ℕ
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .setBit k => (insert k old, ∅)

/-- Operations supported by a max-register (`read-max()`, `write-max(x)`). -/
inductive MaxRegOp (Val : Type) where
  | readMax : MaxRegOp Val
  | writeMax (x : Val) : MaxRegOp Val
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for max-registers over `ℕ` initialized to `0`. -/
@[reducible] def maxRegObjSpec : ObjSpec where
  Dom := ℕ
  init := 0
  Op := MaxRegOp ℕ
  Resp := ℕ
  spec := fun old op =>
    match op with
    | .readMax => (old, old)
    | .writeMax x => (max old x, 0)

/-- Operations supported by `{read(), write(x), fetch-and-increment()}` over `ℕ`. -/
inductive ReadWriteFaiOp where
  | read : ReadWriteFaiOp
  | write (x : ℕ) : ReadWriteFaiOp
  | fai : ReadWriteFaiOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), write(x), fetch-and-increment()}` initialized to `0`. -/
@[reducible] def readWriteFaiObjSpec : ObjSpec where
  Dom := ℕ
  init := 0
  Op := ReadWriteFaiOp
  Resp := ℕ
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .write x => (x, 0)
    | .fai => (old + 1, old)

/-- Operations supported by `{read(), write(x), increment()}` over `ℕ`. -/
inductive ReadWriteIncOp where
  | read : ReadWriteIncOp
  | write (x : ℕ) : ReadWriteIncOp
  | inc : ReadWriteIncOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), write(x), increment()}` initialized to `0`. -/
@[reducible] def readWriteIncObjSpec : ObjSpec where
  Dom := ℕ
  init := 0
  Op := ReadWriteIncOp
  Resp := ℕ
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .write x => (x, 0)
    | .inc => (old + 1, 0)

/-- Operations supported by an `ℓ`-buffer (`ℓ-buffer-read()`, `ℓ-buffer-write(x)`). -/
inductive LBufferOp (Val : Type) where
  | read : LBufferOp Val
  | write (x : Val) : LBufferOp Val
  deriving DecidableEq, Repr

/-- Append `x` to an `ℓ`-buffer history and retain at most the `ℓ` most recent entries. -/
def lBufferPush {Val : Type} (ℓ : ℕ) (old : List Val) (x : Val) : List Val :=
  let next := old ++ [x]
  next.drop (next.length - ℓ)

/-- Pad a write window of length `≤ ℓ` on the left with `none` (`⊥`) to obtain an exact
length-`ℓ` view ordered from least recent to most recent. -/
def lBufferView {Val : Type} (ℓ : ℕ) (buf : List Val) : List (Option Val) :=
  List.replicate (ℓ - buf.length) none ++ (buf.take ℓ).map some

/-- Uniform `ObjSpec` for an `ℓ`-buffer over `Val` initialized to empty history `[]`. -/
@[reducible] def lBufferObjSpec (ℓ : ℕ) (Val : Type) : ObjSpec where
  Dom := List Val
  init := []
  Op := LBufferOp Val
  Resp := List (Option Val)
  spec := fun old op =>
    match op with
    | .read => (old, lBufferView ℓ old)
    | .write x => (lBufferPush ℓ old x, [])

/-- Operations supported by `{read(), test-and-set()}` on a Boolean location. -/
inductive ReadTasOp where
  | read : ReadTasOp
  | tas : ReadTasOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), test-and-set()}` initialized to `false`. -/
@[reducible] def readTasObjSpec : ObjSpec where
  Dom := Bool
  init := false
  Op := ReadTasOp
  Resp := Bool
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .tas => (true, old)

/-- Operations supported by `{read(), write(1)}` on a Boolean location. -/
inductive ReadWrite1Op where
  | read : ReadWrite1Op
  | write1 : ReadWrite1Op
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), write(1)}` initialized to `false`. -/
@[reducible] def readWrite1ObjSpec : ObjSpec where
  Dom := Bool
  init := false
  Op := ReadWrite1Op
  Resp := Bool
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .write1 => (true, false)

/-- Operations supported by `{read(), write(0), write(1)}` on a Boolean location. -/
inductive ReadWrite01Op where
  | read : ReadWrite01Op
  | write (b : Bool) : ReadWrite01Op
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), write(0), write(1)}` initialized to `false`. -/
@[reducible] def readWrite01ObjSpec : ObjSpec where
  Dom := Bool
  init := false
  Op := ReadWrite01Op
  Resp := Bool
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .write b => (b, false)

/-- Operations supported by `{read(), test-and-set(), reset()}` on a Boolean location. -/
inductive ReadTasResetOp where
  | read : ReadTasResetOp
  | tas : ReadTasResetOp
  | reset : ReadTasResetOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), test-and-set(), reset()}` initialized to `false`. -/
@[reducible] def readTasResetObjSpec : ObjSpec where
  Dom := Bool
  init := false
  Op := ReadTasResetOp
  Resp := Bool
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .tas => (true, old)
    | .reset => (false, false)

/-- Operations of an `m`-component unbounded counter object (`increment(c)`, `scan()`). -/
inductive UnboundedCounterOp (m : ℕ) where
  | inc (c : Fin m) : UnboundedCounterOp m
  | scan : UnboundedCounterOp m
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for an `m`-component unbounded counter object initialized to `0`. -/
@[reducible] def unboundedCounterObjSpec (m : ℕ) : ObjSpec where
  Dom := Fin m → ℕ
  init := fun _ => 0
  Op := UnboundedCounterOp m
  Resp := Fin m → ℕ
  spec := fun old op =>
    match op with
    | .inc c => (Function.update old c (old c + 1), fun _ => 0)
    | .scan => (old, old)

/-- Operations of an `m`-component bounded counter object (`increment(c)`, `decrement(c)`,
`scan()`). -/
inductive BoundedCounterOp (m : ℕ) where
  | inc (c : Fin m) : BoundedCounterOp m
  | dec (c : Fin m) : BoundedCounterOp m
  | scan : BoundedCounterOp m
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for an `m`-component bounded counter with capacity `cap` (entries stored in
`{0, …, cap - 1}`; overflowing or decrementing `0` transitions permanently to the broken state
`none`, returning `none` (`⊥`) on all future scans). -/
@[reducible] def boundedCounterObjSpec (m cap : ℕ) : ObjSpec where
  Dom := Option (Fin m → ℕ)
  init := some (fun _ => 0)
  Op := BoundedCounterOp m
  Resp := Option (Fin m → ℕ)
  spec := fun old op =>
    match old with
    | none => (none, none)
    | some f =>
      match op with
      | .inc c =>
        if f c + 1 < cap then (some (Function.update f c (f c + 1)), some f)
        else (none, none)
      | .dec c =>
        if 0 < f c then (some (Function.update f c (f c - 1)), some f)
        else (none, none)
      | .scan => (some f, some f)

/-! ### Standalone `MultiAssignSys` for Section 7 (`[EllenGS16-P2-3]`)

Because `Ovens23SwapModelCore.DetAlgo` allows at most one shared object invocation per step
(`nextAct : ... → Option (Σ o, Op)`), Section 7's atomic multi-location `ℓ-buffer-write`
requires a dedicated `MultiAssignAlgo` model in which a single step can atomically write to an
arbitrary subset of `numObj` heterogeneous- or uniform-capacity buffer locations. -/

/-- Atomic step action in a multi-location `ℓ`-buffer assignment system: either a local step, an
`ℓ-buffer-read` of one location `o`, or a simultaneous `ℓ-buffer-write` to every location `o`
with `writes o = some v`. -/
inductive MultiAssignAct (numObj : ℕ) (Val : Type) where
  | localStep : MultiAssignAct numObj Val
  | readBuf (o : Fin numObj) : MultiAssignAct numObj Val
  | multiWrite (writes : Fin numObj → Option Val) : MultiAssignAct numObj Val

/-- Response received by a process executing a `MultiAssignAct`. -/
abbrev MultiAssignResp (Val : Type) := List (Option Val)

/-- Deterministic `n`-process algorithm over `numObj` buffer locations of capacities `cap`,
supporting atomic multi-location `buffer-write` operations. -/
structure MultiAssignAlgo (n numObj : ℕ) (cap : Fin numObj → ℕ) (Val InVal OutVal : Type) where
  -- Local process state type.
  State : Type
  -- Initial state of process `p` given its input.
  initState : Fin n → InVal → State
  -- Write-once decision register derived from local state (`none` if undecided).
  decided : State → Option OutVal
  -- Next action poised by undecided process `p` in local state `s`.
  nextAct : Fin n → State → MultiAssignAct numObj Val
  -- Local transition after a local step, buffer read, or multi-write.
  stepState : Fin n → State → MultiAssignResp Val → State
  -- Write-once monotonicity for `stepState`.
  stepState_decided_mono : ∀ p s r v, decided s = some v → decided (stepState p s r) = some v

/-- Global configuration of a `MultiAssignAlgo`. -/
@[ext]
structure MultiAssignConfig {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (A : MultiAssignAlgo n numObj cap Val InVal OutVal) where
  -- Current buffer contents (bounded list of length `≤ cap o`) at each location `o`.
  bufVal : Fin numObj → List Val
  -- Current local state of each process `p`.
  procState : Fin n → A.State

/-- Initial configuration of a `MultiAssignAlgo` on input assignment `inp`. -/
def MultiAssignAlgo.initConfig {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (A : MultiAssignAlgo n numObj cap Val InVal OutVal) (inp : Fin n → InVal) :
    MultiAssignConfig A where
  bufVal := fun _ => []
  procState := fun p => A.initState p (inp p)

/-- Execute a single atomic step by process `p` in `MultiAssignAlgo`. -/
def MultiAssignAlgo.step {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) (p : Fin n) : MultiAssignConfig A :=
  match A.decided (C.procState p) with
  | some _ => C
  | none =>
    match A.nextAct p (C.procState p) with
    | .localStep =>
      { bufVal := C.bufVal
        procState := Function.update C.procState p (A.stepState p (C.procState p) []) }
    | .readBuf o =>
      { bufVal := C.bufVal
        procState := Function.update C.procState p
          (A.stepState p (C.procState p) (lBufferView (cap o) (C.bufVal o))) }
    | .multiWrite writes =>
      { bufVal := fun o =>
          match writes o with
          | none => C.bufVal o
          | some v => lBufferPush (cap o) (C.bufVal o) v
        procState := Function.update C.procState p (A.stepState p (C.procState p) []) }

/-- Execute a finite schedule `α : List (Fin n)` in a `MultiAssignAlgo`. -/
def MultiAssignAlgo.exec {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) : List (Fin n) → MultiAssignConfig A
  | [] => C
  | p :: α => A.exec (A.step C p) α

/-- `MultiAssignAlgo.exec` on empty schedule is the identity. -/
@[simp]
theorem MultiAssignAlgo.exec_nil {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) : A.exec C [] = C := rfl

/-- `MultiAssignAlgo.exec` on a cons schedule steps once and continues. -/
@[simp]
theorem MultiAssignAlgo.exec_cons {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) (p : Fin n) (α : List (Fin n)) :
    A.exec C (p :: α) = A.exec (A.step C p) α := rfl

/-- `MultiAssignAlgo.exec` distributes over schedule concatenation. -/
theorem MultiAssignAlgo.exec_append {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) (α β : List (Fin n)) :
    A.exec C (α ++ β) = A.exec (A.exec C α) β := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (A.step C p)

/-- Reachability for a `MultiAssignAlgo`. -/
def MultiAssignAlgo.Reachable {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) : Prop :=
  ∃ (inp : Fin n → InVal) (α : List (Fin n)), A.exec (A.initConfig inp) α = C

/-- Binary agreement for a `MultiAssignAlgo`. -/
def MultiAssignAlgo.BinaryAgreement {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (A : MultiAssignAlgo n numObj cap Val Bool Bool) : Prop :=
  ∀ C, A.Reachable C → ∀ p q u v,
    A.decided (C.procState p) = some u → A.decided (C.procState q) = some v → u = v

/-- Validity for a `MultiAssignAlgo`. -/
def MultiAssignAlgo.Validity {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (A : MultiAssignAlgo n numObj cap Val Bool Bool) : Prop :=
  ∀ inp α p v, A.decided ((A.exec (A.initConfig inp) α).procState p) = some v → ∃ q, inp q = v

/-- Obstruction-free termination for a `MultiAssignAlgo`. -/
def MultiAssignAlgo.ObstructionFree {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal) : Prop :=
  ∀ C, A.Reachable C → ∀ p,
    ∃ t : ℕ, (A.decided ((A.exec C (List.replicate t p)).procState p)).isSome

/-- Full correctness of an obstruction-free binary consensus `MultiAssignAlgo`. -/
structure MultiAssignAlgo.SolvesOFBinaryConsensus {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val : Type} (A : MultiAssignAlgo n numObj cap Val Bool Bool) : Prop where
  -- Binary agreement across all reachable configurations.
  agreement : A.BinaryAgreement
  -- Strong validity from initial inputs.
  validity : A.Validity
  -- Obstruction-free solo termination.
  obstructionFree : A.ObstructionFree

/-- Faithful embedding of any single-location `DetAlgo` over capacities `cap` (`lBufferObjSpec`)
into a `MultiAssignAlgo` whose multi-writes touch at most one location. -/
def detLBufferToMultiAssign {n numObj : ℕ} (cap : Fin numObj → ℕ) (Val InVal OutVal : Type)
    (A : DetAlgo n numObj (fun o => lBufferObjSpec (cap o) Val) InVal OutVal) :
    MultiAssignAlgo n numObj cap Val InVal OutVal where
  State := A.State
  initState := A.initState
  decided := A.decided
  nextAct := fun p s =>
    match A.nextAct p s with
    | none => .localStep
    | some ⟨o, .read⟩ => .readBuf o
    | some ⟨o, .write v⟩ => .multiWrite (fun o' => if o' = o then some v else none)
  stepState := fun p s resp =>
    match A.nextAct p s with
    | none => A.stepLocal p s
    | some ⟨o, .read⟩ => A.stepObj p s o resp
    | some ⟨o, .write _⟩ => A.stepObj p s o []
  stepState_decided_mono := fun p s resp v hdec => by
    cases hact : A.nextAct p s with
    | none => exact A.stepLocal_decided_mono p s v hdec
    | some act =>
      rcases act with ⟨o, op⟩
      cases op with
      | read => exact A.stepObj_decided_mono p s o resp v hdec
      | write _ => exact A.stepObj_decided_mono p s o [] v hdec

/-- Exact configuration equivalence between a `DetAlgo` on `lBufferObjSpec` and its
`detLBufferToMultiAssign` embedding. -/
theorem detLBufferToMultiAssign_exec {n numObj : ℕ} (cap : Fin numObj → ℕ)
    (Val InVal OutVal : Type)
    (A : DetAlgo n numObj (fun o => lBufferObjSpec (cap o) Val) InVal OutVal)
    (inp : Fin n → InVal) (α : List (Fin n)) :
    let M := detLBufferToMultiAssign cap Val InVal OutVal A
    (M.exec (M.initConfig inp) α).procState = (A.exec (A.initConfig inp) α).procState ∧
    (M.exec (M.initConfig inp) α).bufVal = (A.exec (A.initConfig inp) α).objVal := by
  intro M
  have hgen : ∀ (C : DetConfig A) (MC : MultiAssignConfig M),
      MC.procState = C.procState → MC.bufVal = C.objVal →
      (M.exec MC α).procState = (A.exec C α).procState ∧
      (M.exec MC α).bufVal = (A.exec C α).objVal := by
    induction α with
    | nil =>
      intro C MC hp hb
      exact ⟨hp, hb⟩
    | cons p α ih =>
      intro C MC hp hb
      rcases C with ⟨C_obj, C_proc⟩
      rcases MC with ⟨MC_buf, MC_proc⟩
      dsimp only at hp hb
      subst hp hb
      have hstep : M.step ⟨MC_buf, MC_proc⟩ p =
          ⟨(A.step ⟨MC_buf, MC_proc⟩ p).objVal, (A.step ⟨MC_buf, MC_proc⟩ p).procState⟩ := by
        unfold MultiAssignAlgo.step DetAlgo.step
        dsimp only [M, detLBufferToMultiAssign]
        cases hdec : A.decided (MC_proc p) with
        | some _ => rfl
        | none =>
          cases hact : A.nextAct p (MC_proc p) with
          | none => rfl
          | some act =>
            rcases act with ⟨o, op⟩
            cases op with
            | read =>
              ext o' <;> simp [lBufferObjSpec]
              by_cases h : o' = o <;> simp [h]
            | write v =>
              ext o' <;> simp [lBufferObjSpec]
              by_cases h : o' = o <;> simp [h]
      simp only [MultiAssignAlgo.exec_cons, DetAlgo.exec_cons, hstep]
      exact ih (A.step ⟨MC_buf, MC_proc⟩ p) _ rfl rfl
  exact hgen (A.initConfig inp) (M.initConfig inp) rfl rfl

/-- Single-step reachability closure for deterministic algorithms. -/
lemma det_reachable_step {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    {A : DetAlgo n numObj obj InVal OutVal} {C : DetConfig A} (hC : A.Reachable C) (p : Fin n) :
    A.Reachable (A.step C p) := by
  rcases hC with ⟨inp, α, rfl⟩
  exact ⟨inp, α ++ [p], by rw [A.exec_append]; rfl⟩

/-- Finite-schedule reachability closure for deterministic algorithms. -/
lemma det_reachable_exec {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    {A : DetAlgo n numObj obj InVal OutVal} {C : DetConfig A} (hC : A.Reachable C)
    (α : List (Fin n)) : A.Reachable (A.exec C α) := by
  rcases hC with ⟨inp, β, rfl⟩
  exact ⟨inp, β ++ α, A.exec_append _ β α⟩

/-- In a uniform-input execution of an obstruction-free binary consensus algorithm, any process
deciding solo must decide that uniform input. -/
lemma solo_validity_outcome {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hA : A.SolvesOFBinaryConsensus) (p : Fin n) (b : Bool) :
    ∃ t : ℕ, A.decided ((A.exec (A.initConfig (fun _ => b)) (List.replicate t p)).procState p) =
      some b := by
  obtain ⟨t, ht⟩ := hA.obstructionFree (A.initConfig (fun _ => b)) ⟨fun _ => b, [], rfl⟩ p
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨q, hq⟩ := hA.validity (fun _ => b) (List.replicate t p) p v hv
  exact ⟨t, by simpa [hq] using hv⟩

end ModelAndSpecs

/-! ## Section 2: Collapse of Herlihy's Consensus Hierarchy (Intro + `[EllenGS16-E9]`) -/

section HerlihyCollapse

/-- Instruction set `{fetch-and-add(2), test-and-set()}` on a single `ℕ` location (`init = 0`).
`tas` returns the old value and sets it to `1` iff the old value was `0` (matching the paper). -/
inductive Faa2TasOp where
  | faa2 : Faa2TasOp
  | tas : Faa2TasOp
  deriving DecidableEq, Repr

/-- `ObjSpec` for a single `{fetch-and-add(2), test-and-set()}` memory location (`init = 0`). -/
@[reducible] def faa2TasObjSpec : ObjSpec where
  Dom := ℕ
  init := 0
  Op := Faa2TasOp
  Resp := ℕ
  spec := fun old op =>
    match op with
    | .faa2 => (old + 2, old)
    | .tas => (if old = 0 then 1 else old, old)

/-- Single-location `{FAA(2), TAS()}` wait-free binary consensus protocol for any `n ≥ 2`:
processes with input `false` invoke `faa2` and decide `true` iff the return is odd; processes with
input `true` invoke `tas` and decide `true` iff the return is `0` or odd. -/
@[reducible] def faa2TasProto (n : ℕ) : DetAlgo n 1 (fun _ => faa2TasObjSpec) Bool Bool where
  State := Bool × Option Bool
  initState := fun _ inp => (inp, none)
  decided := fun s => s.2
  nextAct := fun _ s =>
    match s.2 with
    | some _ => none
    | none => some ⟨0, if s.1 then .tas else .faa2⟩
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s.2 with
    | some _ => s
    | none =>
      let d : Bool :=
        if s.1 then decide (resp = 0 ∨ resp % 2 = 1)
        else decide (resp % 2 = 1)
      (s.1, some d)
  stepLocal_decided_mono := fun _ _ _ h => h
  stepObj_decided_mono := fun _ s _ _ v h => by
    rcases s with ⟨inp, dec⟩
    cases dec with
    | none => cases h
    | some w => exact h

private theorem faa2TasProto_step_of_some (n : ℕ) (C : DetConfig (faa2TasProto n))
    (p : Fin n) (v : Bool) (hdec : (C.procState p).2 = some v) :
    (faa2TasProto n).step C p = C := by
  unfold DetAlgo.step
  dsimp only [faa2TasProto]
  rw [hdec]

private theorem faa2TasProto_step_obj_none (n : ℕ) (C : DetConfig (faa2TasProto n))
    (p : Fin n) (hdec : (C.procState p).2 = none) :
    ((faa2TasProto n).step C p).objVal 0 =
      if (C.procState p).1 then (if C.objVal 0 = 0 then 1 else C.objVal 0) else C.objVal 0 + 2 := by
  unfold DetAlgo.step
  dsimp only [faa2TasProto]
  rw [hdec]
  cases h : (C.procState p).1 <;> simp [faa2TasObjSpec]

private theorem faa2TasProto_step_proc_none (n : ℕ) (C : DetConfig (faa2TasProto n))
    (p q : Fin n) (hdec : (C.procState p).2 = none) :
    ((faa2TasProto n).step C p).procState q =
      if q = p then
        ((C.procState p).1,
         some (if (C.procState p).1 then decide (C.objVal 0 = 0 ∨ C.objVal 0 % 2 = 1)
               else decide (C.objVal 0 % 2 = 1)))
      else C.procState q := by
  unfold DetAlgo.step
  dsimp only [faa2TasProto]
  rw [hdec]
  cases h : (C.procState p).1 <;> by_cases hqp : q = p <;>
    simp [faa2TasObjSpec, hqp]

private theorem decided_const_step {n : ℕ} {α : Type} (g f : Fin n → α)
    (dec : α → Option Bool) (p : Fin n) (newS : α) (b : Bool)
    (hproc : ∀ q, g q = if q = p then newS else f q)
    (hnew : ∀ v, dec newS = some v → v = b)
    (hold : ∀ q v, dec (f q) = some v → v = b) :
    ∀ q v, dec (g q) = some v → v = b := by
  intro q v hq
  rw [hproc q] at hq
  by_cases hqp : q = p
  · subst hqp; simp only [↓reduceIte] at hq; exact hnew v hq
  · simp only [hqp, ↓reduceIte] at hq; exact hold q v hq

/-- Input bit preservation across any schedule in `faa2TasProto`. -/
private theorem faa2TasProto_input_eq (n : ℕ) (inp : Fin n → Bool) (α : List (Fin n)) (q : Fin n) :
    (((faa2TasProto n).exec ((faa2TasProto n).initConfig inp) α).procState q).1 = inp q := by
  induction α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α r ih =>
    rw [(faa2TasProto n).exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
    by_cases hqr : q = r
    · subst hqr
      cases hdec :
          (((faa2TasProto n).exec ((faa2TasProto n).initConfig inp) α).procState q).2 with
      | some v => rw [faa2TasProto_step_of_some n _ q v hdec]; exact ih
      | none => rw [faa2TasProto_step_proc_none n _ q q hdec]; simpa using ih
    · rw [(faa2TasProto n).step_procState_ne _ r hqr]; exact ih

/-- Global parity invariant for `faa2TasProto`: at `objVal 0 = 0`, no process has decided; at
positive even `objVal 0`, all decisions are `false` and some process had input `false`; at odd
`objVal 0`, all decisions are `true` and some process had input `true`. -/
private def Faa2TasInv (n : ℕ) (inp : Fin n → Bool) (C : DetConfig (faa2TasProto n)) : Prop :=
  (C.objVal 0 = 0 ∧ ∀ p, (C.procState p).2 = none) ∨
  (2 ≤ C.objVal 0 ∧ C.objVal 0 % 2 = 0 ∧
    (∀ p v, (C.procState p).2 = some v → v = false) ∧ (∃ q, inp q = false)) ∨
  (C.objVal 0 % 2 = 1 ∧
    (∀ p v, (C.procState p).2 = some v → v = true) ∧ (∃ q, inp q = true))

private theorem faa2TasProto_inv (n : ℕ) (inp : Fin n → Bool) (α : List (Fin n)) :
    Faa2TasInv n inp ((faa2TasProto n).exec ((faa2TasProto n).initConfig inp) α) := by
  induction α using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, fun _ => rfl⟩
  | append_singleton α p ih =>
    rw [(faa2TasProto n).exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
    let C := (faa2TasProto n).exec ((faa2TasProto n).initConfig inp) α
    change Faa2TasInv n inp C at ih
    have hinp_eq : (C.procState p).1 = inp p := faa2TasProto_input_eq n inp α p
    cases hdec : (C.procState p).2 with
    | some v => rw [faa2TasProto_step_of_some n C p v hdec]; exact ih
    | none =>
      have hobj := faa2TasProto_step_obj_none n C p hdec
      have hproc := fun q => faa2TasProto_step_proc_none n C p q hdec
      dsimp only [Faa2TasInv] at ih ⊢
      cases hbit : (C.procState p).1 with
      | false =>
        have hp0 : inp p = false := by rw [← hinp_eq, hbit]
        rw [hobj, hbit]
        rcases ih with ⟨hz, hnone⟩ | ⟨h2, heven, hdecAll, _⟩ | ⟨hodd, hdecAll, h1⟩
        · right; left
          refine ⟨by simp [hz], by simp [hz], ?_, ⟨p, hp0⟩⟩
          exact decided_const_step _ C.procState (fun s => s.2) p _ false hproc
            (fun v hv => by simpa [hbit, hz] using (Option.some.inj hv).symm)
            (fun q _ hq => by rw [hnone q] at hq; cases hq)
        · right; left
          refine ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
            by simp only [Bool.false_eq_true, ↓reduceIte]; omega, ?_, ⟨p, hp0⟩⟩
          exact decided_const_step _ C.procState (fun s => s.2) p _ false hproc
            (fun v hv => by simpa [hbit, heven] using (Option.some.inj hv).symm) hdecAll
        · right; right
          refine ⟨by simp; omega, ?_, h1⟩
          exact decided_const_step _ C.procState (fun s => s.2) p _ true hproc
            (fun v hv => by simpa [hbit, hodd] using (Option.some.inj hv).symm) hdecAll
      | true =>
        have hp1 : inp p = true := by rw [← hinp_eq, hbit]
        rw [hobj, hbit]
        rcases ih with ⟨hz, hnone⟩ | ⟨h2, heven, hdecAll, h0⟩ | ⟨hodd, hdecAll, _⟩
        · right; right
          refine ⟨by simp [hz], ?_, ⟨p, hp1⟩⟩
          exact decided_const_step _ C.procState (fun s => s.2) p _ true hproc
            (fun v hv => by simpa [hbit, hz] using (Option.some.inj hv).symm)
            (fun q _ hq => by rw [hnone q] at hq; cases hq)
        · right; left
          have hne0 : C.objVal 0 ≠ 0 := fun h => by dsimp only [C] at h; rw [h] at h2; omega
          refine ⟨by simp [hne0, h2], by simp [hne0, heven], ?_, h0⟩
          exact decided_const_step _ C.procState (fun s => s.2) p _ false hproc
            (fun v hv => by simpa [hbit, hne0, heven] using (Option.some.inj hv).symm) hdecAll
        · right; right
          have hne0 : C.objVal 0 ≠ 0 := fun h => by dsimp only [C] at h; rw [h] at hodd; omega
          refine ⟨by simp [hne0, hodd], ?_, ⟨p, hp1⟩⟩
          exact decided_const_step _ C.procState (fun s => s.2) p _ true hproc
            (fun v hv => by simpa [hbit, hodd] using (Option.some.inj hv).symm) hdecAll

/-- `faa2TasProto n` solves wait-free binary consensus in `1` step per process on `1` location
for any `n ≥ 2`. -/
theorem faa2TasProto_waitFree_consensus (n : ℕ) :
    WaitFreeBounded (faa2TasProto n) 1 ∧ (faa2TasProto n).SolvesOFBinaryConsensus := by
  have hwf : WaitFreeBounded (faa2TasProto n) 1 := by
    intro inp α p hcnt
    induction α using List.reverseRecOn with
    | nil => simp at hcnt
    | append_singleton α q ih =>
      rw [(faa2TasProto n).exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
      by_cases hqp : q = p
      · subst hqp
        cases hdec :
            (((faa2TasProto n).exec ((faa2TasProto n).initConfig inp) α).procState q).2 with
        | some v => rw [faa2TasProto_step_of_some n _ q v hdec]; simp [hdec]
        | none =>
          have hproc := faa2TasProto_step_proc_none n
            ((faa2TasProto n).exec ((faa2TasProto n).initConfig inp) α) q q hdec
          change Option.isSome (((faa2TasProto n).step _ q).procState q).2 = true
          rw [hproc]; simp
      · have hcnt' : 1 ≤ α.count p := by
          have hne_beq : (q == p) = false := beq_false_of_ne hqp
          rw [List.count_append, List.count_singleton, hne_beq] at hcnt
          simpa using hcnt
        rw [(faa2TasProto n).step_procState_ne _ q (Ne.symm hqp)]
        exact ih hcnt'
  refine ⟨hwf,
    { agreement := fun C hC p q u v hp hq => ?_
      validity := fun inp α p v hdec => ?_
      obstructionFree := obstructionFree_of_waitFreeBounded hwf }⟩
  · rcases hC with ⟨inp, α, rfl⟩
    rcases faa2TasProto_inv n inp α with ⟨_, hnone⟩ | ⟨_, _, hdecAll, _⟩ | ⟨_, hdecAll, _⟩
    · change ((((faa2TasProto n).exec ((faa2TasProto n).initConfig inp) α).procState p).2 =
        some u) at hp
      rw [hnone p] at hp; cases hp
    · rw [hdecAll p u hp, hdecAll q v hq]
    · rw [hdecAll p u hp, hdecAll q v hq]
  · rcases faa2TasProto_inv n inp α with ⟨_, hnone⟩ | ⟨_, _, hdecAll, h0⟩ | ⟨_, hdecAll, h1⟩
    · change ((((faa2TasProto n).exec ((faa2TasProto n).initConfig inp) α).procState p).2 =
        some v) at hdec
      rw [hnone p] at hdec; cases hdec
    · have hv : v = false := hdecAll p v hdec; subst hv; exact h0
    · have hv : v = true := hdecAll p v hdec; subst hv; exact h1

/-- Operations supported by `{read(), FAA(2)}` over `ℕ`, initialized to `0`. -/
inductive ReadFaa2Op where
  | read : ReadFaa2Op
  | faa2 : ReadFaa2Op
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), FAA(2)}` initialized to `0`. -/
@[reducible] def readFaa2ObjSpec : ObjSpec where
  Dom := ℕ
  init := 0
  Op := ReadFaa2Op
  Resp := ℕ
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .faa2 => (old + 2, old)

/-- Operations supported by `{read(), decrement()}` over `ℤ`, initialized to `1`. -/
inductive ReadDecOp where
  | read : ReadDecOp
  | dec : ReadDecOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), decrement()}` initialized to `1 : ℤ`. -/
@[reducible] def readDecObjSpec : ObjSpec where
  Dom := ℤ
  init := 1
  Op := ReadDecOp
  Resp := ℤ
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .dec => (old - 1, 0)

/-- Operations supported by `{decrement(), multiply(x)}` over `ℤ`, initialized to `1`. -/
inductive DecMulOp where
  | dec : DecMulOp
  | mul (x : ℤ) : DecMulOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{decrement(), multiply(x)}` initialized to `1 : ℤ` (responses carry
no shared state information, always `0`). -/
@[reducible] def decMulObjSpec : ObjSpec where
  Dom := ℤ
  init := 1
  Op := DecMulOp
  Resp := ℤ
  spec := fun old op =>
    match op with
    | .dec => (old - 1, 0)
    | .mul x => (old * x, 0)

/-- Operations supported by `{read(), decrement(), multiply(x)}` over `ℤ`, initialized to `1`. -/
inductive ReadDecMulOp where
  | read : ReadDecMulOp
  | dec : ReadDecMulOp
  | mul (x : ℤ) : ReadDecMulOp
  deriving DecidableEq, Repr

/-- Uniform `ObjSpec` for `{read(), decrement(), multiply(x)}` initialized to `1 : ℤ`. -/
@[reducible] def readDecMulObjSpec : ObjSpec where
  Dom := ℤ
  init := 1
  Op := ReadDecMulOp
  Resp := ℤ
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .dec => (old - 1, 0)
    | .mul x => (old * x, 0)

/-- Active-schedule predicate: every step in `α` is taken while the stepping process is undecided. -/
inductive ActiveSched {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (inp : Fin n → Bool) : List (Fin n) → Prop
  | nil : ActiveSched A inp []
  | snoc {α : List (Fin n)} {p : Fin n} :
      ActiveSched A inp α →
      A.decided ((A.exec (A.initConfig inp) α).procState p) = none →
      ActiveSched A inp (α ++ [p])

private theorem activeSched_count_le {n numObj B : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo n numObj obj Bool Bool} (hwf : WaitFreeBounded A B)
    (inp : Fin n → Bool) {α : List (Fin n)} (hact : ActiveSched A inp α) :
    ∀ p : Fin n, α.count p ≤ B := by
  induction hact with
  | nil => intro p; simp
  | @snoc α q _ hnone ih =>
    intro p
    by_cases hqp : q = p
    · subst hqp
      by_contra hgt
      have hge : B ≤ α.count q := by
        rw [List.count_append, List.count_singleton] at hgt
        simp at hgt
        omega
      have hsome := hwf inp α q hge
      rw [hnone] at hsome
      simp at hsome
    · have hne : (q == p) = false := beq_false_of_ne hqp
      rw [List.count_append, List.count_singleton, hne]
      simpa using ih p

private theorem list_length_eq_sum_count {n : ℕ} (α : List (Fin n)) :
    α.length = ∑ p : Fin n, α.count p := by
  induction α with
  | nil => simp
  | cons q α ih =>
    simp only [List.length_cons, List.count_cons, ih]
    rw [Finset.sum_add_distrib]
    congr 1
    have h1 : (∑ p : Fin n, (if q == p then 1 else 0)) = 1 := by
      have heq : ∀ p : Fin n, (if q == p then 1 else 0) = if p = q then 1 else 0 := by
        intro p
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne : (q == p) = false := beq_false_of_ne (Ne.symm hpq)
          simp [hpq, hne]
      simp_rw [heq]
      simp
    exact h1.symm

private theorem activeSched_length_le {n numObj B : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo n numObj obj Bool Bool} (hwf : WaitFreeBounded A B)
    (inp : Fin n → Bool) {α : List (Fin n)} (hact : ActiveSched A inp α) :
    α.length ≤ n * B := by
  rw [list_length_eq_sum_count]
  calc ∑ p : Fin n, α.count p
      ≤ ∑ _p : Fin n, B := Finset.sum_le_sum fun p _ => activeSched_count_le hwf inp hact p
    _ = n * B := by simp

/-- Global bivalence in a wait-free deterministic binary consensus algorithm: both `false` and
`true` are reachable by some execution from `C`. -/
def IsBivalentWF {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (C : DetConfig A) : Prop :=
  (∃ α p, A.decided ((A.exec C α).procState p) = some false) ∧
  (∃ β q, A.decided ((A.exec C β).procState q) = some true)

/-- Global `v`-univalence in a wait-free deterministic binary consensus algorithm. -/
def UnivalentWF {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (C : DetConfig A) (v : Bool) : Prop :=
  (∃ α p, A.decided ((A.exec C α).procState p) = some v) ∧
  (∀ β q u, A.decided ((A.exec C β).procState q) = some u → u = v)

private theorem init_isBivalentWF {n numObj B : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo n numObj obj Bool Bool} (hn : 2 ≤ n) (hwf : WaitFreeBounded A B)
    (hval : A.Validity) :
    IsBivalentWF A (A.initConfig (bivalentInitInput hn)) := by
  let inp := bivalentInitInput hn
  constructor
  · let p0 := procQ0 hn
    have hdec := hwf (fun _ => false) (List.replicate B p0) p0 (by simp)
    cases hd : A.decided ((A.exec (A.initConfig (fun _ => false))
        (List.replicate B p0)).procState p0) with
    | none => simp [hd] at hdec
    | some v =>
      obtain ⟨_, hv⟩ := hval (fun _ => false) (List.replicate B p0) p0 v hd
      subst hv
      have hrep := A.exec_indist_all_obj (A.initConfig (fun _ => false)) (A.initConfig inp)
        (List.replicate B p0) (P := fun p => p = p0)
        (fun p hp => by subst hp; simp [DetAlgo.initConfig, inp, bivalentInitInput, p0])
        rfl (fun p hp => List.eq_of_mem_replicate hp)
      exact ⟨List.replicate B p0, p0, by rw [← hrep.1 p0 rfl]; exact hd⟩
  · let p1 := procQ1 hn
    have hp1_ne : p1 ≠ procQ0 hn := by
      intro h; have := congrArg Fin.val h; simp [p1, procQ0, procQ1] at this
    have hdec := hwf (fun _ => true) (List.replicate B p1) p1 (by simp)
    cases hd : A.decided ((A.exec (A.initConfig (fun _ => true))
        (List.replicate B p1)).procState p1) with
    | none => simp [hd] at hdec
    | some v =>
      obtain ⟨_, hv⟩ := hval (fun _ => true) (List.replicate B p1) p1 v hd
      subst hv
      have hrep := A.exec_indist_all_obj (A.initConfig (fun _ => true)) (A.initConfig inp)
        (List.replicate B p1) (P := fun p => p = p1)
        (fun p hp => by subst hp; simp [DetAlgo.initConfig, inp, bivalentInitInput, hp1_ne])
        rfl (fun p hp => List.eq_of_mem_replicate hp)
      exact ⟨List.replicate B p1, p1, by rw [← hrep.1 p1 rfl]; exact hd⟩

/-- Existence of a critical bivalent configuration `C` and distinct processes `p₀ ≠ p₁` for any
wait-free binary consensus algorithm (`n ≥ 2`): every process is undecided in `C`, `A.step C p₀`
is `false`-univalent, and `A.step C p₁` is `true`-univalent. -/
theorem exists_critical_bivalent_wf {n numObj B : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo n numObj obj Bool Bool} (hn : 2 ≤ n) (hwf : WaitFreeBounded A B)
    (hagree : A.BinaryAgreement) (hval : A.Validity) :
    ∃ (C : DetConfig A) (p0 p1 : Fin n),
      A.Reachable C ∧ p0 ≠ p1 ∧
      (∀ p, A.decided (C.procState p) = none) ∧
      UnivalentWF A (A.step C p0) false ∧
      UnivalentWF A (A.step C p1) true := by
  classical
  let inp := bivalentInitInput hn
  let P : ℕ → Prop := fun s =>
    ∃ α : List (Fin n), ActiveSched A inp α ∧ α.length + s = n * B ∧
      IsBivalentWF A (A.exec (A.initConfig inp) α)
  have hex : ∃ s, P s := ⟨n * B, [], ActiveSched.nil, by simp, init_isBivalentWF hn hwf hval⟩
  let s0 := Nat.find hex
  obtain ⟨α, hact, hlen, hbiv⟩ := Nat.find_spec hex
  let C := A.exec (A.initConfig inp) α
  have hC_reach : A.Reachable C := ⟨inp, α, rfl⟩
  have hnoneAll : ∀ p, A.decided (C.procState p) = none := by
    intro p
    cases hd : A.decided (C.procState p) with
    | none => rfl
    | some u =>
      exfalso
      rcases hbiv with ⟨⟨β0, q0, hq0⟩, ⟨β1, q1, hq1⟩⟩
      cases u
      · have hp1 := A.exec_decided_mono C β1 hd
        have heq := hagree (A.exec C β1) (A.reachable_exec hC_reach β1) p q1 false true hp1 hq1
        cases heq
      · have hp0 := A.exec_decided_mono C β0 hd
        have heq := hagree (A.exec C β0) (A.reachable_exec hC_reach β0) p q0 true false hp0 hq0
        cases heq
  have hs0_pos : 1 ≤ s0 := by
    by_contra hlt
    have hs0_0 : Nat.find hex = 0 := by omega
    rw [hs0_0, Nat.add_zero] at hlen
    have hact1 : ActiveSched A inp (α ++ [procQ0 hn]) :=
      ActiveSched.snoc hact (hnoneAll (procQ0 hn))
    have hle1 := activeSched_length_le hwf inp hact1
    simp only [List.length_append, List.length_singleton] at hle1
    omega
  have hstep_not_biv : ∀ p : Fin n, ¬ IsBivalentWF A (A.step C p) := by
    intro p hbiv_p
    have hact1 : ActiveSched A inp (α ++ [p]) := ActiveSched.snoc hact (hnoneAll p)
    have hmin := Nat.find_min hex (m := s0 - 1) (by omega)
    apply hmin
    refine ⟨α ++ [p], hact1, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · simpa [C, A.exec_append] using hbiv_p
  have hstep_uni : ∀ p : Fin n, ∃ v : Bool, UnivalentWF A (A.step C p) v := by
    intro p
    obtain ⟨β, hβ_reach, v, hv⟩ :
        ∃ (β : List (Fin n)) (q : Fin n) (v : Bool),
          A.decided ((A.exec (A.step C p) β).procState q) = some v := by
      rcases hC_reach with ⟨inp', α', hCeq⟩
      let δ := List.replicate B p
      have hcnt : B ≤ (α' ++ [p] ++ δ).count p := by
        rw [List.count_append, List.count_append, List.count_replicate]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      have hsome := hwf inp' (α' ++ [p] ++ δ) p hcnt
      cases hd : A.decided ((A.exec (A.initConfig inp') (α' ++ [p] ++ δ)).procState p) with
      | none => rw [hd] at hsome; cases hsome
      | some v =>
        refine ⟨δ, p, v, ?_⟩
        rw [A.exec_append, A.exec_append, hCeq] at hd
        exact hd
    refine ⟨v, ⟨β, hβ_reach, hv⟩, ?_⟩
    intro γ q u hqu
    by_contra hne
    apply hstep_not_biv p
    have hu_eq : u = !v := by cases u <;> cases v <;> simp_all
    cases v
    · have ht : u = true := by simpa using hu_eq
      exact ⟨⟨β, hβ_reach, hv⟩, ⟨γ, q, ht ▸ hqu⟩⟩
    · have hf : u = false := by simpa using hu_eq
      exact ⟨⟨γ, q, hf ▸ hqu⟩, ⟨β, hβ_reach, hv⟩⟩
  have hex_false : ∃ p0 : Fin n, UnivalentWF A (A.step C p0) false := by
    rcases hbiv.1 with ⟨β, q, hq⟩
    cases β with
    | nil =>
      simp only [DetAlgo.exec_nil] at hq
      rw [hnoneAll q] at hq
      cases hq
    | cons p0 β' =>
      refine ⟨p0, ?_⟩
      obtain ⟨v, hv⟩ := hstep_uni p0
      have hv_f : v = false := (hv.2 β' q false hq).symm
      exact hv_f ▸ hv
  have hex_true : ∃ p1 : Fin n, UnivalentWF A (A.step C p1) true := by
    rcases hbiv.2 with ⟨β, q, hq⟩
    cases β with
    | nil =>
      simp only [DetAlgo.exec_nil] at hq
      rw [hnoneAll q] at hq
      cases hq
    | cons p1 β' =>
      refine ⟨p1, ?_⟩
      obtain ⟨v, hv⟩ := hstep_uni p1
      have hv_t : v = true := (hv.2 β' q true hq).symm
      exact hv_t ▸ hv
  obtain ⟨p0, hp0⟩ := hex_false
  obtain ⟨p1, hp1⟩ := hex_true
  have hp01 : p0 ≠ p1 := by
    intro heq
    subst heq
    obtain ⟨β, q, hq⟩ := hp1.1
    have hft := hp0.2 β q true hq
    cases hft
  exact ⟨C, p0, p1, hC_reach, hp01, hnoneAll, hp0, hp1⟩

private theorem univalentWF_contradict_of_indist {n numObj B : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo n numObj obj Bool Bool} (hwf : WaitFreeBounded A B)
    {C1 C2 : DetConfig A} (hC1 : A.Reachable C1) (p2 : Fin n)
    (h1 : UnivalentWF A C1 false) (h2 : UnivalentWF A C2 true)
    (hproc : C1.procState p2 = C2.procState p2) (hobj : C1.objVal = C2.objVal) : False := by
  rcases hC1 with ⟨inp1, α1, rfl⟩
  let δ := List.replicate B p2
  have hcnt : B ≤ (α1 ++ δ).count p2 := by
    rw [List.count_append, List.count_replicate]
    simp
  have hsome := hwf inp1 (α1 ++ δ) p2 hcnt
  cases hd : A.decided ((A.exec (A.initConfig inp1) (α1 ++ δ)).procState p2) with
  | none => simp [hd] at hsome
  | some u =>
    rw [A.exec_append] at hd
    have hu_f : u = false := h1.2 δ p2 u hd
    have hrep := A.exec_indist_all_obj (A.exec (A.initConfig inp1) α1) C2 δ
      (P := fun p => p = p2) (fun p hp => by subst hp; exact hproc)
      hobj (fun p hp => List.eq_of_mem_replicate hp)
    have hd2 : A.decided ((A.exec C2 δ).procState p2) = some u := by
      rw [← hrep.1 p2 rfl]; exact hd
    have hu_t : u = true := h2.2 δ p2 u hd2
    rw [hu_f] at hu_t
    cases hu_t

private theorem univalentWF_after_step {n numObj B : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo n numObj obj Bool Bool} (hwf : WaitFreeBounded A B)
    {C : DetConfig A} (hC : A.Reachable C) {p q : Fin n} (r : Fin n) {v : Bool}
    (hv : UnivalentWF A (A.step C p) v) :
    UnivalentWF A (A.step (A.step C p) q) v := by
  refine ⟨?_, fun β s u h => hv.2 (q :: β) s u h⟩
  have hreach : A.Reachable (A.step (A.step C p) q) :=
    A.reachable_exec (A.reachable_exec hC [p]) [q]
  rcases hreach with ⟨inp', α', heq⟩
  have hsome := hwf inp' (α' ++ List.replicate B r) r (by rw [List.count_append]; simp)
  cases hd : A.decided ((A.exec (A.initConfig inp') (α' ++ List.replicate B r)).procState r) with
  | none => simp [hd] at hsome
  | some u =>
    rw [A.exec_append, heq] at hd
    have hu : u = v := hv.2 (q :: List.replicate B r) r u hd
    exact ⟨List.replicate B r, r, hu ▸ hd⟩

/-- Generic `3`-process wait-free consensus impossibility for any uniform instruction set
whose operations commute on memory values. -/
private theorem commuting_mem_no_waitFree_3consensus {numObj B : ℕ} (spec : ObjSpec)
    (hcomm : ∀ old op1 op2,
      (spec.spec (spec.spec old op1).1 op2).1 = (spec.spec (spec.spec old op2).1 op1).1)
    (A : DetAlgo 3 numObj (fun _ => spec) Bool Bool)
    (hwf : WaitFreeBounded A B) (hagree : A.BinaryAgreement) (hval : A.Validity) : False := by
  obtain ⟨C, p0, p1, hC_reach, hp01, hnoneAll, hp0, hp1⟩ :=
    exists_critical_bivalent_wf (by decide : 2 ≤ 3) hwf hagree hval
  have hp2_ex : ∃ p2 : Fin 3, p2 ≠ p0 ∧ p2 ≠ p1 := by
    fin_cases p0 <;> fin_cases p1 <;> decide
  obtain ⟨p2, hp20, hp21⟩ := hp2_ex
  have hp0_undec : A.decided (C.procState p0) = none := hnoneAll p0
  have hp1_undec : A.decided (C.procState p1) = none := hnoneAll p1
  have hstep10 := univalentWF_after_step hwf hC_reach (p := p0) (q := p1) p2 hp0
  have hstep01 := univalentWF_after_step hwf hC_reach (p := p1) (q := p0) p2 hp1
  have hproc2 : (A.step (A.step C p0) p1).procState p2 =
      (A.step (A.step C p1) p0).procState p2 := by
    rw [A.step_procState_ne _ p1 hp21, A.step_procState_ne _ p0 hp20,
        A.step_procState_ne _ p0 hp20, A.step_procState_ne _ p1 hp21]
  have hobj_eq : (A.step (A.step C p0) p1).objVal = (A.step (A.step C p1) p0).objVal := by
    let C0 := A.step C p0
    let C1 := A.step C p1
    have hst0 : C0.procState p1 = C.procState p1 := A.step_procState_ne C p0 hp01.symm
    have hst1 : C1.procState p0 = C.procState p0 := A.step_procState_ne C p1 hp01
    change (A.step C0 p1).objVal = (A.step C1 p0).objVal
    funext o
    unfold DetAlgo.step
    rw [hst0, hst1, hp0_undec, hp1_undec]
    dsimp only [C0, C1, DetAlgo.step]
    rw [hp0_undec, hp1_undec]
    cases h0 : A.nextAct p0 (C.procState p0) <;> cases h1 : A.nextAct p1 (C.procState p1)
    · rfl
    · rename_i a1; rcases a1 with ⟨o1, op1⟩; rfl
    · rename_i a0; rcases a0 with ⟨o0, op0⟩; rfl
    · rename_i a0 a1; rcases a0 with ⟨o0, op0⟩; rcases a1 with ⟨o1, op1⟩
      dsimp only
      by_cases h01 : o0 = o1
      · subst h01
        by_cases hoo : o = o0
        · subst hoo; simp [hcomm]
        · simp [hoo]
      · by_cases hoo0 : o = o0 <;> by_cases hoo1 : o = o1 <;> simp_all
  exact univalentWF_contradict_of_indist hwf
    (A.reachable_exec (A.reachable_exec hC_reach [p0]) [p1]) p2
    hstep10 hstep01 hproc2 hobj_eq

/-- **Herlihy Collapse (`read` + `FAA(2)` Impossibility):** No `3`-process wait-free binary
consensus algorithm exists using any number `numObj` of `{read, FAA(2)}` objects. -/
theorem readFaa2_no_waitFree_3consensus {numObj B : ℕ}
    (A : DetAlgo 3 numObj (fun _ => readFaa2ObjSpec) Bool Bool)
    (hwf : WaitFreeBounded A B) (hagree : A.BinaryAgreement) (hval : A.Validity) : False :=
  commuting_mem_no_waitFree_3consensus readFaa2ObjSpec
    (fun old op1 op2 => by cases op1 <;> cases op2 <;> simp [readFaa2ObjSpec])
    A hwf hagree hval

/-- **Herlihy Collapse (`read` + `TAS` Impossibility):** No `3`-process wait-free binary
consensus algorithm exists using any number `numObj` of `{read, test-and-set}` objects. -/
theorem readTas_no_waitFree_3consensus {numObj B : ℕ}
    (A : DetAlgo 3 numObj (fun _ => readTasObjSpec) Bool Bool)
    (hwf : WaitFreeBounded A B) (hagree : A.BinaryAgreement) (hval : A.Validity) : False :=
  commuting_mem_no_waitFree_3consensus readTasObjSpec
    (fun old op1 op2 => by cases op1 <;> cases op2 <;> simp [readTasObjSpec])
    A hwf hagree hval

/-- Generic `2`-process wait-free consensus impossibility for any uniform instruction set where
every operation is either trivial (`spec old op = (old, _)`) or a commuting silent update returning
a constant response `c`. -/
private theorem silent_commuting_no_waitFree_2consensus {numObj B : ℕ} (spec : ObjSpec)
    (isTriv : spec.Op → Bool)
    (htriv : ∀ old op, isTriv op = true → (spec.spec old op).1 = old)
    (hsilent : ∃ c : spec.Resp, ∀ old op, isTriv op = false → (spec.spec old op).2 = c)
    (hcomm : ∀ old op1 op2, isTriv op1 = false → isTriv op2 = false →
      (spec.spec (spec.spec old op1).1 op2).1 = (spec.spec (spec.spec old op2).1 op1).1)
    (A : DetAlgo 2 numObj (fun _ => spec) Bool Bool)
    (hwf : WaitFreeBounded A B) (hagree : A.BinaryAgreement) (hval : A.Validity) : False := by
  obtain ⟨C, p0, p1, hC_reach, hp01, hnoneAll, hp0, hp1⟩ :=
    exists_critical_bivalent_wf (by decide : 2 ≤ 2) hwf hagree hval
  have hp0_undec : A.decided (C.procState p0) = none := hnoneAll p0
  have hp1_undec : A.decided (C.procState p1) = none := hnoneAll p1
  have htriv_kill : ∀ {p q : Fin 2} {b : Bool} (hpq : p ≠ q)
      (hp : UnivalentWF A (A.step C p) b) (hq : UnivalentWF A (A.step C q) (!b)),
      (A.nextAct p (C.procState p) = none ∨
        ∃ o op, A.nextAct p (C.procState p) = some ⟨o, op⟩ ∧ isTriv op = true) → False := by
    intro p q b hpq hp hq hact
    have hobj_p : (A.step C p).objVal = C.objVal := by
      unfold DetAlgo.step
      rw [hnoneAll p]
      rcases hact with hnone | ⟨o, op, hsome, htr⟩
      · simp [hnone]
      · simp [hsome]; funext o'; by_cases h : o' = o <;> simp [h, htriv _ _ htr]
    let Cp := A.step C p
    have hq_st : Cp.procState q = C.procState q := A.step_procState_ne C p hpq.symm
    have hreach_pq : A.Reachable (A.step Cp q) :=
      A.reachable_exec (A.reachable_exec hC_reach [p]) [q]
    have hstep_eq : (A.step Cp q).procState q = (A.step C q).procState q := by
      unfold DetAlgo.step
      rw [hq_st, hnoneAll q, hobj_p]
      cases A.nextAct q (C.procState q) <;> simp
    have hobj_eq : (A.step Cp q).objVal = (A.step C q).objVal := by
      unfold DetAlgo.step
      rw [hq_st, hnoneAll q, hobj_p]
      cases A.nextAct q (C.procState q) <;> rfl
    cases b with
    | false =>
      exact univalentWF_contradict_of_indist hwf hreach_pq q
        (univalentWF_after_step hwf hC_reach q hp) hq hstep_eq hobj_eq
    | true =>
      exact univalentWF_contradict_of_indist hwf (A.reachable_exec hC_reach [q]) q
        hq (univalentWF_after_step hwf hC_reach q hp) hstep_eq.symm hobj_eq.symm
  cases h0 : A.nextAct p0 (C.procState p0) with
  | none => exact htriv_kill hp01 hp0 hp1 (Or.inl h0)
  | some a0 =>
    rcases a0 with ⟨o0, op0⟩
    by_cases ht0 : isTriv op0 = true
    · exact htriv_kill hp01 hp0 hp1 (Or.inr ⟨o0, op0, h0, ht0⟩)
    · have hf0 : isTriv op0 = false := Bool.eq_false_iff.2 ht0
      cases h1 : A.nextAct p1 (C.procState p1) with
      | none => exact htriv_kill hp01.symm hp1 hp0 (Or.inl h1)
      | some a1 =>
        rcases a1 with ⟨o1, op1⟩
        by_cases ht1 : isTriv op1 = true
        · exact htriv_kill hp01.symm hp1 hp0 (Or.inr ⟨o1, op1, h1, ht1⟩)
        · have hf1 : isTriv op1 = false := Bool.eq_false_iff.2 ht1
          obtain ⟨c, hc⟩ := hsilent
          have heq_cfg : A.step (A.step C p0) p1 = A.step (A.step C p1) p0 := by
            let C0 := A.step C p0
            let C1 := A.step C p1
            have hst0 : C0.procState p1 = C.procState p1 := A.step_procState_ne C p0 hp01.symm
            have hst1 : C1.procState p0 = C.procState p0 := A.step_procState_ne C p1 hp01
            change A.step C0 p1 = A.step C1 p0
            ext o
            · unfold DetAlgo.step
              rw [hst0, hst1, hp0_undec, hp1_undec]
              dsimp only [C0, C1, DetAlgo.step]
              simp only [hp0_undec, hp1_undec, h0, h1]
              by_cases h01 : o0 = o1
              · subst h01
                by_cases hoo : o = o0
                · subst hoo; simp [hcomm _ _ _ hf0 hf1]
                · simp [hoo]
              · by_cases hoo0 : o = o0 <;> by_cases hoo1 : o = o1 <;> simp_all
            · unfold DetAlgo.step
              rw [hst0, hst1, hp0_undec, hp1_undec]
              dsimp only [C0, C1, DetAlgo.step]
              simp only [hp0_undec, hp1_undec, h0, h1]
              by_cases h01 : o0 = o1
              · subst h01
                simp [hc _ _ hf0, hc _ _ hf1, Function.update_comm hp01]
              · simp only [hc _ _ hf0, hc _ _ hf1]
                rw [Function.update_comm hp01]
          have h10 := univalentWF_after_step hwf hC_reach (p := p1) (q := p0) p0 hp1
          obtain ⟨β, q, hq⟩ := h10.1
          have hft := hp0.2 (p1 :: β) q true (by
            change A.decided ((A.exec (A.step (A.step C p0) p1) β).procState q) = some true
            rw [heq_cfg]
            exact hq)
          cases hft

/-- **Herlihy Collapse (`read` + `dec` Impossibility):** No `2`-process wait-free binary
consensus algorithm exists using any number `numObj` of `{read, decrement}` objects. -/
theorem readDec_no_waitFree_2consensus {numObj B : ℕ}
    (A : DetAlgo 2 numObj (fun _ => readDecObjSpec) Bool Bool)
    (hwf : WaitFreeBounded A B) (hagree : A.BinaryAgreement) (hval : A.Validity) : False :=
  silent_commuting_no_waitFree_2consensus readDecObjSpec
    (fun op => match op with | .read => true | .dec => false)
    (fun _ op h => by cases op <;> simp_all [readDecObjSpec])
    ⟨0, fun _ op h => by cases op <;> simp_all [readDecObjSpec]⟩
    (fun old op1 op2 h1 h2 => by cases op1 <;> cases op2 <;> simp_all [readDecObjSpec])
    A hwf hagree hval

/-- **Herlihy Collapse (`read` + `mul` Impossibility):** No `2`-process wait-free binary
consensus algorithm exists using any number `numObj` of `{read, multiply}` objects. -/
theorem readMul_no_waitFree_2consensus {numObj B : ℕ}
    (A : DetAlgo 2 numObj (fun _ => readMulObjSpec) Bool Bool)
    (hwf : WaitFreeBounded A B) (hagree : A.BinaryAgreement) (hval : A.Validity) : False :=
  silent_commuting_no_waitFree_2consensus readMulObjSpec
    (fun op => match op with | .read => true | .mul _ => false)
    (fun _ op h => by cases op <;> simp_all [readMulObjSpec])
    ⟨0, fun _ op h => by cases op <;> simp_all [readMulObjSpec]⟩
    (fun old op1 op2 h1 h2 => by
      cases op1 <;> cases op2 <;> simp_all [readMulObjSpec, Nat.mul_right_comm])
    A hwf hagree hval

/-- **Herlihy Collapse (`dec` + `mul` Impossibility):** No `2`-process wait-free binary
consensus algorithm exists using any number `numObj` of `{decrement, multiply}` objects. -/
theorem decMul_no_waitFree_2consensus {numObj B : ℕ}
    (A : DetAlgo 2 numObj (fun _ => decMulObjSpec) Bool Bool)
    (hwf : WaitFreeBounded A B) (hagree : A.BinaryAgreement) (hval : A.Validity) : False := by
  let inp : Fin 2 → Bool := fun p => if p.val = 0 then false else true
  have hsolo_indep : ∀ (p : Fin 2) (C1 C2 : DetConfig A) (k : ℕ),
      C1.procState p = C2.procState p →
      (A.exec C1 (List.replicate k p)).procState p =
        (A.exec C2 (List.replicate k p)).procState p := by
    intro p C1 C2 k hst
    induction k generalizing C1 C2 with
    | zero => exact hst
    | succ k ih =>
      simp only [List.replicate_succ, DetAlgo.exec_cons]
      apply ih
      unfold DetAlgo.step
      rw [hst]
      cases A.decided (C2.procState p) with
      | some _ => exact hst
      | none =>
        cases A.nextAct p (C2.procState p) with
        | none => simp
        | some act =>
          rcases act with ⟨o, op⟩
          cases op <;> simp [decMulObjSpec]
  have hs0 := hwf (fun _ => false) (List.replicate B 0) 0 (by simp)
  cases hd0 : A.decided ((A.exec (A.initConfig (fun _ => false))
      (List.replicate B 0)).procState 0) with
  | none => simp [hd0] at hs0
  | some v0 =>
    obtain ⟨_, hv0⟩ := hval (fun _ => false) (List.replicate B 0) 0 v0 hd0
    subst hv0
    have h0_eq := hsolo_indep 0 (A.initConfig (fun _ => false)) (A.initConfig inp) B rfl
    let C1 := A.exec (A.initConfig inp) (List.replicate B 0)
    have hdec0 : A.decided (C1.procState 0) = some false := by rw [← h0_eq]; exact hd0
    have hs1 := hwf (fun _ => true) (List.replicate B 1) 1 (by simp)
    cases hd1 : A.decided ((A.exec (A.initConfig (fun _ => true))
        (List.replicate B 1)).procState 1) with
    | none => simp [hd1] at hs1
    | some v1 =>
      obtain ⟨_, hv1⟩ := hval (fun _ => true) (List.replicate B 1) 1 v1 hd1
      subst hv1
      have hp1_init : (A.initConfig (fun _ => true)).procState 1 = C1.procState 1 := by
        rw [A.exec_procState_of_not_mem (A.initConfig inp) (List.replicate B 0)
          (fun h => by have := List.eq_of_mem_replicate h; cases this)]
        rfl
      have h1_eq := hsolo_indep 1 (A.initConfig (fun _ => true)) C1 B hp1_init
      let C2 := A.exec C1 (List.replicate B 1)
      have hdec1 : A.decided (C2.procState 1) = some true := by rw [← h1_eq]; exact hd1
      have hdec0' : A.decided (C2.procState 0) = some false :=
        A.exec_decided_mono C1 (List.replicate B 1) hdec0
      have hreach2 : A.Reachable C2 := ⟨inp, List.replicate B 0 ++ List.replicate B 1, by
        rw [A.exec_append]⟩
      have heq := hagree C2 hreach2 0 1 false true hdec0' hdec1
      cases heq

/-! ### `[EllenGS16-E9]`: Published `{read, decrement, multiply(n)}` Counterexample & Repair -/

/-- Published `{read, decrement, multiply(n)}` protocol (`[EllenGS16-E9]`): decides `true` iff
returned `r > 0`, `false` iff returned `r < 0`, and leaves `r = 0` undecided (`none`). -/
def readDecMulPublished (n : ℕ) : DetAlgo n 1 (fun _ => readDecMulObjSpec) Bool Bool where
  State := Bool × ℕ × Option Bool
  initState := fun _ inp => (inp, 0, none)
  decided := fun s => s.2.2
  nextAct := fun _ s =>
    if s.2.2.isSome then none
    else match s.2.1 with
      | 0 => some ⟨0, if s.1 then .mul (n : ℤ) else .dec⟩
      | 1 => some ⟨0, .read⟩
      | _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s.2.2 with
    | some _ => s
    | none =>
      match s.2.1 with
      | 0 => (s.1, 1, none)
      | 1 =>
        let d : Option Bool :=
          if 0 < resp then some true
          else if resp < 0 then some false
          else none
        (s.1, 2, d)
      | _ => s
  stepLocal_decided_mono := fun _ _ _ h => h
  stepObj_decided_mono := fun _ s _ _ v h => by
    rcases s with ⟨inp, st, dec⟩
    cases dec with
    | none => cases h
    | some w => exact h

/-- **Formal Counterexample (`[EllenGS16-E9]`):** On `n = 2` with inputs `(false, true)`, if
process `0` executes `decrement()` (`1 -> 0`) and process `1` executes `multiply(2)` (`0 -> 0`),
then BOTH processes read `0` and remain permanently undecided (`none`) after running to completion,
falsifying wait-free and obstruction-free termination of the published rule (`r > 0` vs `r < 0`). -/
theorem erratum_E9_published_protocol_stuck :
    let A := readDecMulPublished 2
    let inp : Fin 2 → Bool := fun p => if p.val = 0 then false else true
    let C := A.exec (A.initConfig inp) [0, 1, 0, 1]
    C.objVal 0 = 0 ∧
    A.decided (C.procState 0) = none ∧
    A.decided (C.procState 1) = none ∧
    (∀ p α, A.decided ((A.exec C α).procState p) = none) := by
  intro A inp C
  have hmem : C.objVal 0 = 0 := by decide
  have h0 : A.decided (C.procState 0) = none := by decide
  have h1 : A.decided (C.procState 1) = none := by decide
  refine ⟨hmem, h0, h1, ?_⟩
  intro p α
  have hstuck : ∀ C' : DetConfig A,
      (∀ q : Fin 2, (C'.procState q).2.1 = 2 ∧ (C'.procState q).2.2 = none) →
      ∀ q : Fin 2, ((A.step C' q).procState q).2.1 = 2 ∧
        ((A.step C' q).procState q).2.2 = none := by
    intro C' hinv q
    obtain ⟨hst, hdec⟩ := hinv q
    unfold DetAlgo.step
    dsimp only [A, readDecMulPublished]
    rw [hdec]
    simp [hst, hdec]
  have hloop : ∀ β : List (Fin 2), ∀ C' : DetConfig A,
      (∀ q : Fin 2, (C'.procState q).2.1 = 2 ∧ (C'.procState q).2.2 = none) →
      ∀ q : Fin 2, ((A.exec C' β).procState q).2.2 = none := by
    intro β
    induction β with
    | nil => intro C' hinv q; exact (hinv q).2
    | cons r β ih =>
      intro C' hinv q
      apply ih
      intro s
      by_cases hsr : s = r
      · subst hsr; exact hstuck C' hinv s
      · rw [A.step_procState_ne C' r hsr]
        exact hinv s
  apply hloop α C
  intro q
  fin_cases q <;> decide

/-- **Repaired `{read, decrement, multiply(n)}` Wait-Free Protocol (`[EllenGS16-E9]`):**
Initializes memory to `1`; processes with input `false` invoke `decrement()`, processes with input
`true` invoke `multiply(n)`, and every process then invokes `read()`, deciding `false` iff the
returned value satisfies `r ≤ 0` and `true` iff `0 < r`. -/
@[reducible] def readDecMulProto (n : ℕ) : DetAlgo n 1 (fun _ => readDecMulObjSpec) Bool Bool where
  State := Bool × ℕ × Option Bool
  initState := fun _ inp => (inp, 0, none)
  decided := fun s => s.2.2
  nextAct := fun _ s =>
    match s.2.2 with
    | some _ => none
    | none =>
      match s.2.1 with
      | 0 => some ⟨0, if s.1 then .mul (n : ℤ) else .dec⟩
      | _ => some ⟨0, .read⟩
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s.2.2 with
    | some _ => s
    | none =>
      match s.2.1 with
      | 0 => (s.1, 1, none)
      | _ => (s.1, 2, some (decide (0 < resp)))
  stepLocal_decided_mono := fun _ _ _ h => h
  stepObj_decided_mono := fun _ s _ _ v h => by
    rcases s with ⟨inp, st, dec⟩
    cases dec with
    | none => cases h
    | some w => exact h

private theorem readDecMulProto_step_of_some (n : ℕ) (C : DetConfig (readDecMulProto n))
    (p : Fin n) (v : Bool) (hdec : (C.procState p).2.2 = some v) :
    (readDecMulProto n).step C p = C := by
  unfold DetAlgo.step
  dsimp only [readDecMulProto]
  rw [hdec]

private theorem readDecMulProto_step_zero (n : ℕ) (C : DetConfig (readDecMulProto n))
    (p : Fin n) (hdec : (C.procState p).2.2 = none) (hst : (C.procState p).2.1 = 0) :
    ((readDecMulProto n).step C p).objVal 0 =
      (if (C.procState p).1 then C.objVal 0 * (n : ℤ) else C.objVal 0 - 1) ∧
    ∀ q, ((readDecMulProto n).step C p).procState q =
      if q = p then ((C.procState p).1, 1, none) else C.procState q := by
  unfold DetAlgo.step
  dsimp only [readDecMulProto]
  rw [hdec, hst]
  constructor
  · cases h : (C.procState p).1 <;> simp [readDecMulObjSpec]
  · intro q
    cases h : (C.procState p).1 <;> by_cases hqp : q = p <;> simp [readDecMulObjSpec, hqp]

private theorem readDecMulProto_step_pos (n : ℕ) (C : DetConfig (readDecMulProto n))
    (p : Fin n) (hdec : (C.procState p).2.2 = none) (hst : (C.procState p).2.1 ≠ 0) :
    ((readDecMulProto n).step C p).objVal 0 = C.objVal 0 ∧
    ∀ q, ((readDecMulProto n).step C p).procState q =
      if q = p then ((C.procState p).1, 2, some (decide (0 < C.objVal 0))) else C.procState q := by
  unfold DetAlgo.step
  dsimp only [readDecMulProto]
  rw [hdec]
  cases hst' : (C.procState p).2.1 with
  | zero => exact absurd hst' hst
  | succ _ =>
    constructor
    · simp [readDecMulObjSpec]
    · intro q
      by_cases hqp : q = p <;> simp [readDecMulObjSpec, hqp]

private def countDone0 {n : ℕ} (C : DetConfig (readDecMulProto n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n => (C.procState p).1 = false ∧ (C.procState p).2.1 ≠ 0).card

private def countRem0 {n : ℕ} (C : DetConfig (readDecMulProto n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n => (C.procState p).1 = false ∧ (C.procState p).2.1 = 0).card

private def countDone1 {n : ℕ} (C : DetConfig (readDecMulProto n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n => (C.procState p).1 = true ∧ (C.procState p).2.1 ≠ 0).card

private theorem readDecMulProto_state_inv (n : ℕ) (inp : Fin n → Bool) (α : List (Fin n)) (q : Fin n) :
    let s := ((readDecMulProto n).exec ((readDecMulProto n).initConfig inp) α).procState q
    s.1 = inp q ∧ (s.2.1 = 0 → s.2.2 = none) ∧
    (s.2.2.isSome → s.2.1 = 2) ∧ min 2 (α.count q) ≤ s.2.1 ∧ (2 ≤ α.count q → s.2.2.isSome) := by
  induction α using List.reverseRecOn with
  | nil => simp [DetAlgo.initConfig, readDecMulProto]
  | append_singleton α r ih =>
    rw [(readDecMulProto n).exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
    let C := (readDecMulProto n).exec ((readDecMulProto n).initConfig inp) α
    change (C.procState q).1 = inp q ∧ ((C.procState q).2.1 = 0 → (C.procState q).2.2 = none) ∧
      ((C.procState q).2.2.isSome → (C.procState q).2.1 = 2) ∧
      min 2 (α.count q) ≤ (C.procState q).2.1 ∧ (2 ≤ α.count q → (C.procState q).2.2.isSome) at ih
    change (((readDecMulProto n).step C r).procState q).1 = inp q ∧
      ((((readDecMulProto n).step C r).procState q).2.1 = 0 →
        (((readDecMulProto n).step C r).procState q).2.2 = none) ∧
      ((((readDecMulProto n).step C r).procState q).2.2.isSome →
        (((readDecMulProto n).step C r).procState q).2.1 = 2) ∧
      min 2 ((α ++ [r]).count q) ≤ (((readDecMulProto n).step C r).procState q).2.1 ∧
      (2 ≤ (α ++ [r]).count q → (((readDecMulProto n).step C r).procState q).2.2.isSome)
    by_cases hqr : q = r
    · subst hqr
      have hcnt_eq : (α ++ [q]).count q = α.count q + 1 := by simp
      rw [hcnt_eq]
      cases hdec : (C.procState q).2.2 with
      | some v =>
        rw [readDecMulProto_step_of_some n C q v hdec]
        have hst2 : (C.procState q).2.1 = 2 := ih.2.2.1 (by simp [hdec])
        refine ⟨ih.1, (fun h => by rw [h] at hst2; cases hst2), (fun _ => hst2), by omega,
          (fun _ => by simp [hdec])⟩
      | none =>
        by_cases hst : (C.procState q).2.1 = 0
        · rw [(readDecMulProto_step_zero n C q hdec hst).2 q]
          have hc0 : α.count q = 0 := by
            by_contra hc_ne
            have hmin : 1 ≤ min 2 (α.count q) := by omega
            have hle := ih.2.2.2.1
            omega
          simp [ih.1, hc0]
        · rw [(readDecMulProto_step_pos n C q hdec hst).2 q]
          simp [ih.1]
    · have hne : (r == q) = false := beq_false_of_ne (Ne.symm hqr)
      rw [List.count_append, List.count_singleton, hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [(readDecMulProto n).step_procState_ne _ r hqr]
      exact ih

private def ReadDecMulInv (n : ℕ) (inp : Fin n → Bool) (C : DetConfig (readDecMulProto n)) : Prop :=
  (C.objVal 0 = 1 - (countDone0 C : ℤ) ∧ countDone1 C = 0 ∧
    (countDone0 C = 0 → ∀ p, (C.procState p).2.2 = none) ∧
    (1 ≤ countDone0 C → ∀ p v, (C.procState p).2.2 = some v → v = false) ∧
    (1 ≤ countDone0 C → ∃ q, inp q = false)) ∨
  (C.objVal 0 ≤ 0 ∧ 1 ≤ countDone0 C ∧
    (∀ p v, (C.procState p).2.2 = some v → v = false) ∧ (∃ q, inp q = false)) ∨
  ((countRem0 C : ℤ) < C.objVal 0 ∧ 1 ≤ countDone1 C ∧
    (∀ p v, (C.procState p).2.2 = some v → v = true) ∧ (∃ q, inp q = true))

private theorem card_filter_update_same {n : ℕ} {α : Type} (g f : Fin n → α) (p : Fin n)
    (P : α → Prop) [DecidablePred P]
    (hother : ∀ q, q ≠ p → g q = f q) (hsame : P (g p) ↔ P (f p)) :
    (Finset.univ.filter fun q => P (g q)).card =
      (Finset.univ.filter fun q => P (f q)).card := by
  congr 1; ext q
  by_cases hqp : q = p
  · subst hqp; simp [hsame]
  · simp [hother q hqp]

private theorem card_filter_update_inc {n : ℕ} {α : Type} (g f : Fin n → α) (p : Fin n)
    (P : α → Prop) [DecidablePred P]
    (hother : ∀ q, q ≠ p → g q = f q) (hnp : ¬ P (f p)) (hp : P (g p)) :
    (Finset.univ.filter fun q => P (g q)).card =
      (Finset.univ.filter fun q => P (f q)).card + 1 := by
  have heq : Finset.univ.filter (fun q => P (g q)) =
      insert p (Finset.univ.filter fun q => P (f q)) := by
    ext q; by_cases hqp : q = p
    · subst hqp; simp [hp]
    · simp [hqp, hother q hqp]
  rw [heq, Finset.card_insert_of_notMem (by simp [hnp])]

private theorem card_filter_update_dec {n : ℕ} {α : Type} (g f : Fin n → α) (p : Fin n)
    (P : α → Prop) [DecidablePred P]
    (hother : ∀ q, q ≠ p → g q = f q) (hp : P (f p)) (hnp : ¬ P (g p)) :
    (Finset.univ.filter fun q => P (g q)).card =
      (Finset.univ.filter fun q => P (f q)).card - 1 := by
  have heq : Finset.univ.filter (fun q => P (g q)) =
      (Finset.univ.filter fun q => P (f q)).erase p := by
    ext q; by_cases hqp : q = p
    · subst hqp; simp [hnp]
    · simp [hqp, hother q hqp]
  rw [heq, Finset.card_erase_of_mem (by simp [hp])]

private theorem countRem0_lt_n_of_true {n : ℕ} (C : DetConfig (readDecMulProto n))
    (p : Fin n) (hp1 : (C.procState p).1 = true) : countRem0 C + 1 ≤ n := by
  unfold countRem0
  have hsub : Finset.univ.filter (fun q : Fin n => (C.procState q).1 = false ∧
      (C.procState q).2.1 = 0) ⊆ Finset.univ.erase p := by
    intro q hq
    rw [Finset.mem_erase]
    have hq' := (Finset.mem_filter.1 hq).2.1
    exact ⟨(fun heq => by subst heq; rw [hp1] at hq'; cases hq'), Finset.mem_univ q⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin] at hc
  have hp_lt := p.isLt
  omega

private theorem readDecMulProto_inv (n : ℕ) (hn : 2 ≤ n) (inp : Fin n → Bool) (α : List (Fin n)) :
    ReadDecMulInv n inp ((readDecMulProto n).exec ((readDecMulProto n).initConfig inp) α) := by
  induction α using List.reverseRecOn with
  | nil =>
    left
    refine ⟨by simp [countDone0, DetAlgo.initConfig, readDecMulProto],
      by simp [countDone1, DetAlgo.initConfig, readDecMulProto],
      fun _ _ => rfl, fun h => by simp [countDone0, DetAlgo.initConfig, readDecMulProto] at h,
      fun h => by simp [countDone0, DetAlgo.initConfig, readDecMulProto] at h⟩
  | append_singleton α p ih =>
    rw [(readDecMulProto n).exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
    let C := (readDecMulProto n).exec ((readDecMulProto n).initConfig inp) α
    change ReadDecMulInv n inp C at ih
    have hinp_eq : (C.procState p).1 = inp p := (readDecMulProto_state_inv n inp α p).1
    cases hdec : (C.procState p).2.2 with
    | some v => rw [readDecMulProto_step_of_some n C p v hdec]; exact ih
    | none =>
      by_cases hst : (C.procState p).2.1 = 0
      · obtain ⟨hobj, hproc⟩ := readDecMulProto_step_zero n C p hdec hst
        have hother : ∀ q, q ≠ p → ((readDecMulProto n).step C p).procState q = C.procState q :=
          fun q hqp => by rw [hproc q]; simp [hqp]
        have hp_new : ((readDecMulProto n).step C p).procState p = ((C.procState p).1, 1, none) := by
          rw [hproc p]; simp
        cases hbit : (C.procState p).1 with
        | false =>
          have hp0 : inp p = false := by rw [← hinp_eq, hbit]
          have hmem : ((readDecMulProto n).step C p).objVal 0 = C.objVal 0 - 1 := by
            simpa [hbit] using hobj
          have hd0' : countDone0 ((readDecMulProto n).step C p) = countDone0 C + 1 :=
            card_filter_update_inc _ C.procState p (fun s => s.1 = false ∧ s.2.1 ≠ 0) hother
              (by simp [hst]) (by rw [hp_new]; simp [hbit])
          have hr0' : countRem0 ((readDecMulProto n).step C p) = countRem0 C - 1 :=
            card_filter_update_dec _ C.procState p (fun s => s.1 = false ∧ s.2.1 = 0) hother
              (by simp [hbit, hst]) (by rw [hp_new]; simp)
          have hd1' : countDone1 ((readDecMulProto n).step C p) = countDone1 C :=
            card_filter_update_same _ C.procState p (fun s => s.1 = true ∧ s.2.1 ≠ 0) hother
              (by rw [hp_new]; simp [hbit])
          have hr0_pos : 1 ≤ countRem0 C :=
            Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hbit, hst⟩⟩
          rcases ih with ⟨hval, h1z, hz_none, hpos_f, _⟩ | ⟨hle, hd0_pos, hf, _⟩ |
              ⟨hlt, hd1_pos, ht, h1⟩
          · left
            refine ⟨by rw [hmem, hval, hd0']; push_cast; ring, by rw [hd1', h1z],
              fun hz => by rw [hd0'] at hz; omega, ?_, fun _ => ⟨p, hp0⟩⟩
            intro _
            exact decided_const_step _ C.procState (fun s => s.2.2) p _ false hproc
              (fun _ h => by cases h) fun q v hq => by
                by_cases h0z : countDone0 C = 0
                · rw [hz_none h0z q] at hq; cases hq
                · exact hpos_f (by omega) q v hq
          · right; left
            refine ⟨by rw [hmem]; dsimp only [C] at hle ⊢; omega, by rw [hd0']; omega, ?_, ⟨p, hp0⟩⟩
            exact decided_const_step _ C.procState (fun s => s.2.2) p _ false hproc
              (fun _ h => by cases h) hf
          · right; right
            refine ⟨by rw [hmem, hr0']; dsimp only [C] at hlt hr0_pos ⊢; omega,
              by rw [hd1']; exact hd1_pos, ?_, h1⟩
            exact decided_const_step _ C.procState (fun s => s.2.2) p _ true hproc
              (fun _ h => by cases h) ht
        | true =>
          have hp1 : inp p = true := by rw [← hinp_eq, hbit]
          have hmem : ((readDecMulProto n).step C p).objVal 0 = C.objVal 0 * (n : ℤ) := by
            simpa [hbit] using hobj
          have hd0' : countDone0 ((readDecMulProto n).step C p) = countDone0 C :=
            card_filter_update_same _ C.procState p (fun s => s.1 = false ∧ s.2.1 ≠ 0) hother
              (by rw [hp_new]; simp [hbit])
          have hr0' : countRem0 ((readDecMulProto n).step C p) = countRem0 C :=
            card_filter_update_same _ C.procState p (fun s => s.1 = false ∧ s.2.1 = 0) hother
              (by rw [hp_new]; simp [hbit])
          have hd1' : countDone1 ((readDecMulProto n).step C p) = countDone1 C + 1 :=
            card_filter_update_inc _ C.procState p (fun s => s.1 = true ∧ s.2.1 ≠ 0) hother
              (by simp [hst]) (by rw [hp_new]; simp [hbit])
          rcases ih with ⟨hval, h1z, hz_none, hpos_f, hex0⟩ | ⟨hle, hd0_pos, hf, h0⟩ |
              ⟨hlt, hd1_pos, ht, _⟩
          · by_cases h0z : countDone0 C = 0
            · right; right
              have hval1 : C.objVal 0 = 1 := by rw [hval, h0z]; norm_num
              have hr_bound : countRem0 C + 1 ≤ n := countRem0_lt_n_of_true C p hbit
              refine ⟨by rw [hmem, hval1, hr0']; dsimp only [C] at hr_bound ⊢; omega,
                by rw [hd1']; omega, ?_, ⟨p, hp1⟩⟩
              exact decided_const_step _ C.procState (fun s => s.2.2) p _ true hproc
                (fun _ h => by cases h) fun q _ hq => by rw [hz_none h0z q] at hq; cases hq
            · right; left
              have h0_pos : 1 ≤ countDone0 C := Nat.pos_of_ne_zero h0z
              have hle0 : C.objVal 0 ≤ 0 := by dsimp only [C] at hval h0_pos ⊢; rw [hval]; omega
              refine ⟨by rw [hmem]; exact mul_nonpos_of_nonpos_of_nonneg hle0 (Int.natCast_nonneg n),
                by rw [hd0']; exact h0_pos, ?_, hex0 h0_pos⟩
              exact decided_const_step _ C.procState (fun s => s.2.2) p _ false hproc
                (fun _ h => by cases h) (hpos_f (by omega))
          · right; left
            refine ⟨by rw [hmem]; exact mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg n),
              by rw [hd0']; exact hd0_pos, ?_, h0⟩
            exact decided_const_step _ C.procState (fun s => s.2.2) p _ false hproc
              (fun _ h => by cases h) hf
          · right; right
            have hpos_mem : 1 ≤ C.objVal 0 := by dsimp only [C] at hlt ⊢; omega
            have hn2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
            have hmul : C.objVal 0 ≤ C.objVal 0 * (n : ℤ) := by nlinarith
            refine ⟨by rw [hmem, hr0']; dsimp only [C] at hlt hmul ⊢; omega,
              by rw [hd1']; omega, ?_, ⟨p, hp1⟩⟩
            exact decided_const_step _ C.procState (fun s => s.2.2) p _ true hproc
              (fun _ h => by cases h) ht
      · obtain ⟨hobj, hproc⟩ := readDecMulProto_step_pos n C p hdec hst
        have hother : ∀ q, q ≠ p → ((readDecMulProto n).step C p).procState q = C.procState q :=
          fun q hqp => by rw [hproc q]; simp [hqp]
        have hp_new : ((readDecMulProto n).step C p).procState p =
            ((C.procState p).1, 2, some (decide (0 < C.objVal 0))) := by rw [hproc p]; simp
        have hd0' : countDone0 ((readDecMulProto n).step C p) = countDone0 C :=
          card_filter_update_same _ C.procState p (fun s => s.1 = false ∧ s.2.1 ≠ 0) hother
            (by rw [hp_new]; simp [hst])
        have hr0' : countRem0 ((readDecMulProto n).step C p) = countRem0 C :=
          card_filter_update_same _ C.procState p (fun s => s.1 = false ∧ s.2.1 = 0) hother
            (by rw [hp_new]; simp [hst])
        have hd1' : countDone1 ((readDecMulProto n).step C p) = countDone1 C :=
          card_filter_update_same _ C.procState p (fun s => s.1 = true ∧ s.2.1 ≠ 0) hother
            (by rw [hp_new]; simp [hst])
        have hp_counted : 1 ≤ countDone0 C + countDone1 C := by
          cases hbit : (C.procState p).1
          · have h1 : 1 ≤ countDone0 C :=
              Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hbit, hst⟩⟩
            omega
          · have h1 : 1 ≤ countDone1 C :=
              Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hbit, hst⟩⟩
            omega
        rcases ih with ⟨hval, h1z, _, hpos_f, hex0⟩ | ⟨hle, hd0_pos, hf, h0⟩ |
            ⟨hlt, hd1_pos, ht, h1⟩
        · left
          have hd0_pos : 1 ≤ countDone0 C := by dsimp only [C] at h1z hp_counted ⊢; omega
          have hle0 : C.objVal 0 ≤ 0 := by dsimp only [C] at hval hd0_pos ⊢; rw [hval]; omega
          have hfalse : decide (0 < C.objVal 0) = false := by
            rw [decide_eq_false_iff_not]; dsimp only [C] at hle0 ⊢; omega
          refine ⟨by rw [hobj, hd0', hval], by rw [hd1', h1z],
            fun _ => by dsimp only [C] at hd0' hd0_pos ⊢; omega, ?_,
            fun _ => hex0 hd0_pos⟩
          intro _
          exact decided_const_step _ C.procState (fun s => s.2.2) p _ false hproc
            (fun v hv => by simpa [hfalse] using (Option.some.inj hv).symm) (hpos_f hd0_pos)
        · right; left
          have hfalse : decide (0 < C.objVal 0) = false := by
            rw [decide_eq_false_iff_not]; dsimp only [C] at hle ⊢; omega
          refine ⟨by rw [hobj]; exact hle, by rw [hd0']; exact hd0_pos, ?_, h0⟩
          exact decided_const_step _ C.procState (fun s => s.2.2) p _ false hproc
            (fun v hv => by simpa [hfalse] using (Option.some.inj hv).symm) hf
        · right; right
          have htrue : decide (0 < C.objVal 0) = true := by
            rw [decide_eq_true_iff]; dsimp only [C] at hlt ⊢; omega
          refine ⟨by rw [hobj, hr0']; exact hlt, by rw [hd1']; exact hd1_pos, ?_, h1⟩
          exact decided_const_step _ C.procState (fun s => s.2.2) p _ true hproc
            (fun v hv => by simpa [htrue] using (Option.some.inj hv).symm) ht

/-- **Repaired `{read, decrement, multiply(n)}` Consensus (`[EllenGS16-E9]`):** For all `n ≥ 2`,
`readDecMulProto n` solves wait-free binary consensus in `2` steps per process on `1` memory
location. -/
theorem readDecMulProto_waitFree_consensus (n : ℕ) (hn : 2 ≤ n) :
    WaitFreeBounded (readDecMulProto n) 2 ∧ (readDecMulProto n).SolvesOFBinaryConsensus := by
  have hwf : WaitFreeBounded (readDecMulProto n) 2 :=
    fun inp α p h => (readDecMulProto_state_inv n inp α p).2.2.2.2 h
  refine ⟨hwf,
    { agreement := fun C hC p q u v hp hq => ?_
      validity := fun inp α p v hdec => ?_
      obstructionFree := obstructionFree_of_waitFreeBounded hwf }⟩
  · rcases hC with ⟨inp, α, rfl⟩
    rcases readDecMulProto_inv n hn inp α with
      ⟨_, _, hz_none, hpos_f, _⟩ | ⟨_, _, hf, _⟩ | ⟨_, _, ht, _⟩
    · by_cases h0z : countDone0 ((readDecMulProto n).exec ((readDecMulProto n).initConfig inp) α) = 0
      · change (((readDecMulProto n).exec ((readDecMulProto n).initConfig inp) α).procState p).2.2 =
          some u at hp
        rw [hz_none h0z p] at hp; cases hp
      · rw [hpos_f (by omega) p u hp, hpos_f (by omega) q v hq]
    · rw [hf p u hp, hf q v hq]
    · rw [ht p u hp, ht q v hq]
  · rcases readDecMulProto_inv n hn inp α with
      ⟨_, _, hz_none, hpos_f, hex0⟩ | ⟨_, _, hf, h0⟩ | ⟨_, _, ht, h1⟩
    · by_cases h0z : countDone0 ((readDecMulProto n).exec ((readDecMulProto n).initConfig inp) α) = 0
      · change (((readDecMulProto n).exec ((readDecMulProto n).initConfig inp) α).procState p).2.2 =
          some v at hdec
        rw [hz_none h0z p] at hdec; cases hdec
      · have hv : v = false := hpos_f (by omega) p v hdec; subst hv; exact hex0 (by omega)
    · have hv : v = false := hf p v hdec; subst hv; exact h0
    · have hv : v = true := ht p v hdec; subst hv; exact h1

end HerlihyCollapse

/-! ## Section 3: Bounded Racing Counters and Arithmetic Instructions (`Lemmas 3.1–3.2`, `Theorem 3.3`) -/

section BoundedRacingCounters

/-- Canonical correspondence between `Bool` and `Fin 2`. -/
def finBool : Bool → Fin 2
  | false => 0
  | true => 1

/-- Negating a `Bool` swaps `0` and `1` under `finBool`. -/
@[simp]
lemma finBool_not_ne (b : Bool) : finBool (!b) ≠ finBool b := by
  cases b <;> decide

/-- Case analysis on `c : Fin 2` matching `finBool b` or `finBool (!b)`. -/
lemma fin2_eq_or_not (b : Bool) (c : Fin 2) : c = finBool b ∨ c = finBool (!b) := by
  cases b <;> fin_cases c <;> simp [finBool]

/-- Direct case split `c = 0 ∨ c = 1` on `Fin 2` avoiding `fin_cases` function wrappers. -/
lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 :=
  match c with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Count processes whose local state satisfies computable boolean predicate `P`. -/
def countPred {n : ℕ} {α : Type} (P : α → Bool) (g : Fin n → α) : ℕ :=
  ∑ q : Fin n, if P (g q) then 1 else 0

/-- Balance equation for `countPred` under single-entry function update. -/
lemma countPred_update {n : ℕ} {α : Type} (P : α → Bool) (g : Fin n → α)
    (p : Fin n) (x : α) :
    countPred P (Function.update g p x) + (if P (g p) then 1 else 0) =
      countPred P g + (if P x then 1 else 0) := by
  dsimp [countPred]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun q => if P (Function.update g p x q) then 1 else 0) (Finset.mem_univ p)
  have h2 := Finset.add_sum_erase Finset.univ (fun q => if P (g q) then 1 else 0) (Finset.mem_univ p)
  have hrest : ∑ q ∈ Finset.univ.erase p, (if P (Function.update g p x q) then 1 else 0) =
      ∑ q ∈ Finset.univ.erase p, (if P (g q) then 1 else 0) :=
    Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
  simp only [Function.update_self] at h1
  omega

/-- `countPred` is preserved when updating entry `p` preserves predicate truth value `P`. -/
lemma countPred_update_of_eq {n : ℕ} {α : Type} (P : α → Bool) (g : Fin n → α)
    (p : Fin n) (x : α) (h : P x = P (g p)) :
    countPred P (Function.update g p x) = countPred P g := by
  have hu := countPred_update P g p x; rw [h] at hu; omega

/-- `countPred` increases by `1` when updating entry `p` flips `P` from `false` to `true`. -/
lemma countPred_update_inc {n : ℕ} {α : Type} (P : α → Bool) (g : Fin n → α)
    (p : Fin n) (x : α) (h0 : P (g p) = false) (h1 : P x = true) :
    countPred P (Function.update g p x) = countPred P g + 1 := by
  have hu := countPred_update P g p x; rw [h0, h1] at hu
  simp only [Bool.false_eq_true, ↓reduceIte] at hu; omega

/-- `countPred` decreases by `1` when updating entry `p` flips `P` from `true` to `false`. -/
lemma countPred_update_dec {n : ℕ} {α : Type} (P : α → Bool) (g : Fin n → α)
    (p : Fin n) (x : α) (h0 : P (g p) = true) (h1 : P x = false) :
    countPred P (Function.update g p x) = countPred P g - 1 := by
  have hu := countPred_update P g p x; rw [h0, h1] at hu
  simp only [Bool.false_eq_true, ↓reduceIte] at hu; omega

/-- Upper and `p`-aware bounds on `countPred`. -/
lemma countPred_le {n : ℕ} {α : Type} (P : α → Bool) (g : Fin n → α) (p : Fin n) :
    countPred P g ≤ n ∧ (P (g p) = true → 1 ≤ countPred P g) ∧
    (P (g p) = false → countPred P g ≤ n - 1) := by
  dsimp [countPred]
  have hpos : 0 < n := Fin.pos p
  have h2 := Finset.add_sum_erase Finset.univ (fun q => if P (g q) then 1 else 0) (Finset.mem_univ p)
  have hsum : ∑ q ∈ Finset.univ.erase p, (if P (g q) then 1 else 0) ≤ n - 1 := by
    calc ∑ q ∈ Finset.univ.erase p, (if P (g q) then 1 else 0)
        ≤ ∑ _ ∈ Finset.univ.erase p, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ p)]
  by_cases hp : P (g p) = true
  · simp only [hp, ↓reduceIte] at h2
    constructor
    · omega
    · constructor
      · intro _; omega
      · intro h; rw [hp] at h; cases h
  · have hpf : P (g p) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h2
    constructor
    · omega
    · constructor
      · intro h; rw [hpf] at h; cases h
      · intro _; omega

/-- Sum bound on two disjoint `countPred` predicates excluding entry `p`. -/
lemma countPred_pair_le {n : ℕ} {α : Type} (P Q : α → Bool) (g : Fin n → α) (p : Fin n)
    (hdisj : ∀ s, !(P s && Q s)) (hpP : P (g p) = false) (hpQ : Q (g p) = false) :
    countPred P g + countPred Q g ≤ n - 1 := by
  dsimp [countPred]; rw [← Finset.sum_add_distrib]
  have hpos : 0 < n := Fin.pos p
  have h2 := Finset.add_sum_erase Finset.univ
    (fun q => (if P (g q) then 1 else 0) + (if Q (g q) then 1 else 0)) (Finset.mem_univ p)
  have hrest : ∑ q ∈ Finset.univ.erase p,
      ((if P (g q) then 1 else 0) + (if Q (g q) then 1 else 0)) ≤ n - 1 := by
    calc ∑ q ∈ Finset.univ.erase p, ((if P (g q) then 1 else 0) + (if Q (g q) then 1 else 0))
        ≤ ∑ _ ∈ Finset.univ.erase p, 1 := Finset.sum_le_sum fun q _ => by
          have hd := hdisj (g q)
          cases hP : P (g q) <;> cases hQ : Q (g q) <;> simp [hP, hQ] at hd ⊢
      _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ p)]
  simp only [hpP, hpQ, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at h2
  omega

/-- Generic lock-inductive step bridge from first deciding transition to agreement lock. -/
lemma prefix_lock_of_step {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal : Type}
    (A : DetAlgo n numObj obj InVal Bool)
    (Inv : DetConfig A → Prop) (Lock : DetConfig A → Bool → Prop)
    (hInv_step : ∀ C, Inv C → ∀ q, Inv (A.step C q))
    (hLock_step : ∀ C b, Inv C → Lock C b → ∀ q, Lock (A.step C q) b)
    (hDec_lock : ∀ C p b, Inv C → A.decided (C.procState p) = none →
      A.decided ((A.step C p).procState p) = some b → Lock (A.step C p) b)
    (C₀ : DetConfig A) (hInv0 : Inv C₀) (α : List (Fin n)) (p : Fin n) (b : Bool)
    (hinit : A.decided (C₀.procState p) = none)
    (hdec : A.decided ((A.exec C₀ α).procState p) = some b) :
    Lock (A.exec C₀ α) b := by
  have hLock_exec : ∀ C b, Inv C → Lock C b → ∀ β, Lock (A.exec C β) b := by
    intro C b hI hL β; induction β generalizing C with
    | nil => exact hL
    | cons q β ih => exact ih _ (hInv_step C hI q) (hLock_step C b hI hL q)
  induction α generalizing C₀ with
  | nil => simp [hinit] at hdec
  | cons q α ih =>
    have hI1 := hInv_step C₀ hInv0 q
    by_cases hp : p = q
    · subst hp
      by_cases hstep : A.decided ((A.step C₀ p).procState p) = some b
      · exact hLock_exec _ b hI1 (hDec_lock C₀ p b hInv0 hinit hstep) α
      · have hnone : A.decided ((A.step C₀ p).procState p) = none := by
          cases hd : A.decided ((A.step C₀ p).procState p) with
          | none => rfl
          | some v =>
            have hc := A.exec_decided_mono (A.step C₀ p) α hd
            simp only [DetAlgo.exec_cons] at hdec
            rw [hdec] at hc; injection hc with hv; subst hv; exact absurd hd hstep
        exact ih _ hI1 hnone hdec
    · have hst : (A.step C₀ q).procState p = C₀.procState p := by
        apply A.step_procState_ne; exact hp
      exact ih _ hI1 (by rw [hst]; exact hinit) hdec

/-- Local phase for the unbounded 2-counter binary consensus algorithm (`Lemma 3.1`). -/
inductive UnboundedPhase where
  | scan (inp : Bool)
  | poisedInc (inp : Bool) (c : Fin 2)
  | done (out : Bool)
  deriving DecidableEq

/-- Recover the original input carried in an undecided `UnboundedPhase`. -/
def UnboundedPhase.input : UnboundedPhase → Option Bool
  | .scan inp => some inp
  | .poisedInc inp _ => some inp
  | .done _ => none

/-- Computable predicate checking if an `UnboundedPhase` is poised to increment counter `c`. -/
def UnboundedPhase.isInc (c : Fin 2) : UnboundedPhase → Bool
  | .poisedInc _ c' => decide (c' = c)
  | _ => false

/-- Number of processes poised to increment counter `c` in `UnboundedPhase`. -/
def pendingUInc {n : ℕ} (proc : Fin n → UnboundedPhase) (c : Fin 2) : ℕ :=
  countPred (UnboundedPhase.isInc c) proc

/-- Next phase after scanning unbounded counter pair `f : Fin 2 → ℕ`. -/
def unboundedCounterScanRule (n : ℕ) (inp : Bool) (f : Fin 2 → ℕ) : UnboundedPhase :=
  if f 1 + n + 1 ≤ f 0 then .done false
  else if f 0 + n + 1 ≤ f 1 then .done true
  else if f 1 < f 0 then .poisedInc inp 0
  else if f 0 < f 1 then .poisedInc inp 1
  else .poisedInc inp (finBool inp)

/-- `Lemma 3.1` algorithm: `n`-process consensus over `1` unbounded `2`-counter. -/
def unboundedCounterAlgo (n : ℕ) :
    DetAlgo n 1 (fun _ => unboundedCounterObjSpec 2) Bool Bool where
  State := UnboundedPhase
  initState := fun _ b => .scan b
  decided := fun | .done out => some out | _ => none
  nextAct := fun _ s =>
    match s with
    | .scan _ => some ⟨0, .scan⟩
    | .poisedInc _ c => some ⟨0, .inc c⟩
    | .done _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s with
    | .scan b => unboundedCounterScanRule n b resp
    | .poisedInc b _ => .scan b
    | .done out => .done out
  stepLocal_decided_mono := fun _ s _ hv => hv
  stepObj_decided_mono := fun _ s _ _ _ hv => by cases s <;> (simp at hv ⊢; try exact hv)

private def UnboundedLocked {n : ℕ} (C : DetConfig (unboundedCounterAlgo n)) (b : Bool) : Prop :=
  C.objVal 0 (finBool (!b)) + pendingUInc C.procState (finBool (!b)) + 1 ≤ C.objVal 0 (finBool b)

private lemma unboundedLocked_step {n : ℕ} (C : DetConfig (unboundedCounterAlgo n)) (b : Bool)
    (hlock : UnboundedLocked C b) (q : Fin n) :
    UnboundedLocked ((unboundedCounterAlgo n).step C q) b := by
  dsimp only [UnboundedLocked, pendingUInc] at hlock ⊢
  unfold DetAlgo.step; dsimp only [unboundedCounterAlgo]
  cases hst : (C.procState : Fin n → UnboundedPhase) q with
  | done _ => exact hlock
  | scan inp =>
    simp only [unboundedCounterObjSpec]
    have hlt : C.objVal 0 (finBool (!b)) < C.objVal 0 (finBool b) := by omega
    have hno : UnboundedPhase.isInc (finBool (!b)) (unboundedCounterScanRule n inp (C.objVal 0)) = false := by
      dsimp [unboundedCounterScanRule, UnboundedPhase.isInc]
      cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hlt ⊢ <;>
        split_ifs <;> (simp; try omega)
    rw [countPred_update_of_eq _ _ q _ (by rw [hst, hno]; rfl)]
    simpa [Function.update_self] using hlock
  | poisedInc inp c =>
    simp only [unboundedCounterObjSpec]
    rcases fin2_eq_or_not b c with rfl | rfl
    · have hne : UnboundedPhase.isInc (finBool (!b)) (C.procState q) = false := by
        rw [hst]; simp [UnboundedPhase.isInc]; cases b <;> decide
      rw [countPred_update_of_eq _ _ q _ (by rw [hne]; simp [UnboundedPhase.isInc])]
      simp [Function.update_self]; omega
    · have hpos := (countPred_le (UnboundedPhase.isInc (finBool (!b)))
        (C.procState : Fin n → UnboundedPhase) q).2.1
        (by rw [hst]; simp [UnboundedPhase.isInc])
      rw [countPred_update_dec (UnboundedPhase.isInc (finBool (!b)))
        (C.procState : Fin n → UnboundedPhase) q (.scan inp)
        (by rw [hst]; simp [UnboundedPhase.isInc]) rfl]
      simp only [↓reduceDIte, Function.update_self,
        Function.update_of_ne (fun h => finBool_not_ne b h.symm)]
      omega

private lemma unbounded_prefix_locked {n : ℕ} (C₀ : DetConfig (unboundedCounterAlgo n))
    (α : List (Fin n)) (p : Fin n) (b : Bool)
    (hinit : (unboundedCounterAlgo n).decided (C₀.procState p) = none)
    (hdec : (unboundedCounterAlgo n).decided (((unboundedCounterAlgo n).exec C₀ α).procState p) = some b) :
    UnboundedLocked ((unboundedCounterAlgo n).exec C₀ α) b := by
  refine prefix_lock_of_step (unboundedCounterAlgo n) (fun _ => True) UnboundedLocked
    (fun _ _ _ => trivial) (fun C b _ h q => unboundedLocked_step C b h q) ?_ C₀ trivial α p b hinit hdec
  intro C p b _ hnot hstep
  unfold DetAlgo.step at hstep; dsimp only [unboundedCounterAlgo] at hnot hstep
  cases hst : (C.procState : Fin n → UnboundedPhase) p with
  | done _ => simp [hst] at hnot
  | poisedInc _ _ => simp [hst] at hstep
  | scan inp =>
    simp only [unboundedCounterObjSpec, hst, Function.update_self] at hstep
    have hthr : C.objVal 0 (finBool (!b)) + n + 1 ≤ C.objVal 0 (finBool b) := by
      dsimp [unboundedCounterScanRule] at hstep
      cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hstep ⊢ <;>
        split_ifs at hstep <;> simp_all
    have hno : UnboundedPhase.isInc (finBool (!b)) (unboundedCounterScanRule n inp (C.objVal 0)) = false := by
      dsimp [unboundedCounterScanRule, UnboundedPhase.isInc]
      cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hthr ⊢ <;>
        split_ifs <;> simp
    have hle := (countPred_le (UnboundedPhase.isInc (finBool (!b)))
      (C.procState : Fin n → UnboundedPhase) p).2.2 (by simp [hst, UnboundedPhase.isInc])
    dsimp only [UnboundedLocked, pendingUInc]
    unfold DetAlgo.step; dsimp only [unboundedCounterAlgo]
    simp only [unboundedCounterObjSpec, hst, ↓reduceDIte]
    rw [countPred_update_of_eq _ _ p _ (by rw [hst, hno]; rfl)]
    omega

private lemma unbounded_validity_inv {n : ℕ} (inp : Fin n → Bool) (b : Bool)
    (hall : ∀ q, inp q = b) (α : List (Fin n)) :
    let C := (unboundedCounterAlgo n).exec ((unboundedCounterAlgo n).initConfig inp) α
    C.objVal 0 (finBool (!b)) = 0 ∧ pendingUInc C.procState (finBool (!b)) = 0 ∧
      ∀ q r, UnboundedPhase.input (C.procState q) = some r → r = b := by
  have hbase : let C := (unboundedCounterAlgo n).initConfig inp
      C.objVal 0 (finBool (!b)) = 0 ∧ pendingUInc C.procState (finBool (!b)) = 0 ∧
      ∀ q r, UnboundedPhase.input (C.procState q) = some r → r = b :=
    ⟨rfl, by simp [pendingUInc, countPred, DetAlgo.initConfig, unboundedCounterAlgo, UnboundedPhase.isInc],
      fun q r hr => by simp [DetAlgo.initConfig, unboundedCounterAlgo, UnboundedPhase.input] at hr; exact hr ▸ hall q⟩
  have hstep : ∀ (C : DetConfig (unboundedCounterAlgo n)),
      (C.objVal 0 (finBool (!b)) = 0 ∧ pendingUInc C.procState (finBool (!b)) = 0 ∧
        ∀ q r, UnboundedPhase.input (C.procState q) = some r → r = b) →
      ∀ p, let C' := (unboundedCounterAlgo n).step C p
      C'.objVal 0 (finBool (!b)) = 0 ∧ pendingUInc C'.procState (finBool (!b)) = 0 ∧
        ∀ q r, UnboundedPhase.input (C'.procState q) = some r → r = b := by
    intro C ⟨h0, hp, hinp⟩ p
    unfold DetAlgo.step; dsimp only [unboundedCounterAlgo]
    cases hst : (C.procState : Fin n → UnboundedPhase) p with
    | done _ => exact ⟨h0, hp, hinp⟩
    | scan r0 =>
      have hr0 : r0 = b := hinp p r0 (by simp [hst, UnboundedPhase.input])
      rw [hr0] at hst ⊢
      simp only [unboundedCounterObjSpec]
      have hno : UnboundedPhase.isInc (finBool (!b)) (unboundedCounterScanRule n b (C.objVal 0)) = false := by
        dsimp [unboundedCounterScanRule, UnboundedPhase.isInc]
        cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at h0 ⊢ <;>
          rw [h0] <;> split_ifs <;> simp <;> omega
      dsimp [pendingUInc] at hp ⊢
      rw [countPred_update_of_eq _ _ p _ (by rw [hst, hno]; rfl)]
      refine ⟨h0, hp, fun q r hqr => ?_⟩
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, unboundedCounterScanRule] at hqr
        split_ifs at hqr <;> simp [UnboundedPhase.input] at hqr <;> exact hqr.symm
      · rw [Function.update_of_ne hqp] at hqr; exact hinp q r hqr
    | poisedInc r0 c =>
      have hr0 : r0 = b := hinp p r0 (by simp [hst, UnboundedPhase.input])
      have hnc : c ≠ finBool (!b) := fun hc => by
        have hpos := (countPred_le (UnboundedPhase.isInc (finBool (!b)))
          (C.procState : Fin n → UnboundedPhase) p).2.1 (by rw [← hc, hst]; simp [UnboundedPhase.isInc])
        dsimp [pendingUInc] at hp; omega
      simp only [unboundedCounterObjSpec]
      have hfc : UnboundedPhase.isInc (finBool (!b)) (C.procState p) = false := by
        rw [hst]; simp [UnboundedPhase.isInc, hnc]
      dsimp [pendingUInc] at hp ⊢
      rw [countPred_update_of_eq _ _ p _ (by rw [hfc]; rfl)]
      refine ⟨by simpa [Function.update_of_ne hnc.symm] using h0, hp, fun q r hqr => ?_⟩
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, UnboundedPhase.input, Option.some.injEq] at hqr
        exact hqr.symm.trans hr0
      · rw [Function.update_of_ne hqp] at hqr; exact hinp q r hqr
  induction α using List.reverseRecOn with
  | nil => exact hbase
  | append_singleton α p ih => simpa [DetAlgo.exec_append] using hstep _ ih p

private lemma unbounded_solo_from_scan (n : ℕ) : ∀ (k : ℕ) (C : DetConfig (unboundedCounterAlgo n))
    (p : Fin n) (inp : Bool), C.procState p = .scan inp →
    (min (C.objVal 0 0) (C.objVal 0 1) + n + 1) - max (C.objVal 0 0) (C.objVal 0 1) ≤ k →
    ∃ t : ℕ, ((unboundedCounterAlgo n).decided
      (((unboundedCounterAlgo n).exec C (List.replicate t p)).procState p)).isSome := by
  intro k; induction k with
  | zero =>
    intro C p inp hsc hk; refine ⟨1, ?_⟩
    simp only [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
    unfold DetAlgo.step; dsimp only [unboundedCounterAlgo]
    simp only [hsc, unboundedCounterObjSpec, Function.update_self, unboundedCounterScanRule]
    split_ifs <;> simp <;> omega
  | succ k ih =>
    intro C p inp hsc hk
    by_cases hfin : C.objVal 0 1 + n + 1 ≤ C.objVal 0 0 ∨ C.objVal 0 0 + n + 1 ≤ C.objVal 0 1
    · refine ⟨1, ?_⟩
      simp only [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
      unfold DetAlgo.step; dsimp only [unboundedCounterAlgo]
      simp only [hsc, unboundedCounterObjSpec, Function.update_self, unboundedCounterScanRule]
      split_ifs <;> simp <;> omega
    · have hfin0 : ¬(C.objVal 0 1 + n + 1 ≤ C.objVal 0 0) := fun h => hfin (Or.inl h)
      have hfin1 : ¬(C.objVal 0 0 + n + 1 ≤ C.objVal 0 1) := fun h => hfin (Or.inr h)
      have hr : ∃ c : Fin 2, unboundedCounterScanRule n inp (C.objVal 0) = .poisedInc inp c ∧
          C.objVal 0 (if c = 0 then 1 else 0) ≤ C.objVal 0 c := by
        dsimp [unboundedCounterScanRule]
        simp only [hfin0, hfin1, ite_false]
        by_cases h01 : C.objVal 0 1 < C.objVal 0 0
        · exact ⟨0, by simp [h01], by simp; omega⟩
        · by_cases h10 : C.objVal 0 0 < C.objVal 0 1
          · exact ⟨1, by simp [h01, h10], by simp; omega⟩
          · exact ⟨finBool inp, by simp [h01, h10], by cases inp <;> simp [finBool] <;> omega⟩
      rcases hr with ⟨c, hrule, hle⟩
      let C2 := (unboundedCounterAlgo n).step ((unboundedCounterAlgo n).step C p) p
      have hsc2 : C2.procState p = .scan inp := by
        unfold C2 DetAlgo.step; dsimp only [unboundedCounterAlgo]
        simp only [hsc, unboundedCounterObjSpec, hrule, ↓reduceDIte, Function.update_self]
      have hgap2 : (min (C2.objVal 0 0) (C2.objVal 0 1) + n + 1) -
          max (C2.objVal 0 0) (C2.objVal 0 1) ≤ k := by
        unfold C2 DetAlgo.step; dsimp only [unboundedCounterAlgo]
        simp only [hsc, unboundedCounterObjSpec, hrule, ↓reduceDIte, Function.update_self]
        rcases fin2_cases c with rfl | rfl <;>
          simp [Function.update_self, Function.update_of_ne] at hle ⊢ <;> omega
      rcases ih C2 p inp hsc2 hgap2 with ⟨t, ht⟩
      refine ⟨t + 2, ?_⟩
      rw [show List.replicate (t + 2) p = [p, p] ++ List.replicate t p by
        rw [Nat.add_comm t 2, List.replicate_add]; simp, DetAlgo.exec_append]
      exact ht

/-- `Lemma 3.1`: `1` unbounded `2`-counter solves obstruction-free binary consensus for `n ≥ 1`. -/
theorem lemma31_unbounded_counter_consensus (n : ℕ) :
    (unboundedCounterAlgo n).SolvesOFBinaryConsensus := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hreach p q u v hpu hqv
    rcases hreach with ⟨inp, α, rfl⟩
    have hLu := unbounded_prefix_locked _ α p u rfl hpu
    have hLv := unbounded_prefix_locked _ α q v rfl hqv
    cases u <;> cases v <;> try rfl
    · dsimp [UnboundedLocked] at hLu hLv
      simp only [finBool, Bool.not_false, Bool.not_true] at hLu hLv; omega
    · dsimp [UnboundedLocked] at hLu hLv
      simp only [finBool, Bool.not_false, Bool.not_true] at hLu hLv; omega
  · intro inp α p v hv
    by_contra hnone
    have hall : ∀ q, inp q = !v := fun q => by cases hq : inp q <;> cases v <;> simp_all
    have hinv := unbounded_validity_inv inp (!v) hall α; dsimp only at hinv
    have hLock := unbounded_prefix_locked _ α p v rfl hv
    dsimp [UnboundedLocked] at hLock
    simp only [finBool, Bool.not_not] at hinv hLock; omega
  · intro C _ p
    cases hst : (C.procState : Fin n → UnboundedPhase) p with
    | done _ =>
      exact ⟨0, by rw [List.replicate_zero, DetAlgo.exec_nil]; simp [unboundedCounterAlgo, hst]⟩
    | scan inp => exact unbounded_solo_from_scan n _ C p inp hst (le_refl _)
    | poisedInc inp _ =>
      let C1 := (unboundedCounterAlgo n).step C p
      have hsc1 : C1.procState p = .scan inp := by
        unfold C1 DetAlgo.step; dsimp only [unboundedCounterAlgo]; simp [hst, Function.update_self]
      rcases unbounded_solo_from_scan n _ C1 p inp hsc1 (le_refl _) with ⟨t, ht⟩
      refine ⟨t + 1, ?_⟩
      rw [show List.replicate (t + 1) p = [p] ++ List.replicate t p by
        simp [List.replicate_succ], DetAlgo.exec_append]
      exact ht

/-- Local phase for the bounded 2-counter racing consensus algorithm (`Lemma 3.2`). -/
inductive BoundedPhase where
  | scan (inp : Bool)
  | poisedInc (inp : Bool) (c : Fin 2)
  | poisedDec (inp : Bool) (c : Fin 2)
  | done (out : Bool)
  deriving DecidableEq

/-- Recover the original input carried in an undecided `BoundedPhase`. -/
def BoundedPhase.input : BoundedPhase → Option Bool
  | .scan inp => some inp
  | .poisedInc inp _ => some inp
  | .poisedDec inp _ => some inp
  | .done _ => none

/-- Decision readout shared across bounded 2-counter algorithms (`boundedCounterAlgo` and `addBoundedAlgo`). -/
def boundedPhaseDecided : BoundedPhase → Option Bool
  | .done out => some out
  | _ => none

/-- Computable predicate checking if a `BoundedPhase` is poised to increment counter `c`. -/
def BoundedPhase.isInc (c : Fin 2) : BoundedPhase → Bool
  | .poisedInc _ c' => decide (c' = c)
  | _ => false

/-- Computable predicate checking if a `BoundedPhase` is poised to decrement counter `c`. -/
def BoundedPhase.isDec (c : Fin 2) : BoundedPhase → Bool
  | .poisedDec _ c' => decide (c' = c)
  | _ => false

/-- Next phase after scanning bounded counter pair `f : Fin 2 → ℕ` (`cap = 3 * n`). -/
def boundedCounterScanRule (n : ℕ) (inp : Bool) (f : Fin 2 → ℕ) : BoundedPhase :=
  if 2 * n ≤ f 0 ∧ f 1 < n then .done false
  else if 2 * n ≤ f 1 ∧ f 0 < n then .done true
  else if n ≤ f 0 ∧ n ≤ f 1 then
    if f 0 ≤ f 1 then .poisedDec inp 0 else .poisedDec inp 1
  else if n ≤ f 0 then .poisedInc inp 0
  else if n ≤ f 1 then .poisedInc inp 1
  else if f 1 < f 0 then .poisedInc inp 0
  else if f 0 < f 1 then .poisedInc inp 1
  else .poisedInc inp (finBool inp)

/-- `Lemma 3.2` algorithm: `n`-process consensus over `1` bounded `2`-counter (`cap = 3 * n`). -/
def boundedCounterAlgo (n : ℕ) :
    DetAlgo n 1 (fun _ => boundedCounterObjSpec 2 (3 * n)) Bool Bool where
  State := BoundedPhase
  initState := fun _ b => .scan b
  decided := boundedPhaseDecided
  nextAct := fun _ s =>
    match s with
    | .scan _ => some ⟨0, .scan⟩
    | .poisedInc _ c => some ⟨0, .inc c⟩
    | .poisedDec _ c => some ⟨0, .dec c⟩
    | .done _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s with
    | .scan b =>
      match resp with
      | some f => boundedCounterScanRule n b f
      | none => .done b
    | .poisedInc b _ => .scan b
    | .poisedDec b _ => .scan b
    | .done out => .done out
  stepLocal_decided_mono := fun _ s _ hv => hv
  stepObj_decided_mono := fun _ s _ _ _ hv => by
    cases s <;> (simp [boundedPhaseDecided] at hv ⊢; try exact hv)

/-- Reachable capacity invariant for `boundedCounterAlgo`: no underflow below `0`, no overflow `≥ 3 * n`. -/
def BoundedCounterInv {n : ℕ} (C : DetConfig (boundedCounterAlgo n)) : Prop :=
  ∃ f : Fin 2 → ℕ, C.objVal 0 = some f ∧
    (∀ c, countPred (BoundedPhase.isDec c) C.procState ≤ f c) ∧
    (∀ c, f c + countPred (BoundedPhase.isInc c) C.procState ≤ 3 * n - 1)

private lemma boundedCounterInv_init {n : ℕ} (_hn : 1 ≤ n) (inp : Fin n → Bool) :
    BoundedCounterInv ((boundedCounterAlgo n).initConfig inp) :=
  ⟨fun _ => 0, rfl,
    fun c => by simp [countPred, DetAlgo.initConfig, boundedCounterAlgo, BoundedPhase.isDec],
    fun c => by simp [countPred, DetAlgo.initConfig, boundedCounterAlgo, BoundedPhase.isInc]⟩

private lemma boundedCounterInv_step {n : ℕ} (C : DetConfig (boundedCounterAlgo n))
    (hinv : BoundedCounterInv C) (p : Fin n) :
    BoundedCounterInv ((boundedCounterAlgo n).step C p) := by
  rcases hinv with ⟨f, hval, hdecB, hincB⟩
  unfold DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
  cases hst : (C.procState : Fin n → BoundedPhase) p with
  | done _ => exact ⟨f, hval, hdecB, hincB⟩
  | scan inp =>
    simp only [boundedCounterObjSpec, hval]
    have hn : 0 < n := Fin.pos p
    refine ⟨f, rfl, fun c => ?_, fun c => ?_⟩
    · have hle := (countPred_le (BoundedPhase.isDec c) (C.procState : Fin n → BoundedPhase) p).2.2
        (by simp [hst, BoundedPhase.isDec])
      by_cases hD : BoundedPhase.isDec c (boundedCounterScanRule n inp f) = true
      · have hfc : n ≤ f c := by
          dsimp [boundedCounterScanRule, BoundedPhase.isDec] at hD
          rcases fin2_cases c with rfl | rfl <;> split_ifs at hD <;> (simp at hD; try omega)
        rw [countPred_update_inc _ _ p _ (by simp [hst, BoundedPhase.isDec]) hD]; omega
      · have hDf := Bool.eq_false_iff.mpr hD
        rw [countPred_update_of_eq _ _ p _ (by rw [hst, hDf]; rfl)]; exact hdecB c
    · have hle := (countPred_le (BoundedPhase.isInc c) (C.procState : Fin n → BoundedPhase) p).2.2
        (by simp [hst, BoundedPhase.isInc])
      by_cases hI : BoundedPhase.isInc c (boundedCounterScanRule n inp f) = true
      · have hlt : f c ≤ 2 * n - 1 := by
          dsimp [boundedCounterScanRule, BoundedPhase.isInc] at hI
          rcases fin2_cases c with rfl | rfl <;> cases inp <;>
            split_ifs at hI <;> (simp [finBool] at hI; try omega)
        rw [countPred_update_inc _ _ p _ (by simp [hst, BoundedPhase.isInc]) hI]; omega
      · have hIf := Bool.eq_false_iff.mpr hI
        rw [countPred_update_of_eq _ _ p _ (by rw [hst, hIf]; rfl)]; exact hincB c
  | poisedInc inp c =>
    have hpos := (countPred_le (BoundedPhase.isInc c) (C.procState : Fin n → BoundedPhase) p).2.1
      (by simp [hst, BoundedPhase.isInc])
    have hlt3n : f c + 1 < 3 * n := by have := hincB c; omega
    simp only [boundedCounterObjSpec, hval, hlt3n, ite_true]
    refine ⟨Function.update f c (f c + 1), rfl, fun u => ?_, fun u => ?_⟩
    · rw [countPred_update_of_eq _ _ p _ (by simp [hst, BoundedPhase.isDec])]
      rcases eq_or_ne u c with rfl | huc
      · have := hdecB u; simp [Function.update_self]; omega
      · have := hdecB u; simp [Function.update_of_ne huc]; omega
    · rcases eq_or_ne u c with rfl | huc
      · have := hincB u
        have hpos' := (countPred_le (BoundedPhase.isInc u) (C.procState : Fin n → BoundedPhase) p).2.1
          (by simp [hst, BoundedPhase.isInc])
        rw [countPred_update_dec (BoundedPhase.isInc u) (C.procState : Fin n → BoundedPhase) p (.scan inp)
          (by simp [hst, BoundedPhase.isInc]) rfl]
        simp [Function.update_self]; omega
      · have := hincB u
        rw [countPred_update_of_eq _ _ p _ (by simp [hst, BoundedPhase.isInc, Ne.symm huc])]
        simp [Function.update_of_ne huc]; omega
  | poisedDec inp c =>
    have hpos := (countPred_le (BoundedPhase.isDec c) (C.procState : Fin n → BoundedPhase) p).2.1
      (by simp [hst, BoundedPhase.isDec])
    have hfcpos : 0 < f c := by have := hdecB c; omega
    simp only [boundedCounterObjSpec, hval, hfcpos, ite_true]
    refine ⟨Function.update f c (f c - 1), rfl, fun u => ?_, fun u => ?_⟩
    · rcases eq_or_ne u c with rfl | huc
      · have := hdecB u
        have hpos' := (countPred_le (BoundedPhase.isDec u) (C.procState : Fin n → BoundedPhase) p).2.1
          (by simp [hst, BoundedPhase.isDec])
        rw [countPred_update_dec (BoundedPhase.isDec u) (C.procState : Fin n → BoundedPhase) p (.scan inp)
          (by simp [hst, BoundedPhase.isDec]) rfl]
        simp [Function.update_self]; omega
      · have := hdecB u
        rw [countPred_update_of_eq _ _ p _ (by simp [hst, BoundedPhase.isDec, Ne.symm huc])]
        simp [Function.update_of_ne huc]; omega
    · rw [countPred_update_of_eq _ _ p _ (by simp [hst, BoundedPhase.isInc])]
      rcases eq_or_ne u c with rfl | huc
      · have := hincB u; simp [Function.update_self]; omega
      · have := hincB u; simp [Function.update_of_ne huc]; omega

private lemma boundedCounterInv_exec {n : ℕ} (C : DetConfig (boundedCounterAlgo n))
    (hinv : BoundedCounterInv C) (α : List (Fin n)) :
    BoundedCounterInv ((boundedCounterAlgo n).exec C α) := by
  induction α generalizing C with
  | nil => exact hinv
  | cons q α ih => exact ih _ (boundedCounterInv_step C hinv q)

private def BoundedLocked {n : ℕ} (C : DetConfig (boundedCounterAlgo n)) (b : Bool) : Prop :=
  ∃ f : Fin 2 → ℕ, C.objVal 0 = some f ∧
    n + 1 + countPred (BoundedPhase.isDec (finBool b)) C.procState ≤ f (finBool b) ∧
    f (finBool (!b)) + 1 + countPred (BoundedPhase.isInc (finBool (!b))) C.procState +
      countPred (BoundedPhase.isDec (finBool b)) C.procState ≤ f (finBool b)

private lemma boundedLocked_step {n : ℕ} (C : DetConfig (boundedCounterAlgo n))
    (b : Bool) (hinv : BoundedCounterInv C) (hlock : BoundedLocked C b) (q : Fin n) :
    BoundedLocked ((boundedCounterAlgo n).step C q) b := by
  rcases hinv with ⟨f', hval', hdecB, hincB⟩
  rcases hlock with ⟨f, hval, h1, h2⟩
  have hf : f' = f := Option.some.inj (hval'.symm.trans hval)
  rw [hf] at hdecB hincB
  unfold DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
  cases hst : (C.procState : Fin n → BoundedPhase) q with
  | done _ => exact ⟨f, hval, h1, h2⟩
  | scan inp =>
    simp only [boundedCounterObjSpec, hval]
    have hgt : f (finBool (!b)) < f (finBool b) := by omega
    have hge : n + 1 ≤ f (finBool b) := by omega
    have hnoD : BoundedPhase.isDec (finBool b) (boundedCounterScanRule n inp f) = false := by
      dsimp [boundedCounterScanRule, BoundedPhase.isDec]
      cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hgt hge ⊢ <;>
        split_ifs <;> (simp; try omega)
    have hnoI : BoundedPhase.isInc (finBool (!b)) (boundedCounterScanRule n inp f) = false := by
      dsimp [boundedCounterScanRule, BoundedPhase.isInc]
      cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hgt hge ⊢ <;>
        split_ifs <;> (simp; try omega)
    refine ⟨f, rfl, ?_, ?_⟩
    · rw [countPred_update_of_eq (BoundedPhase.isDec (finBool b)) _ q _ (by rw [hst, hnoD]; rfl)]
      exact h1
    · rw [countPred_update_of_eq (BoundedPhase.isDec (finBool b)) _ q _ (by rw [hst, hnoD]; rfl),
        countPred_update_of_eq (BoundedPhase.isInc (finBool (!b))) _ q _ (by rw [hst, hnoI]; rfl)]
      exact h2
  | poisedInc inp c =>
    have hpos := (countPred_le (BoundedPhase.isInc c) (C.procState : Fin n → BoundedPhase) q).2.1
      (by simp [hst, BoundedPhase.isInc])
    have hlt3n : f c + 1 < 3 * n := by have := hincB c; omega
    simp only [boundedCounterObjSpec, hval, hlt3n, ite_true]
    rcases fin2_eq_or_not b c with rfl | rfl
    · refine ⟨Function.update f (finBool b) (f (finBool b) + 1), rfl, ?_, ?_⟩ <;>
        rw [countPred_update_of_eq (BoundedPhase.isDec (finBool b)) _ q _ (by simp [hst, BoundedPhase.isDec])]
      · simp [Function.update_self]; omega
      · rw [countPred_update_of_eq (BoundedPhase.isInc (finBool (!b))) _ q _
          (by rw [hst]; simp [BoundedPhase.isInc]; cases b <;> decide)]
        simp [Function.update_self]; omega
    · refine ⟨Function.update f (finBool (!b)) (f (finBool (!b)) + 1), rfl, ?_, ?_⟩ <;>
        rw [countPred_update_of_eq (BoundedPhase.isDec (finBool b)) _ q _ (by simp [hst, BoundedPhase.isDec])]
      · simp [Function.update_of_ne (finBool_not_ne b).symm]; omega
      · rw [countPred_update_dec (BoundedPhase.isInc (finBool (!b)))
          (C.procState : Fin n → BoundedPhase) q (.scan inp) (by simp [hst, BoundedPhase.isInc]) rfl]
        simp [Function.update_self, Function.update_of_ne (finBool_not_ne b).symm]; omega
  | poisedDec inp c =>
    have hpos := (countPred_le (BoundedPhase.isDec c) (C.procState : Fin n → BoundedPhase) q).2.1
      (by simp [hst, BoundedPhase.isDec])
    have hfcpos : 0 < f c := by have := hdecB c; omega
    simp only [boundedCounterObjSpec, hval, hfcpos, ite_true]
    rcases fin2_eq_or_not b c with rfl | rfl
    · refine ⟨Function.update f (finBool b) (f (finBool b) - 1), rfl, ?_, ?_⟩
      · rw [countPred_update_dec (BoundedPhase.isDec (finBool b))
          (C.procState : Fin n → BoundedPhase) q (.scan inp) (by simp [hst, BoundedPhase.isDec]) rfl]
        simp [Function.update_self]; omega
      · rw [countPred_update_of_eq (BoundedPhase.isInc (finBool (!b))) _ q _ (by simp [hst, BoundedPhase.isInc]),
          countPred_update_dec (BoundedPhase.isDec (finBool b))
          (C.procState : Fin n → BoundedPhase) q (.scan inp) (by simp [hst, BoundedPhase.isDec]) rfl]
        simp [Function.update_self]; omega
    · refine ⟨Function.update f (finBool (!b)) (f (finBool (!b)) - 1), rfl, ?_, ?_⟩
      · rw [countPred_update_of_eq (BoundedPhase.isDec (finBool b)) _ q _
          (by rw [hst]; simp [BoundedPhase.isDec])]
        simp [Function.update_of_ne (finBool_not_ne b).symm]; omega
      · rw [countPred_update_of_eq (BoundedPhase.isInc (finBool (!b))) _ q _ (by simp [hst, BoundedPhase.isInc]),
          countPred_update_of_eq (BoundedPhase.isDec (finBool b)) _ q _
          (by rw [hst]; simp [BoundedPhase.isDec])]
        simp [Function.update_self, Function.update_of_ne (finBool_not_ne b).symm]; omega

private lemma bounded_prefix_locked {n : ℕ} (C₀ : DetConfig (boundedCounterAlgo n))
    (hinv : BoundedCounterInv C₀) (α : List (Fin n)) (p : Fin n) (b : Bool)
    (hinit : (boundedCounterAlgo n).decided (C₀.procState p) = none)
    (hdec : (boundedCounterAlgo n).decided (((boundedCounterAlgo n).exec C₀ α).procState p) = some b) :
    BoundedLocked ((boundedCounterAlgo n).exec C₀ α) b := by
  refine prefix_lock_of_step (boundedCounterAlgo n) BoundedCounterInv BoundedLocked
    boundedCounterInv_step boundedLocked_step ?_ C₀ hinv α p b hinit hdec
  intro C p b hinv hnot hdec
  rcases hinv with ⟨f, hval, _, _⟩
  unfold DetAlgo.step at hdec; dsimp only [boundedCounterAlgo, boundedPhaseDecided] at hnot hdec
  cases hst : (C.procState : Fin n → BoundedPhase) p with
  | done _ => simp [hst] at hnot
  | poisedInc _ _ => simp [hst] at hdec
  | poisedDec _ _ => simp [hst] at hdec
  | scan inp =>
    simp only [boundedCounterObjSpec, hval, hst] at hdec
    have hthr : 2 * n ≤ f (finBool b) ∧ f (finBool (!b)) < n := by
      dsimp [boundedCounterScanRule] at hdec
      cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hdec ⊢ <;>
        split_ifs at hdec <;> (simp_all; try omega)
    have hpair := countPred_pair_le (BoundedPhase.isDec (finBool b))
      (BoundedPhase.isInc (finBool (!b))) (C.procState : Fin n → BoundedPhase) p
      (fun s => by cases s <;> simp [BoundedPhase.isDec, BoundedPhase.isInc])
      (by simp [hst, BoundedPhase.isDec]) (by simp [hst, BoundedPhase.isInc])
    have hnoD : BoundedPhase.isDec (finBool b) (boundedCounterScanRule n inp f) = false := by
      dsimp [boundedCounterScanRule, BoundedPhase.isDec]
      cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hthr ⊢ <;>
        split_ifs <;> (simp; try omega)
    have hnoI : BoundedPhase.isInc (finBool (!b)) (boundedCounterScanRule n inp f) = false := by
      dsimp [boundedCounterScanRule, BoundedPhase.isInc]
      cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hthr ⊢ <;>
        split_ifs <;> (simp; try omega)
    dsimp only [BoundedLocked]
    unfold DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
    simp only [boundedCounterObjSpec, hval, hst]
    refine ⟨f, rfl, ?_, ?_⟩
    · rw [countPred_update_of_eq (BoundedPhase.isDec (finBool b)) _ p _ (by rw [hst, hnoD]; rfl)]; omega
    · rw [countPred_update_of_eq (BoundedPhase.isDec (finBool b)) _ p _ (by rw [hst, hnoD]; rfl),
        countPred_update_of_eq (BoundedPhase.isInc (finBool (!b))) _ p _ (by rw [hst, hnoI]; rfl)]; omega

private lemma bounded_validity_inv {n : ℕ} (hn : 1 ≤ n) (inp : Fin n → Bool) (b : Bool)
    (hall : ∀ q, inp q = b) (α : List (Fin n)) :
    let C := (boundedCounterAlgo n).exec ((boundedCounterAlgo n).initConfig inp) α
    ∃ f, C.objVal 0 = some f ∧ f (finBool (!b)) = 0 ∧
      countPred (BoundedPhase.isInc (finBool (!b))) C.procState = 0 ∧
      countPred (BoundedPhase.isDec (finBool (!b))) C.procState = 0 ∧
      ∀ q r, BoundedPhase.input (C.procState q) = some r → r = b := by
  have hbase : let C := (boundedCounterAlgo n).initConfig inp
      ∃ f, C.objVal 0 = some f ∧ f (finBool (!b)) = 0 ∧
      countPred (BoundedPhase.isInc (finBool (!b))) C.procState = 0 ∧
      countPred (BoundedPhase.isDec (finBool (!b))) C.procState = 0 ∧
      ∀ q r, BoundedPhase.input (C.procState q) = some r → r = b :=
    ⟨fun _ => 0, rfl, rfl,
      by simp [countPred, DetAlgo.initConfig, boundedCounterAlgo, BoundedPhase.isInc],
      by simp [countPred, DetAlgo.initConfig, boundedCounterAlgo, BoundedPhase.isDec],
      fun q r hr => by simp [DetAlgo.initConfig, boundedCounterAlgo, BoundedPhase.input] at hr; exact hr ▸ hall q⟩
  have hstep : ∀ (C : DetConfig (boundedCounterAlgo n)), BoundedCounterInv C →
      (∃ f, C.objVal 0 = some f ∧ f (finBool (!b)) = 0 ∧
        countPred (BoundedPhase.isInc (finBool (!b))) C.procState = 0 ∧
        countPred (BoundedPhase.isDec (finBool (!b))) C.procState = 0 ∧
        ∀ q r, BoundedPhase.input (C.procState q) = some r → r = b) →
      ∀ p, let C' := (boundedCounterAlgo n).step C p
      ∃ f, C'.objVal 0 = some f ∧ f (finBool (!b)) = 0 ∧
        countPred (BoundedPhase.isInc (finBool (!b))) C'.procState = 0 ∧
        countPred (BoundedPhase.isDec (finBool (!b))) C'.procState = 0 ∧
        ∀ q r, BoundedPhase.input (C'.procState q) = some r → r = b := by
    intro C hinv ⟨f, hval, hf0, hpI, hpD, hinp⟩ p
    rcases hinv with ⟨f', hval', hdecB, hincB⟩
    have hf : f' = f := Option.some.inj (hval'.symm.trans hval)
    rw [hf] at hdecB hincB
    unfold DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
    cases hst : (C.procState : Fin n → BoundedPhase) p with
    | done _ => exact ⟨f, hval, hf0, hpI, hpD, hinp⟩
    | scan r0 =>
      have hr0 : r0 = b := hinp p r0 (by simp [hst, BoundedPhase.input])
      rw [hr0] at hst ⊢
      simp only [boundedCounterObjSpec, hval]
      have hnoI : BoundedPhase.isInc (finBool (!b)) (boundedCounterScanRule n b f) = false := by
        dsimp [boundedCounterScanRule, BoundedPhase.isInc]
        cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hf0 ⊢ <;>
          rw [hf0] <;> split_ifs <;> (simp; try omega)
      have hnoD : BoundedPhase.isDec (finBool (!b)) (boundedCounterScanRule n b f) = false := by
        dsimp [boundedCounterScanRule, BoundedPhase.isDec]
        cases b <;> simp only [finBool, Bool.not_false, Bool.not_true] at hf0 ⊢ <;>
          rw [hf0] <;> split_ifs <;> (simp; try omega)
      refine ⟨f, rfl, hf0, ?_, ?_, fun q r hqr => ?_⟩
      · rw [countPred_update_of_eq _ _ p _ (by rw [hst, hnoI]; rfl)]; exact hpI
      · rw [countPred_update_of_eq _ _ p _ (by rw [hst, hnoD]; rfl)]; exact hpD
      · by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self, boundedCounterScanRule] at hqr
          split_ifs at hqr <;> simp [BoundedPhase.input] at hqr <;> exact hqr.symm
        · rw [Function.update_of_ne hqp] at hqr; exact hinp q r hqr
    | poisedInc r0 c =>
      have hr0 : r0 = b := hinp p r0 (by simp [hst, BoundedPhase.input])
      have hnc : c ≠ finBool (!b) := fun hc => by
        have hpos := (countPred_le (BoundedPhase.isInc (finBool (!b)))
          (C.procState : Fin n → BoundedPhase) p).2.1 (by rw [← hc, hst]; simp [BoundedPhase.isInc])
        omega
      have hpos := (countPred_le (BoundedPhase.isInc c)
        (C.procState : Fin n → BoundedPhase) p).2.1 (by simp [hst, BoundedPhase.isInc])
      have hlt : f c + 1 < 3 * n := by have := hincB c; omega
      simp only [boundedCounterObjSpec, hval, hlt, ite_true]
      refine ⟨Function.update f c (f c + 1), rfl,
        by simpa [Function.update_of_ne hnc.symm] using hf0, ?_, ?_, fun q r hqr => ?_⟩
      · rw [countPred_update_of_eq _ _ p _ (by rw [hst]; simp [BoundedPhase.isInc, hnc])]; exact hpI
      · rw [countPred_update_of_eq _ _ p _ (by simp [hst, BoundedPhase.isDec])]; exact hpD
      · by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self, BoundedPhase.input, Option.some.injEq] at hqr
          exact hqr.symm.trans hr0
        · rw [Function.update_of_ne hqp] at hqr; exact hinp q r hqr
    | poisedDec r0 c =>
      have hr0 : r0 = b := hinp p r0 (by simp [hst, BoundedPhase.input])
      have hnc : c ≠ finBool (!b) := fun hc => by
        have hpos := (countPred_le (BoundedPhase.isDec (finBool (!b)))
          (C.procState : Fin n → BoundedPhase) p).2.1 (by rw [← hc, hst]; simp [BoundedPhase.isDec])
        omega
      have hpos := (countPred_le (BoundedPhase.isDec c)
        (C.procState : Fin n → BoundedPhase) p).2.1 (by simp [hst, BoundedPhase.isDec])
      have hfcpos : 0 < f c := by have := hdecB c; omega
      simp only [boundedCounterObjSpec, hval, hfcpos, ite_true]
      refine ⟨Function.update f c (f c - 1), rfl,
        by simpa [Function.update_of_ne hnc.symm] using hf0, ?_, ?_, fun q r hqr => ?_⟩
      · rw [countPred_update_of_eq _ _ p _ (by simp [hst, BoundedPhase.isInc])]; exact hpI
      · rw [countPred_update_of_eq _ _ p _ (by rw [hst]; simp [BoundedPhase.isDec, hnc])]; exact hpD
      · by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self, BoundedPhase.input, Option.some.injEq] at hqr
          exact hqr.symm.trans hr0
        · rw [Function.update_of_ne hqp] at hqr; exact hinp q r hqr
  induction α using List.reverseRecOn with
  | nil => exact hbase
  | append_singleton α p ih =>
    simpa [DetAlgo.exec_append] using hstep _ (boundedCounterInv_exec _ (boundedCounterInv_init hn inp) α) ih p

private def bSoloRank (n : ℕ) (f : Fin 2 → ℕ) : ℕ :=
  if n ≤ f 0 ∧ n ≤ f 1 then 2 * n + f 0 + f 1 else 2 * n - max (f 0) (f 1)

private lemma bounded_solo_from_scan {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (C : DetConfig (boundedCounterAlgo n)) (p : Fin n) (inp : Bool),
      BoundedCounterInv C → C.procState p = .scan inp →
      (∀ f, C.objVal 0 = some f → bSoloRank n f ≤ k) →
      ∃ t : ℕ, ((boundedCounterAlgo n).decided
        (((boundedCounterAlgo n).exec C (List.replicate t p)).procState p)).isSome := by
  intro k; induction k with
  | zero =>
    intro C p inp hinv hsc hk; rcases hinv with ⟨f, hval, _, _⟩
    have hr := hk f hval; dsimp [bSoloRank] at hr
    refine ⟨1, ?_⟩
    simp only [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
    unfold DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
    simp only [hsc, boundedCounterObjSpec, hval, Function.update_self, boundedCounterScanRule]
    split_ifs at hr ⊢ <;> simp <;> omega
  | succ k ih =>
    intro C p inp hinv hsc hk; rcases hinv with ⟨f, hval, hdecB, hincB⟩
    have hr := hk f hval
    by_cases hfin : (2 * n ≤ f 0 ∧ f 1 < n) ∨ (2 * n ≤ f 1 ∧ f 0 < n)
    · refine ⟨1, ?_⟩
      simp only [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
      unfold DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
      simp only [hsc, boundedCounterObjSpec, hval, Function.update_self, boundedCounterScanRule]
      rcases hfin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> simp <;> omega
    · have hfin0 : ¬(2 * n ≤ f 0 ∧ f 1 < n) := fun h => hfin (Or.inl h)
      have hfin1 : ¬(2 * n ≤ f 1 ∧ f 0 < n) := fun h => hfin (Or.inr h)
      have hrule :
          (∃ c : Fin 2, boundedCounterScanRule n inp f = .poisedInc inp c ∧
            f c + 1 < 3 * n ∧
            bSoloRank n (Function.update f c (f c + 1)) ≤ k) ∨
          (∃ c : Fin 2, boundedCounterScanRule n inp f = .poisedDec inp c ∧
            0 < f c ∧ bSoloRank n (Function.update f c (f c - 1)) ≤ k) := by
        dsimp [boundedCounterScanRule]
        simp only [hfin0, hfin1, ite_false]
        by_cases hboth : n ≤ f 0 ∧ n ≤ f 1
        · simp only [hboth, ite_true]
          right
          by_cases h01 : f 0 ≤ f 1
          · refine ⟨0, by simp [h01], by omega, ?_⟩
            dsimp [bSoloRank] at hr ⊢
            simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            split_ifs at hr ⊢ <;> omega
          · refine ⟨1, by simp [h01], by omega, ?_⟩
            dsimp [bSoloRank] at hr ⊢
            simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            split_ifs at hr ⊢ <;> omega
        · simp only [hboth, ite_false]
          left
          by_cases hn0 : n ≤ f 0
          · refine ⟨0, by simp [hn0], by omega, ?_⟩
            dsimp [bSoloRank] at hr ⊢
            simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            split_ifs at hr ⊢ <;> omega
          · by_cases hn1 : n ≤ f 1
            · refine ⟨1, by simp [hn0, hn1], by omega, ?_⟩
              dsimp [bSoloRank] at hr ⊢
              simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
              split_ifs at hr ⊢ <;> omega
            · by_cases h10 : f 1 < f 0
              · refine ⟨0, by simp [hn0, hn1, h10], by omega, ?_⟩
                dsimp [bSoloRank] at hr ⊢
                simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
                split_ifs at hr ⊢ <;> omega
              · by_cases h01 : f 0 < f 1
                · refine ⟨1, by simp [hn0, hn1, h10, h01], by omega, ?_⟩
                  dsimp [bSoloRank] at hr ⊢
                  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
                  split_ifs at hr ⊢ <;> omega
                · refine ⟨finBool inp, by simp [hn0, hn1, h10, h01], ?_, ?_⟩
                  · cases inp <;> simp [finBool] <;> omega
                  · cases inp <;> dsimp [bSoloRank, finBool] at hr ⊢ <;>
                      simp only [Function.update_self,
                        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
                        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] <;>
                      split_ifs at hr ⊢ <;> omega
      have hinv2 := boundedCounterInv_step _ (boundedCounterInv_step C ⟨f, hval, hdecB, hincB⟩ p) p
      let C2 := (boundedCounterAlgo n).step ((boundedCounterAlgo n).step C p) p
      rcases hrule with ⟨c, hst1, hok, hrank⟩ | ⟨c, hst1, hok, hrank⟩
      · have hsc2 : C2.procState p = .scan inp := by
          unfold C2 DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
          simp only [hsc, boundedCounterObjSpec, hval, hst1, Function.update_self]
        have hrank2 : ∀ f2, C2.objVal 0 = some f2 → bSoloRank n f2 ≤ k := by
          intro f2 hval2
          unfold C2 DetAlgo.step at hval2; dsimp only [boundedCounterAlgo, boundedPhaseDecided] at hval2
          simp only [hsc, boundedCounterObjSpec, hval, hst1, hok, ite_true, Function.update_self,
            ↓reduceDIte, Option.some.injEq] at hval2
          rw [← hval2]; exact hrank
        rcases ih C2 p inp hinv2 hsc2 hrank2 with ⟨t, ht⟩
        refine ⟨t + 2, ?_⟩
        rw [show List.replicate (t + 2) p = [p, p] ++ List.replicate t p by
          rw [Nat.add_comm t 2, List.replicate_add]; simp, DetAlgo.exec_append]
        exact ht
      · have hsc2 : C2.procState p = .scan inp := by
          unfold C2 DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
          simp only [hsc, boundedCounterObjSpec, hval, hst1, Function.update_self]
        have hrank2 : ∀ f2, C2.objVal 0 = some f2 → bSoloRank n f2 ≤ k := by
          intro f2 hval2
          unfold C2 DetAlgo.step at hval2; dsimp only [boundedCounterAlgo, boundedPhaseDecided] at hval2
          simp only [hsc, boundedCounterObjSpec, hval, hst1, hok, ite_true, Function.update_self,
            ↓reduceDIte, Option.some.injEq] at hval2
          rw [← hval2]; exact hrank
        rcases ih C2 p inp hinv2 hsc2 hrank2 with ⟨t, ht⟩
        refine ⟨t + 2, ?_⟩
        rw [show List.replicate (t + 2) p = [p, p] ++ List.replicate t p by
          rw [Nat.add_comm t 2, List.replicate_add]; simp, DetAlgo.exec_append]
        exact ht

/-- `Lemma 3.2`: `1` bounded `2`-counter (`cap = 3 * n`) solves obstruction-free binary consensus (`1 ≤ n`). -/
theorem lemma32_bounded_counter_consensus (n : ℕ) (hn : 1 ≤ n) :
    (boundedCounterAlgo n).SolvesOFBinaryConsensus := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hreach p q u v hpu hqv; rcases hreach with ⟨inp, α, rfl⟩
    have hinv0 := boundedCounterInv_init hn inp
    rcases bounded_prefix_locked _ hinv0 α p u rfl hpu with ⟨f, hval, h1u, h2u⟩
    rcases bounded_prefix_locked _ hinv0 α q v rfl hqv with ⟨g, hval', h1v, h2v⟩
    have hg : g = f := Option.some.inj (hval'.symm.trans hval)
    rw [hg] at h1v h2v
    cases u <;> cases v <;> try rfl
    · simp only [finBool, Bool.not_false, Bool.not_true] at h1u h1v h2u h2v; omega
    · simp only [finBool, Bool.not_false, Bool.not_true] at h1u h1v h2u h2v; omega
  · intro inp α p v hv; by_contra hnone
    have hall : ∀ q, inp q = !v := fun q => by cases hq : inp q <;> cases v <;> simp_all
    rcases bounded_validity_inv hn inp (!v) hall α with ⟨f, hval, hf0, _, _, _⟩
    rcases bounded_prefix_locked _ (boundedCounterInv_init hn inp) α p v rfl hv with ⟨g, hval', h1, _⟩
    have hg : g = f := Option.some.inj (hval'.symm.trans hval)
    rw [hg] at h1
    simp only [Bool.not_not] at hf0; omega
  · intro C hreach p; rcases hreach with ⟨inp, α, rfl⟩
    set C' := (boundedCounterAlgo n).exec ((boundedCounterAlgo n).initConfig inp) α
    have hinv := boundedCounterInv_exec _ (boundedCounterInv_init hn inp) α
    change BoundedCounterInv C' at hinv
    have hrank_of_inv : ∀ D : DetConfig (boundedCounterAlgo n), BoundedCounterInv D →
        ∀ f, D.objVal 0 = some f → bSoloRank n f ≤ 8 * n := by
      intro D hD f hval; rcases hD with ⟨f', hval', _, hinc⟩
      have hf : f' = f := Option.some.inj (hval'.symm.trans hval)
      rw [hf] at hinc
      have h0 := hinc 0; have h1 := hinc 1
      dsimp [bSoloRank]; split_ifs <;> omega
    cases hst : (C'.procState : Fin n → BoundedPhase) p with
    | done _ =>
      exact ⟨0, by rw [List.replicate_zero, DetAlgo.exec_nil, hst]; simp [boundedCounterAlgo, boundedPhaseDecided]⟩
    | scan inp' =>
      exact bounded_solo_from_scan hn (8 * n) C' p inp' hinv hst (hrank_of_inv C' hinv)
    | poisedInc inp' _ =>
      have hsc1 : ((boundedCounterAlgo n).step C' p).procState p = .scan inp' := by
        unfold DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
        simp [hst, Function.update_self]
      have hinv1 := boundedCounterInv_step C' hinv p
      rcases bounded_solo_from_scan hn (8 * n) ((boundedCounterAlgo n).step C' p) p inp' hinv1 hsc1
          (hrank_of_inv _ hinv1) with ⟨t, ht⟩
      refine ⟨t + 1, ?_⟩
      rw [show List.replicate (t + 1) p = [p] ++ List.replicate t p by
        simp [List.replicate_succ], DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
      exact ht
    | poisedDec inp' _ =>
      have hsc1 : ((boundedCounterAlgo n).step C' p).procState p = .scan inp' := by
        unfold DetAlgo.step; dsimp only [boundedCounterAlgo, boundedPhaseDecided]
        simp [hst, Function.update_self]
      have hinv1 := boundedCounterInv_step C' hinv p
      rcases bounded_solo_from_scan hn (8 * n) ((boundedCounterAlgo n).step C' p) p inp' hinv1 hsc1
          (hrank_of_inv _ hinv1) with ⟨t, ht⟩
      refine ⟨t + 1, ?_⟩
      rw [show List.replicate (t + 1) p = [p] ++ List.replicate t p by
        simp [List.replicate_succ], DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
      exact ht

/-- Single-object simulation interface lowering `unboundedCounterAlgo n` onto `1` `ObjSpec`. -/
structure UnboundedCounter1Sim (n : ℕ) (spec : ObjSpec) where
  -- Operation used to read the underlying object's full state.
  readOp : spec.Op
  -- Operation used by process `p` at local step index `seq` to increment logical counter `c`.
  incOp : Fin n → ℕ → Fin 2 → spec.Op
  -- Decoder mapping `readOp` responses to `(c₀, c₁)`.
  decode : spec.Resp → Fin 2 → ℕ
  -- Coupling invariant relating physical state `d`, logical counts `f`, and per-process sequence numbers.
  DomInv : spec.Dom → (Fin 2 → ℕ) → (Fin n → ℕ) → Prop
  -- Initial state satisfies `DomInv` for `(0, 0)` and zero sequences.
  domInv_init : DomInv spec.init (fun _ => 0) (fun _ => 0)
  -- Reading preserves `d` and faithfully decodes `f`.
  domInv_read : ∀ d f seq, DomInv d f seq →
    (spec.spec d readOp).1 = d ∧ decode (spec.spec d readOp).2 = f
  -- Executing `incOp` updates `f` at `c` by `+1` and increments `seq p`.
  domInv_inc : ∀ d f seq p c, DomInv d f seq →
    DomInv (spec.spec d (incOp p (seq p) c)).1
      (Function.update f c (f c + 1)) (Function.update seq p (seq p + 1))

/-- Shared decision function for `unboundedCounterAlgo` and `simUnbounded1`. -/
def unboundedPhaseDecided : UnboundedPhase → Option Bool
  | .done out => some out
  | _ => none

/-- Compiled single-object binary consensus algorithm from an `UnboundedCounter1Sim`. -/
def simUnbounded1 {n : ℕ} {spec : ObjSpec} (S : UnboundedCounter1Sim n spec) :
    DetAlgo n 1 (fun _ => spec) Bool Bool where
  State := UnboundedPhase × ℕ
  initState := fun _ b => (.scan b, 0)
  decided := fun s => unboundedPhaseDecided s.1
  nextAct := fun p s =>
    match s.1 with
    | .scan _ => some ⟨0, S.readOp⟩
    | .poisedInc _ c => some ⟨0, S.incOp p s.2 c⟩
    | .done _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s.1 with
    | .scan b => (unboundedCounterScanRule n b (S.decode resp), s.2)
    | .poisedInc b _ => (.scan b, s.2 + 1)
    | .done out => (.done out, s.2)
  stepLocal_decided_mono := fun _ s _ hv => hv
  stepObj_decided_mono := fun _ s _ _ _ hv => by
    cases h : s.1 <;> (simp [h, unboundedPhaseDecided] at hv ⊢; try exact hv)

private lemma simUnbounded1_exec {n : ℕ} {spec : ObjSpec} (S : UnboundedCounter1Sim n spec)
    (inp : Fin n → Bool) (α : List (Fin n)) :
    let SC := (simUnbounded1 S).exec ((simUnbounded1 S).initConfig inp) α
    let UC := (unboundedCounterAlgo n).exec ((unboundedCounterAlgo n).initConfig inp) α
    (fun q => (SC.procState q).1) = UC.procState ∧
    S.DomInv (SC.objVal 0) (UC.objVal 0) (fun q => (SC.procState q).2) := by
  have hgen : ∀ (SC : DetConfig (simUnbounded1 S)) (UC : DetConfig (unboundedCounterAlgo n)),
      (fun q => (SC.procState q).1) = UC.procState →
      S.DomInv (SC.objVal 0) (UC.objVal 0) (fun q => (SC.procState q).2) →
      ∀ β, let SC' := (simUnbounded1 S).exec SC β; let UC' := (unboundedCounterAlgo n).exec UC β
      (fun q => (SC'.procState q).1) = UC'.procState ∧
      S.DomInv (SC'.objVal 0) (UC'.objVal 0) (fun q => (SC'.procState q).2) := by
    intro SC UC hst hdom β; induction β generalizing SC UC with
    | nil => exact ⟨hst, hdom⟩
    | cons p β ih =>
      refine ih _ _ ?_ ?_
      · funext q; unfold DetAlgo.step; dsimp only [simUnbounded1, unboundedCounterAlgo, unboundedPhaseDecided]
        have hpq := congrFun hst p
        cases hsp : (SC.procState p).1 with
        | scan b =>
          have huc : UC.procState p = .scan b := by rw [← hpq, hsp]
          simp only [huc]
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self]
            rw [(S.domInv_read _ _ _ hdom).2]
          · simp [Function.update_of_ne hqp, congrFun hst q]; rfl
        | poisedInc b c =>
          have huc : UC.procState p = .poisedInc b c := by rw [← hpq, hsp]
          simp only [huc]
          by_cases hqp : q = p
          · subst hqp; simp [Function.update_self]
          · simp [Function.update_of_ne hqp, congrFun hst q]; rfl
        | done out =>
          have huc : UC.procState p = .done out := by rw [← hpq, hsp]
          simp only [huc]
          by_cases hqp : q = p
          · subst hqp; exact hsp.trans huc.symm
          · simp [congrFun hst q]; rfl
      · have hpq := congrFun hst p
        cases hsp : (SC.procState p).1 with
        | done out =>
          have huc : UC.procState p = .done out := by rw [← hpq, hsp]
          unfold DetAlgo.step; dsimp only [simUnbounded1, unboundedCounterAlgo, unboundedPhaseDecided]
          simp only [hsp, huc]; exact hdom
        | scan b =>
          have huc : UC.procState p = .scan b := by rw [← hpq, hsp]
          have hobjS : ((simUnbounded1 S).step SC p).objVal 0 = SC.objVal 0 := by
            unfold DetAlgo.step; dsimp only [simUnbounded1, unboundedPhaseDecided]
            simp only [hsp, ↓reduceDIte]
            exact (S.domInv_read _ _ _ hdom).1
          have hobjU : ((unboundedCounterAlgo n).step UC p).objVal 0 = UC.objVal 0 := by
            unfold DetAlgo.step; dsimp only [unboundedCounterAlgo]
            simp only [huc, unboundedCounterObjSpec, ↓reduceDIte]
          have hseq : (fun q => (((simUnbounded1 S).step SC p).procState q).2) =
              fun q => (SC.procState q).2 := by
            funext q; unfold DetAlgo.step; dsimp only [simUnbounded1, unboundedPhaseDecided]
            simp only [hsp]
            by_cases hqp : q = p
            · subst hqp; simp [Function.update_self]
            · simp [Function.update_of_ne hqp]
          rw [hobjS, hobjU, hseq]; exact hdom
        | poisedInc b c =>
          have huc : UC.procState p = .poisedInc b c := by rw [← hpq, hsp]
          have hobjS : ((simUnbounded1 S).step SC p).objVal 0 =
              (spec.spec (SC.objVal 0) (S.incOp p (SC.procState p).2 c)).1 := by
            unfold DetAlgo.step; dsimp only [simUnbounded1, unboundedPhaseDecided]
            simp only [hsp, ↓reduceDIte]
          have hobjU : ((unboundedCounterAlgo n).step UC p).objVal 0 =
              Function.update (UC.objVal 0) c (UC.objVal 0 c + 1) := by
            unfold DetAlgo.step; dsimp only [unboundedCounterAlgo]
            simp only [huc, unboundedCounterObjSpec, ↓reduceDIte]
          have hseq : (fun q => (((simUnbounded1 S).step SC p).procState q).2) =
              Function.update (fun q => (SC.procState q).2) p ((SC.procState p).2 + 1) := by
            funext q; unfold DetAlgo.step; dsimp only [simUnbounded1, unboundedPhaseDecided]
            simp only [hsp]
            by_cases hqp : q = p
            · subst hqp; simp [Function.update_self]
            · simp [Function.update_of_ne hqp]
          rw [hobjS, hobjU, hseq]; exact S.domInv_inc _ _ _ p c hdom
  exact hgen _ _ rfl S.domInv_init α

/-- Any `UnboundedCounter1Sim` solves obstruction-free binary consensus on `1` object (`SP = 1`). -/
theorem simUnbounded1_solves {n : ℕ} {spec : ObjSpec} (S : UnboundedCounter1Sim n spec) :
    (simUnbounded1 S).SolvesOFBinaryConsensus := by
  have hU := lemma31_unbounded_counter_consensus n
  refine ⟨?_, ?_, ?_⟩
  · intro C hreach p q u v hpu hqv; rcases hreach with ⟨inp, α, rfl⟩
    have hsim := (simUnbounded1_exec S inp α).1
    have hpu' : (unboundedCounterAlgo n).decided
        (((unboundedCounterAlgo n).exec ((unboundedCounterAlgo n).initConfig inp) α).procState p) = some u := by
      change unboundedPhaseDecided _ = some u at hpu ⊢
      rw [← congrFun hsim p]; exact hpu
    have hqv' : (unboundedCounterAlgo n).decided
        (((unboundedCounterAlgo n).exec ((unboundedCounterAlgo n).initConfig inp) α).procState q) = some v := by
      change unboundedPhaseDecided _ = some v at hqv ⊢
      rw [← congrFun hsim q]; exact hqv
    exact hU.agreement _ ⟨inp, α, rfl⟩ p q u v hpu' hqv'
  · intro inp α p v hv
    have hsim := (simUnbounded1_exec S inp α).1
    have hv' : (unboundedCounterAlgo n).decided
        (((unboundedCounterAlgo n).exec ((unboundedCounterAlgo n).initConfig inp) α).procState p) = some v := by
      change unboundedPhaseDecided _ = some v at hv ⊢
      rw [← congrFun hsim p]; exact hv
    exact hU.validity inp α p v hv'
  · intro C hreach p; rcases hreach with ⟨inp, α, rfl⟩
    rcases hU.obstructionFree _ ⟨inp, α, rfl⟩ p with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hsim := (simUnbounded1_exec S inp (α ++ List.replicate t p)).1
    rw [DetAlgo.exec_append, DetAlgo.exec_append] at hsim
    change (unboundedPhaseDecided _).isSome = true at ht ⊢
    rw [congrFun hsim p]; exact ht

/-- `Theorem 3.3 (a)`: `1` `{read, mul}` object (`readMulObjSpec`) solves `n`-process OF binary consensus. -/
theorem theorem33_readMul_sp1 (n : ℕ) :
    ∃ A : DetAlgo n 1 (fun _ => readMulObjSpec) Bool Bool, A.SolvesOFBinaryConsensus := by
  refine ⟨simUnbounded1 {
    readOp := .read
    incOp := fun _ _ c => .mul (if c = 0 then 2 else 3)
    decode := fun v c => if c = 0 then v.factorization 2 else v.factorization 3
    DomInv := fun d f _ => d ≠ 0 ∧ d.factorization 2 = f 0 ∧ d.factorization 3 = f 1
    domInv_init := ⟨one_ne_zero, by simp, by simp⟩
    domInv_read := fun d f _ h => ⟨rfl, by
      funext c; rcases fin2_cases c with rfl | rfl
      · simp [h.2.1]
      · simp [h.2.2]⟩
    domInv_inc := fun d f _ _ c h => ?_ }, simUnbounded1_solves _⟩
  rcases h with ⟨hd0, h2, h3⟩
  rcases fin2_cases c with rfl | rfl
  · have hfac := Nat.factorization_mul hd0 (by decide : (2 : ℕ) ≠ 0)
    have h3nd2 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    dsimp only [readMulObjSpec]
    simp only [↓reduceIte, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    refine ⟨Nat.mul_ne_zero hd0 (by decide), ?_, ?_⟩
    · rw [hfac, Finsupp.add_apply, Nat.prime_two.factorization_self, h2]
    · rw [hfac, Finsupp.add_apply, h3nd2, add_zero, h3]
  · have hfac := Nat.factorization_mul hd0 (by decide : (3 : ℕ) ≠ 0)
    have h2nd3 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    dsimp only [readMulObjSpec]
    simp only [eq_false (by decide : (1 : Fin 2) ≠ 0), ite_false,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    refine ⟨Nat.mul_ne_zero hd0 (by decide), ?_, ?_⟩
    · rw [hfac, Finsupp.add_apply, h2nd3, add_zero, h2]
    · rw [hfac, Finsupp.add_apply, Nat.prime_three.factorization_self, h3]

/-- `Theorem 3.3 (b)`: `1` `{read, set-bit}` object (`readSetBitObjSpec`) solves `n`-process OF binary consensus. -/
theorem theorem33_readSetBit_sp1 (n : ℕ) :
    ∃ A : DetAlgo n 1 (fun _ => readSetBitObjSpec) Bool Bool, A.SolvesOFBinaryConsensus := by
  refine ⟨simUnbounded1 {
    readOp := .read
    incOp := fun p seq c => .setBit (2 * (seq * n + p.val) + c.val)
    decode := fun s c => (s.filter (fun k => k % 2 = c.val)).card
    DomInv := fun s f seq =>
      (s.filter (fun k => k % 2 = 0)).card = f 0 ∧
      (s.filter (fun k => k % 2 = 1)).card = f 1 ∧
      ∀ p m (c : Fin 2), seq p ≤ m → (2 * (m * n + p.val) + c.val) ∉ s
    domInv_init := ⟨by simp, by simp, fun _ _ _ _ => Finset.notMem_empty _⟩
    domInv_read := fun s f _ h => ⟨rfl, by
      funext c; rcases fin2_cases c with rfl | rfl
      · simp [h.1]
      · simp [h.2.1]⟩
    domInv_inc := fun s f seq p c h => ?_ }, simUnbounded1_solves _⟩
  rcases h with ⟨h0, h1, hfresh⟩
  let idx := 2 * (seq p * n + p.val) + c.val
  have hnot : idx ∉ s := hfresh p (seq p) c (le_refl _)
  have hins : (insert idx s).filter (fun k => k % 2 = c.val) =
      insert idx (s.filter (fun k => k % 2 = c.val)) := by
    rw [Finset.filter_insert]; have hc : idx % 2 = c.val := by omega
    simp [hc]
  have hother : ∀ d : Fin 2, d ≠ c →
      (insert idx s).filter (fun k => k % 2 = d.val) = s.filter (fun k => k % 2 = d.val) := by
    intro d hdc; rw [Finset.filter_insert]
    have hne : idx % 2 ≠ d.val := by
      rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;> simp_all <;> omega
    simp [hne]
  refine ⟨?_, ?_, ?_⟩
  · rcases fin2_cases c with rfl | rfl
    · simp only [Function.update_self]
      dsimp only [idx] at hins ⊢; simp only [Fin.val_zero] at hins ⊢
      rw [hins, Finset.card_insert_of_notMem (by
        dsimp only [idx] at hnot; simp only [Fin.val_zero] at hnot
        exact fun h => hnot (Finset.mem_filter.mp h).1)]
      omega
    · simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      have h' := hother 0 (by decide)
      dsimp only [idx] at h' ⊢; simp only [Fin.val_zero, Fin.val_one] at h' ⊢
      rw [h']; exact h0
  · rcases fin2_cases c with rfl | rfl
    · simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      have h' := hother 1 (by decide)
      dsimp only [idx] at h' ⊢; simp only [Fin.val_zero, Fin.val_one] at h' ⊢
      rw [h']; exact h1
    · simp only [Function.update_self]
      dsimp only [idx] at hins ⊢; simp only [Fin.val_one] at hins ⊢
      rw [hins, Finset.card_insert_of_notMem (by
        dsimp only [idx] at hnot; simp only [Fin.val_one] at hnot; simp [Finset.mem_filter, hnot])]
      omega
  · intro q m d hmq hmem
    simp only [readSetBitObjSpec, Finset.mem_insert] at hmem
    rcases hmem with heq | hold
    · have hc : idx % 2 = c.val := by omega
      have hd : (2 * (m * n + q.val) + d.val) % 2 = d.val := by omega
      have hdc : d = c := Fin.ext (by rw [← hd, heq, hc])
      subst hdc
      have hmn : m * n + q.val = seq p * n + p.val := by omega
      have hqp : q.val = p.val := by
        have h1' := congrArg (· % n) hmn
        rw [Nat.add_comm (m * n), Nat.add_comm (seq p * n)] at h1'
        simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt, Nat.mod_eq_of_lt p.isLt] using h1'
      have hqp' : q = p := Fin.ext hqp
      subst hqp'
      have hm1 : m * n = seq q * n := by omega
      have hm2 : m = seq q := Nat.eq_of_mul_eq_mul_right q.pos hm1
      simp [Function.update_self] at hmq; omega
    · by_cases hqp : q = p
      · subst hqp; simp [Function.update_self] at hmq; exact hfresh q m d (by omega) hold
      · simp [Function.update_of_ne hqp] at hmq; exact hfresh q m d hmq hold

/-- Compiled single-object consensus algorithm over `readAddObjSpec` (`Lemma 3.2`). -/
def addBoundedAlgo (n : ℕ) : DetAlgo n 1 (fun _ => readAddObjSpec) Bool Bool where
  State := BoundedPhase
  initState := fun _ b => .scan b
  decided := boundedPhaseDecided
  nextAct := fun _ s =>
    match s with
    | .scan _ => some ⟨0, .read⟩
    | .poisedInc _ c => some ⟨0, .add (if c = 0 then 1 else (3 * n : ℤ))⟩
    | .poisedDec _ c => some ⟨0, .add (if c = 0 then -1 else -(3 * n : ℤ))⟩
    | .done _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s with
    | .scan b => boundedCounterScanRule n b (fun c => if c = 0 then resp.toNat % (3 * n) else resp.toNat / (3 * n))
    | .poisedInc b _ => .scan b
    | .poisedDec b _ => .scan b
    | .done out => .done out
  stepLocal_decided_mono := fun _ s _ hv => hv
  stepObj_decided_mono := fun _ s _ _ _ hv => by
    cases s <;> (simp [boundedPhaseDecided] at hv ⊢; try exact hv)

private lemma addBoundedAlgo_exec {n : ℕ} (hn : 1 ≤ n) (inp : Fin n → Bool) (α : List (Fin n)) :
    let AC := (addBoundedAlgo n).exec ((addBoundedAlgo n).initConfig inp) α
    let BC := (boundedCounterAlgo n).exec ((boundedCounterAlgo n).initConfig inp) α
    AC.procState = BC.procState ∧ ∃ f, BC.objVal 0 = some f ∧ f 0 < 3 * n ∧ f 1 < 3 * n ∧
      AC.objVal 0 = (f 0 : ℤ) + (3 * n : ℤ) * (f 1 : ℤ) := by
  induction α using List.reverseRecOn with
  | nil =>
    exact ⟨rfl, fun _ => 0, rfl, by simp; omega, by simp; omega,
      by simp [addBoundedAlgo, DetAlgo.initConfig, readAddObjSpec]⟩
  | append_singleton α p ih =>
    rcases ih with ⟨hpst, f, hval, hf0, hf1, hobj⟩
    simp only [DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
    set AC := (addBoundedAlgo n).exec ((addBoundedAlgo n).initConfig inp) α
    set BC := (boundedCounterAlgo n).exec ((boundedCounterAlgo n).initConfig inp) α
    have hinv := boundedCounterInv_exec _ (boundedCounterInv_init hn inp) α
    change BoundedCounterInv BC at hinv
    rcases hinv with ⟨f', hval', hdecB, hincB⟩
    have hf : f' = f := Option.some.inj (hval'.symm.trans hval)
    rw [hf] at hdecB hincB
    unfold DetAlgo.step; dsimp only [addBoundedAlgo, boundedCounterAlgo, boundedPhaseDecided]
    cases hst : (BC.procState : Fin n → BoundedPhase) p with
    | done out =>
      have hstA : (AC.procState : Fin n → BoundedPhase) p = .done out := by rw [hpst, hst]
      simp only [hstA, hpst]
      exact ⟨rfl, f, hval, hf0, hf1, hobj⟩
    | scan b =>
      have hstA : (AC.procState : Fin n → BoundedPhase) p = .scan b := by rw [hpst, hst]
      have hdec : (fun c : Fin 2 => if c = 0 then (AC.objVal 0).toNat % (3 * n) else
          (AC.objVal 0).toNat / (3 * n)) = f := by
        have htoNat : (AC.objVal 0).toNat = f 0 + 3 * n * f 1 := by
          rw [hobj, show (↑(f 0) + (3 : ℤ) * ↑n * ↑(f 1) : ℤ) = ↑(f 0 + 3 * n * f 1) by
            push_cast; ring]
          exact Int.toNat_natCast _
        funext c; rcases fin2_cases c with rfl | rfl
        · simp only [↓reduceIte]
          rw [htoNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
        · simp only [eq_false (by decide : (1 : Fin 2) ≠ 0), ite_false]
          rw [htoNat, Nat.add_mul_div_left _ _ (by omega : 0 < 3 * n), Nat.div_eq_of_lt hf0,
            Nat.zero_add]
      simp only [hstA, readAddObjSpec, boundedCounterObjSpec, hval, hpst, hdec, ↓reduceDIte]
      exact ⟨trivial, f, rfl, hf0, hf1, hobj⟩
    | poisedInc b c =>
      have hstA : (AC.procState : Fin n → BoundedPhase) p = .poisedInc b c := by rw [hpst, hst]
      have hpos := (countPred_le (BoundedPhase.isInc c) (BC.procState : Fin n → BoundedPhase) p).2.1
        (by simp [hst, BoundedPhase.isInc])
      have hlt : f c + 1 < 3 * n := by have := hincB c; omega
      simp only [hstA, readAddObjSpec, boundedCounterObjSpec, hval, hlt, ite_true, hpst, ↓reduceDIte]
      refine ⟨trivial, Function.update f c (f c + 1), rfl, ?_, ?_, ?_⟩
      · rcases fin2_cases c with rfl | rfl <;>
          simp [Function.update_self, Function.update_of_ne] <;> omega
      · rcases fin2_cases c with rfl | rfl <;>
          simp [Function.update_self, Function.update_of_ne] <;> omega
      · rcases fin2_cases c with rfl | rfl <;>
          simp [Function.update_self, Function.update_of_ne] <;>
          rw [hobj] <;> ring
    | poisedDec b c =>
      have hstA : (AC.procState : Fin n → BoundedPhase) p = .poisedDec b c := by rw [hpst, hst]
      have hpos := (countPred_le (BoundedPhase.isDec c) (BC.procState : Fin n → BoundedPhase) p).2.1
        (by simp [hst, BoundedPhase.isDec])
      have hfc : 0 < f c := by have := hdecB c; omega
      simp only [hstA, readAddObjSpec, boundedCounterObjSpec, hval, hfc, ite_true, hpst, ↓reduceDIte]
      refine ⟨trivial, Function.update f c (f c - 1), rfl, ?_, ?_, ?_⟩
      · rcases fin2_cases c with rfl | rfl <;>
          simp [Function.update_self, Function.update_of_ne] <;> omega
      · rcases fin2_cases c with rfl | rfl <;>
          simp [Function.update_self, Function.update_of_ne] <;> omega
      · rcases fin2_cases c with rfl | rfl <;>
          simp [Function.update_self, Function.update_of_ne]
        · rw [hobj, Nat.cast_sub (by omega : 1 ≤ f 0)]; push_cast; ring
        · rw [hobj, Nat.cast_sub (by omega : 1 ≤ f 1)]; push_cast; ring

/-- `Theorem 3.3 (c)`: `1` `{read, add}` object (`readAddObjSpec`) solves `n`-process OF binary consensus (`1 ≤ n`). -/
theorem theorem33_readAdd_sp1 (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : DetAlgo n 1 (fun _ => readAddObjSpec) Bool Bool, A.SolvesOFBinaryConsensus := by
  have hB := lemma32_bounded_counter_consensus n hn
  refine ⟨addBoundedAlgo n, ⟨?_, ?_, ?_⟩⟩
  · intro C hreach p q u v hpu hqv; rcases hreach with ⟨inp, α, rfl⟩
    have hsim := (addBoundedAlgo_exec hn inp α).1
    have hpu' : (boundedCounterAlgo n).decided
        (((boundedCounterAlgo n).exec ((boundedCounterAlgo n).initConfig inp) α).procState p) = some u := by
      change boundedPhaseDecided _ = some u at hpu ⊢; rw [← hsim]; exact hpu
    have hqv' : (boundedCounterAlgo n).decided
        (((boundedCounterAlgo n).exec ((boundedCounterAlgo n).initConfig inp) α).procState q) = some v := by
      change boundedPhaseDecided _ = some v at hqv ⊢; rw [← hsim]; exact hqv
    exact hB.agreement _ ⟨inp, α, rfl⟩ p q u v hpu' hqv'
  · intro inp α p v hv
    have hsim := (addBoundedAlgo_exec hn inp α).1
    have hv' : (boundedCounterAlgo n).decided
        (((boundedCounterAlgo n).exec ((boundedCounterAlgo n).initConfig inp) α).procState p) = some v := by
      change boundedPhaseDecided _ = some v at hv ⊢; rw [← hsim]; exact hv
    exact hB.validity inp α p v hv'
  · intro C hreach p; rcases hreach with ⟨inp, α, rfl⟩
    rcases hB.obstructionFree _ ⟨inp, α, rfl⟩ p with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hsim := (addBoundedAlgo_exec hn inp (α ++ List.replicate t p)).1
    rw [DetAlgo.exec_append, DetAlgo.exec_append] at hsim
    change (boundedPhaseDecided _).isSome = true at ht ⊢
    rw [hsim]; exact ht

end BoundedRacingCounters

end PNP.EllenGS16SyncHierarchyCore
