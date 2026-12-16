/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens22ScannableSpaceCore
import PNP.ChenWei16RegisterModelCore
import PNP.AspnesHT18AbortableLockCore
import PNP.FLP85AsyncConsensusCore
import PNP.EGWZ19SignalDetectionCore

/-!
# Swap, Readable Swap, and Historyless Shared-Memory Models (Ovens 2023 Core)

Core asynchronous shared-memory object models, nondeterministic and deterministic execution
semantics, inline historyless-object simulations, and binary-consensus valency/covering lemmas for:
- Sean Ovens, *"The Space Complexity of Consensus from Swap"*, `arXiv:2305.06507v2` (Aug 2023);
  *PODC 2022* (`doi:10.1145/3519270.3538420`), *DISC 2023* Brief Announcement
  (`doi:10.4230/LIPIcs.DISC.2023.46`), and *Journal of the ACM* **71**(1), 2024
  (`doi:10.1145/3631390`).

## Contents

1. **Shared Object Specifications and Cross-Module Bridges (`Section 1`):**
   - `ObjSpec`: deterministic shared object `(Dom, init, Op, Resp, spec)`.
   - `swapObjSpec` (swap-only), `readableSwapObjSpec` (`Read` + `Swap`), and `HistorylessSpec`
     (every operation is either trivial or overwrites the object to a state-independent value),
     together with `embedHistorylessSpec` for injective domain embeddings.
   - Bridges to `PNP.Ovens22ScannableSpaceCore.BaseObj`, `PNP.FLP85AsyncConsensusCore.writeOnce`,
     `PNP.AspnesHT18AbortableLockCore.SharedStep` / `allocateOnUseSpace`, and
     `PNP.EGWZ19SignalDetectionCore.OnlyFrom` / `countSteps`.
2. **Nondeterministic and Deterministic Execution Semantics (`Section 2`):**
   - `NondetAlgo` (nondeterministic solo-terminating `k`-set agreement, covering randomized
     wait-free and obstruction-free algorithms) and `DetAlgo` (obstruction-free algorithms) with
     per-process trace indistinguishability `traceOfProc`, `ProcOnly`, replay lemmas, and the
     faithful embedding `DetAlgo.toNondet`.
3. **Inline Historyless Simulations (`Section 3`):**
   - Self-contained simulations (following Fich–Herlihy–Shavit 1998 and Ellen–Fatourou–Ruppert
     2007) showing that any historyless object is simulated one-for-one by a readable swap object
     of the same domain, and any nontrivial-only historyless object is simulated one-for-one by a
     swap object of the same domain.
4. **Valency, Covering, `Observation 12`, `Lemma 13`, `Lemma 14`, and `Observation 15` (`Section 4`):**
   - Process partition `Q = {0, 1}` and `P_i = {p | i + 2 ≤ p}` for `n ≥ 2`.
   - `BivalentQ`, `UnivalentQ`, `Covers`, `IsBlockSwap`, and full proofs of `Observation 12`,
     `Lemma 13` (handling already-decided processes in `Q`), repaired `(Q ∪ P_i)`-only `Lemma 14`
     (with explicit `r ≥ 1` proof from `Q`-bivalence), and `Observation 15`.
-/

set_option autoImplicit false

namespace PNP.Ovens23SwapModelCore

open PNP.Ovens22ScannableSpaceCore
open PNP.ChenWei16RegisterModelCore
open PNP.AspnesHT18AbortableLockCore
open PNP.FLP85AsyncConsensusCore
open PNP.EGWZ19SignalDetectionCore

/-! ## Section 1: Shared Object Specifications and Anchor Bridges -/

section ObjectSpecs

/-- A deterministic shared base object with value domain `Dom`, initial value `init`,
operation type `Op`, response type `Resp`, and sequential transition `spec`. -/
structure ObjSpec where
  -- Value domain stored by the shared object.
  Dom : Type
  -- Initial value before any process takes a step.
  init : Dom
  -- Primitive invocations supported by the object.
  Op : Type
  -- Responses returned by primitive invocations.
  Resp : Type
  -- Sequential specification `(newVal, resp) = spec oldVal op`.
  spec : Dom → Op → Dom × Resp

/-- Operations supported by a swap-only object over domain `Dom`. -/
structure SwapOp (Dom : Type) where
  -- Value to swap into the object.
  val : Dom
  deriving DecidableEq, Repr

/-- Swap-only object specification over domain `Dom` with initial value `init`:
`Swap(v')` atomically sets the value to `v'` and returns the previous value. -/
def swapObjSpec (Dom : Type) (init : Dom) : ObjSpec where
  Dom := Dom
  init := init
  Op := SwapOp Dom
  Resp := Dom
  spec := fun old op => (op.val, old)

/-- Operations supported by a readable swap object over domain `Dom`:
either `Read` (non-mutating) or `Swap(v')` (overwriting). -/
inductive ReadableSwapOp (Dom : Type) where
  | read : ReadableSwapOp Dom
  | swap (val : Dom) : ReadableSwapOp Dom
  deriving DecidableEq, Repr

/-- Readable swap object specification over domain `Dom` with initial value `init`. -/
def readableSwapObjSpec (Dom : Type) (init : Dom) : ObjSpec where
  Dom := Dom
  init := init
  Op := ReadableSwapOp Dom
  Resp := Dom
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .swap v => (v, old)

/-- Classification of a `ReadableSwapOp` into `AspnesHT18.OpKind` (`read` vs. `update`). -/
def readableSwapOpKind {Dom : Type} : ReadableSwapOp Dom → OpKind
  | .read => .read
  | .swap _ => .update

/-- A historyless shared object over domain `Dom`: every operation `op` is either trivial
(`opEffect op = none`, leaving every state unchanged) or overwriting (`opEffect op = some w`,
always setting the state to `w` regardless of the prior state). -/
structure HistorylessSpec (Dom : Type) where
  -- Initial value stored in the historyless object.
  init : Dom
  -- Invocations supported by the historyless object.
  Op : Type
  -- Responses returned by invocations.
  Resp : Type
  -- Deterministic sequential transition `(newVal, resp) = spec oldVal op`.
  spec : Dom → Op → Dom × Resp
  -- State transition classification: `none` for trivial operations, `some w` for overwriting ops.
  opEffect : Op → Option Dom
  -- Every operation's state update is determined solely by `opEffect`.
  opEffect_spec : ∀ (op : Op) (v : Dom),
    (spec v op).1 = match opEffect op with | none => v | some w => w

/-- Forget the historyless certificate to view a `HistorylessSpec` as a general `ObjSpec`. -/
def HistorylessSpec.toObjSpec {Dom : Type} (H : HistorylessSpec Dom) : ObjSpec where
  Dom := Dom
  init := H.init
  Op := H.Op
  Resp := H.Resp
  spec := H.spec

/-- A historyless object supports only nontrivial (overwriting) operations iff `opEffect op`
is `some _` for every operation `op`. -/
def HistorylessSpec.NontrivialOnly {Dom : Type} (H : HistorylessSpec Dom) : Prop :=
  ∀ op : H.Op, (H.opEffect op).isSome

/-- Embed a historyless object over domain `Dom₁` into a larger domain `Dom₂` along a map
`toFun : Dom₁ → Dom₂` with retraction `invFun : Dom₂ → Dom₁`. -/
def embedHistorylessSpec {Dom₁ Dom₂ : Type} (H : HistorylessSpec Dom₁)
    (toFun : Dom₁ → Dom₂) (invFun : Dom₂ → Dom₁) : HistorylessSpec Dom₂ where
  init := toFun H.init
  Op := H.Op
  Resp := H.Resp
  spec := fun v op =>
    let res := H.spec (invFun v) op
    (match H.opEffect op with | none => v | some w => toFun w, res.2)
  opEffect := fun op => (H.opEffect op).map toFun
  opEffect_spec := fun op v => by
    cases h : H.opEffect op <;> simp

/-- `embedHistorylessSpec` preserves `NontrivialOnly`. -/
theorem embedHistorylessSpec_nontrivialOnly {Dom₁ Dom₂ : Type} (H : HistorylessSpec Dom₁)
    (toFun : Dom₁ → Dom₂) (invFun : Dom₂ → Dom₁) (hnt : H.NontrivialOnly) :
    (embedHistorylessSpec H toFun invFun).NontrivialOnly := by
  intro op
  simp [embedHistorylessSpec, hnt op]

/-- Instantiate a domain-`b` readable swap object as an `Ovens22ScannableSpaceCore.BaseObj`. -/
def readableSwapBaseObj (b : ℕ) (init : Fin b) : BaseObj where
  Dom := Fin b
  fintypeDom := inferInstance
  decEqDom := inferInstance
  init := init
  Prim := ReadableSwapOp (Fin b)
  Resp := Fin b
  spec := (readableSwapObjSpec (Fin b) init).spec

/-- Instantiate a binary readable swap object (`Bool`) as an `Ovens22ScannableSpaceCore.BaseObj`. -/
def binaryReadableSwapBaseObj (init : Bool) : BaseObj where
  Dom := Bool
  fintypeDom := inferInstance
  decEqDom := inferInstance
  init := init
  Prim := ReadableSwapOp Bool
  Resp := Bool
  spec := (readableSwapObjSpec Bool init).spec

/-- Instantiate a finite-domain swap object (`Fin b`) as an `Ovens22ScannableSpaceCore.BaseObj`. -/
def swapFinBaseObj (b : ℕ) (init : Fin b) : BaseObj where
  Dom := Fin b
  fintypeDom := inferInstance
  decEqDom := inferInstance
  init := init
  Prim := SwapOp (Fin b)
  Resp := Fin b
  spec := (swapObjSpec (Fin b) init).spec

/-- Instantiate a finite-domain `HistorylessSpec` as an `Ovens22ScannableSpaceCore.BaseObj`. -/
def historylessBaseObj {Dom : Type} [Fintype Dom] [DecidableEq Dom]
    (H : HistorylessSpec Dom) : BaseObj where
  Dom := Dom
  fintypeDom := inferInstance
  decEqDom := inferInstance
  init := H.init
  Prim := H.Op
  Resp := H.Resp
  spec := H.spec

/-- Domain cardinality of `readableSwapBaseObj b init` equals `b`. -/
theorem card_readableSwapBaseObj (b : ℕ) (init : Fin b) :
    @Fintype.card (readableSwapBaseObj b init).Dom (readableSwapBaseObj b init).fintypeDom = b :=
  Fintype.card_fin b

/-- Domain cardinality of `binaryReadableSwapBaseObj init` equals `2`. -/
theorem card_binaryReadableSwapBaseObj (init : Bool) :
    @Fintype.card (binaryReadableSwapBaseObj init).Dom
      (binaryReadableSwapBaseObj init).fintypeDom = 2 :=
  Fintype.card_bool

/-- Generic write-once decision register combinator matching `FLP85AsyncConsensusCore.writeOnce`. -/
def writeOnceOpt {α : Type} (old proposed : Option α) : Option α :=
  match old with
  | some v => some v
  | none => proposed

/-- On `Option Bool`, `writeOnceOpt` coincides identically with `FLP85AsyncConsensusCore.writeOnce`. -/
theorem writeOnceOpt_bool_eq_flp85 (old proposed : Option Bool) :
    writeOnceOpt old proposed = writeOnce old proposed := by
  cases old <;> rfl

/-- Once `writeOnceOpt` holds `some v`, subsequent proposals leave it unchanged. -/
@[simp]
theorem writeOnceOpt_some {α : Type} (v : α) (proposed : Option α) :
    writeOnceOpt (some v) proposed = some v := rfl

/-- An undecided `writeOnceOpt` adopts the proposed decision. -/
@[simp]
theorem writeOnceOpt_none {α : Type} (proposed : Option α) :
    writeOnceOpt none proposed = proposed := rfl

/-- Equivalence between `Fin (n + 1)` and `EGWZ19SignalDetectionCore.Proc n`, mapping `0` to
`Proc.sig` and `i + 1` to `Proc.reader i`. -/
def finSuccEquivProc (n : ℕ) : Fin (n + 1) ≃ Proc n where
  toFun p :=
    if h : p.val = 0 then .sig else .reader ⟨p.val - 1, by omega⟩
  invFun
    | .sig => ⟨0, Nat.zero_lt_succ n⟩
    | .reader i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  left_inv p := by
    by_cases h : p.val = 0
    · simp only [h, ↓reduceDIte]
      exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    cases p with
    | sig => simp
    | reader i =>
      simp

/-- Process-restricted schedule predicate on `Fin n`: every process appearing in `α` satisfies `P`. -/
def ProcOnly {n : ℕ} (P : Fin n → Prop) (α : List (Fin n)) : Prop :=
  ∀ p ∈ α, P p

/-- `ProcOnly` holds vacuously for the empty schedule. -/
@[simp]
theorem procOnly_nil {n : ℕ} (P : Fin n → Prop) : ProcOnly P [] := by
  intro p hp
  cases hp

/-- `ProcOnly` on a cons schedule splits into the head process and tail schedule. -/
@[simp]
theorem procOnly_cons {n : ℕ} (P : Fin n → Prop) (p : Fin n) (α : List (Fin n)) :
    ProcOnly P (p :: α) ↔ P p ∧ ProcOnly P α := by
  constructor
  · intro h
    exact ⟨h p List.mem_cons_self, fun q hq => h q (List.mem_cons_of_mem p hq)⟩
  · rintro ⟨hp, hα⟩ q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact hα q hq

/-- `ProcOnly` distributes across schedule concatenation. -/
@[simp]
theorem procOnly_append {n : ℕ} (P : Fin n → Prop) (α β : List (Fin n)) :
    ProcOnly P (α ++ β) ↔ ProcOnly P α ∧ ProcOnly P β := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append_left β hp),
      fun p hp => h p (List.mem_append_right α hp)⟩
  · rintro ⟨hα, hβ⟩ p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hα p hp
    · exact hβ p hp

/-- `ProcOnly` is monotone in the process predicate. -/
theorem procOnly_mono {n : ℕ} {P Q : Fin n → Prop} {α : List (Fin n)}
    (hsub : ∀ p, P p → Q p) (h : ProcOnly P α) : ProcOnly Q α :=
  fun p hp => hsub p (h p hp)

/-- Exact bridge between `ProcOnly` on `Fin (n + 1)` and `EGWZ19SignalDetectionCore.OnlyFrom`. -/
theorem procOnly_iff_egwz_onlyFrom {n : ℕ} (P : Fin (n + 1) → Prop) (α : List (Fin (n + 1))) :
    ProcOnly P α ↔
      OnlyFrom (fun q : Proc n => P ((finSuccEquivProc n).symm q))
        (α.map (finSuccEquivProc n)) := by
  constructor
  · intro h q hq
    rcases List.mem_map.1 hq with ⟨p, hp, rfl⟩
    simpa using h p hp
  · intro h p hp
    have hq : finSuccEquivProc n p ∈ α.map (finSuccEquivProc n) := List.mem_map_of_mem hp
    simpa using h (finSuccEquivProc n p) hq

/-- Exact step-count bridge between `List.count` on `Fin (n + 1)` and
`EGWZ19SignalDetectionCore.countSteps`. -/
theorem count_eq_egwz_countSteps {n : ℕ} (p : Fin (n + 1)) (α : List (Fin (n + 1))) :
    α.count p = countSteps (finSuccEquivProc n p) (α.map (finSuccEquivProc n)) := by
  unfold countSteps
  induction α with
  | nil => rfl
  | cons q α ih =>
    simp only [List.map_cons, List.count_cons, ih]
    have hinj : (finSuccEquivProc n q == finSuccEquivProc n p) = (q == p) := by
      cases h : (q == p)
      · simp only [beq_eq_false_iff_ne] at h ⊢
        exact fun heq => h ((finSuccEquivProc n).injective heq)
      · simp only [beq_iff_eq] at h ⊢
        exact congrArg (finSuccEquivProc n) h
    rw [hinj]

end ObjectSpecs

/-! ## Section 2: Nondeterministic and Deterministic Shared-Memory Algorithms -/

section AlgoSemantics

/-- A nondeterministic `n`-process shared-memory algorithm over `numObj` specified shared objects
`obj`, with inputs in `InVal`, outputs in `OutVal`, local choice alphabet `Coin`, and write-once
decisions. Once a process has decided (`decided s = some v`), further steps by it are no-ops. -/
structure NondetAlgo (n numObj : ℕ) (obj : Fin numObj → ObjSpec) (InVal OutVal : Type) where
  -- Nondeterministic local choice / coin alphabet.
  Coin : Type
  [nonemptyCoin : Nonempty Coin]
  -- Local process state type.
  State : Type
  -- Initial local state of process `p` given its input value.
  initState : Fin n → InVal → State
  -- Write-once decision value recorded in a local state (`none` if undecided).
  decided : State → Option OutVal
  -- Next shared object and operation poised by undecided process `p` in state `s`
  -- (`none` represents a local-only decision/transition step accessing no shared object).
  nextAct : Fin n → State → Option (Σ o : Fin numObj, (obj o).Op)
  -- Local transition when `nextAct p s = none`.
  stepLocal : Fin n → State → Coin → State
  -- Local transition upon receiving response `resp` from object `o`.
  stepObj : (p : Fin n) → State → (o : Fin numObj) → (obj o).Resp → Coin → State
  -- Write-once monotonicity for `stepLocal`.
  stepLocal_decided_mono : ∀ p s c v, decided s = some v → decided (stepLocal p s c) = some v
  -- Write-once monotonicity for `stepObj`.
  stepObj_decided_mono : ∀ p s o r c v, decided s = some v → decided (stepObj p s o r c) = some v

attribute [instance] NondetAlgo.nonemptyCoin

/-- Global configuration of a `NondetAlgo`: current object values and per-process local states. -/
@[ext]
structure NondetConfig {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : NondetAlgo n numObj obj InVal OutVal) where
  -- Current value of each shared object `o`.
  objVal : (o : Fin numObj) → (obj o).Dom
  -- Current local state of each process `p`.
  procState : Fin n → A.State

/-- Initial configuration of `A` on input assignment `inp : Fin n → InVal`. -/
def NondetAlgo.initConfig {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : NondetAlgo n numObj obj InVal OutVal) (inp : Fin n → InVal) : NondetConfig A where
  objVal := fun o => (obj o).init
  procState := fun p => A.initState p (inp p)

/-- A single atomic step in a nondeterministic execution: process `proc` with local choice `coin`. -/
structure NondetStep (n : ℕ) (Coin : Type) where
  -- Stepping process.
  proc : Fin n
  -- Local nondeterministic choice / coin outcome.
  coin : Coin

/-- Execute a single nondeterministic step `e = (p, c)` from configuration `C`.
If `p` has already decided, the step is a no-op leaving all objects and states unchanged. -/
def NondetAlgo.step {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : NondetAlgo n numObj obj InVal OutVal)
    (C : NondetConfig A) (e : NondetStep n A.Coin) : NondetConfig A :=
  match A.decided (C.procState e.proc) with
  | some _ => C
  | none =>
    match A.nextAct e.proc (C.procState e.proc) with
    | none =>
      { objVal := C.objVal
        procState := Function.update C.procState e.proc
          (A.stepLocal e.proc (C.procState e.proc) e.coin) }
    | some ⟨o, op⟩ =>
      let res := (obj o).spec (C.objVal o) op
      { objVal := fun o' => if h : o' = o then h ▸ res.1 else C.objVal o'
        procState := Function.update C.procState e.proc
          (A.stepObj e.proc (C.procState e.proc) o res.2 e.coin) }

/-- Execute a finite list of nondeterministic steps sequentially from `C`. -/
def NondetAlgo.exec {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : NondetAlgo n numObj obj InVal OutVal) (C : NondetConfig A) :
    List (NondetStep n A.Coin) → NondetConfig A
  | [] => C
  | e :: α => A.exec (A.step C e) α

/-- `NondetAlgo.exec` on the empty schedule is the identity. -/
@[simp]
theorem NondetAlgo.exec_nil {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : NondetAlgo n numObj obj InVal OutVal) (C : NondetConfig A) : A.exec C [] = C := rfl

/-- `NondetAlgo.exec` on a cons schedule steps once and continues. -/
@[simp]
theorem NondetAlgo.exec_cons {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : NondetAlgo n numObj obj InVal OutVal) (C : NondetConfig A)
    (e : NondetStep n A.Coin) (α : List (NondetStep n A.Coin)) :
    A.exec C (e :: α) = A.exec (A.step C e) α := rfl

/-- `NondetAlgo.exec` composes over schedule concatenation. -/
theorem NondetAlgo.exec_append {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : NondetAlgo n numObj obj InVal OutVal) (C : NondetConfig A)
    (α β : List (NondetStep n A.Coin)) :
    A.exec C (α ++ β) = A.exec (A.exec C α) β := by
  induction α generalizing C with
  | nil => rfl
  | cons e α ih => exact ih (A.step C e)

/-- A step by `e.proc` never modifies the local state of any distinct process `q`. -/
theorem NondetAlgo.step_procState_ne {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : NondetAlgo n numObj obj InVal OutVal)
    (C : NondetConfig A) (e : NondetStep n A.Coin) {q : Fin n} (hq : q ≠ e.proc) :
    (A.step C e).procState q = C.procState q := by
  unfold NondetAlgo.step
  cases A.decided (C.procState e.proc) with
  | some _ => rfl
  | none =>
    cases A.nextAct e.proc (C.procState e.proc) with
    | none => simp [Function.update_of_ne hq]
    | some act =>
      rcases act with ⟨o, op⟩
      simp [Function.update_of_ne hq]

/-- Once `A.decided (C.procState q) = some v`, every subsequent step preserves `some v`. -/
theorem NondetAlgo.step_decided_mono {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : NondetAlgo n numObj obj InVal OutVal)
    (C : NondetConfig A) (e : NondetStep n A.Coin) {q : Fin n} {v : OutVal}
    (hdec : A.decided (C.procState q) = some v) :
    A.decided ((A.step C e).procState q) = some v := by
  by_cases hq : q = e.proc
  · subst hq
    unfold NondetAlgo.step
    rw [hdec]
    exact hdec
  · rw [A.step_procState_ne C e hq]
    exact hdec

/-- Write-once decision monotonicity across any finite nondeterministic execution `α`. -/
theorem NondetAlgo.exec_decided_mono {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : NondetAlgo n numObj obj InVal OutVal)
    (C : NondetConfig A) (α : List (NondetStep n A.Coin)) {q : Fin n} {v : OutVal}
    (hdec : A.decided (C.procState q) = some v) :
    A.decided ((A.exec C α).procState q) = some v := by
  induction α generalizing C with
  | nil => exact hdec
  | cons e α ih => exact ih (A.step C e) (A.step_decided_mono C e hdec)

/-- Process-restriction predicate for nondeterministic schedules. -/
def NondetOnlyFrom {n : ℕ} {Coin : Type} (P : Fin n → Prop)
    (α : List (NondetStep n Coin)) : Prop :=
  ∀ e ∈ α, P e.proc

/-- If `q` never takes a step in `α`, then `q`'s local state is unchanged across `α`. -/
theorem NondetAlgo.exec_procState_of_not_in {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : NondetAlgo n numObj obj InVal OutVal)
    (C : NondetConfig A) (α : List (NondetStep n A.Coin))
    {q : Fin n} (hnot : ∀ e ∈ α, e.proc ≠ q) :
    (A.exec C α).procState q = C.procState q := by
  induction α generalizing C with
  | nil => rfl
  | cons e α ih =>
    have hne : q ≠ e.proc := (hnot e List.mem_cons_self).symm
    have htail : ∀ e' ∈ α, e'.proc ≠ q := fun e' he' => hnot e' (List.mem_cons_of_mem e he')
    rw [NondetAlgo.exec_cons, ih (A.step C e) htail, A.step_procState_ne C e hne]

/-- The object accessed by a single nondeterministic step `e` in configuration `C`, or `none` if
`e.proc` is already decided or performs a local-only step. -/
def NondetAlgo.accessedObj {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : NondetAlgo n numObj obj InVal OutVal)
    (C : NondetConfig A) (e : NondetStep n A.Coin) : Option (Fin numObj) :=
  match A.decided (C.procState e.proc) with
  | some _ => none
  | none => (A.nextAct e.proc (C.procState e.proc)).map Sigma.fst

/-- A step `e` leaves every object other than `accessedObj C e` unchanged. -/
theorem NondetAlgo.step_objVal_ne {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : NondetAlgo n numObj obj InVal OutVal)
    (C : NondetConfig A) (e : NondetStep n A.Coin) {o' : Fin numObj}
    (hne : A.accessedObj C e ≠ some o') :
    (A.step C e).objVal o' = C.objVal o' := by
  unfold NondetAlgo.step NondetAlgo.accessedObj at *
  cases hdec : A.decided (C.procState e.proc) with
  | some _ => rfl
  | none =>
    rw [hdec] at hne
    cases hact : A.nextAct e.proc (C.procState e.proc) with
    | none => rfl
    | some act =>
      rcases act with ⟨o, op⟩
      rw [hact] at hne
      have hne' : o' ≠ o := fun h => hne (by simp [h])
      simp [hne']

/-- Replay / indistinguishability lemma for `NondetAlgo`: if `C₁` and `C₂` agree on all local states
of processes in `P` and on all objects in `O`, and every step of `α` is by a process in `P` and
accesses only objects in `O` (when run from `C₁`), then running `α` from `C₁` and `C₂` preserves
agreement on `P` and `O`. -/
theorem NondetAlgo.exec_indist_replay {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : NondetAlgo n numObj obj InVal OutVal)
    {P : Fin n → Prop} {O : Fin numObj → Prop}
    (C₁ C₂ : NondetConfig A) (α : List (NondetStep n A.Coin))
    (hP : ∀ p, P p → C₁.procState p = C₂.procState p)
    (hO : ∀ o, O o → C₁.objVal o = C₂.objVal o)
    (hαP : NondetOnlyFrom P α)
    (hαO : ∀ (k : ℕ) (hk : k < α.length) (o : Fin numObj),
      A.accessedObj (A.exec C₁ (α.take k)) (α[k]'hk) = some o → O o) :
    (∀ p, P p → (A.exec C₁ α).procState p = (A.exec C₂ α).procState p) ∧
    (∀ o, O o → (A.exec C₁ α).objVal o = (A.exec C₂ α).objVal o) := by
  induction α generalizing C₁ C₂ with
  | nil => exact ⟨hP, hO⟩
  | cons e α ih =>
    have heP : P e.proc := hαP e List.mem_cons_self
    have hαP' : NondetOnlyFrom P α := fun e' he' => hαP e' (List.mem_cons_of_mem e he')
    have hsEq : C₁.procState e.proc = C₂.procState e.proc := hP e.proc heP
    have hstepP : ∀ p, P p → (A.step C₁ e).procState p = (A.step C₂ e).procState p := by
      intro p hp
      by_cases hpe : p = e.proc
      · subst hpe
        unfold NondetAlgo.step
        rw [hsEq]
        cases hdec : A.decided (C₂.procState e.proc) with
        | some _ => exact hsEq
        | none =>
          cases hact : A.nextAct e.proc (C₂.procState e.proc) with
          | none => simp
          | some act =>
            rcases act with ⟨o, op⟩
            have ho : O o := by
              apply hαO 0 (Nat.zero_lt_succ _) o
              simp [NondetAlgo.accessedObj, hsEq, hdec, hact]
            simp [hO o ho]
      · rw [A.step_procState_ne C₁ e hpe, A.step_procState_ne C₂ e hpe]
        exact hP p hp
    have hstepO : ∀ o, O o → (A.step C₁ e).objVal o = (A.step C₂ e).objVal o := by
      intro o ho
      unfold NondetAlgo.step
      rw [hsEq]
      cases hdec : A.decided (C₂.procState e.proc) with
      | some _ => exact hO o ho
      | none =>
        cases hact : A.nextAct e.proc (C₂.procState e.proc) with
        | none => exact hO o ho
        | some act =>
          rcases act with ⟨o₀, op⟩
          have ho₀ : O o₀ := by
            apply hαO 0 (Nat.zero_lt_succ _) o₀
            simp [NondetAlgo.accessedObj, hsEq, hdec, hact]
          by_cases heq : o = o₀
          · subst heq
            simp [hO o ho₀]
          · simp [heq, hO o ho]
    have hαO' : ∀ (k : ℕ) (hk : k < α.length) (o : Fin numObj),
        A.accessedObj (A.exec (A.step C₁ e) (α.take k)) (α[k]'hk) = some o → O o :=
      fun k hk o ho => hαO (k + 1) (Nat.succ_lt_succ hk) o ho
    exact ih (A.step C₁ e) (A.step C₂ e) hstepP hstepO hαP' hαO'

/-- The finite set of values decided by all processes in a given `NondetConfig`. -/
def NondetAlgo.decidedSet {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    [DecidableEq OutVal] (A : NondetAlgo n numObj obj InVal OutVal)
    (C : NondetConfig A) : Finset OutVal :=
  (Finset.univ : Finset (Fin n)).biUnion (fun p =>
    match A.decided (C.procState p) with
    | none => ∅
    | some v => {v})

/-- Membership characterization for `NondetAlgo.decidedSet`. -/
theorem NondetAlgo.mem_decidedSet_iff {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} [DecidableEq OutVal] (A : NondetAlgo n numObj obj InVal OutVal)
    (C : NondetConfig A) (v : OutVal) :
    v ∈ A.decidedSet C ↔ ∃ p : Fin n, A.decided (C.procState p) = some v := by
  unfold NondetAlgo.decidedSet
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : A.decided (C.procState p) with
    | none => simp [h] at hp
    | some w =>
      simp only [h, Finset.mem_singleton] at hp
      exact ⟨p, by rw [h, hp]⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, by simp [hp]⟩

/-- `k`-Agreement for a `NondetAlgo`: in every reachable configuration, at most `k` distinct output
values have been decided across all processes. -/
def NondetAlgo.KAgreement {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    [DecidableEq OutVal] (A : NondetAlgo n numObj obj InVal OutVal) (k : ℕ) : Prop :=
  ∀ (inp : Fin n → InVal) (α : List (NondetStep n A.Coin)),
    (A.decidedSet (A.exec (A.initConfig inp) α)).card ≤ k

/-- Validity for a `NondetAlgo`: every value decided in any reachable configuration was the input
value of some process. -/
def NondetAlgo.Validity {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    (A : NondetAlgo n numObj obj Val Val) : Prop :=
  ∀ (inp : Fin n → Val) (α : List (NondetStep n A.Coin)) (p : Fin n) (v : Val),
    A.decided ((A.exec (A.initConfig inp) α).procState p) = some v →
    ∃ q : Fin n, inp q = v

/-- Nondeterministic solo-termination: from every reachable configuration `C` and for every process
`p`, there exists a finite `p`-only execution from `C` in which `p` decides. -/
def NondetAlgo.NondetSoloTerm {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : NondetAlgo n numObj obj InVal OutVal) : Prop :=
  ∀ (inp : Fin n → InVal) (α : List (NondetStep n A.Coin)) (p : Fin n),
    ∃ σ : List (NondetStep n A.Coin),
      NondetOnlyFrom (fun q => q = p) σ ∧
      (A.decided ((A.exec (A.exec (A.initConfig inp) α) σ).procState p)).isSome

/-- Full correctness specification of a nondeterministic solo-terminating `k`-set agreement
algorithm. -/
structure NondetAlgo.SolvesKSetAgreement {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    [DecidableEq Val] (A : NondetAlgo n numObj obj Val Val) (k : ℕ) : Prop where
  -- At most `k` distinct values are decided in any reachable configuration.
  agreement : A.KAgreement k
  -- Every decided value is the input of some process.
  validity : A.Validity
  -- Every process has a solo-terminating execution from every reachable configuration.
  soloTerm : A.NondetSoloTerm

/-- A deterministic `n`-process shared-memory algorithm over `numObj` specified objects `obj`.
Schedules are plain process lists `List (Fin n)`. -/
structure DetAlgo (n numObj : ℕ) (obj : Fin numObj → ObjSpec) (InVal OutVal : Type) where
  -- Local process state type.
  State : Type
  -- Initial local state of process `p` given its input.
  initState : Fin n → InVal → State
  -- Write-once decision register derived from local state (`none` if undecided).
  decided : State → Option OutVal
  -- Next shared object and operation poised by undecided process `p` in state `s`.
  nextAct : Fin n → State → Option (Σ o : Fin numObj, (obj o).Op)
  -- Local transition when `nextAct p s = none`.
  stepLocal : Fin n → State → State
  -- Local transition upon receiving response `resp` from object `o`.
  stepObj : (p : Fin n) → State → (o : Fin numObj) → (obj o).Resp → State
  -- Write-once monotonicity for `stepLocal`.
  stepLocal_decided_mono : ∀ p s v, decided s = some v → decided (stepLocal p s) = some v
  -- Write-once monotonicity for `stepObj`.
  stepObj_decided_mono : ∀ p s o r v, decided s = some v → decided (stepObj p s o r) = some v

/-- Global configuration of a deterministic algorithm `A`. -/
@[ext]
structure DetConfig {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) where
  -- Current value of each shared object `o`.
  objVal : (o : Fin numObj) → (obj o).Dom
  -- Current local state of each process `p`.
  procState : Fin n → A.State

/-- Initial configuration of `A` on input assignment `inp`. -/
def DetAlgo.initConfig {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (inp : Fin n → InVal) : DetConfig A where
  objVal := fun o => (obj o).init
  procState := fun p => A.initState p (inp p)

/-- Execute a single deterministic step by process `p` from configuration `C`.
If `p` has already decided, the step is a no-op. -/
def DetAlgo.step {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) (p : Fin n) : DetConfig A :=
  match A.decided (C.procState p) with
  | some _ => C
  | none =>
    match A.nextAct p (C.procState p) with
    | none =>
      { objVal := C.objVal
        procState := Function.update C.procState p (A.stepLocal p (C.procState p)) }
    | some ⟨o, op⟩ =>
      let res := (obj o).spec (C.objVal o) op
      { objVal := fun o' => if h : o' = o then h ▸ res.1 else C.objVal o'
        procState := Function.update C.procState p (A.stepObj p (C.procState p) o res.2) }

/-- Execute a finite deterministic schedule `α : List (Fin n)` from configuration `C`. -/
def DetAlgo.exec {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) : List (Fin n) → DetConfig A
  | [] => C
  | p :: α => A.exec (A.step C p) α

/-- `DetAlgo.exec` on the empty schedule is the identity. -/
@[simp]
theorem DetAlgo.exec_nil {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) : A.exec C [] = C := rfl

/-- `DetAlgo.exec` on a cons schedule steps once and continues. -/
@[simp]
theorem DetAlgo.exec_cons {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) (p : Fin n) (α : List (Fin n)) :
    A.exec C (p :: α) = A.exec (A.step C p) α := rfl

/-- `DetAlgo.exec` composes over schedule concatenation. -/
theorem DetAlgo.exec_append {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) (α β : List (Fin n)) :
    A.exec C (α ++ β) = A.exec (A.exec C α) β := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (A.step C p)

/-- A deterministic step by `p` leaves the local state of every distinct process `q ≠ p` intact. -/
theorem DetAlgo.step_procState_ne {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (C : DetConfig A) (p : Fin n) {q : Fin n} (hq : q ≠ p) :
    (A.step C p).procState q = C.procState q := by
  unfold DetAlgo.step
  cases A.decided (C.procState p) with
  | some _ => rfl
  | none =>
    cases A.nextAct p (C.procState p) with
    | none => simp [Function.update_of_ne hq]
    | some act =>
      rcases act with ⟨o, op⟩
      simp [Function.update_of_ne hq]

/-- Once `A.decided (C.procState q) = some v`, every subsequent deterministic step preserves it. -/
theorem DetAlgo.step_decided_mono {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (C : DetConfig A) (p : Fin n) {q : Fin n} {v : OutVal}
    (hdec : A.decided (C.procState q) = some v) :
    A.decided ((A.step C p).procState q) = some v := by
  by_cases hq : q = p
  · subst hq
    unfold DetAlgo.step
    rw [hdec]
    exact hdec
  · rw [A.step_procState_ne C p hq]
    exact hdec

/-- Write-once decision monotonicity across any finite deterministic execution. -/
theorem DetAlgo.exec_decided_mono {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (C : DetConfig A) (α : List (Fin n)) {q : Fin n} {v : OutVal}
    (hdec : A.decided (C.procState q) = some v) :
    A.decided ((A.exec C α).procState q) = some v := by
  induction α generalizing C with
  | nil => exact hdec
  | cons p α ih => exact ih (A.step C p) (A.step_decided_mono C p hdec)

/-- If process `q` does not occur in schedule `α`, its local state is unchanged across `α`. -/
theorem DetAlgo.exec_procState_of_not_mem {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (C : DetConfig A) (α : List (Fin n)) {q : Fin n} (hnot : q ∉ α) :
    (A.exec C α).procState q = C.procState q := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih =>
    have hne : q ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
    have htail : q ∉ α := fun h => hnot (List.mem_cons_of_mem p h)
    rw [DetAlgo.exec_cons, ih (A.step C p) htail, A.step_procState_ne C p hne]

/-- If `C₁` and `C₂` agree on all object values and on all local states of processes in `P`, then
any `P`-only deterministic execution `α` preserves agreement on all object values and on `P`. -/
theorem DetAlgo.exec_indist_all_obj {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    {P : Fin n → Prop} (C₁ C₂ : DetConfig A) (α : List (Fin n))
    (hP : ∀ p, P p → C₁.procState p = C₂.procState p)
    (hO : C₁.objVal = C₂.objVal)
    (hα : ProcOnly P α) :
    (∀ p, P p → (A.exec C₁ α).procState p = (A.exec C₂ α).procState p) ∧
    (A.exec C₁ α).objVal = (A.exec C₂ α).objVal := by
  induction α generalizing C₁ C₂ with
  | nil => exact ⟨hP, hO⟩
  | cons p α ih =>
    rcases (procOnly_cons P p α).1 hα with ⟨hp, hα'⟩
    have hsEq : C₁.procState p = C₂.procState p := hP p hp
    have hstepP : ∀ q, P q → (A.step C₁ p).procState q = (A.step C₂ p).procState q := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp
        unfold DetAlgo.step
        rw [hsEq, hO]
        cases A.decided (C₂.procState q) with
        | some _ => exact hsEq
        | none =>
          cases A.nextAct q (C₂.procState q) with
          | none => simp
          | some act => rcases act with ⟨o, op⟩; simp
      · rw [A.step_procState_ne C₁ p hqp, A.step_procState_ne C₂ p hqp]
        exact hP q hq
    have hstepO : (A.step C₁ p).objVal = (A.step C₂ p).objVal := by
      unfold DetAlgo.step
      rw [hsEq, hO]
      cases A.decided (C₂.procState p) with
      | some _ => exact hO
      | none =>
        cases A.nextAct p (C₂.procState p) with
        | none => rfl
        | some act => rcases act with ⟨o, op⟩; rfl
    exact ih (A.step C₁ p) (A.step C₂ p) hstepP hstepO hα'

/-- Per-process observable active step event in a deterministic execution. -/
abbrev DetStepEvent {numObj : ℕ} (obj : Fin numObj → ObjSpec) : Type :=
  Option (Σ o : Fin numObj, (obj o).Op × (obj o).Resp)

/-- Active step event observed by process `p` in configuration `C`, or `none` if `p` has already
decided. -/
def DetAlgo.stepEvent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) (p : Fin n) :
    Option (DetStepEvent obj) :=
  match A.decided (C.procState p) with
  | some _ => none
  | none =>
    match A.nextAct p (C.procState p) with
    | none => some none
    | some ⟨o, op⟩ => some (some ⟨o, op, ((obj o).spec (C.objVal o) op).2⟩)

/-- Sequence of active step events observed by process `p` during schedule `α` from `C`. -/
def DetAlgo.traceOfProc {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (p : Fin n) :
    DetConfig A → List (Fin n) → List (DetStepEvent obj)
  | _, [] => []
  | C, q :: α =>
    let rest := A.traceOfProc p (A.step C q) α
    if q = p then
      match A.stepEvent C p with
      | none => rest
      | some ev => ev :: rest
    else
      rest

/-- `traceOfProc` composes as list concatenation over schedule append. -/
theorem DetAlgo.traceOfProc_append {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (p : Fin n) (C : DetConfig A) (α β : List (Fin n)) :
    A.traceOfProc p C (α ++ β) = A.traceOfProc p C α ++ A.traceOfProc p (A.exec C α) β := by
  induction α generalizing C with
  | nil => rfl
  | cons q α ih =>
    simp only [List.cons_append, DetAlgo.traceOfProc, DetAlgo.exec_cons]
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
      cases A.stepEvent C q <;> simp [ih (A.step C q)]
    · simp only [hqp, ↓reduceIte]
      exact ih (A.step C q)

/-- If `p ∉ α`, then `traceOfProc p C α = []`. -/
theorem DetAlgo.traceOfProc_of_not_mem {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (p : Fin n) (C : DetConfig A) (α : List (Fin n)) (hnot : p ∉ α) :
    A.traceOfProc p C α = [] := by
  induction α generalizing C with
  | nil => rfl
  | cons q α ih =>
    have hne : q ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
    have htail : p ∉ α := fun h => hnot (List.mem_cons_of_mem q h)
    simp [DetAlgo.traceOfProc, hne, ih (A.step C q) htail]

/-- Single-event state replay step (cast-free). -/
def DetAlgo.replayEvent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (p : Fin n) (s : A.State) :
    DetStepEvent obj → A.State
  | none => A.stepLocal p s
  | some ⟨o, _, resp⟩ => A.stepObj p s o resp

/-- Replay process `p`'s local state solely from its initial state and `traceOfProc` event list. -/
def DetAlgo.replayProcState {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (p : Fin n) :
    A.State → List (DetStepEvent obj) → A.State
  | s, [] => s
  | s, ev :: evs => A.replayProcState p (A.replayEvent p s ev) evs

/-- Helper: replaying one `stepEvent` recovers `(A.step C p).procState p`. -/
private theorem DetAlgo.replayProcState_step {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (p : Fin n) (C : DetConfig A) (evs : List (DetStepEvent obj)) :
    (match A.stepEvent C p with
      | none => A.replayProcState p (C.procState p) evs
      | some ev => A.replayProcState p (C.procState p) (ev :: evs)) =
    A.replayProcState p ((A.step C p).procState p) evs := by
  unfold DetAlgo.stepEvent DetAlgo.step
  cases A.decided (C.procState p) with
  | some _ => rfl
  | none =>
    cases A.nextAct p (C.procState p) with
    | none => simp [DetAlgo.replayProcState, DetAlgo.replayEvent]
    | some act =>
      rcases act with ⟨o, op⟩
      simp [DetAlgo.replayProcState, DetAlgo.replayEvent]

/-- Fundamental `traceOfProc` faithfulness theorem: `p`'s final local state in `A.exec C α`
is completely determined by `C.procState p` and `A.traceOfProc p C α`. -/
theorem DetAlgo.exec_procState_eq_replay {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (p : Fin n) (C : DetConfig A) (α : List (Fin n)) :
    (A.exec C α).procState p = A.replayProcState p (C.procState p) (A.traceOfProc p C α) := by
  induction α generalizing C with
  | nil => rfl
  | cons q α ih =>
    simp only [DetAlgo.exec_cons, DetAlgo.traceOfProc]
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
      rw [ih (A.step C q)]
      have hr := A.replayProcState_step q C (A.traceOfProc q (A.step C q) α)
      cases hev : A.stepEvent C q with
      | none => rw [hev] at hr; exact hr.symm
      | some ev => rw [hev] at hr; exact hr.symm
    · simp only [hqp, ↓reduceIte]
      rw [ih (A.step C q), A.step_procState_ne C q (Ne.symm hqp)]

/-- Execution indistinguishability to process `p`: equal starting states and equal `traceOfProc`
imply equal ending states. -/
theorem DetAlgo.exec_procState_eq_of_trace_eq {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    {p : Fin n} {C₁ C₂ : DetConfig A} {α₁ α₂ : List (Fin n)}
    (hinit : C₁.procState p = C₂.procState p)
    (htr : A.traceOfProc p C₁ α₁ = A.traceOfProc p C₂ α₂) :
    (A.exec C₁ α₁).procState p = (A.exec C₂ α₂).procState p := by
  rw [A.exec_procState_eq_replay p C₁ α₁, A.exec_procState_eq_replay p C₂ α₂, hinit, htr]

/-- Reachability of a configuration in a deterministic algorithm `A`. -/
def DetAlgo.Reachable {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) : Prop :=
  ∃ (inp : Fin n → InVal) (α : List (Fin n)), A.exec (A.initConfig inp) α = C

/-- Every initial configuration is reachable. -/
theorem DetAlgo.reachable_init {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (inp : Fin n → InVal) :
    A.Reachable (A.initConfig inp) :=
  ⟨inp, [], rfl⟩

/-- Executing any schedule `β` from a reachable configuration yields a reachable configuration. -/
theorem DetAlgo.reachable_exec {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) {C : DetConfig A} (hC : A.Reachable C)
    (β : List (Fin n)) : A.Reachable (A.exec C β) := by
  rcases hC with ⟨inp, α, rfl⟩
  exact ⟨inp, α ++ β, A.exec_append _ α β⟩

/-- The finite set of values decided by all processes in a given `DetConfig`. -/
def DetAlgo.decidedSet {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    [DecidableEq OutVal] (A : DetAlgo n numObj obj InVal OutVal)
    (C : DetConfig A) : Finset OutVal :=
  (Finset.univ : Finset (Fin n)).biUnion (fun p =>
    match A.decided (C.procState p) with
    | none => ∅
    | some v => {v})

/-- Membership characterization for `DetAlgo.decidedSet`. -/
theorem DetAlgo.mem_decidedSet_iff {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} [DecidableEq OutVal] (A : DetAlgo n numObj obj InVal OutVal)
    (C : DetConfig A) (v : OutVal) :
    v ∈ A.decidedSet C ↔ ∃ p : Fin n, A.decided (C.procState p) = some v := by
  unfold DetAlgo.decidedSet
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : A.decided (C.procState p) with
    | none => simp [h] at hp
    | some w =>
      simp only [h, Finset.mem_singleton] at hp
      exact ⟨p, by rw [h, hp]⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, by simp [hp]⟩

/-- `k`-Agreement for a deterministic algorithm `A`. -/
def DetAlgo.KAgreement {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    [DecidableEq OutVal] (A : DetAlgo n numObj obj InVal OutVal) (k : ℕ) : Prop :=
  ∀ (inp : Fin n → InVal) (α : List (Fin n)),
    (A.decidedSet (A.exec (A.initConfig inp) α)).card ≤ k

/-- Binary agreement (`1`-agreement) for a deterministic binary consensus algorithm. -/
def DetAlgo.BinaryAgreement {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) : Prop :=
  ∀ (C : DetConfig A), A.Reachable C →
    ∀ (p q : Fin n) (u v : Bool),
      A.decided (C.procState p) = some u →
      A.decided (C.procState q) = some v → u = v

/-- `KAgreement 1` implies `BinaryAgreement` for any binary `DetAlgo`. -/
theorem DetAlgo.binaryAgreement_of_kAgreement_one {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo n numObj obj Bool Bool} (h1 : A.KAgreement 1) : A.BinaryAgreement := by
  intro C hC p q u v hp hq
  rcases hC with ⟨inp, α, rfl⟩
  have hcard := h1 inp α
  by_contra hne
  have hsub : ({u, v} : Finset Bool) ⊆ A.decidedSet (A.exec (A.initConfig inp) α) := by
    intro x hx
    rw [A.mem_decidedSet_iff]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨p, hp⟩
    · rcases Finset.mem_singleton.1 hx with rfl
      exact ⟨q, hq⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h2
  omega

/-- Validity for a deterministic algorithm `A`. -/
def DetAlgo.Validity {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    (A : DetAlgo n numObj obj Val Val) : Prop :=
  ∀ (inp : Fin n → Val) (α : List (Fin n)) (p : Fin n) (v : Val),
    A.decided ((A.exec (A.initConfig inp) α).procState p) = some v →
    ∃ q : Fin n, inp q = v

/-- Obstruction-freedom for a deterministic algorithm `A`. -/
def DetAlgo.ObstructionFree {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) : Prop :=
  ∀ (C : DetConfig A), A.Reachable C → ∀ p : Fin n,
    ∃ t : ℕ, (A.decided ((A.exec C (List.replicate t p)).procState p)).isSome

/-- Full correctness of an obstruction-free `k`-set agreement deterministic algorithm. -/
structure DetAlgo.SolvesOFKSetAgreement {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    [DecidableEq Val] (A : DetAlgo n numObj obj Val Val) (k : ℕ) : Prop where
  -- At most `k` distinct values are decided.
  agreement : A.KAgreement k
  -- Every decided value is some process's input.
  validity : A.Validity
  -- Every process decides in a finite solo execution from any reachable configuration.
  obstructionFree : A.ObstructionFree

/-- Full correctness of an obstruction-free binary consensus algorithm. -/
structure DetAlgo.SolvesOFBinaryConsensus {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) : Prop where
  -- All deciding processes agree on the same Boolean value.
  agreement : A.BinaryAgreement
  -- Every decided value is some process's input.
  validity : A.Validity
  -- Every process decides in a finite solo execution from any reachable configuration.
  obstructionFree : A.ObstructionFree

/-- Embed any deterministic algorithm `A` into a `NondetAlgo` with `Coin = Unit`. -/
def DetAlgo.toNondet {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) : NondetAlgo n numObj obj InVal OutVal where
  Coin := Unit
  nonemptyCoin := ⟨()⟩
  State := A.State
  initState := A.initState
  decided := A.decided
  nextAct := A.nextAct
  stepLocal := fun p s _ => A.stepLocal p s
  stepObj := fun p s o r _ => A.stepObj p s o r
  stepLocal_decided_mono := fun p s _ v h => A.stepLocal_decided_mono p s v h
  stepObj_decided_mono := fun p s o r _ v h => A.stepObj_decided_mono p s o r v h

/-- Convert a deterministic configuration to the corresponding `toNondet` configuration. -/
def DetConfig.toNondet {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    {A : DetAlgo n numObj obj InVal OutVal} (C : DetConfig A) : NondetConfig A.toNondet :=
  ⟨C.objVal, C.procState⟩

/-- Exact multi-step correspondence between `DetAlgo.exec` and `A.toNondet.exec`. -/
theorem DetAlgo.toNondet_exec {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A)
    (α : List (NondetStep n A.toNondet.Coin)) :
    A.toNondet.exec C.toNondet α = (A.exec C (α.map NondetStep.proc)).toNondet := by
  induction α generalizing C with
  | nil => rfl
  | cons e α ih =>
    have hstep : A.toNondet.step C.toNondet e = (A.step C e.proc).toNondet := by
      unfold NondetAlgo.step DetAlgo.step DetAlgo.toNondet DetConfig.toNondet
      dsimp only
      cases A.decided (C.procState e.proc) with
      | some _ => rfl
      | none =>
        cases A.nextAct e.proc (C.procState e.proc) with
        | none => rfl
        | some act => rcases act with ⟨o, op⟩; rfl
    change A.toNondet.exec (A.toNondet.step C.toNondet e) α = _
    rw [hstep, ih (A.step C e.proc)]
    rfl

/-- Every obstruction-free `k`-set agreement deterministic algorithm is a nondeterministic
solo-terminating `k`-set agreement algorithm over the exact same objects. -/
theorem DetAlgo.solvesOFKSetAgreement_toNondet {n numObj k : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} [DecidableEq Val] {A : DetAlgo n numObj obj Val Val}
    (h : A.SolvesOFKSetAgreement k) : A.toNondet.SolvesKSetAgreement k where
  agreement := fun inp α => by
    have heq := A.toNondet_exec (A.initConfig inp) α
    have hinit : (A.initConfig inp).toNondet = A.toNondet.initConfig inp := rfl
    rw [hinit] at heq
    have hset : A.toNondet.decidedSet (A.toNondet.exec (A.toNondet.initConfig inp) α) =
        A.decidedSet (A.exec (A.initConfig inp) (α.map NondetStep.proc)) := by
      ext v
      rw [A.toNondet.mem_decidedSet_iff, A.mem_decidedSet_iff, heq]
      rfl
    rw [hset]
    exact h.agreement inp (α.map NondetStep.proc)
  validity := fun inp α p v hdec => by
    have heq := A.toNondet_exec (A.initConfig inp) α
    have hinit : (A.initConfig inp).toNondet = A.toNondet.initConfig inp := rfl
    rw [hinit] at heq
    rw [heq] at hdec
    exact h.validity inp (α.map NondetStep.proc) p v hdec
  soloTerm := fun inp α p => by
    have heq := A.toNondet_exec (A.initConfig inp) α
    have hinit : (A.initConfig inp).toNondet = A.toNondet.initConfig inp := rfl
    rw [hinit] at heq
    have hreach : A.Reachable (A.exec (A.initConfig inp) (α.map NondetStep.proc)) :=
      ⟨inp, α.map NondetStep.proc, rfl⟩
    obtain ⟨t, ht⟩ := h.obstructionFree _ hreach p
    refine ⟨List.replicate t (⟨p, ()⟩ : NondetStep n A.toNondet.Coin), ?_, ?_⟩
    · intro e he
      have hmem := List.eq_of_mem_replicate he
      simp [hmem]
    · have heq2 := A.toNondet_exec (A.exec (A.initConfig inp) (α.map NondetStep.proc))
        (List.replicate t (⟨p, ()⟩ : NondetStep n A.toNondet.Coin))
      have hrep : (List.replicate t (⟨p, ()⟩ : NondetStep n A.toNondet.Coin)).map NondetStep.proc =
          List.replicate t p := List.map_replicate
      change (A.decided ((A.toNondet.exec (A.toNondet.exec (A.toNondet.initConfig inp) α)
        (List.replicate t (⟨p, ()⟩ : NondetStep n A.toNondet.Coin))).procState p)).isSome = true
      rw [heq, heq2, hrep]
      exact ht

/-- Extract the `AspnesHT18.SharedStep` execution trace of a deterministic algorithm `A`. -/
def DetAlgo.execSharedSteps {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal)
    (kindOf : (o : Fin numObj) → (obj o).Op → OpKind) :
    DetConfig A → List (Fin n) → List (SharedStep (Fin n) (Fin numObj))
  | _, [] => []
  | C, p :: α =>
    let rest := A.execSharedSteps kindOf (A.step C p) α
    match A.decided (C.procState p) with
    | some _ => rest
    | none =>
      match A.nextAct p (C.procState p) with
      | none => rest
      | some ⟨o, op⟩ => ⟨p, o, kindOf o op⟩ :: rest

/-- Bridge to `AspnesHT18AbortableLockCore.allocateOnUseSpace`: every execution of `A` accesses
at most `numObj` distinct shared objects. -/
theorem DetAlgo.allocateOnUseSpace_exec_le {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (kindOf : (o : Fin numObj) → (obj o).Op → OpKind)
    (C : DetConfig A) (α : List (Fin n)) :
    allocateOnUseSpace (A.execSharedSteps kindOf C α) ≤ numObj := by
  have h := allocateOnUseSpace_le_fintype_card (A.execSharedSteps kindOf C α)
  simpa [Fintype.card_fin] using h

end AlgoSemantics

/-! ## Section 3: Inline Historyless-Object Simulations (`0`-BB) -/

section HistorylessSimulations

/-- Inline `0`-BB simulation (following Fich–Herlihy–Shavit 1998 and Ellen–Fatourou–Ruppert 2007):
any deterministic algorithm using `numObj` historyless objects `hObj` over domain `Dom` is
simulated step-for-step by a deterministic algorithm using `numObj` readable swap objects over
the exact same domain `Dom`. -/
def simulateDetHistorylessByReadableSwap {n numObj : ℕ} {Dom InVal OutVal : Type}
    (hObj : Fin numObj → HistorylessSpec Dom)
    (A : DetAlgo n numObj (fun o => (hObj o).toObjSpec) InVal OutVal) :
    DetAlgo n numObj (fun o => readableSwapObjSpec Dom (hObj o).init) InVal OutVal where
  State := A.State
  initState := A.initState
  decided := A.decided
  nextAct := fun p s =>
    match A.nextAct p s with
    | none => none
    | some ⟨o, op⟩ =>
      some ⟨o, match (hObj o).opEffect op with | none => .read | some w => .swap w⟩
  stepLocal := A.stepLocal
  stepObj := fun p s o oldVal =>
    match A.nextAct p s with
    | some ⟨o', op⟩ =>
      if h : o' = o then
        A.stepObj p s o ((hObj o).spec oldVal (h ▸ op)).2
      else s
    | none => s
  stepLocal_decided_mono := A.stepLocal_decided_mono
  stepObj_decided_mono := fun p s o oldVal v hdec => by
    cases hact : A.nextAct p s with
    | none => exact hdec
    | some act =>
      rcases act with ⟨o', op⟩
      dsimp only
      by_cases h : o' = o
      · simp only [h, ↓reduceDIte]
        exact A.stepObj_decided_mono p s o _ v hdec
      · simp [h, hdec]

/-- Configuration map for `simulateDetHistorylessByReadableSwap` (identity on values and states). -/
private def detConfigToSim {n numObj : ℕ} {Dom InVal OutVal : Type}
    (hObj : Fin numObj → HistorylessSpec Dom)
    (A : DetAlgo n numObj (fun o => (hObj o).toObjSpec) InVal OutVal)
    (C : DetConfig A) : DetConfig (simulateDetHistorylessByReadableSwap hObj A) :=
  ⟨C.objVal, C.procState⟩

/-- Exact one-step simulation commutativity for `simulateDetHistorylessByReadableSwap`. -/
private theorem simulateDetHistoryless_step {n numObj : ℕ} {Dom InVal OutVal : Type}
    (hObj : Fin numObj → HistorylessSpec Dom)
    (A : DetAlgo n numObj (fun o => (hObj o).toObjSpec) InVal OutVal)
    (C : DetConfig A) (p : Fin n) :
    (simulateDetHistorylessByReadableSwap hObj A).step (detConfigToSim hObj A C) p =
    detConfigToSim hObj A (A.step C p) := by
  unfold simulateDetHistorylessByReadableSwap detConfigToSim DetAlgo.step
  dsimp only
  cases A.decided (C.procState p) with
  | some _ => rfl
  | none =>
    cases hact : A.nextAct p (C.procState p) with
    | none => rfl
    | some act =>
      rcases act with ⟨o, op⟩
      ext o'
      · simp only [readableSwapObjSpec, HistorylessSpec.toObjSpec]
        by_cases heq : o' = o
        · subst heq
          have heff := (hObj o').opEffect_spec op (C.objVal o')
          cases hE : (hObj o').opEffect op <;> simp [hE] at heff ⊢ <;> exact heff.symm
        · cases hE : (hObj o).opEffect op <;> simp [heq]
      · cases hE : (hObj o).opEffect op <;>
          simp [hE, readableSwapObjSpec, HistorylessSpec.toObjSpec]

/-- Exact multi-step simulation commutativity for `simulateDetHistorylessByReadableSwap`. -/
theorem simulateDetHistoryless_exec {n numObj : ℕ} {Dom InVal OutVal : Type}
    (hObj : Fin numObj → HistorylessSpec Dom)
    (A : DetAlgo n numObj (fun o => (hObj o).toObjSpec) InVal OutVal)
    (C : DetConfig A) (α : List (Fin n)) :
    (simulateDetHistorylessByReadableSwap hObj A).exec (detConfigToSim hObj A C) α =
    detConfigToSim hObj A (A.exec C α) := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih =>
    rw [DetAlgo.exec_cons, simulateDetHistoryless_step, ih (A.step C p)]
    rfl

/-- `simulateDetHistorylessByReadableSwap` preserves `SolvesOFBinaryConsensus` verbatim (`0`-BB). -/
theorem simulateDetHistoryless_preserves_OFBinaryConsensus {n numObj : ℕ} {Dom : Type}
    (hObj : Fin numObj → HistorylessSpec Dom)
    (A : DetAlgo n numObj (fun o => (hObj o).toObjSpec) Bool Bool)
    (hsol : A.SolvesOFBinaryConsensus) :
    (simulateDetHistorylessByReadableSwap hObj A).SolvesOFBinaryConsensus where
  agreement := fun C hC p q u v hp hq => by
    rcases hC with ⟨inp, α, rfl⟩
    have hinit : (simulateDetHistorylessByReadableSwap hObj A).initConfig inp =
        detConfigToSim hObj A (A.initConfig inp) := rfl
    rw [hinit, simulateDetHistoryless_exec] at hp hq
    exact hsol.agreement (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ p q u v hp hq
  validity := fun inp α p v hdec => by
    have hinit : (simulateDetHistorylessByReadableSwap hObj A).initConfig inp =
        detConfigToSim hObj A (A.initConfig inp) := rfl
    rw [hinit, simulateDetHistoryless_exec] at hdec
    exact hsol.validity inp α p v hdec
  obstructionFree := fun C hC p => by
    rcases hC with ⟨inp, α, rfl⟩
    obtain ⟨t, ht⟩ := hsol.obstructionFree (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ p
    refine ⟨t, ?_⟩
    have hinit : (simulateDetHistorylessByReadableSwap hObj A).initConfig inp =
        detConfigToSim hObj A (A.initConfig inp) := rfl
    rw [hinit, simulateDetHistoryless_exec, simulateDetHistoryless_exec]
    exact ht

/-- Extract the overwrite value from a nontrivial-only historyless operation. -/
private def nontrivialTarget {Dom : Type} (H : HistorylessSpec Dom)
    (hnt : H.NontrivialOnly) (op : H.Op) : Dom :=
  match h : H.opEffect op with
  | some w => w
  | none => False.elim (by have := hnt op; simp [h] at this)

/-- `nontrivialTarget` equals `(H.spec old op).1` for every prior value `old`. -/
private theorem nontrivialTarget_spec {Dom : Type} (H : HistorylessSpec Dom)
    (hnt : H.NontrivialOnly) (op : H.Op) (old : Dom) :
    (H.spec old op).1 = nontrivialTarget H hnt op := by
  have heff := H.opEffect_spec op old
  unfold nontrivialTarget
  split
  · rename_i w hw
    rw [hw] at heff
    exact heff
  · rename_i hw
    have := hnt op
    simp [hw] at this

/-- Inline `0`-BB simulation of any `NondetAlgo` using nontrivial-only historyless objects by a
`NondetAlgo` using the exact same number of swap-only objects over the same domain `Dom`. -/
def simulateNondetNontrivialHistorylessBySwap {n numObj : ℕ} {Dom InVal OutVal : Type}
    (hObj : Fin numObj → HistorylessSpec Dom)
    (hnt : ∀ o, (hObj o).NontrivialOnly)
    (A : NondetAlgo n numObj (fun o => (hObj o).toObjSpec) InVal OutVal) :
    NondetAlgo n numObj (fun o => swapObjSpec Dom (hObj o).init) InVal OutVal where
  Coin := A.Coin
  nonemptyCoin := A.nonemptyCoin
  State := A.State
  initState := A.initState
  decided := A.decided
  nextAct := fun p s =>
    match A.nextAct p s with
    | none => none
    | some ⟨o, op⟩ => some ⟨o, ⟨nontrivialTarget (hObj o) (hnt o) op⟩⟩
  stepLocal := A.stepLocal
  stepObj := fun p s o oldVal c =>
    match A.nextAct p s with
    | some ⟨o', op⟩ =>
      if h : o' = o then
        A.stepObj p s o ((hObj o).spec oldVal (h ▸ op)).2 c
      else s
    | none => s
  stepLocal_decided_mono := A.stepLocal_decided_mono
  stepObj_decided_mono := fun p s o oldVal c v hdec => by
    cases hact : A.nextAct p s with
    | none => exact hdec
    | some act =>
      rcases act with ⟨o', op⟩
      dsimp only
      by_cases h : o' = o
      · simp only [h, ↓reduceDIte]
        exact A.stepObj_decided_mono p s o _ c v hdec
      · simp [h, hdec]

/-- Configuration map for `simulateNondetNontrivialHistorylessBySwap`. -/
private def nondetConfigToSim {n numObj : ℕ} {Dom InVal OutVal : Type}
    (hObj : Fin numObj → HistorylessSpec Dom)
    (hnt : ∀ o, (hObj o).NontrivialOnly)
    (A : NondetAlgo n numObj (fun o => (hObj o).toObjSpec) InVal OutVal)
    (C : NondetConfig A) :
    NondetConfig (simulateNondetNontrivialHistorylessBySwap hObj hnt A) :=
  ⟨C.objVal, C.procState⟩

/-- Exact one-step simulation commutativity for `simulateNondetNontrivialHistorylessBySwap`. -/
private theorem simulateNondetNontrivial_step {n numObj : ℕ} {Dom InVal OutVal : Type}
    (hObj : Fin numObj → HistorylessSpec Dom)
    (hnt : ∀ o, (hObj o).NontrivialOnly)
    (A : NondetAlgo n numObj (fun o => (hObj o).toObjSpec) InVal OutVal)
    (C : NondetConfig A) (e : NondetStep n A.Coin) :
    (simulateNondetNontrivialHistorylessBySwap hObj hnt A).step
      (nondetConfigToSim hObj hnt A C) e =
    nondetConfigToSim hObj hnt A (A.step C e) := by
  unfold simulateNondetNontrivialHistorylessBySwap nondetConfigToSim NondetAlgo.step
  dsimp only
  cases A.decided (C.procState e.proc) with
  | some _ => rfl
  | none =>
    cases hact : A.nextAct e.proc (C.procState e.proc) with
    | none => rfl
    | some act =>
      rcases act with ⟨o, op⟩
      ext o'
      · simp only [swapObjSpec, HistorylessSpec.toObjSpec]
        by_cases heq : o' = o
        · subst heq
          simp only [↓reduceDIte]
          exact (nontrivialTarget_spec (hObj o') (hnt o') op (C.objVal o')).symm
        · simp [heq]
      · simp [swapObjSpec, HistorylessSpec.toObjSpec]

/-- Exact multi-step simulation commutativity for `simulateNondetNontrivialHistorylessBySwap`. -/
theorem simulateNondetNontrivial_exec {n numObj : ℕ} {Dom InVal OutVal : Type}
    (hObj : Fin numObj → HistorylessSpec Dom)
    (hnt : ∀ o, (hObj o).NontrivialOnly)
    (A : NondetAlgo n numObj (fun o => (hObj o).toObjSpec) InVal OutVal)
    (C : NondetConfig A) (α : List (NondetStep n A.Coin)) :
    (simulateNondetNontrivialHistorylessBySwap hObj hnt A).exec
      (nondetConfigToSim hObj hnt A C) α =
    nondetConfigToSim hObj hnt A (A.exec C α) := by
  induction α generalizing C with
  | nil => rfl
  | cons e α ih =>
    change (simulateNondetNontrivialHistorylessBySwap hObj hnt A).exec
      ((simulateNondetNontrivialHistorylessBySwap hObj hnt A).step
        (nondetConfigToSim hObj hnt A C) e) α = _
    rw [simulateNondetNontrivial_step, ih (A.step C e)]
    rfl

/-- `simulateNondetNontrivialHistorylessBySwap` preserves `SolvesKSetAgreement` verbatim (`0`-BB). -/
theorem simulateNondetNontrivial_preserves_KSetAgreement {n numObj k : ℕ} {Dom Val : Type}
    [DecidableEq Val]
    (hObj : Fin numObj → HistorylessSpec Dom)
    (hnt : ∀ o, (hObj o).NontrivialOnly)
    (A : NondetAlgo n numObj (fun o => (hObj o).toObjSpec) Val Val)
    (hsol : A.SolvesKSetAgreement k) :
    (simulateNondetNontrivialHistorylessBySwap hObj hnt A).SolvesKSetAgreement k where
  agreement := fun inp α => by
    have hsim := simulateNondetNontrivial_exec hObj hnt A (A.initConfig inp) α
    have hinit : (simulateNondetNontrivialHistorylessBySwap hObj hnt A).initConfig inp =
        nondetConfigToSim hObj hnt A (A.initConfig inp) := rfl
    have hset : (simulateNondetNontrivialHistorylessBySwap hObj hnt A).decidedSet
        ((simulateNondetNontrivialHistorylessBySwap hObj hnt A).exec
          ((simulateNondetNontrivialHistorylessBySwap hObj hnt A).initConfig inp) α) =
        A.decidedSet (A.exec (A.initConfig inp) α) := by
      ext v
      rw [NondetAlgo.mem_decidedSet_iff, NondetAlgo.mem_decidedSet_iff, hinit, hsim]
      rfl
    rw [hset]
    exact hsol.agreement inp α
  validity := fun inp α p v hdec => by
    have hsim := simulateNondetNontrivial_exec hObj hnt A (A.initConfig inp) α
    have hinit : (simulateNondetNontrivialHistorylessBySwap hObj hnt A).initConfig inp =
        nondetConfigToSim hObj hnt A (A.initConfig inp) := rfl
    change A.decided (((simulateNondetNontrivialHistorylessBySwap hObj hnt A).exec
      ((simulateNondetNontrivialHistorylessBySwap hObj hnt A).initConfig inp) α).procState p) =
      some v at hdec
    rw [hinit, hsim] at hdec
    exact hsol.validity inp α p v hdec
  soloTerm := fun inp α p => by
    obtain ⟨σ, hσP, hσdec⟩ := hsol.soloTerm inp α p
    refine ⟨σ, hσP, ?_⟩
    have hsim1 := simulateNondetNontrivial_exec hObj hnt A (A.initConfig inp) α
    have hsim2 := simulateNondetNontrivial_exec hObj hnt A (A.exec (A.initConfig inp) α) σ
    have hinit : (simulateNondetNontrivialHistorylessBySwap hObj hnt A).initConfig inp =
        nondetConfigToSim hObj hnt A (A.initConfig inp) := rfl
    change (A.decided (((simulateNondetNontrivialHistorylessBySwap hObj hnt A).exec
      ((simulateNondetNontrivialHistorylessBySwap hObj hnt A).exec
        ((simulateNondetNontrivialHistorylessBySwap hObj hnt A).initConfig inp) α) σ).procState p)).isSome
    rw [hinit, hsim1, hsim2]
    exact hσdec

end HistorylessSimulations

/-! ## Section 4: Valency, Covering, `Obs 12`, `Lemmas 13–14`, and `Obs 15` (Section 5 Core) -/

section ReadableSwapSection5Core

/-- Shorthand for a deterministic binary consensus algorithm using `numObj` readable swap objects
over domain `Dom` with initial values `initObj`. -/
abbrev ReadableSwapAlgo (n numObj : ℕ) (Dom : Type) (initObj : Fin numObj → Dom) : Type 1 :=
  DetAlgo n numObj (fun o => readableSwapObjSpec Dom (initObj o)) Bool Bool

/-- Next readable-swap operation poised by undecided process `p` in configuration `C`. -/
def poisedOp {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) (p : Fin n) :
    Option (Fin numObj × ReadableSwapOp Dom) :=
  match R.decided (C.procState p) with
  | some _ => none
  | none =>
    match R.nextAct p (C.procState p) with
    | none => none
    | some ⟨o, op⟩ => some (o, op)

/-- Value update semantics of a single deterministic step `p` in a readable swap algorithm. -/
theorem objVal_step_readableSwap {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    (C : DetConfig R) (p : Fin n) (o' : Fin numObj) :
    (R.step C p).objVal o' =
      match poisedOp R C p with
      | some (o, .swap w) => if o' = o then w else C.objVal o'
      | _ => C.objVal o' := by
  unfold DetAlgo.step poisedOp
  cases R.decided (C.procState p) with
  | some _ => rfl
  | none =>
    cases R.nextAct p (C.procState p) with
    | none => rfl
    | some act =>
      rcases act with ⟨o, op⟩
      cases op with
      | read =>
        simp only [readableSwapObjSpec]
        by_cases heq : o' = o
        · subst heq; simp
        · simp [heq]
      | swap w =>
        simp only [readableSwapObjSpec]
        by_cases heq : o' = o
        · subst heq; simp
        · simp [heq]

/-- `poisedOp R C p` depends solely on `C.procState p`. -/
theorem poisedOp_eq_of_procState_eq {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) {C₁ C₂ : DetConfig R} {p : Fin n}
    (h : C₁.procState p = C₂.procState p) :
    poisedOp R C₁ p = poisedOp R C₂ p := by
  unfold poisedOp
  rw [h]

/-- Distinguished first process `q₀ = 0 ∈ Q` (for `n ≥ 2`). -/
def procQ0 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

/-- Distinguished second process `q₁ = 1 ∈ Q` (for `n ≥ 2`). -/
def procQ1 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

/-- Membership predicate for `Q = {0, 1}`. -/
def inQ {n : ℕ} (p : Fin n) : Prop := p.val < 2

/-- Membership predicate for `P_i = {p : Fin n | i + 2 ≤ p.val}` (`P = P_0`, `P_{n-2} = ∅`). -/
def inPi {n : ℕ} (i : ℕ) (p : Fin n) : Prop := i + 2 ≤ p.val

/-- Process `p_i = ⟨i + 2, _⟩ ∈ P_i \ P_{i+1}` for `i + 2 < n`. -/
def procPi {n : ℕ} {i : ℕ} (hi : i + 2 < n) : Fin n := ⟨i + 2, hi⟩

/-- Membership predicate for `Q ∪ P_i`. -/
def inQorPi {n : ℕ} (i : ℕ) (p : Fin n) : Prop := inQ p ∨ inPi i p

/-- Membership predicate for `P \ P_i = {p | 2 ≤ p.val < i + 2}`. -/
def inPminusPi {n : ℕ} (i : ℕ) (p : Fin n) : Prop := 2 ≤ p.val ∧ p.val < i + 2

/-- `Q` can decide Boolean value `v` from configuration `C` via a `Q`-only execution. -/
def CanDecideQ {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) (v : Bool) : Prop :=
  ∃ α : List (Fin n), ProcOnly inQ α ∧
    ∃ q : Fin n, inQ q ∧ R.decided ((R.exec C α).procState q) = some v

/-- `Q` is bivalent in configuration `C`. -/
def BivalentQ {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) : Prop :=
  CanDecideQ R C false ∧ CanDecideQ R C true

/-- `Q` is `v`-univalent in configuration `C`. -/
def UnivalentQ {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) (v : Bool) : Prop :=
  CanDecideQ R C v ∧ ¬ CanDecideQ R C (!v)

/-- `Q` is univalent in configuration `C` (not bivalent). -/
def IsUnivalentQ {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) : Prop :=
  ¬ BivalentQ R C

/-- `CanDecideQ` is invariant under `Q`-indistinguishability with identical object values. -/
theorem canDecideQ_of_indist {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) {C₁ C₂ : DetConfig R}
    (hQ : ∀ q, inQ q → C₁.procState q = C₂.procState q)
    (hO : ∀ o, C₁.objVal o = C₂.objVal o)
    {v : Bool} (h : CanDecideQ R C₁ v) : CanDecideQ R C₂ v := by
  rcases h with ⟨α, hαQ, q, hqQ, hdec⟩
  have hrep := R.exec_indist_all_obj C₁ C₂ α hQ (funext hO) hαQ
  exact ⟨α, hαQ, q, hqQ, by rw [← hrep.1 q hqQ]; exact hdec⟩

/-- `BivalentQ` is invariant under `Q`-indistinguishability with identical object values. -/
theorem bivalentQ_of_indist {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) {C₁ C₂ : DetConfig R}
    (hQ : ∀ q, inQ q → C₁.procState q = C₂.procState q)
    (hO : ∀ o, C₁.objVal o = C₂.objVal o)
    (hbiv : BivalentQ R C₁) : BivalentQ R C₂ :=
  ⟨canDecideQ_of_indist R hQ hO hbiv.1, canDecideQ_of_indist R hQ hO hbiv.2⟩

/-- In any reachable configuration of an obstruction-free algorithm with `n ≥ 2`, `IsUnivalentQ`
implies `∃ v, UnivalentQ R C v`. -/
theorem exists_univalentQ_of_not_bivalentQ {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    (hn : 2 ≤ n) (hsol : R.SolvesOFBinaryConsensus)
    {C : DetConfig R} (hC : R.Reachable C) (huni : IsUnivalentQ R C) :
    ∃ v : Bool, UnivalentQ R C v := by
  obtain ⟨t, ht⟩ := hsol.obstructionFree C hC (procQ0 hn)
  cases hdec : R.decided ((R.exec C (List.replicate t (procQ0 hn))).procState (procQ0 hn)) with
  | none => simp [hdec] at ht
  | some v =>
    have hcan : CanDecideQ R C v := by
      refine ⟨List.replicate t (procQ0 hn), ?_, procQ0 hn, by simp [inQ, procQ0], hdec⟩
      intro p hp
      have hmem := List.eq_of_mem_replicate hp
      subst hmem
      simp [inQ, procQ0]
    refine ⟨v, hcan, ?_⟩
    intro hother
    apply huni
    cases v
    · exact ⟨hcan, hother⟩
    · exact ⟨hother, hcan⟩

/-- If some process `p` has already decided `u` in reachable `C`, then `Q` cannot decide `!u`. -/
theorem not_canDecideQ_neg_of_decided {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (hsol : R.SolvesOFBinaryConsensus)
    {C : DetConfig R} (hC : R.Reachable C)
    {p : Fin n} {u : Bool} (hdec : R.decided (C.procState p) = some u) :
    ¬ CanDecideQ R C (!u) := by
  rintro ⟨α, _, q, _, hqdec⟩
  have hpdec : R.decided ((R.exec C α).procState p) = some u := R.exec_decided_mono C α hdec
  have heq := hsol.agreement (R.exec C α) (R.reachable_exec hC α) p q u (!u) hpdec hqdec
  cases u <;> simp at heq

/-- If some process `p` has already decided `u` in reachable `C`, then `Q` is univalent in `C`. -/
theorem isUnivalentQ_of_decided {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (hsol : R.SolvesOFBinaryConsensus)
    {C : DetConfig R} (hC : R.Reachable C)
    {p : Fin n} {u : Bool} (hdec : R.decided (C.procState p) = some u) :
    IsUnivalentQ R C := by
  intro hbiv
  have hnot := not_canDecideQ_neg_of_decided R hsol hC hdec
  cases u
  · exact hnot hbiv.2
  · exact hnot hbiv.1

/-- Canonical bivalent initial input assignment (`q₀ ↦ false`, all other processes `↦ true`). -/
def bivalentInitInput {n : ℕ} (hn : 2 ≤ n) : Fin n → Bool :=
  fun p => if p = procQ0 hn then false else true

/-- **Observation 12 (Ovens 2023):** In any initial configuration `C` where `q₀` has input `false`
and `q₁` has input `true`, the process pair `Q = {q₀, q₁}` is bivalent. -/
theorem observation12_init_bivalentQ {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    (hn : 2 ≤ n) (hsol : R.SolvesOFBinaryConsensus)
    (inp : Fin n → Bool) (h0 : inp (procQ0 hn) = false) (h1 : inp (procQ1 hn) = true) :
    BivalentQ R (R.initConfig inp) := by
  constructor
  · let D0 := R.initConfig (fun _ => false)
    obtain ⟨t, ht⟩ := hsol.obstructionFree D0 (R.reachable_init _) (procQ0 hn)
    cases hdec : R.decided ((R.exec D0 (List.replicate t (procQ0 hn))).procState (procQ0 hn)) with
    | none => simp [hdec] at ht
    | some v =>
      have hv : v = false := by
        obtain ⟨q, hq⟩ := hsol.validity (fun _ => false) (List.replicate t (procQ0 hn))
          (procQ0 hn) v hdec
        exact hq.symm
      subst hv
      have hrep := R.exec_indist_all_obj D0 (R.initConfig inp) (List.replicate t (procQ0 hn))
        (P := fun p => p = procQ0 hn)
        (fun p hp => by subst hp; simp [D0, DetAlgo.initConfig, h0])
        rfl (fun p hp => List.eq_of_mem_replicate hp)
      refine ⟨List.replicate t (procQ0 hn), ?_, procQ0 hn, by simp [inQ, procQ0], ?_⟩
      · intro p hp
        have hmem := List.eq_of_mem_replicate hp
        subst hmem
        simp [inQ, procQ0]
      · rw [← hrep.1 (procQ0 hn) rfl]; exact hdec
  · let D1 := R.initConfig (fun _ => true)
    obtain ⟨t, ht⟩ := hsol.obstructionFree D1 (R.reachable_init _) (procQ1 hn)
    cases hdec : R.decided ((R.exec D1 (List.replicate t (procQ1 hn))).procState (procQ1 hn)) with
    | none => simp [hdec] at ht
    | some v =>
      have hv : v = true := by
        obtain ⟨q, hq⟩ := hsol.validity (fun _ => true) (List.replicate t (procQ1 hn))
          (procQ1 hn) v hdec
        exact hq.symm
      subst hv
      have hrep := R.exec_indist_all_obj D1 (R.initConfig inp) (List.replicate t (procQ1 hn))
        (P := fun p => p = procQ1 hn)
        (fun p hp => by subst hp; simp [D1, DetAlgo.initConfig, h1])
        rfl (fun p hp => List.eq_of_mem_replicate hp)
      refine ⟨List.replicate t (procQ1 hn), ?_, procQ1 hn, by simp [inQ, procQ1], ?_⟩
      · intro p hp
        have hmem := List.eq_of_mem_replicate hp
        subst hmem
        simp [inQ, procQ1]
      · rw [← hrep.1 (procQ1 hn) rfl]; exact hdec

/-- Process `p` covers object `o` with swap value `w` in configuration `C`. -/
def CoversObj {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R)
    (p : Fin n) (o : Fin numObj) (w : Dom) : Prop :=
  poisedOp R C p = some (o, .swap w)

/-- Process set `S ⊆ P` covers object set `B` in configuration `C`. -/
structure Covers {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R)
    (S : Finset (Fin n)) (B : Finset (Fin numObj)) : Prop where
  -- All covering processes belong to `P` (disjoint from `Q`).
  sub_P : ∀ p ∈ S, ¬ inQ p
  -- Each `p ∈ S` is poised to apply a `Swap` to some object in `B`.
  poised_swap : ∀ p ∈ S, ∃ o ∈ B, ∃ w : Dom, CoversObj R C p o w
  -- Distinct processes in `S` cover distinct objects.
  inj_obj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ o w₁ w₂,
    CoversObj R C p₁ o w₁ → CoversObj R C p₂ o w₂ → p₁ = p₂
  -- Every object in `B` is covered by some process in `S`.
  surj_obj : ∀ o ∈ B, ∃ p ∈ S, ∃ w : Dom, CoversObj R C p o w

/-- A covering set `S` satisfies `S.card = B.card`. -/
theorem Covers.card_eq {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    {R : ReadableSwapAlgo n numObj Dom initObj} {C : DetConfig R}
    {S : Finset (Fin n)} {B : Finset (Fin numObj)} (hcov : Covers R C S B) :
    S.card = B.card := by
  classical
  refine Finset.card_bij (fun p hp => Classical.choose (hcov.poised_swap p hp)) ?_ ?_ ?_
  · intro p hp
    exact (Classical.choose_spec (hcov.poised_swap p hp)).1
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨_, w₁, hc₁⟩ := Classical.choose_spec (hcov.poised_swap p₁ hp₁)
    obtain ⟨_, w₂, hc₂⟩ := Classical.choose_spec (hcov.poised_swap p₂ hp₂)
    rw [heq] at hc₁
    exact hcov.inj_obj p₁ hp₁ p₂ hp₂ _ w₁ w₂ hc₁ hc₂
  · intro o ho
    obtain ⟨p, hp, w, hco⟩ := hcov.surj_obj o ho
    refine ⟨p, hp, ?_⟩
    obtain ⟨_, w', hc'⟩ := Classical.choose_spec (hcov.poised_swap p hp)
    unfold CoversObj at hco hc'
    exact (Prod.mk.inj (Option.some.inj (hco.symm.trans hc'))).1.symm

/-- `Covers` implies `S.card ≤ numObj`. -/
theorem Covers.card_le_numObj {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    {R : ReadableSwapAlgo n numObj Dom initObj} {C : DetConfig R}
    {S : Finset (Fin n)} {B : Finset (Fin numObj)} (hcov : Covers R C S B) :
    S.card ≤ numObj := by
  rw [hcov.card_eq]
  simpa [Fintype.card_fin] using Finset.card_le_univ B

/-- A block swap schedule `β` for a covering set `S`: any duplicate-free list containing each
process in `S` exactly once. -/
structure IsBlockSwap {n : ℕ} (S : Finset (Fin n)) (β : List (Fin n)) : Prop where
  -- No process appears twice in `β`.
  nodup : β.Nodup
  -- `β` contains exactly the processes in `S`.
  mem_iff : ∀ p : Fin n, p ∈ β ↔ p ∈ S

/-- Every finite set `S` admits a canonical block swap list `S.toList`. -/
theorem exists_isBlockSwap {n : ℕ} (S : Finset (Fin n)) :
    ∃ β : List (Fin n), IsBlockSwap S β :=
  ⟨S.toList, S.nodup_toList, fun _ => Finset.mem_toList⟩

/-- Preserving `Covers` under any execution `α` disjoint from `S`. -/
theorem Covers.of_exec_disjoint {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    {R : ReadableSwapAlgo n numObj Dom initObj} {C : DetConfig R}
    {S : Finset (Fin n)} {B : Finset (Fin numObj)} (hcov : Covers R C S B)
    {α : List (Fin n)} (hdisj : ∀ p ∈ S, p ∉ α) :
    Covers R (R.exec C α) S B := by
  have hpo : ∀ p ∈ S, ∀ o w, CoversObj R (R.exec C α) p o w ↔ CoversObj R C p o w := by
    intro p hp o w
    unfold CoversObj
    rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem C α (hdisj p hp))]
  exact {
    sub_P := hcov.sub_P
    poised_swap := fun p hp => by
      obtain ⟨o, hoB, w, hco⟩ := hcov.poised_swap p hp
      exact ⟨o, hoB, w, (hpo p hp o w).2 hco⟩
    inj_obj := fun p₁ hp₁ p₂ hp₂ o w₁ w₂ h₁ h₂ =>
      hcov.inj_obj p₁ hp₁ p₂ hp₂ o w₁ w₂ ((hpo p₁ hp₁ o w₁).1 h₁) ((hpo p₂ hp₂ o w₂).1 h₂)
    surj_obj := fun o ho => by
      obtain ⟨p, hp, w, hco⟩ := hcov.surj_obj o ho
      exact ⟨p, hp, w, (hpo p hp o w).2 hco⟩
  }

/-- Helper: stepping one covering process `p ∈ S` leaves `S.erase p` covering `B.erase o_p`. -/
private theorem Covers.erase_step {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    {R : ReadableSwapAlgo n numObj Dom initObj} {C : DetConfig R}
    {S : Finset (Fin n)} {B : Finset (Fin numObj)} (hcov : Covers R C S B)
    {p : Fin n} (hpS : p ∈ S) {o_p : Fin numObj} {w_p : Dom} (hcop : CoversObj R C p o_p w_p) :
    Covers R (R.step C p) (S.erase p) (B.erase o_p) := by
  have hpo' : ∀ q ∈ S.erase p, ∀ o' w',
      CoversObj R (R.step C p) q o' w' ↔ CoversObj R C q o' w' := by
    intro q hq o' w'
    have hqp : q ≠ p := (Finset.mem_erase.1 hq).1
    unfold CoversObj
    rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne C p hqp)]
  refine ⟨fun q hq => hcov.sub_P q (Finset.mem_of_mem_erase hq), ?_, ?_, ?_⟩
  · intro q hq
    have ⟨hqp, hqS⟩ := Finset.mem_erase.1 hq
    obtain ⟨o', ho'B, w', hco'⟩ := hcov.poised_swap q hqS
    have ho'ne : o' ≠ o_p := fun heq =>
      hqp (hcov.inj_obj q hqS p hpS o' w' w_p hco' (heq ▸ hcop))
    exact ⟨o', Finset.mem_erase.2 ⟨ho'ne, ho'B⟩, w', (hpo' q hq o' w').2 hco'⟩
  · intro q₁ hq₁ q₂ hq₂ o' w₁ w₂ h₁ h₂
    exact hcov.inj_obj q₁ (Finset.mem_of_mem_erase hq₁) q₂ (Finset.mem_of_mem_erase hq₂)
      o' w₁ w₂ ((hpo' q₁ hq₁ o' w₁).1 h₁) ((hpo' q₂ hq₂ o' w₂).1 h₂)
  · intro o' ho'
    have ⟨ho'ne, ho'B⟩ := Finset.mem_erase.1 ho'
    obtain ⟨q, hqS, w', hco'⟩ := hcov.surj_obj o' ho'B
    have hqp : q ≠ p := by
      intro heq
      subst heq
      unfold CoversObj at hco' hcop
      rw [hcop] at hco'
      exact ho'ne ((Prod.mk.inj (Option.some.inj hco')).1.symm)
    have hq : q ∈ S.erase p := Finset.mem_erase.2 ⟨hqp, hqS⟩
    exact ⟨q, hq, w', (hpo' q hq o' w').2 hco'⟩

/-- Value effect of executing any prefix `β` of a block swap from a covering configuration `C`. -/
private theorem val_exec_blockSwap_aux {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    (β : List (Fin n)) :
    ∀ {S : Finset (Fin n)} {B : Finset (Fin numObj)} (C : DetConfig R),
      β.Nodup → (∀ p ∈ β, p ∈ S) → Covers R C S B → ∀ o : Fin numObj,
      (∀ p ∈ β, ∀ w : Dom, CoversObj R C p o w → (R.exec C β).objVal o = w) ∧
      ((∀ p ∈ β, ∀ w : Dom, ¬ CoversObj R C p o w) → (R.exec C β).objVal o = C.objVal o) := by
  induction β with
  | nil =>
    intro S B C _ _ _ o
    exact ⟨fun _ hp => False.elim (by cases hp), fun _ => rfl⟩
  | cons p β ih =>
    intro S B C hnodup hsub hcov o
    rcases List.nodup_cons.1 hnodup with ⟨hpnot, hnodup'⟩
    have hpS : p ∈ S := hsub p List.mem_cons_self
    have hsub' : ∀ q ∈ β, q ∈ S := fun q hq => hsub q (List.mem_cons_of_mem p hq)
    obtain ⟨o_p, _, w_p, hcop⟩ := hcov.poised_swap p hpS
    have hcov' : Covers R (R.step C p) (S.erase p) (B.erase o_p) := hcov.erase_step hpS hcop
    have hsub_erase : ∀ q ∈ β, q ∈ S.erase p := fun q hq =>
      Finset.mem_erase.2 ⟨fun h => hpnot (h ▸ hq), hsub' q hq⟩
    have hih := ih (R.step C p) hnodup' hsub_erase hcov' o
    have hstep_val : (R.step C p).objVal o = if o = o_p then w_p else C.objVal o := by
      have hcop' : poisedOp R C p = some (o_p, .swap w_p) := hcop
      rw [objVal_step_readableSwap, hcop']
      rfl
    have hst_rest : ∀ q ∈ β, (R.step C p).procState q = C.procState q := fun q hq =>
      R.step_procState_ne C p (fun h => hpnot (h ▸ hq))
    constructor
    · intro q hq w hcoq
      rcases List.mem_cons.1 hq with rfl | hqβ
      · have heq : o = o_p ∧ w = w_p := by
          have h1 := Prod.mk.inj (Option.some.inj
            ((show poisedOp R C q = some (o, .swap w) from hcoq).symm.trans hcop))
          exact ⟨h1.1, ReadableSwapOp.swap.inj h1.2⟩
        rcases heq with ⟨rfl, rfl⟩
        have hnone : ∀ r ∈ β, ∀ w', ¬ CoversObj R (R.step C q) r o w' := by
          intro r hr w' hcor
          have hrne : r ≠ q := fun h => hpnot (h ▸ hr)
          unfold CoversObj at hcor
          rw [poisedOp_eq_of_procState_eq R (hst_rest r hr)] at hcor
          exact hrne (hcov.inj_obj r (hsub' r hr) q hpS o w' w hcor hcop)
        rw [DetAlgo.exec_cons, hih.2 hnone, hstep_val]
        simp only [↓reduceIte]
        rfl
      · have hcoq' : CoversObj R (R.step C p) q o w := by
          unfold CoversObj
          rw [poisedOp_eq_of_procState_eq R (hst_rest q hqβ)]
          exact hcoq
        rw [DetAlgo.exec_cons]
        exact hih.1 q hqβ w hcoq'
    · intro hnone
      have hone : o ≠ o_p := fun heq => hnone p List.mem_cons_self w_p (heq ▸ hcop)
      have hnone' : ∀ r ∈ β, ∀ w', ¬ CoversObj R (R.step C p) r o w' := by
        intro r hr w' hcor
        unfold CoversObj at hcor
        rw [poisedOp_eq_of_procState_eq R (hst_rest r hr)] at hcor
        exact hnone r (List.mem_cons_of_mem p hr) w' hcor
      rw [DetAlgo.exec_cons, hih.2 hnone', hstep_val]
      simp [hone]

/-- Exact value of a covered object after a block swap `β` by `S`. -/
theorem val_exec_blockSwap_covered {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    {C : DetConfig R} {S : Finset (Fin n)} {B : Finset (Fin numObj)}
    (hcov : Covers R C S B) {β : List (Fin n)} (hβ : IsBlockSwap S β)
    {p : Fin n} (hp : p ∈ S) {o : Fin numObj} {w : Dom} (hco : CoversObj R C p o w) :
    (R.exec C β).objVal o = w :=
  (val_exec_blockSwap_aux R β C hβ.nodup (fun q hq => (hβ.mem_iff q).1 hq) hcov o).1
    p ((hβ.mem_iff p).2 hp) w hco

/-- Objects outside `B` are unchanged by a block swap `β` by `S`. -/
theorem val_exec_blockSwap_uncovered {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    {C : DetConfig R} {S : Finset (Fin n)} {B : Finset (Fin numObj)}
    (hcov : Covers R C S B) {β : List (Fin n)} (hβ : IsBlockSwap S β)
    {o : Fin numObj} (ho : o ∉ B) :
    (R.exec C β).objVal o = C.objVal o := by
  apply (val_exec_blockSwap_aux R β C hβ.nodup (fun q hq => (hβ.mem_iff q).1 hq) hcov o).2
  intro p hp w hco
  obtain ⟨o', ho'B, _, hco'⟩ := hcov.poised_swap p ((hβ.mem_iff p).1 hp)
  unfold CoversObj at hco hco'
  rw [hco] at hco'
  have heq := (Prod.mk.inj (Option.some.inj hco')).1
  exact ho (heq ▸ ho'B)

/-- Every process outside `S` keeps its local state across a block swap `β` by `S`. -/
theorem procState_exec_blockSwap_outside {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    {C : DetConfig R} {S : Finset (Fin n)} {β : List (Fin n)} (hβ : IsBlockSwap S β)
    {q : Fin n} (hq : q ∉ S) :
    (R.exec C β).procState q = C.procState q :=
  R.exec_procState_of_not_mem C β (fun h => hq ((hβ.mem_iff q).1 h))

/-- Every process in `Q` keeps its local state across any block swap by `S ⊆ P`. -/
theorem procState_exec_blockSwap_Q {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    {C : DetConfig R} {S : Finset (Fin n)} {B : Finset (Fin numObj)}
    (hcov : Covers R C S B) {β : List (Fin n)} (hβ : IsBlockSwap S β)
    {q : Fin n} (hq : inQ q) :
    (R.exec C β).procState q = C.procState q :=
  procState_exec_blockSwap_outside R hβ (fun h => hcov.sub_P q h hq)

/-- **Observation 15 (Ovens 2023):** If `S` covers `B` in `C`, `Q` is bivalent in `Cβ`, and every
object `o ∈ B` has `val(o, C) = val(o, Cβ)`, then `Q` is bivalent in `C`. -/
theorem observation15_blockSwap_unchanged_bivalent {n numObj : ℕ} {Dom : Type}
    {initObj : Fin numObj → Dom} (R : ReadableSwapAlgo n numObj Dom initObj)
    {C : DetConfig R} {S : Finset (Fin n)} {B : Finset (Fin numObj)}
    (hcov : Covers R C S B) {β : List (Fin n)} (hβ : IsBlockSwap S β)
    (hbiv : BivalentQ R (R.exec C β))
    (hunch : ∀ o ∈ B, C.objVal o = (R.exec C β).objVal o) :
    BivalentQ R C := by
  refine bivalentQ_of_indist R ?_ ?_ hbiv
  · intro q hq; exact procState_exec_blockSwap_Q R hcov hβ hq
  · intro o
    by_cases ho : o ∈ B
    · exact (hunch o ho).symm
    · exact val_exec_blockSwap_uncovered R hcov hβ ho

/-- Contrapositive of `Observation 15`: if `Q` is univalent in `C` and `β` changes no object in
`B`, then `Q` is univalent in `Cβ`. -/
theorem observation15_contrapositive {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    {C : DetConfig R} {S : Finset (Fin n)} {B : Finset (Fin numObj)}
    (hcov : Covers R C S B) {β : List (Fin n)} (hβ : IsBlockSwap S β)
    (huni : IsUnivalentQ R C)
    (hunch : ∀ o ∈ B, C.objVal o = (R.exec C β).objVal o) :
    IsUnivalentQ R (R.exec C β) :=
  fun hbiv => huni (observation15_blockSwap_unchanged_bivalent R hcov hβ hbiv hunch)

/-- Single-step commutativity for distinct processes poised on distinct objects. -/
private theorem step_commute_disjoint_obj {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) {p q : Fin n} (hpq : p ≠ q)
    (hdisj : ∀ o₁ op₁ o₂ op₂, poisedOp R C q = some (o₁, op₁) →
      poisedOp R C p = some (o₂, op₂) → o₁ ≠ o₂) :
    R.step (R.step C q) p = R.step (R.step C p) q := by
  ext o
  · unfold DetAlgo.step
    cases hdecq : R.decided (C.procState q) <;> cases hdecp : R.decided (C.procState p)
    · cases hactq : R.nextAct q (C.procState q) <;> cases hactp : R.nextAct p (C.procState p)
      · simp [Function.update_of_ne hpq, Function.update_of_ne hpq.symm, hdecq, hdecp,
          hactq, hactp]
      · rename_i actp; rcases actp with ⟨o₂, op₂⟩
        simp [Function.update_of_ne hpq, Function.update_of_ne hpq.symm, hdecq, hdecp,
          hactq, hactp]
      · rename_i actq; rcases actq with ⟨o₁, op₁⟩
        simp [Function.update_of_ne hpq, Function.update_of_ne hpq.symm, hdecq, hdecp,
          hactq, hactp]
      · rename_i actq actp
        rcases actq with ⟨o₁, op₁⟩
        rcases actp with ⟨o₂, op₂⟩
        have hone : o₁ ≠ o₂ := hdisj o₁ op₁ o₂ op₂
          (by simp [poisedOp, hdecq, hactq]) (by simp [poisedOp, hdecp, hactp])
        simp only [Function.update_of_ne hpq, Function.update_of_ne hpq.symm, hdecq, hdecp,
          hactq, hactp]
        by_cases h1o : o = o₁
        · subst h1o; simp [hone]
        · by_cases h2o : o = o₂
          · subst h2o; simp [hone.symm]
          · simp [h1o, h2o]
    · cases R.nextAct q (C.procState q) with
      | none => simp [Function.update_of_ne hpq, hdecq, hdecp]
      | some act => rcases act with ⟨_, _⟩; simp [Function.update_of_ne hpq, hdecq, hdecp]
    · cases R.nextAct p (C.procState p) with
      | none => simp [Function.update_of_ne hpq.symm, hdecq]
      | some act => rcases act with ⟨_, _⟩; simp [Function.update_of_ne hpq.symm, hdecq]
    · simp [hdecq]
  · unfold DetAlgo.step
    cases hdecq : R.decided (C.procState q) <;> cases hdecp : R.decided (C.procState p)
    · cases hactq : R.nextAct q (C.procState q) <;> cases hactp : R.nextAct p (C.procState p)
      · simp only [Function.update_of_ne hpq, Function.update_of_ne hpq.symm, hdecq, hdecp,
          hactq, hactp]
        rw [Function.update_comm hpq.symm]
      · rename_i actp; rcases actp with ⟨o₂, op₂⟩
        simp only [Function.update_of_ne hpq, Function.update_of_ne hpq.symm, hdecq, hdecp,
          hactq, hactp]
        rw [Function.update_comm hpq.symm]
      · rename_i actq; rcases actq with ⟨o₁, op₁⟩
        simp only [Function.update_of_ne hpq, Function.update_of_ne hpq.symm, hdecq, hdecp,
          hactq, hactp]
        rw [Function.update_comm hpq.symm]
      · rename_i actq actp
        rcases actq with ⟨o₁, op₁⟩
        rcases actp with ⟨o₂, op₂⟩
        have hone : o₁ ≠ o₂ := hdisj o₁ op₁ o₂ op₂
          (by simp [poisedOp, hdecq, hactq]) (by simp [poisedOp, hdecp, hactp])
        simp only [Function.update_of_ne hpq, Function.update_of_ne hpq.symm, hdecq, hdecp,
          hactq, hactp, hone, hone.symm, ↓reduceDIte]
        rw [Function.update_comm hpq.symm]
    · cases R.nextAct q (C.procState q) with
      | none => simp [Function.update_of_ne hpq, hdecq, hdecp]
      | some act => rcases act with ⟨_, _⟩; simp [Function.update_of_ne hpq, hdecq, hdecp]
    · cases R.nextAct p (C.procState p) with
      | none => simp [Function.update_of_ne hpq.symm, hdecq]
      | some act => rcases act with ⟨_, _⟩; simp [Function.update_of_ne hpq.symm, hdecq]
    · simp [hdecq]

/-- Commutativity of a step `q ∉ S` (poised outside `B`) with a block swap `β` by `S`. -/
private theorem blockSwap_commute_outside {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (β : List (Fin n)) :
    ∀ {S : Finset (Fin n)} {B : Finset (Fin numObj)} (C : DetConfig R),
      β.Nodup → (∀ p ∈ β, p ∈ S) → Covers R C S B →
      ∀ {q : Fin n}, q ∉ S →
      (∀ o op, poisedOp R C q = some (o, op) → o ∉ B) →
      R.exec (R.step C q) β = R.step (R.exec C β) q := by
  induction β with
  | nil => intro _ _ _ _ _ _ _ _ _; rfl
  | cons p β ih =>
    intro S B C hnodup hsub hcov q hq hnotB
    rcases List.nodup_cons.1 hnodup with ⟨hpnot, hnodup'⟩
    have hpS : p ∈ S := hsub p List.mem_cons_self
    have hpq : p ≠ q := fun h => hq (h ▸ hpS)
    obtain ⟨o_p, ho_pB, w_p, hcop⟩ := hcov.poised_swap p hpS
    have hdisj : ∀ o₁ op₁ o₂ op₂, poisedOp R C q = some (o₁, op₁) →
        poisedOp R C p = some (o₂, op₂) → o₁ ≠ o₂ := by
      intro o₁ op₁ o₂ op₂ hqop hpop heq
      subst heq
      unfold CoversObj at hcop
      rw [hcop] at hpop
      exact hnotB o₁ op₁ hqop ((Prod.mk.inj (Option.some.inj hpop)).1 ▸ ho_pB)
    rw [DetAlgo.exec_cons, step_commute_disjoint_obj R C hpq hdisj, DetAlgo.exec_cons]
    have hnotB' : ∀ o op, poisedOp R (R.step C p) q = some (o, op) → o ∉ B.erase o_p := by
      intro o op hpo ho'
      rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne C p hpq.symm)] at hpo
      exact hnotB o op hpo (Finset.mem_of_mem_erase ho')
    exact ih (R.step C p) hnodup'
      (fun r hr => Finset.mem_erase.2
        ⟨fun (h : r = p) => hpnot (h ▸ hr), hsub r (List.mem_cons_of_mem p hr)⟩)
      (hcov.erase_step hpS hcop) (fun h => hq (Finset.mem_of_mem_erase h)) hnotB'

/-- **Lemma 13 (Ovens 2023):** Let `C` be a reachable configuration in which `Q` is bivalent and
a set `S ⊆ P` covers a set `B` of readable swap objects, with block swap `β`. Then there exists a
`Q`-only execution `γ` from `C` such that `Q` is bivalent in `Cγβ`. -/
theorem lemma13_blockSwap_bivalentQ {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    (hn : 2 ≤ n) (hsol : R.SolvesOFBinaryConsensus)
    {C : DetConfig R} (hC : R.Reachable C) (hbiv : BivalentQ R C)
    {S : Finset (Fin n)} {B : Finset (Fin numObj)}
    (hcov : Covers R C S B) {β : List (Fin n)} (hβ : IsBlockSwap S β) :
    ∃ γ : List (Fin n), ProcOnly inQ γ ∧ BivalentQ R (R.exec (R.exec C γ) β) := by
  classical
  by_cases h0 : BivalentQ R (R.exec C β)
  · exact ⟨[], procOnly_nil inQ, h0⟩
  · obtain ⟨v, hvUni⟩ := exists_univalentQ_of_not_bivalentQ R hn hsol (R.reachable_exec hC β) h0
    have hcanNeg : CanDecideQ R C (!v) := by
      cases v
      · exact hbiv.2
      · exact hbiv.1
    obtain ⟨α, hαQ, q_dec, hq_decQ, hq_dec⟩ := hcanNeg
    have hnotUniEnd : ¬ UnivalentQ R (R.exec (R.exec C α) β) v := by
      intro huni
      have hq_still : R.decided ((R.exec (R.exec C α) β).procState q_dec) = some (!v) := by
        rw [procState_exec_blockSwap_Q R (hcov.of_exec_disjoint (fun p hp hmem =>
          hcov.sub_P p hp (hαQ p hmem))) hβ hq_decQ]
        exact hq_dec
      exact huni.2 ⟨[], procOnly_nil inQ, q_dec, hq_decQ, hq_still⟩
    have hex : ∃ k : ℕ, ∃ hk : k < α.length,
        UnivalentQ R (R.exec (R.exec C (α.take k)) β) v ∧
        ¬ UnivalentQ R (R.exec (R.exec C (α.take (k + 1))) β) v := by
      have hgen : ∀ (m : ℕ), m ≤ α.length →
          ¬ UnivalentQ R (R.exec (R.exec C (α.take m)) β) v →
          ∃ k < m, UnivalentQ R (R.exec (R.exec C (α.take k)) β) v ∧
            ¬ UnivalentQ R (R.exec (R.exec C (α.take (k + 1))) β) v := by
        intro m
        induction m with
        | zero => intro _ hnot; exact False.elim (hnot hvUni)
        | succ m ih =>
          intro hm hnot
          by_cases hm_uni : UnivalentQ R (R.exec (R.exec C (α.take m)) β) v
          · exact ⟨m, Nat.lt_succ_self m, hm_uni, hnot⟩
          · obtain ⟨k, hk, h1, h2⟩ := ih (Nat.le_of_succ_le hm) hm_uni
            exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
      obtain ⟨k, hk, h1, h2⟩ := hgen α.length le_rfl (by simpa [List.take_length] using hnotUniEnd)
      exact ⟨k, hk, h1, h2⟩
    obtain ⟨k, hk, huni_k, hnot_k1⟩ := hex
    let α' := α.take k
    let s := α[k]'hk
    have hα'_Q : ProcOnly inQ α' := fun p hp => hαQ p (List.mem_of_mem_take hp)
    have hsQ : inQ s := hαQ s (List.getElem_mem hk)
    have htake_eq : α.take (k + 1) = α' ++ [s] :=
      List.take_succ_eq_append_getElem hk
    rw [htake_eq, R.exec_append] at hnot_k1
    let C' := R.exec C α'
    have hC'_reach : R.Reachable C' := R.reachable_exec hC α'
    have hcov' : Covers R C' S B :=
      hcov.of_exec_disjoint (fun p hp hmem => hcov.sub_P p hp (hα'_Q p hmem))
    change ¬ UnivalentQ R (R.exec (R.step C' s) β) v at hnot_k1
    change UnivalentQ R (R.exec C' β) v at huni_k
    refine ⟨α' ++ [s], (procOnly_append inQ α' [s]).2 ⟨hα'_Q, by simp [hsQ]⟩, ?_⟩
    rw [R.exec_append]
    change BivalentQ R (R.exec (R.step C' s) β)
    by_cases hhitB : ∃ o ∈ B, ∃ op, poisedOp R C' s = some (o, op)
    · obtain ⟨o_s, ho_sB, op_s, hpo_s⟩ := hhitB
      have hcov_s : Covers R (R.step C' s) S B :=
        hcov'.of_exec_disjoint (α := [s]) (fun p hp hmem => by
          have hpq : p = s := List.mem_singleton.1 hmem
          exact hcov'.sub_P p hp (hpq ▸ hsQ))
      have hval_eq : ∀ o : Fin numObj,
          (R.exec (R.step C' s) β).objVal o = (R.exec C' β).objVal o := by
        intro o
        by_cases hoB : o ∈ B
        · obtain ⟨p, hpS, w, hco⟩ := hcov'.surj_obj o hoB
          have hps : p ≠ s := fun heq => hcov'.sub_P p hpS (heq ▸ hsQ)
          have hco' : CoversObj R (R.step C' s) p o w := by
            unfold CoversObj
            rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne C' s hps)]
            exact hco
          rw [val_exec_blockSwap_covered R hcov_s hβ hpS hco',
              val_exec_blockSwap_covered R hcov' hβ hpS hco]
        · rw [val_exec_blockSwap_uncovered R hcov_s hβ hoB,
              val_exec_blockSwap_uncovered R hcov' hβ hoB, objVal_step_readableSwap, hpo_s]
          cases op_s with
          | read => rfl
          | swap w =>
            have hone : o ≠ o_s := fun heq => hoB (heq ▸ ho_sB)
            simp [hone]
      let q' : Fin n := if s = procQ0 hn then procQ1 hn else procQ0 hn
      have hq'Q : inQ q' := by
        unfold q' inQ
        split_ifs <;> simp [procQ0, procQ1]
      have hq'ne : q' ≠ s := by
        unfold q'
        split_ifs with hs0
        · rw [hs0]; simp [procQ0, procQ1, Fin.ext_iff]
        · exact fun h => hs0 h.symm
      have hq'_st : (R.exec (R.step C' s) β).procState q' = (R.exec C' β).procState q' := by
        rw [procState_exec_blockSwap_Q R hcov_s hβ hq'Q,
            procState_exec_blockSwap_Q R hcov' hβ hq'Q,
            R.step_procState_ne C' s hq'ne]
      obtain ⟨t, ht⟩ := hsol.obstructionFree (R.exec C' β) (R.reachable_exec hC'_reach β) q'
      cases hq'dec : R.decided ((R.exec (R.exec C' β) (List.replicate t q')).procState q') with
      | none => simp [hq'dec] at ht
      | some w =>
        have hq'only : ProcOnly inQ (List.replicate t q') := fun p hp =>
          List.eq_of_mem_replicate hp ▸ hq'Q
        have hwv : w = v := by
          by_contra hne
          have hwneg : w = !v := by cases w <;> cases v <;> simp_all
          exact huni_k.2 ⟨List.replicate t q', hq'only, q', hq'Q, hwneg ▸ hq'dec⟩
        have hrep := R.exec_indist_all_obj (R.exec C' β) (R.exec (R.step C' s) β)
          (List.replicate t q') (P := fun p => p = q')
          (fun p hp => by subst hp; exact hq'_st.symm)
          (funext fun o => (hval_eq o).symm)
          (fun p hp => List.eq_of_mem_replicate hp)
        have hcanV : CanDecideQ R (R.exec (R.step C' s) β) v :=
          ⟨List.replicate t q', hq'only, q', hq'Q, by rw [← hrep.1 q' rfl, ← hwv]; exact hq'dec⟩
        have hcanNegV : CanDecideQ R (R.exec (R.step C' s) β) (!v) := by
          by_contra hnotNeg
          exact hnot_k1 ⟨hcanV, hnotNeg⟩
        cases v
        · exact ⟨hcanV, hcanNegV⟩
        · exact ⟨hcanNegV, hcanV⟩
    · have hnotB : ∀ o op, poisedOp R C' s = some (o, op) → o ∉ B :=
        fun o op hpo hoB => hhitB ⟨o, hoB, op, hpo⟩
      have hcomm := blockSwap_commute_outside R β C' hβ.nodup (fun p hp => (hβ.mem_iff p).1 hp)
        hcov' (fun hsS => hcov'.sub_P s hsS hsQ) hnotB
      rw [hcomm] at hnot_k1 ⊢
      have hnoNeg : ¬ CanDecideQ R (R.step (R.exec C' β) s) (!v) := by
        rintro ⟨η, hηQ, q, hqQ, hdec⟩
        exact huni_k.2 ⟨s :: η, (procOnly_cons inQ s η).2 ⟨hsQ, hηQ⟩, q, hqQ, hdec⟩
      have hreach_s : R.Reachable (R.step (R.exec C' β) s) :=
        R.reachable_exec (R.reachable_exec hC'_reach β) [s]
      obtain ⟨t, ht⟩ := hsol.obstructionFree _ hreach_s (procQ0 hn)
      cases hdec : R.decided ((R.exec (R.step (R.exec C' β) s)
          (List.replicate t (procQ0 hn))).procState (procQ0 hn)) with
      | none => simp [hdec] at ht
      | some w =>
        have hcanW : CanDecideQ R (R.step (R.exec C' β) s) w := by
          refine ⟨List.replicate t (procQ0 hn), ?_, procQ0 hn, by simp [inQ, procQ0], hdec⟩
          intro p hp
          have hmem := List.eq_of_mem_replicate hp
          subst hmem
          simp [inQ, procQ0]
        have hwv : w = v := by
          by_contra hne
          have hwneg : w = !v := by cases w <;> cases v <;> simp_all
          exact hnoNeg (hwneg ▸ hcanW)
        exact False.elim (hnot_k1 ⟨hwv ▸ hcanW, hnoNeg⟩)

/-- **Lemma 14 (`r ≥ 1` Guard, `[Ovens23-E3]`):** If `C` is reachable, `Q` is bivalent in `C`,
`C ∼_p C'`, and `p` decides in `r` solo steps from `C'`, then `1 ≤ r`. -/
theorem lemma14_solo_steps_pos {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (hsol : R.SolvesOFBinaryConsensus)
    {C C' : DetConfig R} (hC : R.Reachable C) (hbiv : BivalentQ R C)
    {p : Fin n} (hind : C.procState p = C'.procState p)
    {r : ℕ} (hdec : (R.decided ((R.exec C' (List.replicate r p)).procState p)).isSome) :
    1 ≤ r := by
  by_contra hlt
  have hr0 : r = 0 := by omega
  subst hr0
  simp only [List.replicate_zero, DetAlgo.exec_nil] at hdec
  cases hdp : R.decided (C'.procState p) with
  | none => simp [hdp] at hdec
  | some u =>
    rw [← hind] at hdp
    exact isUnivalentQ_of_decided R hsol hC hdp hbiv

/-- Minimal solo-terminating step count `r` for process `p` from reachable `C'`. -/
theorem exists_min_solo_term {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (hsol : R.SolvesOFBinaryConsensus)
    {C' : DetConfig R} (hC' : R.Reachable C') (p : Fin n) :
    ∃ r : ℕ,
      (R.decided ((R.exec C' (List.replicate r p)).procState p)).isSome ∧
      ∀ s < r, R.decided ((R.exec C' (List.replicate s p)).procState p) = none := by
  classical
  obtain ⟨t, ht⟩ := hsol.obstructionFree C' hC' p
  let P : ℕ → Prop := fun k => (R.decided ((R.exec C' (List.replicate k p)).procState p)).isSome
  have hex : ∃ k, P k := ⟨t, ht⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro s hs
  have hnot := Nat.find_min hex hs
  cases h : R.decided ((R.exec C' (List.replicate s p)).procState p) with
  | none => rfl
  | some u => exact False.elim (hnot (by simp [P, h]))

/-- Helper: equal process state and equal accessed-object value yield equal `stepEvent`. -/
private theorem stepEvent_eq_of_val_eq {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    {C₁ C₂ : DetConfig R} {p : Fin n}
    (hst : C₁.procState p = C₂.procState p)
    (hval : ∀ o op, poisedOp R C₂ p = some (o, op) → C₁.objVal o = C₂.objVal o) :
    R.stepEvent C₁ p = R.stepEvent C₂ p := by
  unfold DetAlgo.stepEvent
  rw [hst]
  cases hdec : R.decided (C₂.procState p) with
  | some _ => rfl
  | none =>
    cases hact : R.nextAct p (C₂.procState p) with
    | none => rfl
    | some act =>
      rcases act with ⟨o, op⟩
      have hv : C₁.objVal o = C₂.objVal o :=
        hval o op (by unfold poisedOp; simp [hdec, hact])
      simp [hv]

/-- **Lemma 14 (Ovens 2023, repaired `(Q ∪ P_i)`-only scope `[Ovens23-E3]`):**
Given `p_i = procPi hi ∈ P_i` (`i + 2 < n`), reachable `C, C'` with `Q` bivalent in `C` and
`C ∼_{p_i} C'`, and `p_i`'s minimal solo-terminating execution `δ = replicate r p_i` from `C'`
(`1 ≤ r`), there exists `j < r` satisfying Part (a) (`(Q ∪ P_i)`-only bivalent indistinguishable
prefixes for all `j' ≤ j`), the universal `(Q ∪ P_i)`-only univalence at `j + 1`, Part (b), and
Part (c). -/
theorem lemma14_critical_prefix {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (hsol : R.SolvesOFBinaryConsensus)
    {i : ℕ} (hi : i + 2 < n)
    {C C' : DetConfig R} (hC : R.Reachable C) (hC' : R.Reachable C')
    (hbiv : BivalentQ R C) (hind : C.procState (procPi hi) = C'.procState (procPi hi)) :
    ∃ (r j : ℕ), 1 ≤ r ∧ j < r ∧
      (R.decided ((R.exec C' (List.replicate r (procPi hi))).procState (procPi hi))).isSome ∧
      (∀ s < r, R.decided ((R.exec C' (List.replicate s (procPi hi))).procState
        (procPi hi)) = none) ∧
      (∀ j' ≤ j, ∃ α : List (Fin n),
        ProcOnly (inQorPi i) α ∧
        BivalentQ R (R.exec C α) ∧
        R.traceOfProc (procPi hi) C α =
          R.traceOfProc (procPi hi) C' (List.replicate j' (procPi hi))) ∧
      (∀ α : List (Fin n),
        ProcOnly (inQorPi i) α →
        R.traceOfProc (procPi hi) C α =
          R.traceOfProc (procPi hi) C' (List.replicate (j + 1) (procPi hi)) →
        IsUnivalentQ R (R.exec C α)) ∧
      (∀ (α_j lam : List (Fin n)),
        ProcOnly (inQorPi i) α_j →
        R.traceOfProc (procPi hi) C α_j =
          R.traceOfProc (procPi hi) C' (List.replicate j (procPi hi)) →
        ProcOnly (inQorPi (i + 1)) lam →
        (∀ B op, poisedOp R (R.exec C' (List.replicate j (procPi hi))) (procPi hi) =
            some (B, op) →
          (R.exec (R.exec C α_j) lam).objVal B =
            (R.exec C' (List.replicate j (procPi hi))).objVal B) →
        IsUnivalentQ R (R.step (R.exec (R.exec C α_j) lam) (procPi hi))) ∧
      (∀ (α_j lam1 lam2 : List (Fin n)),
        ProcOnly (inQorPi i) α_j →
        R.traceOfProc (procPi hi) C α_j =
          R.traceOfProc (procPi hi) C' (List.replicate j (procPi hi)) →
        ProcOnly (inQorPi (i + 1)) lam1 →
        ProcOnly (inQorPi (i + 1)) lam2 →
        (∀ B op, poisedOp R (R.exec C' (List.replicate j (procPi hi))) (procPi hi) =
            some (B, op) →
          (R.exec C' (List.replicate j (procPi hi))).objVal B =
            (R.step (R.exec C' (List.replicate j (procPi hi))) (procPi hi)).objVal B ∧
          (R.exec (R.exec C α_j) lam1).objVal B =
            (R.exec C' (List.replicate j (procPi hi))).objVal B) →
        IsUnivalentQ R (R.exec (R.exec C α_j) (lam1 ++ lam2))) := by
  classical
  let pi := procPi hi
  obtain ⟨r, hr_dec, hr_min⟩ := exists_min_solo_term R hsol hC' pi
  have hr_pos : 1 ≤ r := lemma14_solo_steps_pos R hsol hC hbiv hind hr_dec
  let HasBiv : ℕ → Prop := fun s =>
    ∃ α : List (Fin n), ProcOnly (inQorPi i) α ∧ BivalentQ R (R.exec C α) ∧
      R.traceOfProc pi C α = R.traceOfProc pi C' (List.replicate s pi)
  have h0 : HasBiv 0 := ⟨[], procOnly_nil _, hbiv, rfl⟩
  have hnot_r : ¬ HasBiv r := by
    rintro ⟨α, _, hbiv_α, htr⟩
    have hst := R.exec_procState_eq_of_trace_eq hind htr
    cases hdp : R.decided ((R.exec C' (List.replicate r pi)).procState pi) with
    | none => simp [hdp] at hr_dec
    | some u =>
      rw [← hst] at hdp
      exact isUnivalentQ_of_decided R hsol (R.reachable_exec hC α) hdp hbiv_α
  have hex_not : ∃ s, ¬ HasBiv s := ⟨r, hnot_r⟩
  let s₀ := Nat.find hex_not
  have hs₀_not : ¬ HasBiv s₀ := Nat.find_spec hex_not
  have hs₀_le : s₀ ≤ r := Nat.find_le hnot_r
  have hs₀_pos : 1 ≤ s₀ := by
    by_contra hlt
    have hs0 : s₀ = 0 := by omega
    exact hs₀_not (hs0 ▸ h0)
  let j := s₀ - 1
  have hjr : j < r := by omega
  have hpartA : ∀ j' ≤ j, HasBiv j' := by
    intro j' hj'
    by_contra hnj'
    exact Nat.find_min hex_not (show j' < s₀ by omega) hnj'
  have hnot_j1 : ¬ HasBiv (j + 1) := by
    have : j + 1 = s₀ := by omega
    rw [this]; exact hs₀_not
  have hpi_in_QPi : inQorPi i pi := Or.inr (show i + 2 ≤ pi.val by simp [pi, procPi])
  have hQPi1_sub : ∀ p : Fin n, inQorPi (i + 1) p → inQorPi i p := by
    intro p hp
    rcases hp with hq | hp
    · exact Or.inl hq
    · exact Or.inr (by unfold inPi at hp ⊢; omega)
  have hpi_not_QPi1 : ¬ inQorPi (i + 1) pi := by
    rintro (hq | hp)
    · unfold inQ at hq; simp [pi, procPi] at hq
    · unfold inPi at hp; simp [pi, procPi] at hp
  have huniv_j1 : ∀ α : List (Fin n), ProcOnly (inQorPi i) α →
      R.traceOfProc pi C α = R.traceOfProc pi C' (List.replicate (j + 1) pi) →
      IsUnivalentQ R (R.exec C α) := fun α hα htr hbiv_α => hnot_j1 ⟨α, hα, hbiv_α, htr⟩
  have hrep_succ : List.replicate (j + 1) pi = List.replicate j pi ++ [pi] :=
    List.replicate_succ'
  have hpartB : ∀ (α_j lam : List (Fin n)),
      ProcOnly (inQorPi i) α_j →
      R.traceOfProc pi C α_j = R.traceOfProc pi C' (List.replicate j pi) →
      ProcOnly (inQorPi (i + 1)) lam →
      (∀ B op, poisedOp R (R.exec C' (List.replicate j pi)) pi = some (B, op) →
        (R.exec (R.exec C α_j) lam).objVal B = (R.exec C' (List.replicate j pi)).objVal B) →
      IsUnivalentQ R (R.step (R.exec (R.exec C α_j) lam) pi) := by
    intro α_j lam hα_j htr_j hlam hval_eq
    have hpi_not_lam : pi ∉ lam := fun h => hpi_not_QPi1 (hlam pi h)
    have hst_j : (R.exec C α_j).procState pi = (R.exec C' (List.replicate j pi)).procState pi :=
      R.exec_procState_eq_of_trace_eq hind htr_j
    have hst_lam : (R.exec (R.exec C α_j) lam).procState pi =
        (R.exec C' (List.replicate j pi)).procState pi := by
      rw [R.exec_procState_of_not_mem _ lam hpi_not_lam, hst_j]
    have hev_eq : R.stepEvent (R.exec (R.exec C α_j) lam) pi =
        R.stepEvent (R.exec C' (List.replicate j pi)) pi :=
      stepEvent_eq_of_val_eq R hst_lam hval_eq
    have hα_full : ProcOnly (inQorPi i) (α_j ++ lam ++ [pi]) := by
      rw [procOnly_append, procOnly_append]
      exact ⟨⟨hα_j, procOnly_mono hQPi1_sub hlam⟩, by simp [hpi_in_QPi]⟩
    have htr_full : R.traceOfProc pi C (α_j ++ lam ++ [pi]) =
        R.traceOfProc pi C' (List.replicate (j + 1) pi) := by
      rw [hrep_succ, R.traceOfProc_append, R.traceOfProc_append,
          R.traceOfProc_append, htr_j,
          R.traceOfProc_of_not_mem pi _ lam hpi_not_lam, List.append_nil, R.exec_append]
      congr 1
      simp only [DetAlgo.traceOfProc, ↓reduceIte, hev_eq]
    have huni := huniv_j1 (α_j ++ lam ++ [pi]) hα_full htr_full
    simpa [R.exec_append] using huni
  have hpartC : ∀ (α_j lam1 lam2 : List (Fin n)),
      ProcOnly (inQorPi i) α_j →
      R.traceOfProc pi C α_j = R.traceOfProc pi C' (List.replicate j pi) →
      ProcOnly (inQorPi (i + 1)) lam1 →
      ProcOnly (inQorPi (i + 1)) lam2 →
      (∀ B op, poisedOp R (R.exec C' (List.replicate j pi)) pi = some (B, op) →
        (R.exec C' (List.replicate j pi)).objVal B =
          (R.step (R.exec C' (List.replicate j pi)) pi).objVal B ∧
        (R.exec (R.exec C α_j) lam1).objVal B =
          (R.exec C' (List.replicate j pi)).objVal B) →
      IsUnivalentQ R (R.exec (R.exec C α_j) (lam1 ++ lam2)) := by
    intro α_j lam1 lam2 hα_j htr_j hlam1 hlam2 hspec
    have hpi_not_1 : pi ∉ lam1 := fun h => hpi_not_QPi1 (hlam1 pi h)
    have hpi_not_2 : pi ∉ lam2 := fun h => hpi_not_QPi1 (hlam2 pi h)
    have hst_j : (R.exec C α_j).procState pi = (R.exec C' (List.replicate j pi)).procState pi :=
      R.exec_procState_eq_of_trace_eq hind htr_j
    let C₁ := R.exec (R.exec C α_j) lam1
    have hst_1 : C₁.procState pi = (R.exec C' (List.replicate j pi)).procState pi := by
      rw [R.exec_procState_of_not_mem _ lam1 hpi_not_1, hst_j]
    have hev_eq : R.stepEvent C₁ pi = R.stepEvent (R.exec C' (List.replicate j pi)) pi :=
      stepEvent_eq_of_val_eq R hst_1 (fun B op hpo => (hspec B op hpo).2)
    have hval_unch : ∀ o : Fin numObj, (R.step C₁ pi).objVal o = C₁.objVal o := by
      intro o
      rw [objVal_step_readableSwap, poisedOp_eq_of_procState_eq R hst_1]
      cases hpo : poisedOp R (R.exec C' (List.replicate j pi)) pi with
      | none => rfl
      | some p_op =>
        rcases p_op with ⟨B, op⟩
        cases op with
        | read => rfl
        | swap w =>
          by_cases hoB : o = B
          · subst hoB
            have ⟨hunch, hveq⟩ := hspec o (.swap w) hpo
            have hstep' : (R.step (R.exec C' (List.replicate j pi)) pi).objVal o = w := by
              rw [objVal_step_readableSwap, hpo]
              simp only [↓reduceIte]
              rfl
            rw [hstep'] at hunch
            simp only [↓reduceIte]
            exact hunch.symm.trans hveq.symm
          · simp [hoB]
    have hrep2 := R.exec_indist_all_obj C₁ (R.step C₁ pi) lam2 (P := inQorPi (i + 1))
      (fun q hq => (R.step_procState_ne C₁ pi (fun heq => hpi_not_QPi1 (heq ▸ hq))).symm)
      (funext fun o => (hval_unch o).symm) hlam2
    have hα_full : ProcOnly (inQorPi i) (α_j ++ lam1 ++ [pi] ++ lam2) := by
      rw [procOnly_append, procOnly_append, procOnly_append]
      exact ⟨⟨⟨hα_j, procOnly_mono hQPi1_sub hlam1⟩, by simp [hpi_in_QPi]⟩,
        procOnly_mono hQPi1_sub hlam2⟩
    have htr_full : R.traceOfProc pi C (α_j ++ lam1 ++ [pi] ++ lam2) =
        R.traceOfProc pi C' (List.replicate (j + 1) pi) := by
      rw [hrep_succ, R.traceOfProc_append, R.traceOfProc_append,
          R.traceOfProc_append, R.traceOfProc_append, htr_j,
          R.traceOfProc_of_not_mem pi _ lam1 hpi_not_1,
          R.traceOfProc_of_not_mem pi _ lam2 hpi_not_2,
          List.append_nil, List.append_nil]
      congr 1
      have hC1_eq : R.exec C (α_j ++ lam1) = C₁ := R.exec_append C α_j lam1
      rw [hC1_eq]
      simp only [DetAlgo.traceOfProc, ↓reduceIte, hev_eq]
    have huni_full : IsUnivalentQ R (R.exec (R.step C₁ pi) lam2) := by
      have h := huniv_j1 (α_j ++ lam1 ++ [pi] ++ lam2) hα_full htr_full
      simpa [C₁, R.exec_append] using h
    rw [R.exec_append]
    intro hbiv_end
    apply huni_full
    exact bivalentQ_of_indist R (fun q hq => hrep2.1 q (Or.inl hq))
      (fun o => congrFun hrep2.2 o) hbiv_end
  exact ⟨r, j, hr_pos, hjr, hr_dec, hr_min, hpartA, huniv_j1, hpartB, hpartC⟩

end ReadableSwapSection5Core

end PNP.Ovens23SwapModelCore
