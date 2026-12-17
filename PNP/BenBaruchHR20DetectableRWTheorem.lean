/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import PNP.BenBaruchHR20RecoverableModelCore
import PNP.IRT22AnonElectionModelCore
import PNP.ChenWei16RegisterModelCore
import PNP.AspnesHT18AbortableLockCore

/-!
# Wait-Free Bounded-Space Detectable RW Algorithm (BBHR 2020, Section 3)

Formalizes Algorithm 1 (`alg1DetectableRW`), wait-freedom (`BoundedWaitFree` with bound `N + 14`),
durable linearizability and detectability (`DLinAndDetectable`, `Lemma 1`), `SharedStep` space
bounds (`≤ 1 + N * (N * 2)`), and machine-verified counterexamples + repairs for the published
PODC 2020 pseudocode bugs (`[BBHR20-E1]`, `[BBHR20-P2-1]`, `[BBHR20-P2-2]`):
- Ohad Ben-Baruch, Danny Hendler, and Matan Rusanovsky,
  *"Upper and Lower Bounds on the Space Complexity of Detectable Objects"*,
  `arXiv:2002.11378v1` (Feb 2020) / *PODC 2020* (`https://doi.org/10.1145/3382734.3405725`).
-/

set_option autoImplicit false

namespace PNP.BenBaruchHR20DetectableRWTheorem

open PNP.BenBaruchHR20RecoverableModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.AspnesHT18AbortableLockCore

/-! ## Section 1: Algorithm 1 — Wait-Free Bounded-Space Detectable Read/Write Object -/

section Algorithm1

/-- Shared non-volatile memory state for Algorithm 1 (`[BBHR20-E1]` sentinel `Option (Fin N)`):
`regR` holds `(val, writerOpt, toggleBit)` and `arrA` holds `A[N][N][2]`. -/
structure Alg1Shared (N : ℕ) (Val : Type) where
  regR : Val × Option (Fin N) × Bool -- Shared register `R = ⟨v, q?, b⟩`, initially `(vInit, none, false)`.
  arrA : Fin N → Fin N → Bool → Bool -- Toggle-bit array `A[i][q][b]`, initially all `false`.

/-- Per-process private non-volatile memory for Algorithm 1: `rd`, `toggle` (`T_p`),
checkpoint `cp` (`Ann_p.CP`), and persisted result `result` (`Ann_p.result`). -/
structure Alg1Priv (N : ℕ) (Val : Type) where
  rd : Option (Bool × Val × Option (Fin N) × Bool) -- Recovery descriptor `RD_p`.
  toggle : Bool -- Alternating toggle-bit selector `T_p`, initially `false`.
  cp : ℕ -- Checkpoint field `Ann_p.CP`, reset to `0` by caller on invocation.
  result : Option (RWOutcome Val) -- Persisted response `Ann_p.result`, reset to `none` by caller.
  deriving DecidableEq

/-- Per-process volatile local variables for Algorithm 1 (reset on crash). -/
structure Alg1Local (N : ℕ) (Val : Type) where
  qval : Val -- Value component read from `R` in line 1 (`qval`).
  mq : Option (Fin N) -- Writer component read from `R` in line 1 (`mq`), or `none` for sentinel.
  qtoggle : Bool -- Toggle component read from `R` in line 1 (`qtoggle`).
  mtoggle : Bool -- Toggle index read from `T_p` in line 3 (`mtoggle`).
  r2 : Val × Option (Fin N) × Bool -- Second read of `R` in line 5 or recovery line 20a.
  hasRD : Bool -- Whether `RD_p` was populated (`some`) upon recovery.
  readRes : Val -- Value read by `Read`.
  deriving DecidableEq, Repr

/-- Control locations (program counter) for repaired Algorithm 1. Notice `wrReadR` strictly
precedes `wrReadA q` (`[BBHR20-P2-1]`). -/
inductive Alg1PC (N : ℕ)
  | wReadR1 | wResetA | wReadT | wWriteRD | wReadR2 | wSetCP1 | wWriteR | wSetCP2 | wSetA (idx : Fin N)
  | wFlipT | wSetRes | wRet | wrReadRD | wrCheckRes | wrCheckCP | wrReadR | wrReadA (q : Fin N)
  | wrSetCP2 | wrSetA (idx : Fin N) | wrFlipT | wrSetRes | wrRetAck | wrRetFail
  | rReadR | rSetRes | rRet | rrCheckRes
  deriving DecidableEq, Repr

/-- Program phase wrapper with uniform operation/recovery entry points. -/
inductive Alg1Phase (N : ℕ)
  | opEntry | recEntry | body (pc : Alg1PC N)
  deriving DecidableEq, Repr

/-- Step transition of normal operations (`Write` and `Read`) in repaired Algorithm 1. -/
def alg1OpStep {N : ℕ} {Val : Type} [DecidableEq Val] (p : Fin N) (op : RWOp Val) (_ : Unit)
    (pc : Alg1PC N) (loc : Alg1Local N Val) :
    StepAction (Alg1Shared N Val) (Alg1Priv N Val) (Alg1Local N Val) (Alg1PC N) (RWOutcome Val) :=
  match op with
  | .write val =>
      match pc with
      | .wReadR1 => .shared fun sh l =>
          let (qv, mq, qt) := sh.regR; (sh, { l with qval := qv, mq := mq, qtoggle := qt }, .wResetA)
      | .wResetA => match loc.mq with
        | some q => .shared fun sh l => ({ sh with arrA := fun i j b =>
            if i = p ∧ j = q ∧ b = !l.qtoggle then false else sh.arrA i j b }, l, .wReadT)
        | none => .localStep fun l => (l, .wReadT)
      | .wReadT => .priv fun pv l => (pv, { l with mtoggle := pv.toggle }, .wWriteRD)
      | .wWriteRD => .priv fun pv l => ({ pv with rd := some (l.mtoggle, l.qval, l.mq, l.qtoggle) }, l, .wReadR2)
      | .wReadR2 => .shared fun sh l => if sh.regR = (l.qval, l.mq, l.qtoggle)
          then (sh, { l with r2 := sh.regR }, .wSetCP1) else (sh, { l with r2 := sh.regR }, .wSetCP2)
      | .wSetCP1 => .priv fun pv l => ({ pv with cp := 1 }, l, .wWriteR)
      | .wWriteR => .shared fun sh l => ({ sh with regR := (val, some p, l.mtoggle) }, l, .wSetCP2)
      | .wSetCP2 => .priv fun pv l => ({ pv with cp := 2 }, l, .wSetA ⟨0, p.pos⟩)
      | .wSetA idx => .shared fun sh l =>
          let sh' := { sh with arrA := fun i j b =>
            if i = idx ∧ j = p ∧ b = l.mtoggle then true else sh.arrA i j b }
          if h : idx.val + 1 < N then (sh', l, .wSetA ⟨idx.val + 1, h⟩) else (sh', l, .wFlipT)
      | .wFlipT => .priv fun pv l => ({ pv with toggle := !l.mtoggle }, l, .wSetRes)
      | .wSetRes => .priv fun pv l => ({ pv with result := some .writeAck }, l, .wRet)
      | .wRet => .ret fun _ => .writeAck
      | _ => .ret fun _ => .writeAck
  | .read =>
      match pc with
      | .rReadR => .shared fun sh l => (sh, { l with readRes := sh.regR.1 }, .rSetRes)
      | .rSetRes => .priv fun pv l => ({ pv with result := some (.readVal l.readRes) }, l, .rRet)
      | .rRet => .ret fun l => .readVal l.readRes
      | _ => .ret fun l => .readVal l.readRes

/-- Entry PC for normal operations in Algorithm 1. -/
def alg1OpInitPC {N : ℕ} {Val : Type} : RWOp Val → Alg1PC N
  | .write _ => .wReadR1 | .read => .rReadR

/-- Step transition of recovery (`Write.Recover` and `Read.Recover`) in repaired Algorithm 1,
enforcing `wrReadR` strictly before `wrReadA` (`[BBHR20-P2-1]`) and `Option (Fin N)` sentinel
handling (`[BBHR20-E1]`). -/
def alg1RecStep {N : ℕ} {Val : Type} [DecidableEq Val] (p : Fin N) (op : RWOp Val) (_ : Unit)
    (pc : Alg1PC N) (_loc : Alg1Local N Val) :
    StepAction (Alg1Shared N Val) (Alg1Priv N Val) (Alg1Local N Val) (Alg1PC N)
      (RecOutcome (RWOutcome Val)) :=
  match op with
  | .write _ =>
      match pc with
      | .wrReadRD => .priv fun pv l => match pv.rd with
          | some (mt, qv, mq, qt) =>
              (pv, { l with mtoggle := mt, qval := qv, mq := mq, qtoggle := qt, hasRD := true }, .wrCheckRes)
          | none => (pv, { l with hasRD := false }, .wrCheckRes)
      | .wrCheckRes => .priv fun pv l => match pv.result with
          | some _ => (pv, l, .wrRetAck) | none => (pv, l, .wrCheckCP)
      | .wrCheckCP => .priv fun pv l => if pv.cp == 0 then (pv, l, .wrRetFail)
          else if pv.cp == 1 then if l.hasRD then (pv, l, .wrReadR) else (pv, l, .wrRetFail)
          else if l.hasRD then (pv, l, .wrSetCP2) else (pv, l, .wrRetFail)
      | .wrReadR => .shared fun sh l => if sh.regR = (l.qval, l.mq, l.qtoggle)
          then match l.mq with | none => (sh, l, .wrRetFail) | some q => (sh, l, .wrReadA q)
          else (sh, l, .wrSetCP2)
      | .wrReadA q => .shared fun sh l =>
          if sh.arrA p q (!l.qtoggle) = false then (sh, l, .wrRetFail) else (sh, l, .wrSetCP2)
      | .wrSetCP2 => .priv fun pv l => ({ pv with cp := 2 }, l, .wrSetA ⟨0, p.pos⟩)
      | .wrSetA idx => .shared fun sh l =>
          let sh' := { sh with arrA := fun i j b =>
            if i = idx ∧ j = p ∧ b = l.mtoggle then true else sh.arrA i j b }
          if h : idx.val + 1 < N then (sh', l, .wrSetA ⟨idx.val + 1, h⟩) else (sh', l, .wrFlipT)
      | .wrFlipT => .priv fun pv l => ({ pv with toggle := !l.mtoggle }, l, .wrSetRes)
      | .wrSetRes => .priv fun pv l => ({ pv with result := some .writeAck }, l, .wrRetAck)
      | .wrRetAck => .ret fun _ => .ok .writeAck
      | .wrRetFail => .ret fun _ => .fail
      | _ => .ret fun _ => .fail
  | .read =>
      match pc with
      | .rrCheckRes => .priv fun pv l => match pv.result with
          | some (.readVal v) => (pv, { l with readRes := v }, .rRet) | _ => (pv, l, .rReadR)
      | .rReadR => .shared fun sh l => (sh, { l with readRes := sh.regR.1 }, .rSetRes)
      | .rSetRes => .priv fun pv l => ({ pv with result := some (.readVal l.readRes) }, l, .rRet)
      | .rRet => .ret fun l => .ok (.readVal l.readRes)
      | _ => .ret fun _ => .fail

/-- Lift a `StepAction` on `Alg1PC N` into `Alg1Phase N`. -/
def liftAlg1Action {Shared Priv Local RespOut : Type} {N : ℕ} :
    StepAction Shared Priv Local (Alg1PC N) RespOut → StepAction Shared Priv Local (Alg1Phase N) RespOut
  | .shared fn => .shared fun sh l => let (s', l', c') := fn sh l; (s', l', .body c')
  | .priv fn => .priv fun pv l => let (p', l', c') := fn pv l; (p', l', .body c')
  | .localStep fn => .localStep fun l => let (l', c') := fn l; (l', .body c')
  | .ret res => .ret res

/-- Parameterized constructor for Algorithm 1 variants with custom initial shared state, local
variables, and recovery step body. -/
def alg1With (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val)
    (initSh : Alg1Shared N Val) (initLoc : Alg1Local N Val)
    (recBody : Fin N → RWOp Val → Unit → Alg1PC N → Alg1Local N Val →
      StepAction (Alg1Shared N Val) (Alg1Priv N Val) (Alg1Local N Val) (Alg1PC N)
        (RecOutcome (RWOutcome Val))) : RecImpl N (rwAbsObj Val vInit) :=
  { Shared := Alg1Shared N Val, PrivNVM := Alg1Priv N Val, Local := Alg1Local N Val
    PC := Alg1Phase N, Arg := Unit, initShared := initSh
    initPrivNVM := { rd := none, toggle := false, cp := 0, result := none }, initLocal := initLoc
    opInitPC := .opEntry, recInitPC := .recEntry, onInvokeShared := fun _ _ _ sh => sh
    onInvokePriv := fun _ _ _ pv => { pv with cp := 0, result := none }
    opStep := fun p op _ ph loc =>
      let pc := match ph with | .opEntry => alg1OpInitPC op | .recEntry => alg1OpInitPC op | .body c => c
      liftAlg1Action (alg1OpStep p op () pc loc)
    recStep := fun p op _ ph loc =>
      let pc := match ph with
        | .opEntry => match op with | .write _ => .wrReadRD | .read => .rrCheckRes
        | .recEntry => match op with | .write _ => .wrReadRD | .read => .rrCheckRes
        | .body c => c
      liftAlg1Action (recBody p op () pc loc) }

/-- Repaired **Algorithm 1** (`RecImpl` of `rwAbsObj Val vInit`):
uses `Option (Fin N)` sentinel (`R_init = (vInit, none, false)`) and sequential Line 20 evaluation
(`wrReadR` strictly before `wrReadA`). -/
def alg1DetectableRW (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) :
    RecImpl N (rwAbsObj Val vInit) :=
  alg1With N Val vInit { regR := (vInit, none, false), arrA := fun _ _ _ => false }
    { qval := vInit, mq := none, qtoggle := false, mtoggle := false,
      r2 := (vInit, none, false), hasRD := false, readRes := vInit } alg1RecStep

/-- Shared object identifiers for Algorithm 1 (`regR` or an entry of `A[N][N][2]`), giving
allocate-on-use space bound `≤ 1 + 2 * N * N`. -/
inductive Alg1Obj (N : ℕ)
  | regR | arrA (i j : Fin N) (b : Bool)
  deriving DecidableEq

/-- `Fintype` equivalence for `Alg1Obj N`. -/
def alg1ObjEquiv (N : ℕ) : Alg1Obj N ≃ Unit ⊕ (Fin N × Fin N × Bool) where
  toFun | .regR => .inl () | .arrA i j b => .inr (i, j, b)
  invFun | .inl () => .regR | .inr (i, j, b) => .arrA i j b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨_, _, _⟩ <;> rfl

/-- Finite type instance on `Alg1Obj N`. -/
instance instFintypeAlg1Obj (N : ℕ) : Fintype (Alg1Obj N) :=
  Fintype.ofEquiv (Unit ⊕ (Fin N × Fin N × Bool)) (alg1ObjEquiv N).symm

/-- Exact object count of Algorithm 1: `1 + N * N * 2` bounded base objects. -/
theorem fintype_card_alg1Obj (N : ℕ) : Fintype.card (Alg1Obj N) = 1 + N * (N * 2) := by
  rw [Fintype.card_congr (alg1ObjEquiv N)]; simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Equivalence between `Alg1Shared N Val` and its product decomposition. -/
def alg1SharedEquiv (N : ℕ) (Val : Type) :
    Alg1Shared N Val ≃ (Val × Option (Fin N) × Bool) × (Fin N × Fin N × Bool → Bool) where
  toFun s := (s.regR, fun k => s.arrA k.1 k.2.1 k.2.2)
  invFun x := { regR := x.1, arrA := fun i j b => x.2 (i, j, b) }
  left_inv s := by cases s; rfl
  right_inv x := by cases x; rfl

/-- Finite instance on `Alg1Shared N Val`. -/
instance instFintypeAlg1Shared (N : ℕ) (Val : Type) [Fintype Val] : Fintype (Alg1Shared N Val) :=
  Fintype.ofEquiv _ (alg1SharedEquiv N Val).symm

/-- Exact state count of `Alg1Shared N Val`: `O(log N + N^2)` bits alongside `Val`. -/
theorem fintype_card_alg1Shared (N : ℕ) (Val : Type) [Fintype Val] :
    Fintype.card (Alg1Shared N Val) = Fintype.card Val * ((N + 1) * 2) * 2 ^ (N * (N * 2)) := by
  rw [Fintype.card_congr (alg1SharedEquiv N Val)]
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, mul_assoc]

/-- Step-level shared-object classifier for `alg1DetectableRW`, extracting `SharedStep`s for
`AspnesHT18AbortableLockCore.allocateOnUseSpace`. -/
def alg1ClassifyShared {N : ℕ} {Val : Type} (p : Fin N) (op : RWOp Val) (_ : Unit)
    (isRec : Bool) (ph : Alg1Phase N) (loc : Alg1Local N Val) : Option (Alg1Obj N × OpKind) :=
  let pc := match ph with
    | .opEntry => alg1OpInitPC op
    | .recEntry => match op with | .write _ => .wrReadRD | .read => .rrCheckRes
    | .body c => c
  if !isRec then match op, pc with
    | .write _, .wReadR1 | .write _, .wReadR2 => some (.regR, .read)
    | .write _, .wResetA => match loc.mq with | some q => some (.arrA p q (!loc.qtoggle), .update) | none => none
    | .write _, .wWriteR => some (.regR, .update)
    | .write _, .wSetA idx => some (.arrA idx p loc.mtoggle, .update)
    | .read, .rReadR => some (.regR, .read) | _, _ => none
  else match op, pc with
    | .write _, .wrReadR => some (.regR, .read)
    | .write _, .wrReadA q => some (.arrA p q (!loc.qtoggle), .read)
    | .write _, .wrSetA idx => some (.arrA idx p loc.mtoggle, .update)
    | .read, .rReadR => some (.regR, .read) | _, _ => none

/-- Allocate-on-use space of any `alg1DetectableRW` execution is bounded by `1 + N * (N * 2)`. -/
theorem alg1_allocateOnUseSpace_le {N : ℕ} {Val : Type} [DecidableEq Val] (vInit : Val)
    (st : ExecState (alg1DetectableRW N Val vInit)) (s : List (SchedEvent N (RWOp Val) Unit)) :
    allocateOnUseSpace (execSharedSteps (alg1DetectableRW N Val vInit) alg1ClassifyShared st s) ≤
      1 + N * (N * 2) := by
  rw [← fintype_card_alg1Obj N]; exact allocateOnUseSpace_execSharedSteps_le _ alg1ClassifyShared st s

/-! ### Published PODC 2020 Bug Variants and Machine-Verified Counterexamples -/

/-- **Published Buggy Variant (`[BBHR20-E1]` / `[BBHR20-P2-2]`):**
Published Algorithm 1 initializes `R := (vInit, some ⟨0, hN⟩, false)` and `T_0 := false`, omitting
the sentinel writer tag (`none`) and matching `T_0 = 0` with `R.qtoggle = 0`. -/
def alg1Published (N : ℕ) (hN : 0 < N) (Val : Type) [DecidableEq Val] (vInit : Val) :
    RecImpl N (rwAbsObj Val vInit) :=
  alg1With N Val vInit
    { regR := (vInit, some ⟨0, hN⟩, false), arrA := fun _ _ _ => false }
    { qval := vInit, mq := some ⟨0, hN⟩, qtoggle := false, mtoggle := false,
      r2 := (vInit, some ⟨0, hN⟩, false), hasRD := false, readRes := vInit }
    alg1RecStep

/-- Auxiliary Line-20 step body for `alg1AThenR` (`A` read strictly before `R`). -/
def alg1AThenRBody {N : ℕ} {Val : Type} [DecidableEq Val] (p : Fin N) (op : RWOp Val) (_ : Unit)
    (pc : Alg1PC N) (loc : Alg1Local N Val) :
    StepAction (Alg1Shared N Val) (Alg1Priv N Val) (Alg1Local N Val) (Alg1PC N) (RecOutcome (RWOutcome Val)) :=
  match op with
  | .write _ =>
      match pc with
      | .wrCheckCP => .priv fun pv l => if pv.cp == 0 then (pv, l, .wrRetFail)
          else if pv.cp == 1 then if l.hasRD then match l.mq with
            | some q => (pv, l, .wrReadA q) | none => (pv, l, .wrReadR) else (pv, l, .wrRetFail)
          else if l.hasRD then (pv, l, .wrSetCP2) else (pv, l, .wrRetFail)
      | .wrReadA q => .shared fun sh l =>
          if sh.arrA p q (!l.qtoggle) = false then (sh, l, .wrReadR) else (sh, l, .wrSetCP2)
      | .wrReadR => .shared fun sh l =>
          if sh.regR = (l.qval, l.mq, l.qtoggle) then (sh, l, .wrRetFail) else (sh, l, .wrSetCP2)
      | other => alg1RecStep p op () other loc
  | .read => alg1RecStep p op () pc loc

/-- **Evaluation-Order Buggy Variant (`[BBHR20-P2-1]`):**
Uses the `Option (Fin N)` sentinel (`[BBHR20-E1]` repaired), but evaluates Line 20 with
`A[p][q][1 - qtoggle]` read **strictly before** `R` (`A_then_R`). -/
def alg1AThenR (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) : RecImpl N (rwAbsObj Val vInit) :=
  alg1With N Val vInit { regR := (vInit, none, false), arrA := fun _ _ _ => false }
    { qval := vInit, mq := none, qtoggle := false, mtoggle := false,
      r2 := (vInit, none, false), hasRD := false, readRes := vInit } alg1AThenRBody

private def schedWriteSolo {N : ℕ} (p : Fin N) (val nSteps : ℕ) : List (SchedEvent N (RWOp ℕ) Unit) :=
  .inv p (.write val) () :: List.replicate nSteps (.step p)

private def schedReadSolo {N : ℕ} (p : Fin N) : List (SchedEvent N (RWOp ℕ) Unit) :=
  .inv p .read () :: List.replicate 3 (.step p)

private def flatOfArrA {N : ℕ} (f : Fin N → Fin N → Bool → Bool) : List (List (Bool × Bool)) :=
  (List.finRange N).map fun i => (List.finRange N).map fun j => (f i j false, f i j true)

private def flatToArrA {N : ℕ} (rows : List (List (Bool × Bool))) (i j : Fin N) (b : Bool) : Bool :=
  match (rows[i.1]?).bind (fun r => r[j.1]?) with
  | some p => if b then p.2 else p.1
  | none => false

private theorem flatToArrA_ofArrA {N : ℕ} (f : Fin N → Fin N → Bool → Bool) :
    flatToArrA (flatOfArrA f) = f := by
  funext i j b; unfold flatToArrA flatOfArrA
  simp only [List.getElem?_eq_getElem (by simp [i.isLt] : i.1 < ((List.finRange N).map _).length),
    Option.bind_some, List.getElem_map, List.getElem_finRange]
  simp only [List.getElem?_eq_getElem (by simp [j.isLt] : j.1 < ((List.finRange N).map _).length),
    List.getElem_map, List.getElem_finRange]
  cases b <;> rfl

private def flatOfFinFun {N : ℕ} {α : Type} (f : Fin N → α) : List α := (List.finRange N).map f
private def flatToFinFun {N : ℕ} {α : Type} (d : α) (l : List α) (i : Fin N) : α := (l[i.1]?).getD d

private theorem flatToFinFun_ofFinFun {N : ℕ} {α : Type} (d : α) (f : Fin N → α) :
    flatToFinFun d (flatOfFinFun f) = f := by
  funext i; unfold flatToFinFun flatOfFinFun; simp

private structure FlatAlg1 (N : ℕ) where
  regR : ℕ × Option (Fin N) × Bool
  arrA : List (List (Bool × Bool))
  priv : List (Alg1Priv N ℕ)
  localVar : List (Alg1Local N ℕ)
  status : List (ProcStatus (RWOp ℕ) Unit (Alg1Phase N))
  hist : List (OpHistEntry (RWOp ℕ) (RWOutcome ℕ))
  time : ℕ

private abbrev Alg1RecFn (N : ℕ) :=
  Fin N → RWOp ℕ → Unit → Alg1PC N → Alg1Local N ℕ →
    StepAction (Alg1Shared N ℕ) (Alg1Priv N ℕ) (Alg1Local N ℕ) (Alg1PC N) (RecOutcome (RWOutcome ℕ))

private def mkLoc {N : ℕ} (qv : ℕ) (mq : Option (Fin N)) (qt mt : Bool)
    (r2 : ℕ × Option (Fin N) × Bool) (hrd : Bool) (rr : ℕ) : Alg1Local N ℕ :=
  { qval := qv, mq := mq, qtoggle := qt, mtoggle := mt, r2 := r2, hasRD := hrd, readRes := rr }

private def FlatAlg1.ofExec {N : ℕ} (initSh : Alg1Shared N ℕ) (initLoc : Alg1Local N ℕ)
    (recBody : Alg1RecFn N) (st : ExecState (alg1With N ℕ 0 initSh initLoc recBody)) : FlatAlg1 N :=
  ⟨st.cfg.shared.regR, flatOfArrA st.cfg.shared.arrA, flatOfFinFun st.cfg.priv,
   flatOfFinFun st.cfg.localVar, flatOfFinFun st.cfg.status, st.hist, st.time⟩

private def FlatAlg1.toExec {N : ℕ} (initSh : Alg1Shared N ℕ) (initLoc : Alg1Local N ℕ)
    (recBody : Alg1RecFn N) (f : FlatAlg1 N) : ExecState (alg1With N ℕ 0 initSh initLoc recBody) :=
  ⟨⟨{ regR := f.regR, arrA := flatToArrA f.arrA },
    flatToFinFun { rd := none, toggle := false, cp := 0, result := none } f.priv,
    flatToFinFun initLoc f.localVar, flatToFinFun .idle f.status⟩, f.hist, f.time⟩

private theorem flatToExec_ofExec {N : ℕ} (initSh : Alg1Shared N ℕ) (initLoc : Alg1Local N ℕ)
    (recBody : Alg1RecFn N) (st : ExecState (alg1With N ℕ 0 initSh initLoc recBody)) :
    FlatAlg1.toExec initSh initLoc recBody (FlatAlg1.ofExec initSh initLoc recBody st) = st := by
  rcases st with ⟨⟨⟨_, arrA⟩, pv, lc, stt⟩, _, _⟩
  simp only [FlatAlg1.ofExec, FlatAlg1.toExec]; congr 1; congr 1
  · congr 1; exact flatToArrA_ofArrA arrA
  · exact flatToFinFun_ofFinFun _ pv
  · exact flatToFinFun_ofFinFun _ lc
  · exact flatToFinFun_ofFinFun _ stt

private theorem flat_init {N : ℕ} (initSh : Alg1Shared N ℕ) (initLoc : Alg1Local N ℕ)
    (recBody : Alg1RecFn N) (f0 : FlatAlg1 N)
    (h : FlatAlg1.ofExec initSh initLoc recBody (initExecState (alg1With N ℕ 0 initSh initLoc recBody)) = f0) :
    initExecState (alg1With N ℕ 0 initSh initLoc recBody) = FlatAlg1.toExec initSh initLoc recBody f0 := by
  rw [← h, flatToExec_ofExec]

private theorem flat_chunk {N : ℕ} (initSh : Alg1Shared N ℕ) (initLoc : Alg1Local N ℕ)
    (recBody : Alg1RecFn N) (f0 f1 : FlatAlg1 N) (chunk : List (SchedEvent N (RWOp ℕ) Unit))
    (h : (runSched (alg1With N ℕ 0 initSh initLoc recBody)
      (FlatAlg1.toExec initSh initLoc recBody f0) chunk).map
        (FlatAlg1.ofExec initSh initLoc recBody) = some f1) :
    runSched (alg1With N ℕ 0 initSh initLoc recBody) (FlatAlg1.toExec initSh initLoc recBody f0) chunk =
      some (FlatAlg1.toExec initSh initLoc recBody f1) := by
  cases hrun : runSched (alg1With N ℕ 0 initSh initLoc recBody) (FlatAlg1.toExec initSh initLoc recBody f0) chunk with
  | none => simp [hrun] at h
  | some st => simp only [hrun, Option.map_some, Option.some.injEq] at h; rw [← h, flatToExec_ofExec]

private theorem flat_last {N : ℕ} (initSh : Alg1Shared N ℕ) (initLoc : Alg1Local N ℕ)
    (recBody : Alg1RecFn N) (f0 : FlatAlg1 N) (chunk : List (SchedEvent N (RWOp ℕ) Unit))
    (pred : List (OpHistEntry (rwAbsObj ℕ 0).Op (rwAbsObj ℕ 0).Resp) → Bool)
    (h : (match runSched (alg1With N ℕ 0 initSh initLoc recBody)
        (FlatAlg1.toExec initSh initLoc recBody f0) chunk with | some st => pred st.hist | none => false) = true) :
    ∃ st, runSched (alg1With N ℕ 0 initSh initLoc recBody)
      (FlatAlg1.toExec initSh initLoc recBody f0) chunk = some st ∧ pred st.hist = true := by
  cases hrun : runSched (alg1With N ℕ 0 initSh initLoc recBody) (FlatAlg1.toExec initSh initLoc recBody f0) chunk with
  | none => simp [hrun] at h
  | some st => exact ⟨st, rfl, by simpa [hrun] using h⟩

private theorem rwOut_of {hist : List (OpHistEntry (rwAbsObj ℕ 0).Op (rwAbsObj ℕ 0).Resp)}
    {i : ℕ} {exp : RecOutcome (RWOutcome ℕ)} (h : hasOut eqRWOutNat' hist i exp = true)
    (hi : i < hist.length) : hist[i].outcome = some exp :=
  outcome_of_hasOut (fun _ _ h => eqRWOutNat'_eq h) h hi

private theorem rwOp_of {hist : List (OpHistEntry (rwAbsObj ℕ 0).Op (rwAbsObj ℕ 0).Resp)}
    {i : ℕ} {op : RWOp ℕ} (hi : i < hist.length) (h : hasOp eqRWOpNat' hist i op = true) :
    hist[i].op = op :=
  hasOp_eq (fun _ _ h => eqRWOpNat'_eq h) hi h

/-- **`[BBHR20-P2-2]` Minimal `N = 1` Solo Counterexample to Published Algorithm 1:**
With `T_0 = false` and `R_init = (0, some 0, false)`, process `0` runs `Write(0)` through Line 7
(`R := (0, some 0, false)`, `CP := 1`), crashes, and runs `Write.Recover(0)` to completion — yet
`Write.Recover(0)` returns `.fail` even though `p_0` already executed the Line 7 write to `R`! -/
theorem bug_BBHR20_P2_2_alg1Published_solo_n1 :
    let A := alg1Published 1 (by decide) ℕ 0
    let p0 : Fin 1 := 0
    let sched : List (SchedEvent 1 (RWOp ℕ) Unit) :=
      [.inv p0 (.write 0) ()] ++ List.replicate 7 (.step p0) ++
      [.crash, .recover p0] ++ List.replicate 6 (.step p0)
    ∃ st, runSched A (initExecState A) sched = some st ∧
      st.cfg.status p0 = .idle ∧
      (st.hist[0]?).bind OpHistEntry.outcome = some .fail := by
  refine ⟨_, rfl, rfl, rfl⟩

private def e1InitSh : Alg1Shared 3 ℕ := { regR := (0, some 0, false), arrA := fun _ _ _ => false }
private def e1InitLoc : Alg1Local 3 ℕ := mkLoc 0 (some 0) false false (0, some 0, false) false 0
private def e1Arr0 : List (List (Bool × Bool)) := List.replicate 3 (List.replicate 3 (false, false))
private def e1Arr1 : List (List (Bool × Bool)) :=
  List.replicate 3 [(false, false), (true, false), (false, false)]
private def e1F0 : FlatAlg1 3 :=
  ⟨(0, some 0, false), e1Arr0, List.replicate 3 ⟨none, false, 0, none⟩,
   List.replicate 3 e1InitLoc, List.replicate 3 .idle, [], 0⟩
private def e1F1 : FlatAlg1 3 :=
  ⟨(0, some 0, false), e1Arr0,
   [⟨some (false, 0, some 0, false), false, 1, none⟩, ⟨none, false, 0, none⟩, ⟨none, false, 0, none⟩],
   [e1InitLoc, e1InitLoc, e1InitLoc], [.running (.write 0) () 0 (.body .wWriteR), .idle, .idle],
   [⟨0, 0, .write 0, 0, none, none⟩], 7⟩
private def e1F2 : FlatAlg1 3 :=
  ⟨(1, some 1, false), e1Arr1,
   [⟨some (false, 0, some 0, false), false, 1, none⟩,
    ⟨some (false, 0, some 0, false), true, 2, some .writeAck⟩, ⟨none, false, 0, none⟩],
   [e1InitLoc, e1InitLoc, e1InitLoc], [.running (.write 0) () 0 (.body .wWriteR), .idle, .idle],
   [⟨0, 0, .write 0, 0, none, none⟩, ⟨1, 1, .write 1, 7, some (.ok .writeAck), some 22⟩], 22⟩
private def e1F3 : FlatAlg1 3 :=
  ⟨(0, some 0, false), e1Arr1,
   [⟨some (false, 0, some 0, false), false, 1, none⟩,
    ⟨some (false, 0, some 0, false), true, 2, some .writeAck⟩, ⟨none, false, 0, some (.readVal 0)⟩],
   [e1InitLoc, e1InitLoc, e1InitLoc], [.running (.write 0) () 0 (.body .wSetCP2), .idle, .idle],
   [⟨0, 0, .write 0, 0, none, none⟩, ⟨1, 1, .write 1, 7, some (.ok .writeAck), some 22⟩,
    ⟨2, 2, .read, 22, some (.ok (.readVal 1)), some 26⟩,
    ⟨3, 2, .read, 27, some (.ok (.readVal 0)), some 31⟩], 31⟩
private def e1Pred (hist : List (OpHistEntry (rwAbsObj ℕ 0).Op (rwAbsObj ℕ 0).Resp)) : Bool :=
  decide (hist.length = 4) && hasOut eqRWOutNat' hist 0 .fail && hasOut eqRWOutNat' hist 1 (.ok .writeAck) &&
    hasOut eqRWOutNat' hist 2 (.ok (.readVal 1)) && hasOut eqRWOutNat' hist 3 (.ok (.readVal 0)) &&
    rtLe hist 1 2 && rtLe hist 2 3 && hasOp eqRWOpNat' hist 1 (.write 1) &&
    hasOp eqRWOpNat' hist 2 .read && hasOp eqRWOpNat' hist 3 .read

/-- **`[BBHR20-E1]` Concrete `N = 3` Durable-Linearizability/Detectability Counterexample to
Published Algorithm 1:**
`p_0` pauses after `CP := 1`, `p_1` completes `Write(1)`, `p_2` reads `1`, `p_0` executes `wWriteR`
writing `(0, some 0, false)`, `p_2` reads `0`, the system crashes, and `p_0`'s `Write.Recover(0)`
returns `.fail` — refuting `DLinAndDetectable alg1Published`! -/
theorem bug_BBHR20_E1_alg1Published_not_dlin :
    ¬ DLinAndDetectable (alg1Published 3 (by decide) ℕ 0) := by
  intro hdlin
  let c1 : List (SchedEvent 3 (RWOp ℕ) Unit) := [.inv 0 (.write 0) ()] ++ List.replicate 6 (.step 0)
  let sched := c1 ++ ((schedWriteSolo (1 : Fin 3) 1 14) ++
    ((schedReadSolo (2 : Fin 3) ++ [.step 0] ++ schedReadSolo (2 : Fin 3)) ++
      ([.crash, .recover 0] ++ List.replicate 6 (.step 0))))
  have hrun := flat_init e1InitSh e1InitLoc alg1RecStep e1F0 rfl ▸
    runSched_chain (flat_chunk e1InitSh e1InitLoc alg1RecStep e1F0 e1F1 c1 rfl)
      (runSched_chain (flat_chunk e1InitSh e1InitLoc alg1RecStep e1F1 e1F2 (schedWriteSolo (1 : Fin 3) 1 14) rfl)
        (runSched_chain (flat_chunk e1InitSh e1InitLoc alg1RecStep e1F2 e1F3
            (schedReadSolo (2 : Fin 3) ++ [SchedEvent.step 0] ++ schedReadSolo (2 : Fin 3)) rfl)
          (flat_last e1InitSh e1InitLoc alg1RecStep e1F3
            ([SchedEvent.crash, SchedEvent.recover 0] ++ List.replicate 6 (SchedEvent.step 0)) e1Pred rfl)))
  rcases hrun with ⟨st, hsched, hchk⟩; simp only [e1Pred, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, ho0b⟩, ho1b⟩, ho2b⟩, ho3b⟩, hrt12b⟩, hrt23b⟩, hop1b⟩, hop2b⟩, hop3b⟩
  rcases hdlin st ⟨sched, hsched⟩ with ⟨L, hL⟩; have hm := fun j hj => hL.2.2.1 ⟨j, by omega⟩
  have hm0 := hm 0 (by omega); simp only [Fin.getElem_fin, rwOut_of ho0b (by omega)] at hm0
  have hm1 := hm 1 (by omega); simp only [Fin.getElem_fin, rwOut_of ho1b (by omega)] at hm1
  have hm2 := hm 2 (by omega); simp only [Fin.getElem_fin, rwOut_of ho2b (by omega)] at hm2
  have hm3 := hm 3 (by omega); simp only [Fin.getElem_fin, rwOut_of ho3b (by omega)] at hm3
  have hLeq : L = [1, 2, 3] := validLin_unique_3 hL (by omega) (by omega) (by omega) (by decide) (by decide)
    (mem_of_mem_seqEval hm1) (mem_of_mem_seqEval hm2) (mem_of_mem_seqEval hm3)
    (fun x hx => by have := hlen ▸ hL.2.1 x hx; have hx0 : x ≠ 0 := fun h => hm0 (h ▸ hx); simp; omega)
    (rtLe_eq (by omega) (by omega) hrt12b) (rtLe_eq (by omega) (by omega) hrt23b)
  subst hLeq
  rw [seqEval_congr _ (fun j => match j with | 1 => RWOp.write 1 | _ => RWOp.read) _ [1, 2, 3] (fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl <;>
      [simp [List.getElem?_eq_getElem (by omega : 1 < st.hist.length), rwOp_of (by omega) hop1b];
       simp [List.getElem?_eq_getElem (by omega : 2 < st.hist.length), rwOp_of (by omega) hop2b];
       simp [List.getElem?_eq_getElem (by omega : 3 < st.hist.length), rwOp_of (by omega) hop3b]] <;> rfl)] at hm3
  change (3, RWOutcome.readVal 0) ∈
    [(1, RWOutcome.writeAck), (2, RWOutcome.readVal 1), (3, RWOutcome.readVal 1)] at hm3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3; rcases hm3 with h | h | h <;> simp at h

private def p2InitSh : Alg1Shared 2 ℕ := { regR := (0, none, false), arrA := fun _ _ _ => false }
private def p2InitLoc : Alg1Local 2 ℕ := mkLoc 0 none false false (0, none, false) false 0
private def p2F0 : FlatAlg1 2 :=
  ⟨(0, none, false), List.replicate 2 (List.replicate 2 (false, false)),
   List.replicate 2 ⟨none, false, 0, none⟩, List.replicate 2 p2InitLoc, [.idle, .idle], [], 0⟩
private def p2F1 : FlatAlg1 2 :=
  ⟨(1, some 1, false), [[(false, false), (true, false)], [(false, false), (true, false)]],
   [⟨none, false, 0, none⟩, ⟨some (false, 0, none, false), true, 2, some .writeAck⟩],
   [p2InitLoc, p2InitLoc], [.idle, .idle], [⟨0, 1, .write 1, 0, some (.ok .writeAck), some 14⟩], 14⟩
private def p2F2 : FlatAlg1 2 :=
  ⟨(2, some 0, false), [[(false, false), (true, false)], [(false, false), (true, false)]],
   [⟨some (false, 1, some 1, false), false, 1, none⟩, ⟨some (false, 0, none, false), true, 0, some (.readVal 2)⟩],
   [mkLoc 1 (some 1) false false (1, some 1, false) false 0, mkLoc 0 none false false (0, none, false) false 2],
   [.running (.write 2) () 1 (.body .wSetCP2), .idle],
   [⟨0, 1, .write 1, 0, some (.ok .writeAck), some 14⟩, ⟨1, 0, .write 2, 14, none, none⟩,
    ⟨2, 1, .read, 22, some (.ok (.readVal 2)), some 26⟩], 26⟩
private def p2F3 : FlatAlg1 2 :=
  ⟨(2, some 0, false), [[(false, false), (true, false)], [(false, false), (true, false)]],
   [⟨some (false, 1, some 1, false), false, 1, none⟩, ⟨some (true, 2, some 0, false), true, 1, none⟩],
   [mkLoc 1 (some 1) false false (0, none, false) true 0, mkLoc 2 (some 0) false true (2, some 0, false) false 0],
   [.recovering (.write 2) () 1 (.body .wrReadR), .running (.write 3) () 3 (.body .wWriteR)],
   [⟨0, 1, .write 1, 0, some (.ok .writeAck), some 14⟩, ⟨1, 0, .write 2, 14, none, none⟩,
    ⟨2, 1, .read, 22, some (.ok (.readVal 2)), some 26⟩, ⟨3, 1, .write 3, 32, none, none⟩], 39⟩
private def p2F4 : FlatAlg1 2 :=
  ⟨(3, some 1, true), [[(false, false), (true, true)], [(false, false), (false, true)]],
   [⟨some (false, 1, some 1, false), false, 1, none⟩, ⟨some (false, 3, some 1, true), false, 1, none⟩],
   [mkLoc 1 (some 1) false false (0, none, false) true 0, mkLoc 3 (some 1) true false (3, some 1, true) false 0],
   [.recovering (.write 2) () 1 (.body .wrReadR), .running (.write 1) () 4 (.body .wWriteR)],
   [⟨0, 1, .write 1, 0, some (.ok .writeAck), some 14⟩, ⟨1, 0, .write 2, 14, none, none⟩,
    ⟨2, 1, .read, 22, some (.ok (.readVal 2)), some 26⟩,
    ⟨3, 1, .write 3, 32, some (.ok .writeAck), some 46⟩, ⟨4, 1, .write 1, 46, none, none⟩], 53⟩
private def p2Pred (hist : List (OpHistEntry (rwAbsObj ℕ 0).Op (rwAbsObj ℕ 0).Resp)) : Bool :=
  decide (hist.length = 5) && hasOut eqRWOutNat' hist 0 (.ok .writeAck) && hasOut eqRWOutNat' hist 1 .fail &&
    hasOut eqRWOutNat' hist 2 (.ok (.readVal 2)) && hasOut eqRWOutNat' hist 3 (.ok .writeAck) &&
    hasOut eqRWOutNat' hist 4 (.ok .writeAck) && rtLe hist 0 2 && rtLe hist 2 3 && rtLe hist 3 4 &&
    hasOp eqRWOpNat' hist 0 (.write 1) && hasOp eqRWOpNat' hist 2 .read &&
    hasOp eqRWOpNat' hist 3 (.write 3) && hasOp eqRWOpNat' hist 4 (.write 1)

/-- **`[BBHR20-P2-1]` Concrete `N = 2` Evaluation-Order Counterexample (`A_then_R`) WITH Sentinel:**
Even with the `Option (Fin N)` sentinel (`[BBHR20-E1]` applied!), reading `A[0][1][true]` before
`R` in Line 20 causes `Write.Recover(2)` to return `.fail` after `p_1` already observed `2`! -/
theorem bug_BBHR20_P2_1_alg1AThenR_not_dlin :
    ¬ DLinAndDetectable (alg1AThenR 2 ℕ 0) := by
  intro hdlin
  let c2 : List (SchedEvent 2 (RWOp ℕ) Unit) :=
    [.inv 0 (.write 2) ()] ++ List.replicate 7 (.step 0) ++ schedReadSolo (1 : Fin 2)
  let c3 : List (SchedEvent 2 (RWOp ℕ) Unit) :=
    [.crash, .recover 0] ++ List.replicate 4 (.step 0) ++ [.inv 1 (.write 3) ()] ++ List.replicate 6 (.step 1)
  let c4 : List (SchedEvent 2 (RWOp ℕ) Unit) :=
    List.replicate 7 (.step 1) ++ [.inv 1 (.write 1) ()] ++ List.replicate 6 (.step 1)
  let sched :=
    schedWriteSolo (1 : Fin 2) 1 13 ++ (c2 ++ (c3 ++ (c4 ++ (List.replicate 7 (.step 1) ++ [.step 0, .step 0]))))
  have hrun := flat_init p2InitSh p2InitLoc alg1AThenRBody p2F0 rfl ▸
    runSched_chain (flat_chunk p2InitSh p2InitLoc alg1AThenRBody p2F0 p2F1 (schedWriteSolo (1 : Fin 2) 1 13) rfl)
      (runSched_chain (flat_chunk p2InitSh p2InitLoc alg1AThenRBody p2F1 p2F2 c2 rfl)
        (runSched_chain (flat_chunk p2InitSh p2InitLoc alg1AThenRBody p2F2 p2F3 c3 rfl)
          (runSched_chain (flat_chunk p2InitSh p2InitLoc alg1AThenRBody p2F3 p2F4 c4 rfl)
            (flat_last p2InitSh p2InitLoc alg1AThenRBody p2F4
              (List.replicate 7 (SchedEvent.step 1) ++ [SchedEvent.step 0, SchedEvent.step 0]) p2Pred rfl))))
  rcases hrun with ⟨st, hsched, hchk⟩; simp only [p2Pred, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, ho0b⟩, ho1b⟩, ho2b⟩, ho3b⟩, ho4b⟩, hrt02b⟩, hrt23b⟩, hrt34b⟩, hop0b⟩, hop2b⟩, hop3b⟩, hop4b⟩
  have ho0 := rwOut_of ho0b (by omega); have ho1 := rwOut_of ho1b (by omega)
  have ho2 := rwOut_of ho2b (by omega); have ho3 := rwOut_of ho3b (by omega); have ho4 := rwOut_of ho4b (by omega)
  rcases hdlin st ⟨sched, hsched⟩ with ⟨L, hL⟩
  have hm0 := hL.2.2.1 ⟨0, by omega⟩; simp only [Fin.getElem_fin, ho0] at hm0
  have hm1 := hL.2.2.1 ⟨1, by omega⟩; simp only [Fin.getElem_fin, ho1] at hm1
  have hm2 := hL.2.2.1 ⟨2, by omega⟩; simp only [Fin.getElem_fin, ho2] at hm2
  have hm3 := hL.2.2.1 ⟨3, by omega⟩; simp only [Fin.getElem_fin, ho3] at hm3
  have hm4 := hL.2.2.1 ⟨4, by omega⟩; simp only [Fin.getElem_fin, ho4] at hm4
  have hLeq : L = [0, 2, 3, 4] := validLin_unique_4 hL (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (mem_of_mem_seqEval hm0) (mem_of_mem_seqEval hm2)
    (mem_of_mem_seqEval hm3) (mem_of_mem_seqEval hm4)
    (fun x hx => by have := hlen ▸ hL.2.1 x hx; have hx1 : x ≠ 1 := fun h => hm1 (h ▸ hx); simp; omega)
    (rtLe_eq (by omega) (by omega) hrt02b) (rtLe_eq (by omega) (by omega) hrt23b)
    (rtLe_eq (by omega) (by omega) hrt34b)
  subst hLeq
  rw [seqEval_congr _ (fun j => match j with
    | 0 => RWOp.write 1 | 3 => RWOp.write 3 | 4 => RWOp.write 1 | _ => RWOp.read) _ [0, 2, 3, 4] (fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl | rfl <;>
      [simp [List.getElem?_eq_getElem (by omega : 0 < st.hist.length), rwOp_of (by omega) hop0b];
       simp [List.getElem?_eq_getElem (by omega : 2 < st.hist.length), rwOp_of (by omega) hop2b];
       simp [List.getElem?_eq_getElem (by omega : 3 < st.hist.length), rwOp_of (by omega) hop3b];
       simp [List.getElem?_eq_getElem (by omega : 4 < st.hist.length), rwOp_of (by omega) hop4b]] <;> rfl)] at hm2
  change (2, RWOutcome.readVal 2) ∈
    [(0, RWOutcome.writeAck), (2, RWOutcome.readVal 1), (3, RWOutcome.writeAck), (4, RWOutcome.writeAck)] at hm2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2; rcases hm2 with h | h | h | h <;> simp at h

/-- Remaining solo steps until returning (`0` iff `.idle`) for an Algorithm 1 status. -/
def alg1StatusRank (N : ℕ) {Val : Type} : ProcStatus (RWOp Val) Unit (Alg1Phase N) → ℕ
  | .idle => 0
  | .crashed _ _ _ => 1
  | .running (.write _) _ _ .opEntry | .running (.write _) _ _ .recEntry => N + 12
  | .running (.write _) _ _ (.body pc) => match pc with
      | .wReadR1 => N + 12 | .wResetA => N + 11 | .wReadT => N + 10 | .wWriteRD => N + 9
      | .wReadR2 => N + 8 | .wSetCP1 => N + 7 | .wWriteR => N + 6 | .wSetCP2 => N + 5
      | .wSetA idx => N - idx.1 + 4 | .wFlipT => 3 | .wSetRes => 2 | _ => 1
  | .running .read _ _ .opEntry | .running .read _ _ .recEntry => 3
  | .running .read _ _ (.body pc) => match pc with | .rReadR => 3 | .rSetRes => 2 | _ => 1
  | .recovering (.write _) _ _ .opEntry | .recovering (.write _) _ _ .recEntry => N + 11
  | .recovering (.write _) _ _ (.body pc) => match pc with
      | .wrReadRD => N + 11 | .wrCheckRes => N + 10 | .wrCheckCP => N + 9 | .wrReadR => N + 8
      | .wrReadA _ => N + 7 | .wrSetCP2 => N + 5 | .wrSetA idx => N - idx.1 + 4
      | .wrFlipT => 3 | .wrSetRes => 2 | _ => 1
  | .recovering .read _ _ .opEntry | .recovering .read _ _ .recEntry => 4
  | .recovering .read _ _ (.body pc) =>
      match pc with | .rrCheckRes => 4 | .rReadR => 3 | .rSetRes => 2 | _ => 1

private theorem alg1StatusRank_le (N : ℕ) {Val : Type} (s : ProcStatus (RWOp Val) Unit (Alg1Phase N)) :
    alg1StatusRank N s ≤ N + 14 := by
  cases s with
  | idle | crashed _ _ _ => simp [alg1StatusRank]
  | running op _ _ ph | recovering op _ _ ph => cases op <;> cases ph with
      | opEntry | recEntry => simp [alg1StatusRank]; try omega
      | body pc => cases pc <;> simp [alg1StatusRank] <;> try omega

private theorem alg1StatusRank_zero_iff (N : ℕ) {Val : Type} (s : ProcStatus (RWOp Val) Unit (Alg1Phase N)) :
    alg1StatusRank N s = 0 ↔ s = .idle := by
  cases s with
  | idle | crashed _ _ _ => simp [alg1StatusRank]
  | running op _ _ ph | recovering op _ _ ph => cases op <;> cases ph with
      | opEntry | recEntry => simp [alg1StatusRank]
      | body pc => cases pc <;> simp [alg1StatusRank]

/-- **Algorithm 1 Wait-Freedom:** `alg1DetectableRW N Val vInit` is uniformly bounded wait-free
with per-operation step bound `N + 14`. -/
theorem alg1_boundedWaitFree (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) :
    BoundedWaitFree (alg1DetectableRW N Val vInit) (N + 14) := by
  refine ⟨⟨fun st p => alg1StatusRank N (st.cfg.status p),
    fun _ _ _ => alg1StatusRank_le N _, fun _ _ _ => alg1StatusRank_zero_iff N _, ?_, ?_⟩⟩
  · intro st _ p st' hstep; cases hs : st.cfg.status p with
    | idle | crashed _ _ _ => simp [execEvent, hs] at hstep
    | running op u id ph =>
        cases u; simp only [execEvent, hs, Option.some.injEq] at hstep; subst hstep; cases op with
        | read =>
            cases ph with
            | opEntry | recEntry => simp [applyStepAction, alg1DetectableRW, alg1With, alg1OpInitPC, alg1OpStep,
                liftAlg1Action, alg1StatusRank]
            | body pc => cases pc <;> simp [applyStepAction, alg1DetectableRW, alg1With, alg1OpStep,
                liftAlg1Action, alg1StatusRank]
        | write _ =>
            cases ph with
            | opEntry | recEntry => simp [applyStepAction, alg1DetectableRW, alg1With, alg1OpInitPC, alg1OpStep,
                liftAlg1Action, alg1StatusRank]
            | body pc => cases pc with
              | wResetA => dsimp only [applyStepAction, alg1DetectableRW, alg1With, alg1OpStep]
                           cases (st.cfg.localVar p).mq <;> simp [liftAlg1Action, alg1StatusRank]
              | wReadR2 | wSetA _ => simp only [applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, liftAlg1Action]
                                     split_ifs <;> simp [alg1StatusRank] <;> try omega
              | _ => simp [applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, liftAlg1Action, alg1StatusRank]
    | recovering op u id ph =>
        cases u; simp only [execEvent, hs] at hstep; injection hstep with hstep; subst hstep; cases op with
        | read => cases ph with
          | opEntry | recEntry =>
              simp only [applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action]
              split <;> simp [alg1StatusRank]
          | body pc => cases pc with
            | rrCheckRes =>
                simp only [applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action]
                cases hres : (st.cfg.priv p).result with
                | none => simp [alg1StatusRank] | some rv => cases rv <;> simp [alg1StatusRank]
            | _ => simp [applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action, alg1StatusRank]
        | write _ => cases ph with
          | opEntry | recEntry =>
              simp only [applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action]
              split <;> simp [alg1StatusRank]
          | body pc => cases pc with
            | wrReadRD =>
                dsimp only [applyStepAction, alg1DetectableRW, alg1With, alg1RecStep]
                rcases hrd : (st.cfg.priv p).rd with _ | ⟨_, _, _, _⟩ <;> simp [hrd, liftAlg1Action, alg1StatusRank]
            | wrCheckRes =>
                simp only [applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action]
                cases (st.cfg.priv p).result <;> simp [alg1StatusRank]
            | wrCheckCP | wrReadA _ | wrSetA _ =>
                simp only [applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action]
                split_ifs <;> simp [alg1StatusRank] <;> try omega
            | wrReadR =>
                simp only [applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action]
                split_ifs <;> [cases (st.cfg.localVar p).mq <;> simp [alg1StatusRank]; simp [alg1StatusRank]]
            | _ => simp [applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action, alg1StatusRank]
  · intro st _ p ev st' hnc hne hev; have hqp : ∀ q, ev.proc? = some q → p ≠ q := fun q hq heq => hne (heq ▸ hq)
    cases ev with
    | crash => exact False.elim (hnc rfl)
    | inv q _ _ | recover q => have hne' := hqp q rfl; cases hs : st.cfg.status q <;> simp [execEvent, hs] at hev
                               subst hev; simp [Function.update_of_ne hne']
    | step q =>
        have hne' := hqp q rfl; cases hs : st.cfg.status q <;> simp [execEvent, hs] at hev <;> subst hev
        · cases (alg1DetectableRW N Val vInit).opStep q _ _ _ (st.cfg.localVar q) <;>
            simp [applyStepAction, Function.update_of_ne hne']
        · cases (alg1DetectableRW N Val vInit).recStep q _ _ _ (st.cfg.localVar q) <;>
            simp [applyStepAction, Function.update_of_ne hne']


private structure Alg1Ghost (N : ℕ) (Val : Type) where
  lin : List (KeyedLinItem (RWOp Val) (RWOutcome Val))
  rVer : ℕ
  r1Ver : Fin N → ℕ
  r1Snap : Fin N → Val × Option (Fin N) × Bool
  changedAfterR1 : Fin N → Option ℕ
  curKey : Fin N → Option LinKey
  wroteRInCur : Fin N → Bool

private def invTimeLt {Op Resp : Type} (hist : List (OpHistEntry Op Resp)) (opId tw : ℕ) : Prop :=
  ∀ e, hist[opId]? = some e → e.invTime < tw

private def Alg1QBeforeFlip {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (g : Alg1Ghost N Val) (q : Fin N) (qt : Bool) : Prop :=
  (st.cfg.priv q).toggle = qt ∧
  match st.cfg.status q with
  | .running (.write _) () _ (.body pc) =>
      ((pc = .wSetCP2 ∧ (st.cfg.priv q).cp = 1 ∧ g.wroteRInCur q = true) ∨ (∃ idx, pc = .wSetA idx) ∨ pc = .wFlipT) ∧
      (st.cfg.localVar q).mtoggle = qt
  | .crashed (.write _) () _ =>
      ((st.cfg.priv q).cp = 2 ∨ ((st.cfg.priv q).cp = 1 ∧ g.wroteRInCur q = true)) ∧ (st.cfg.priv q).result = none ∧
      ∃ qv mq qt', (st.cfg.priv q).rd = some (qt, qv, mq, qt')
  | .recovering (.write _) () _ ph =>
      ((st.cfg.priv q).cp = 2 ∨ ((st.cfg.priv q).cp = 1 ∧ g.wroteRInCur q = true)) ∧ (st.cfg.priv q).result = none ∧
      ∃ qv mq qt', (st.cfg.priv q).rd = some (qt, qv, mq, qt') ∧
      match ph with | .body .wrSetRes | .body .wrRetAck | .body .wrRetFail => False | _ => True
  | _ => False

private def Alg1QAtOrPastWFlip {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (q p : Fin N) (b : Bool) : Prop :=
  match st.cfg.status q with
  | .running (.write _) () _ (.body (.wSetA idx)) | .recovering (.write _) () _ (.body (.wrSetA idx)) =>
      p.1 < idx.1 ∧ (st.cfg.localVar q).mtoggle = b
  | .running (.write _) () _ (.body .wFlipT) | .recovering (.write _) () _ (.body .wrFlipT) =>
      (st.cfg.localVar q).mtoggle = b
  | _ => False

private def Alg1WritePastR2 {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (g : Alg1Ghost N Val) (p : Fin N) : Prop :=
  ∀ q, (g.r1Snap p).2.1 = some q → st.cfg.shared.arrA p q (!(g.r1Snap p).2.2) = true ∨
    ((st.cfg.priv q).toggle = !(g.r1Snap p).2.2 ∧ ¬ Alg1QAtOrPastWFlip st q p (!(g.r1Snap p).2.2)) ∨
    Alg1QBeforeFlip st g q (g.r1Snap p).2.2

private def Alg1SnapMatch {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (g : Alg1Ghost N Val) (p : Fin N) : Prop :=
  (st.cfg.localVar p).qval = (g.r1Snap p).1 ∧ (st.cfg.localVar p).mq = (g.r1Snap p).2.1 ∧
  (st.cfg.localVar p).qtoggle = (g.r1Snap p).2.2

private def Alg1PreWriteR1Prop {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (g : Alg1Ghost N Val)
    (p : Fin N) (opId : ℕ) (checkArr : Bool) : Prop :=
  (g.r1Ver p = g.rVer → st.cfg.shared.regR = g.r1Snap p ∧
    (checkArr = true → ∀ q, (g.r1Snap p).2.1 = some q → st.cfg.shared.arrA p q (!(g.r1Snap p).2.2) = false)) ∧
  (g.r1Ver p < g.rVer → st.cfg.shared.regR.2.1 ≠ some p ∧
    ∃ tw, g.changedAfterR1 p = some tw ∧ invTimeLt st.hist opId tw)

private def Alg1WriteCoreInv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (g : Alg1Ghost N Val) (p : Fin N) (val : Val) (opId : ℕ) : Prop :=
  (match g.curKey p with
   | none => opId ∉ g.lin.map KeyedLinItem.id
   | some k => ∃ item ∈ g.lin, item.id = opId ∧ item.key = k ∧ item.op = .write val ∧ item.resp = .writeAck) ∧
  ((st.cfg.priv p).cp = 0 ∨ (st.cfg.priv p).cp = 1 ∨ (st.cfg.priv p).cp = 2) ∧
  ((st.cfg.priv p).cp = 0 → (st.cfg.priv p).result = none ∧ g.curKey p = none ∧ g.wroteRInCur p = false) ∧
  ((st.cfg.priv p).cp = 1 → (st.cfg.priv p).result = none ∧ (∃ mt, (st.cfg.priv p).rd = some (mt, g.r1Snap p)) ∧
    (g.wroteRInCur p = false → g.curKey p = none ∧ Alg1PreWriteR1Prop st g p opId true) ∧
    (g.wroteRInCur p = true → ∃ tw, g.curKey p = some (tw, 1, 0)) ∧ Alg1WritePastR2 st g p ∧
    (g.wroteRInCur p = true → ∀ q, (g.r1Snap p).2.1 = some q →
      st.cfg.shared.regR = g.r1Snap p → st.cfg.shared.arrA p q (!(g.r1Snap p).2.2) = true)) ∧
  ((st.cfg.priv p).cp = 2 → (g.wroteRInCur p = false → st.cfg.shared.regR.2.1 ≠ some p) ∧
    (∃ mt, (st.cfg.priv p).rd = some (mt, g.r1Snap p)) ∧ (∃ k, g.curKey p = some k) ∧
    ((st.cfg.priv p).result = none ∨ (st.cfg.priv p).result = some .writeAck))

private def Alg1ReadResInv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (g : Alg1Ghost N Val) (p : Fin N) (opId : ℕ) : Prop :=
  match (st.cfg.priv p).result with
  | none => (g.curKey p = none ∧ opId ∉ g.lin.map KeyedLinItem.id) ∨ (∃ tr item,
      g.curKey p = some (tr, 0, 0) ∧ item ∈ g.lin ∧ item.id = opId ∧ item.key = (tr, 0, 0) ∧ item.op = .read)
  | some (.readVal v) => ∃ tr item, g.curKey p = some (tr, 0, 0) ∧ item ∈ g.lin ∧
      item.id = opId ∧ item.key = (tr, 0, 0) ∧ item.op = .read ∧ item.resp = .readVal v
  | some .writeAck => False

private def Alg1ProcInv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (g : Alg1Ghost N Val) (p : Fin N) : Prop :=
  g.r1Ver p ≤ g.rVer ∧
  match st.cfg.status p with
  | .idle => True
  | .running (.write val) () opId ph => ph ≠ .recEntry ∧ Alg1WriteCoreInv st g p val opId ∧
      (match ph with
       | .opEntry | .body .wReadR1 => (st.cfg.priv p).cp = 0
       | .body .wResetA => (st.cfg.priv p).cp = 0 ∧
           g.wroteRInCur p = false ∧ Alg1SnapMatch st g p ∧ Alg1PreWriteR1Prop st g p opId false
       | .body .wReadT | .body .wWriteRD | .body .wReadR2 | .body .wSetCP1 | .body .wWriteR =>
           Alg1SnapMatch st g p ∧ g.wroteRInCur p = false ∧ Alg1PreWriteR1Prop st g p opId true ∧
           (match ph with
            | .body .wReadT => (st.cfg.priv p).cp = 0
            | .body .wWriteRD => (st.cfg.priv p).cp = 0 ∧ (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle
            | .body .wReadR2 => (st.cfg.priv p).cp = 0 ∧ (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle ∧
                (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p)
            | .body .wSetCP1 => (st.cfg.priv p).cp = 0 ∧ (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle ∧
                (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p) ∧ Alg1WritePastR2 st g p
            | .body .wWriteR => (st.cfg.priv p).cp = 1 ∧ (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle ∧
                (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p)
            | _ => True)
       | .body .wSetCP2 | .body (.wSetA _) | .body .wFlipT | .body .wSetRes | .body .wRet =>
           Alg1SnapMatch st g p ∧ (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p) ∧
           (match ph with
            | .body .wSetCP2 => (g.wroteRInCur p = true →
                  (st.cfg.priv p).cp = 1 ∧ (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle) ∧
                (g.wroteRInCur p = false → (st.cfg.priv p).cp = 0 ∧ g.curKey p = none ∧
                  st.cfg.shared.regR.2.1 ≠ some p ∧ (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle ∧
                  ∃ tw, g.changedAfterR1 p = some tw ∧ invTimeLt st.hist opId tw)
            | .body (.wSetA _) | .body .wFlipT => (st.cfg.priv p).cp = 2 ∧
                (st.cfg.priv p).result = none ∧ (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle
            | .body .wSetRes => (st.cfg.priv p).cp = 2 ∧ (st.cfg.priv p).result = none
            | .body .wRet => (st.cfg.priv p).cp = 2 ∧ (st.cfg.priv p).result = some .writeAck
            | _ => True)
       | _ => False)
  | .running .read () opId ph => ph ≠ .recEntry ∧ (match ph with
       | .opEntry | .body .rReadR =>
           (st.cfg.priv p).result = none ∧ g.curKey p = none ∧ opId ∉ g.lin.map KeyedLinItem.id
       | .body .rSetRes => (st.cfg.priv p).result = none ∧ ∃ tr item, g.curKey p = some (tr, 0, 0) ∧
           item ∈ g.lin ∧ item.id = opId ∧ item.key = (tr, 0, 0) ∧ item.op = .read ∧
           item.resp = .readVal (st.cfg.localVar p).readRes
       | .body .rRet => (st.cfg.priv p).result = some (.readVal (st.cfg.localVar p).readRes) ∧
           ∃ tr item, g.curKey p = some (tr, 0, 0) ∧ item ∈ g.lin ∧ item.id = opId ∧ item.key = (tr, 0, 0) ∧
             item.op = .read ∧ item.resp = .readVal (st.cfg.localVar p).readRes
       | _ => False)
  | .crashed (.write val) () opId => Alg1WriteCoreInv st g p val opId
  | .crashed .read () opId => Alg1ReadResInv st g p opId
  | .recovering (.write val) () opId ph => ph ≠ .opEntry ∧ Alg1WriteCoreInv st g p val opId ∧
      (match ph with
       | .recEntry | .body .wrReadRD => True
       | .body .wrCheckRes | .body .wrCheckCP =>
           (match ph with | .body .wrCheckCP => (st.cfg.priv p).result = none | _ => True) ∧
           ((st.cfg.priv p).cp ≠ 0 → ((st.cfg.localVar p).hasRD = true →
             (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p) ∧ Alg1SnapMatch st g p) ∧
             ((st.cfg.localVar p).hasRD = false → (st.cfg.priv p).rd = none))
       | .body .wrReadR | .body (.wrReadA _) | .body .wrSetCP2 | .body (.wrSetA _)
       | .body .wrFlipT | .body .wrSetRes => (st.cfg.localVar p).hasRD = true ∧
           (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p) ∧ Alg1SnapMatch st g p ∧
           (st.cfg.priv p).result = none ∧
           (match ph with
            | .body .wrReadR => (st.cfg.priv p).cp = 1
            | .body (.wrReadA q) => (st.cfg.priv p).cp = 1 ∧ (st.cfg.localVar p).mq = some q ∧
                (g.r1Snap p).2.1 = some q ∧ (g.wroteRInCur p = true → st.cfg.shared.arrA p q (!(g.r1Snap p).2.2) = true)
            | .body .wrSetCP2 => (g.wroteRInCur p = false → st.cfg.shared.regR.2.1 ≠ some p) ∧
                ((∃ k, g.curKey p = some k) ∨
                  (g.curKey p = none ∧ ∃ tw, g.changedAfterR1 p = some tw ∧ invTimeLt st.hist opId tw))
            | .body (.wrSetA _) | .body .wrFlipT | .body .wrSetRes => (st.cfg.priv p).cp = 2 | _ => True)
       | .body .wrRetAck => (st.cfg.priv p).cp = 2 ∧ (st.cfg.priv p).result = some .writeAck
       | .body .wrRetFail => g.curKey p = none | _ => False)
  | .recovering .read () opId ph => ph ≠ .opEntry ∧ (match ph with
       | .recEntry | .body .rrCheckRes => Alg1ReadResInv st g p opId
       | .body .rReadR => (st.cfg.priv p).result = none ∧ Alg1ReadResInv st g p opId
       | .body .rSetRes => (st.cfg.priv p).result = none ∧ ∃ tr item, g.curKey p = some (tr, 0, 0) ∧
           item ∈ g.lin ∧ item.id = opId ∧ item.key = (tr, 0, 0) ∧ item.op = .read ∧
           item.resp = .readVal (st.cfg.localVar p).readRes
       | .body .rRet => (st.cfg.priv p).result = some (.readVal (st.cfg.localVar p).readRes) ∧
           ∃ tr item, g.curKey p = some (tr, 0, 0) ∧ item ∈ g.lin ∧ item.id = opId ∧ item.key = (tr, 0, 0) ∧
             item.op = .read ∧ item.resp = .readVal (st.cfg.localVar p).readRes
       | _ => False)

private abbrev Alg1RegRMarkerP {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (g : Alg1Ghost N Val) (p : Fin N) : Prop :=
  match st.cfg.status p with
  | .running (.write _) () _ (.body pc) =>
      (pc = .wSetCP2 ∨ (∃ idx, pc = .wSetA idx) ∨ pc = .wFlipT ∨ pc = .wSetRes ∨ pc = .wRet) →
      st.cfg.shared.regR.2.1 = some p → st.cfg.shared.regR.2.2 = (st.cfg.localVar p).mtoggle
  | .crashed (.write _) () _ | .recovering (.write _) () _ _ =>
      ((st.cfg.priv p).cp = 2 ∨ ((st.cfg.priv p).cp = 1 ∧ g.wroteRInCur p = true)) →
      ∃ mt qv mq qt, (st.cfg.priv p).rd = some (mt, qv, mq, qt) ∧
        (st.cfg.shared.regR.2.1 = some p → st.cfg.shared.regR.2.2 = mt)
  | _ => True

private structure Alg1Inv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg1DetectableRW N Val vInit)) (g : Alg1Ghost N Val) : Prop where
  wf : WellFormedState (alg1DetectableRW N Val vInit) st
  lin_sorted : KeyedSorted g.lin
  lin_nodup : (g.lin.map KeyedLinItem.id).Nodup
  lin_stepOK : RWSeqStepOK vInit g.lin
  lin_fold : rwFold vInit g.lin = st.cfg.shared.regR.1
  lin_items : ∀ item ∈ g.lin, ∃ hlt : item.id < st.hist.length,
    st.hist[item.id].op = item.op ∧ st.hist[item.id].invTime < item.key.1 ∧
    item.key.1 < st.time ∧ item.key.2.2 < st.time ∧
    (∀ et, st.hist[item.id].endTime = some et → item.key.1 < et ∧ st.hist[item.id].outcome = some (.ok item.resp)) ∧
    (item.op = .read → ∀ w ∈ g.lin, w.key = (item.key.1, 1, 0) → False)
  hist_ok : ∀ (i : ℕ) (hi : i < st.hist.length) (r : RWOutcome Val),
    st.hist[i].outcome = some (.ok r) → ∃ item ∈ g.lin, item.id = i ∧ item.resp = r
  hist_fail : ∀ (i : ℕ) (hi : i < st.hist.length), st.hist[i].outcome = some .fail → i ∉ g.lin.map KeyedLinItem.id
  hist_incomplete : ∀ (i : ℕ) (hi : i < st.hist.length), st.hist[i].endTime = none → st.hist[i].outcome = none
  rVer_none : g.rVer = 0 → st.cfg.shared.regR.2.1 = none
  rVer_some : 0 < g.rVer → st.cfg.shared.regR.2.1.isSome = true
  rVer_pos_of_write : ∀ w ∈ g.lin, w.key.2.1 = 1 → 0 < g.rVer
  toggle_regR : ∀ q qt, st.cfg.shared.regR.2 = (some q, qt) → (st.cfg.priv q).toggle = !qt ∨ Alg1QBeforeFlip st g q qt
  regR_marker : ∀ q, Alg1RegRMarkerP st g q
  writer_marker_r1 : ∀ p tw, g.changedAfterR1 p = some tw →
    (∃ w ∈ g.lin, w.key = (tw, 1, 0) ∧ ∃ vw, w.op = .write vw) ∧ (∀ r ∈ g.lin, r.op = .read → r.key.1 ≠ tw)
  proc_inv : ∀ p : Fin N, Alg1ProcInv st g p

private theorem alg1Inv_init (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) :
    Alg1Inv (initExecState (alg1DetectableRW N Val vInit))
      { lin := [], rVer := 0, r1Ver := fun _ => 0, r1Snap := fun _ => (vInit, none, false),
        changedAfterR1 := fun _ => none, curKey := fun _ => none, wroteRInCur := fun _ => false } :=
  { wf := wellFormed_init _, lin_sorted := List.Pairwise.nil, lin_nodup := List.nodup_nil,
    lin_stepOK := trivial, lin_fold := rfl, lin_items := (fun _ hm => by cases hm),
    hist_ok := (fun _ hi => by simp [initExecState] at hi), hist_fail := (fun _ hi => by simp [initExecState] at hi),
    hist_incomplete := (fun _ hi => by simp [initExecState] at hi),
    rVer_none := (fun _ => rfl), rVer_some := (fun h => False.elim (Nat.lt_irrefl 0 h)),
    rVer_pos_of_write := (fun _ hm => by cases hm),
    toggle_regR := (fun _ _ h => by simp [initExecState, initRecConfig, alg1DetectableRW, alg1With] at h),
    regR_marker := (fun _ => by simp [Alg1RegRMarkerP, initExecState, initRecConfig]),
    writer_marker_r1 := (fun _ _ h => by cases h),
    proc_inv := (fun _ => ⟨le_rfl, by simp [initExecState, initRecConfig, alg1DetectableRW, alg1With]⟩) }

private theorem alg1QBeforeFlip_rec_preserve {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    {p : Fin N} {qt : Bool} {val : Val} {opId : ℕ} {ph : Alg1Phase N}
    (hbef : Alg1QBeforeFlip st g p qt) (htog : (st'.cfg.priv p).toggle = (st.cfg.priv p).toggle)
    (hcp : (st'.cfg.priv p).cp = (st.cfg.priv p).cp) (hres : (st'.cfg.priv p).result = (st.cfg.priv p).result)
    (hrd : (st'.cfg.priv p).rd = (st.cfg.priv p).rd)
    (hph : match ph with | .body .wrSetRes | .body .wrRetAck | .body .wrRetFail => False | _ => True)
    (hst' : st'.cfg.status p = .recovering (.write val) () opId ph)
    (hnot_run : ∀ v id pc, st.cfg.status p ≠ .running (.write v) () id (.body pc)) :
    Alg1QBeforeFlip st' g p qt := by
  rcases hbef with ⟨ht, hmat⟩; refine ⟨htog.symm ▸ ht, ?_⟩; rw [hst']
  cases hsp : st.cfg.status p with
  | idle => simp [hsp] at hmat
  | running op _ id ph0 =>
      cases op with
      | read => simp [hsp] at hmat
      | write v =>
          cases ph0 with
          | opEntry | recEntry => simp [hsp] at hmat
          | body pc => exact False.elim (hnot_run v id pc hsp)
  | crashed op _ _ =>
      cases op with
      | read => simp [hsp] at hmat
      | write _ =>
          simp only [hsp] at hmat; rcases hmat with ⟨hc, hr, qv, mq, qt', hrd0⟩
          exact ⟨hcp ▸ hc, hres ▸ hr, qv, mq, qt', hrd.trans hrd0, by
            cases ph with
            | opEntry | recEntry => trivial
            | body c => cases c with | wrSetRes | wrRetAck | wrRetFail => simp at hph | _ => trivial⟩
  | recovering op _ _ _ =>
      cases op with
      | read => simp [hsp] at hmat
      | write _ =>
          simp only [hsp] at hmat; rcases hmat with ⟨hc, hr, qv, mq, qt', hrd0, _⟩
          exact ⟨hcp ▸ hc, hres ▸ hr, qv, mq, qt', hrd.trans hrd0, by
            cases ph with
            | opEntry | recEntry => trivial
            | body c => cases c with | wrSetRes | wrRetAck | wrRetFail => simp at hph | _ => trivial⟩

private theorem alg1WritePastR2_frame_sameArr {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g g' : Alg1Ghost N Val}
    {p q : Fin N} (hpast : Alg1WritePastR2 st g q) (hrs : g'.r1Snap q = g.r1Snap q)
    (harr : ∀ r, (g.r1Snap q).2.1 = some r → st.cfg.shared.arrA q r (!(g.r1Snap q).2.2) = true →
      st'.cfg.shared.arrA q r (!(g.r1Snap q).2.2) = true)
    (hr_ne : ∀ r, r ≠ p → (st'.cfg.priv r).toggle = (st.cfg.priv r).toggle ∧
      (∀ b, Alg1QAtOrPastWFlip st' r q b → Alg1QAtOrPastWFlip st r q b) ∧
      (∀ qt, Alg1QBeforeFlip st g r qt → Alg1QBeforeFlip st' g' r qt))
    (hr_p : (g.r1Snap q).2.1 = some p → (st.cfg.shared.arrA q p (!(g.r1Snap q).2.2) = true ∨
        ((st.cfg.priv p).toggle = !(g.r1Snap q).2.2 ∧ ¬ Alg1QAtOrPastWFlip st p q (!(g.r1Snap q).2.2)) ∨
        Alg1QBeforeFlip st g p (g.r1Snap q).2.2) →
      (st'.cfg.shared.arrA q p (!(g.r1Snap q).2.2) = true ∨
        ((st'.cfg.priv p).toggle = !(g.r1Snap q).2.2 ∧ ¬ Alg1QAtOrPastWFlip st' p q (!(g.r1Snap q).2.2)) ∨
        Alg1QBeforeFlip st' g' p (g.r1Snap q).2.2)) : Alg1WritePastR2 st' g' q := by
  intro r hr; rw [hrs] at hr ⊢; by_cases hrp : r = p; subst r; exact hr_p hr (hpast p hr)
  rcases hpast r hr with h1 | ⟨h2a, h2b⟩ | h3
  · exact Or.inl (harr r hr h1)
  · rcases hr_ne r hrp with ⟨ht, hflip, _⟩; exact Or.inr (Or.inl ⟨ht.symm ▸ h2a, fun h => h2b (hflip _ h)⟩)
  · exact Or.inr (Or.inr ((hr_ne r hrp).2.2 _ h3))

private theorem alg1WritePastR2_self_preserve {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g g' : Alg1Ghost N Val}
    {p : Fin N} (hpast : Alg1WritePastR2 st g p) (hrs : g'.r1Snap p = g.r1Snap p) (hsh : st'.cfg.shared = st.cfg.shared)
    (hq : ∀ r ≠ p, st'.cfg.priv r = st.cfg.priv r ∧ st'.cfg.localVar r = st.cfg.localVar r ∧
      st'.cfg.status r = st.cfg.status r ∧ g'.wroteRInCur r = g.wroteRInCur r)
    (hp_priv : (st'.cfg.priv p).toggle = (st.cfg.priv p).toggle)
    (hp_flip : ∀ b, Alg1QAtOrPastWFlip st' p p b → Alg1QAtOrPastWFlip st p p b)
    (hp_bef : ∀ qt, Alg1QBeforeFlip st g p qt → Alg1QBeforeFlip st' g' p qt) : Alg1WritePastR2 st' g' p :=
  alg1WritePastR2_frame_sameArr hpast hrs (fun _ _ h => hsh ▸ h)
    (fun r hrp => let ⟨hpv, hloc, hst, hwr⟩ := hq r hrp
      ⟨by rw [hpv], fun b h => by simpa [Alg1QAtOrPastWFlip, hloc, hst] using h,
       fun qt h => by simpa [Alg1QBeforeFlip, hpv, hloc, hst, hwr] using h⟩)
    (fun _ hp => hp.elim (fun h1 => Or.inl (hsh ▸ h1))
      (fun h2 => h2.elim (fun ⟨ha, hb⟩ => Or.inr (Or.inl ⟨hp_priv.symm ▸ ha, fun h => hb (hp_flip _ h)⟩))
        (fun hb => Or.inr (Or.inr (hp_bef _ hb)))))

private theorem opId?_inj {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st : ExecState A}
    (hwf : WellFormedState A st) {p q : Fin N} {id : ℕ}
    (hp : (st.cfg.status p).opId? = some id) (hq : (st.cfg.status q).opId? = some id) : p = q := by
  have := hwf.active_inj p q
  cases hsp : st.cfg.status p <;> cases hsq : st.cfg.status q <;> simp [hsp, hsq, ProcStatus.opId?] at hp hq this
  all_goals (subst hp; exact this hq.symm)

private theorem alg1WriteCoreInv_frame {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g g' : Alg1Ghost N Val} {q : Fin N} {val : Val} {idq : ℕ}
    (hcore : Alg1WriteCoreInv st g q val idq) (hqp : st'.cfg.priv q = st.cfg.priv q) (hr1s : g'.r1Snap q = g.r1Snap q)
    (hck : g'.curKey q = g.curKey q) (hwr : g'.wroteRInCur q = g.wroteRInCur q)
    (hmem : ∀ x ∈ g.lin, x.id = idq → x ∈ g'.lin)
    (hnotin : idq ∉ g.lin.map KeyedLinItem.id → idq ∉ g'.lin.map KeyedLinItem.id)
    (hreg_ne : st.cfg.shared.regR.2.1 ≠ some q → st'.cfg.shared.regR.2.1 ≠ some q)
    (hpre_up : Alg1PreWriteR1Prop st g q idq true → Alg1PreWriteR1Prop st' g' q idq true)
    (hpast : Alg1WritePastR2 st g q → Alg1WritePastR2 st' g' q)
    (harr_match : g.wroteRInCur q = true → Alg1WritePastR2 st g q → (∀ r, (g.r1Snap q).2.1 = some r →
        st.cfg.shared.regR = g.r1Snap q → st.cfg.shared.arrA q r (!(g.r1Snap q).2.2) = true) →
      ∀ r, (g.r1Snap q).2.1 = some r → st'.cfg.shared.regR = g.r1Snap q →
        st'.cfg.shared.arrA q r (!(g.r1Snap q).2.2) = true) :
    Alg1WriteCoreInv st' g' q val idq := by
  rcases hcore with ⟨c1, c2, c0, c1p, c2p⟩
  refine ⟨?_, hqp ▸ c2, fun h0 => by simpa [hqp, hck, hwr] using c0 (hqp ▸ h0), ?_, ?_⟩
  · cases hk : g.curKey q with
    | none => simp only [hk] at c1; rw [hck, hk]; exact hnotin c1
    | some k =>
        simp only [hk] at c1; rw [hck, hk]; rcases c1 with ⟨x, hxm, h1, h2, h3, h4⟩
        exact ⟨x, hmem x hxm h1, h1, h2, h3, h4⟩
  · intro h1; rcases c1p (hqp ▸ h1) with ⟨a, ⟨mt, b⟩, c, d, e, f⟩
    exact ⟨hqp ▸ a, ⟨mt, by simpa [hqp, hr1s] using b⟩, fun hf => let ⟨x1, x2⟩ := c (hwr ▸ hf); ⟨hck ▸ x1, hpre_up x2⟩,
      fun ht => by simpa [hck] using d (hwr ▸ ht), hpast e,
      fun ht r hr hreq => by rw [hr1s] at hr hreq ⊢; exact harr_match (hwr ▸ ht) e (f (hwr ▸ ht)) r hr hreq⟩
  · intro h2; rcases c2p (hqp ▸ h2) with ⟨ha, ⟨mt, hb⟩, hc, hd⟩
    exact ⟨fun hf => hreg_ne (ha (hwr ▸ hf)), ⟨mt, by simpa [hqp, hr1s] using hb⟩, by simpa [hck] using hc, hqp ▸ hd⟩

private theorem alg1WriteCoreInv_cp2 {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} {p : Fin N} {val : Val} {opId : ℕ}
    (hcore : Alg1WriteCoreInv st g p val opId) (hcp2 : (st.cfg.priv p).cp = 2)
    (hsh : st'.cfg.shared.regR = st.cfg.shared.regR) (hcp' : (st'.cfg.priv p).cp = 2)
    (hrd' : (st'.cfg.priv p).rd = (st.cfg.priv p).rd)
    (hres' : (st'.cfg.priv p).result = none ∨ (st'.cfg.priv p).result = some .writeAck) :
    Alg1WriteCoreInv st' g p val opId := by
  rcases hcore.2.2.2.2 hcp2 with ⟨ha, hb, hc, _⟩; dsimp only [Alg1WriteCoreInv]
  exact ⟨hcore.1, Or.inr (Or.inr hcp'), (fun h : (st'.cfg.priv p).cp = 0 => by rw [hcp'] at h; cases h),
    (fun h : (st'.cfg.priv p).cp = 1 => by rw [hcp'] at h; cases h),
    fun _ => ⟨by simpa [hsh] using ha, by simpa [hrd'] using hb, hc, hres'⟩⟩

private theorem alg1WriteCoreInv_rd0 {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} {p : Fin N} {val : Val} {opId : ℕ}
    (hcore : Alg1WriteCoreInv st g p val opId) (hcp0 : (st.cfg.priv p).cp = 0)
    (hcp' : (st'.cfg.priv p).cp = 0) (hres' : (st'.cfg.priv p).result = none) : Alg1WriteCoreInv st' g p val opId := by
  have hc0 := hcore.2.2.1 hcp0; dsimp only [Alg1WriteCoreInv]
  exact ⟨hcore.1, Or.inl hcp', fun _ => ⟨hres', hc0.2.1, hc0.2.2⟩,
    (fun h => by rw [hcp'] at h; cases h), (fun h => by rw [hcp'] at h; cases h)⟩

private theorem alg1WriteCoreInv_cp1 {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} {p : Fin N} {val : Val} {opId : ℕ}
    (hcore : Alg1WriteCoreInv st g p val opId) (hcp0 : (st.cfg.priv p).cp = 0) (hcp' : (st'.cfg.priv p).cp = 1)
    (hres' : (st'.cfg.priv p).result = none) (hrd' : ∃ mt, (st'.cfg.priv p).rd = some (mt, g.r1Snap p))
    (hpre' : Alg1PreWriteR1Prop st' g p opId true) (hwrf : g.wroteRInCur p = false)
    (hpast' : Alg1WritePastR2 st' g p) : Alg1WriteCoreInv st' g p val opId := by
  have hc0 := hcore.2.2.1 hcp0; dsimp only [Alg1WriteCoreInv]
  exact ⟨hcore.1, Or.inr (Or.inl hcp'), (fun h => by rw [hcp'] at h; cases h),
    fun _ => ⟨hres', hrd', fun _ => ⟨hc0.2.1, hpre'⟩, fun ht => by simp [hwrf] at ht, hpast',
      fun ht => by simp [hwrf] at ht⟩, (fun h => by rw [hcp'] at h; cases h)⟩

private theorem alg1WriteCoreInv_toCp2 {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} {p : Fin N} {val : Val} {opId : ℕ}
    (hcore : Alg1WriteCoreInv st g p val opId) (hcp' : (st'.cfg.priv p).cp = 2)
    (hne : g.wroteRInCur p = false → st'.cfg.shared.regR.2.1 ≠ some p)
    (hrd' : ∃ mt, (st'.cfg.priv p).rd = some (mt, g.r1Snap p)) (hk : ∃ k, g.curKey p = some k)
    (hres' : (st'.cfg.priv p).result = none ∨ (st'.cfg.priv p).result = some .writeAck) :
    Alg1WriteCoreInv st' g p val opId := by
  dsimp only [Alg1WriteCoreInv]
  exact ⟨hcore.1, Or.inr (Or.inr hcp'), (fun h => by rw [hcp'] at h; cases h),
    (fun h => by rw [hcp'] at h; cases h), fun _ => ⟨hne, hrd', hk, hres'⟩⟩

private theorem alg1WriteCoreInv_samePriv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} {p : Fin N} {val : Val} {opId : ℕ}
    (hcore : Alg1WriteCoreInv st g p val opId) (hsh : st'.cfg.shared = st.cfg.shared) (hhist : st'.hist = st.hist)
    (hqp : st'.cfg.priv p = st.cfg.priv p) (hq : ∀ r ≠ p, st'.cfg.priv r = st.cfg.priv r ∧
      st'.cfg.localVar r = st.cfg.localVar r ∧ st'.cfg.status r = st.cfg.status r)
    (hnoat : ∀ b, Alg1QAtOrPastWFlip st' p p b → Alg1QAtOrPastWFlip st p p b)
    (hnobef : ∀ qt, Alg1QBeforeFlip st g p qt → Alg1QBeforeFlip st' g p qt) : Alg1WriteCoreInv st' g p val opId :=
  alg1WriteCoreInv_frame hcore hqp rfl rfl rfl (fun _ hx _ => hx) id (fun h => by rw [hsh]; exact h)
    (fun hp => ⟨fun h => by rw [hsh]; exact hp.1 h, fun h => by rw [hsh, hhist]; exact hp.2 h⟩)
    (fun hpast => alg1WritePastR2_self_preserve hpast rfl hsh
      (fun r hrp => ⟨(hq r hrp).1, (hq r hrp).2.1, (hq r hrp).2.2, rfl⟩) (congrArg (·.toggle) hqp) hnoat hnobef)
    (fun _ _ f _ hr hreq => by rw [hsh] at hreq ⊢; exact f _ hr hreq)

private theorem alg1ReadResInv_frame {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g g' : Alg1Ghost N Val} {q : Fin N} {idq : ℕ}
    (hri : Alg1ReadResInv st g q idq) (hqp : st'.cfg.priv q = st.cfg.priv q) (hck : g'.curKey q = g.curKey q)
    (hmem : ∀ x ∈ g.lin, x.id = idq → x ∈ g'.lin)
    (hnotin : idq ∉ g.lin.map KeyedLinItem.id → idq ∉ g'.lin.map KeyedLinItem.id) : Alg1ReadResInv st' g' q idq := by
  unfold Alg1ReadResInv at hri ⊢; rw [hqp, hck]
  cases hres : (st.cfg.priv q).result with
  | none =>
      simp only [hres] at hri ⊢; rcases hri with ⟨hn, hnot⟩ | ⟨tr, x, hk, hxm, hid, hkey, hop⟩
      · exact Or.inl ⟨hn, hnotin hnot⟩
      · exact Or.inr ⟨tr, x, hk, hmem x hxm hid, hid, hkey, hop⟩
  | some rv =>
      cases rv with
      | writeAck => simp only [hres] at hri
      | readVal v =>
          simp only [hres] at hri; rcases hri with ⟨tr, x, hk, hxm, hid, hkey, hop, hrsp⟩
          exact ⟨tr, x, hk, hmem x hxm hid, hid, hkey, hop, hrsp⟩

private theorem alg1Inv_frame_proc {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g g' : Alg1Ghost N Val} {q : Fin N}
    (hprev : Alg1ProcInv st g q) (hqs : st'.cfg.status q = st.cfg.status q)
    (hqp : st'.cfg.priv q = st.cfg.priv q) (hql : st'.cfg.localVar q = st.cfg.localVar q)
    (hr1v : g'.r1Ver q = g.r1Ver q) (hr1s : g'.r1Snap q = g.r1Snap q)
    (hck : g'.curKey q = g.curKey q) (hwr : g'.wroteRInCur q = g.wroteRInCur q) (hrver : g.rVer ≤ g'.rVer)
    (hmem : ∀ x ∈ g.lin, (st.cfg.status q).opId? = some x.id → x ∈ g'.lin)
    (hback : ∀ x ∈ g'.lin, (st.cfg.status q).opId? = some x.id → x ∈ g.lin)
    (hreg_ne : st.cfg.shared.regR.2.1 ≠ some q → st'.cfg.shared.regR.2.1 ≠ some q)
    (hpre_up : ∀ id b, (st.cfg.status q).opId? = some id →
      Alg1PreWriteR1Prop st g q id b → Alg1PreWriteR1Prop st' g' q id b)
    (hch_up : ∀ id tw, (st.cfg.status q).opId? = some id → g.changedAfterR1 q = some tw →
      invTimeLt st.hist id tw → ∃ tw', g'.changedAfterR1 q = some tw' ∧ invTimeLt st'.hist id tw')
    (hpast : Alg1WritePastR2 st g q → Alg1WritePastR2 st' g' q)
    (harr_keep : ∀ r, (g.r1Snap q).2.1 = some r →
      st.cfg.shared.arrA q r (!(g.r1Snap q).2.2) = true → st'.cfg.shared.arrA q r (!(g.r1Snap q).2.2) = true)
    (harr_match : g.wroteRInCur q = true → Alg1WritePastR2 st g q → (∀ r, (g.r1Snap q).2.1 = some r →
        st.cfg.shared.regR = g.r1Snap q → st.cfg.shared.arrA q r (!(g.r1Snap q).2.2) = true) →
      ∀ r, (g.r1Snap q).2.1 = some r → st'.cfg.shared.regR = g.r1Snap q →
        st'.cfg.shared.arrA q r (!(g.r1Snap q).2.2) = true) : Alg1ProcInv st' g' q := by
  refine ⟨by have := hprev.1; rw [hr1v]; exact le_trans this hrver, ?_⟩
  have hmem_id : ∀ idq, (st.cfg.status q).opId? = some idq → ∀ x ∈ g.lin, x.id = idq → x ∈ g'.lin :=
    fun idq hid x hxm hx => hmem x hxm (hx ▸ hid)
  have hnot_id : ∀ idq, (st.cfg.status q).opId? = some idq →
      idq ∉ g.lin.map KeyedLinItem.id → idq ∉ g'.lin.map KeyedLinItem.id := fun idq hid hnot hm => by
    rcases List.mem_map.1 hm with ⟨x, hxm, hx⟩; exact hnot (hx ▸ List.mem_map_of_mem (hback x hxm (hx ▸ hid)))
  cases hsq : st.cfg.status q with
  | idle => simp only [Alg1ProcInv, hsq, hqs] at hprev ⊢
  | crashed opq _ idq =>
      have hidq : (st.cfg.status q).opId? = some idq := by simp [hsq, ProcStatus.opId?]
      cases opq <;> simp only [Alg1ProcInv, hsq, hqs] at hprev ⊢
      · exact alg1ReadResInv_frame hprev.2 hqp hck (hmem_id idq hidq) (hnot_id idq hidq)
      · exact alg1WriteCoreInv_frame hprev.2 hqp hr1s hck hwr (hmem_id idq hidq) (hnot_id idq hidq)
          hreg_ne (hpre_up idq true hidq) hpast harr_match
  | running opq argq idq phq =>
      cases argq; have hidq : (st.cfg.status q).opId? = some idq := by simp [hsq, ProcStatus.opId?]
      cases opq with
      | read =>
          simp only [Alg1ProcInv, hsq, hqs] at hprev ⊢; refine ⟨hprev.2.1, ?_⟩; have hp2 := hprev.2.2
          cases phq with
          | recEntry => exact False.elim hp2
          | opEntry => exact ⟨hqp ▸ hp2.1, hck ▸ hp2.2.1, hnot_id idq hidq hp2.2.2⟩
          | body pc =>
              cases pc <;> simp only at hp2 ⊢ <;> first
              | exact False.elim hp2
              | exact ⟨hqp ▸ hp2.1, hck ▸ hp2.2.1, hnot_id idq hidq hp2.2.2⟩
              | (rcases hp2 with ⟨hr, tr, x, hk, hxm, hid, hkey, hop, hrsp⟩; rw [hqp, hck, hql]
                 exact ⟨hr, tr, x, hk, hmem_id idq hidq x hxm hid, hid, hkey, hop, hrsp⟩)
      | write val =>
          simp only [Alg1ProcInv, hsq, hqs] at hprev ⊢
          refine ⟨hprev.2.1, alg1WriteCoreInv_frame hprev.2.2.1 hqp hr1s hck hwr (hmem_id idq hidq)
            (hnot_id idq hidq) hreg_ne (hpre_up idq true hidq) hpast harr_match, ?_⟩
          have hsm_up : Alg1SnapMatch st g q → Alg1SnapMatch st' g' q := fun h => by
            simpa [Alg1SnapMatch, hql, hr1s] using h
          have hp2 := hprev.2.2.2
          cases phq with
          | recEntry => exact False.elim hp2
          | opEntry => exact hqp ▸ hp2
          | body pc => cases pc with
            | wReadR1 => exact hqp ▸ hp2
            | wResetA => rcases hp2 with ⟨h1, h2, h3, h4⟩
                         exact ⟨hqp ▸ h1, hwr ▸ h2, hsm_up h3, hpre_up idq false hidq h4⟩
            | wReadT => rcases hp2 with ⟨h1, h2, h3, h4⟩
                        exact ⟨hsm_up h1, hwr ▸ h2, hpre_up idq true hidq h3, hqp ▸ h4⟩
            | wWriteRD => rcases hp2 with ⟨h1, h2, h3, h4⟩
                          exact ⟨hsm_up h1, hwr ▸ h2, hpre_up idq true hidq h3, hqp ▸ h4.1, hql ▸ hqp ▸ h4.2⟩
            | wReadR2 | wWriteR => rcases hp2 with ⟨h1, h2, h3, h4⟩
                                   exact ⟨hsm_up h1, hwr ▸ h2, hpre_up idq true hidq h3, hqp ▸ h4.1,
                                     hql ▸ hqp ▸ h4.2.1, by rw [hqp, hql, hr1s]; exact h4.2.2⟩
            | wSetCP1 => rcases hp2 with ⟨h1, h2, h3, h4⟩
                         exact ⟨hsm_up h1, hwr ▸ h2, hpre_up idq true hidq h3, hqp ▸ h4.1, hql ▸ hqp ▸ h4.2.1,
                           by rw [hqp, hql, hr1s]; exact h4.2.2.1, hpast h4.2.2.2⟩
            | wSetCP2 =>
                rcases hp2 with ⟨h1, h2, h3⟩
                refine ⟨hsm_up h1, by simpa [hqp, hql, hr1s] using h2,
                  fun ht => by simpa [hqp, hql, hwr] using h3.1 (hwr ▸ ht), fun hf => ?_⟩
                rcases h3.2 (hwr ▸ hf) with ⟨a, b, c, d, tw, e1, e2⟩
                rcases hch_up idq tw hidq e1 e2 with ⟨tw', ht1, ht2⟩
                exact ⟨hqp ▸ a, hck ▸ b, hreg_ne c, hql ▸ hqp ▸ d, tw', ht1, ht2⟩
            | wSetA _ | wFlipT | wSetRes | wRet =>
                rcases hp2 with ⟨h1, h2, h3⟩
                exact ⟨hsm_up h1, by simpa [hqp, hql, hr1s] using h2, by simpa [hqp, hql] using h3⟩
            | _ => exact False.elim hp2
  | recovering opq argq idq phq =>
      cases argq; have hidq : (st.cfg.status q).opId? = some idq := by simp [hsq, ProcStatus.opId?]
      cases opq with
      | read =>
          simp only [Alg1ProcInv, hsq, hqs] at hprev ⊢; refine ⟨hprev.2.1, ?_⟩; have hp2 := hprev.2.2
          cases phq with
          | opEntry => exact False.elim hp2
          | recEntry => exact alg1ReadResInv_frame hp2 hqp hck (hmem_id idq hidq) (hnot_id idq hidq)
          | body pc => cases pc <;> simp only at hp2 ⊢ <;> first
              | exact False.elim hp2 | exact alg1ReadResInv_frame hp2 hqp hck (hmem_id idq hidq) (hnot_id idq hidq)
              | exact ⟨hqp ▸ hp2.1, alg1ReadResInv_frame hp2.2 hqp hck (hmem_id idq hidq) (hnot_id idq hidq)⟩
              | (rcases hp2 with ⟨hr, tr, x, hk, hxm, hid, hkey, hop, hrsp⟩; rw [hqp, hck, hql]
                 exact ⟨hr, tr, x, hk, hmem_id idq hidq x hxm hid, hid, hkey, hop, hrsp⟩)
      | write val =>
          simp only [Alg1ProcInv, hsq, hqs] at hprev ⊢
          refine ⟨hprev.2.1, alg1WriteCoreInv_frame hprev.2.2.1 hqp hr1s hck hwr (hmem_id idq hidq)
            (hnot_id idq hidq) hreg_ne (hpre_up idq true hidq) hpast harr_match, ?_⟩
          have hsm_up : Alg1SnapMatch st g q → Alg1SnapMatch st' g' q := fun h => by
            simpa [Alg1SnapMatch, hql, hr1s] using h
          have hp2 := hprev.2.2.2
          cases phq with
          | opEntry => exact False.elim hp2
          | recEntry => exact hp2
          | body pc => cases pc with
            | wrReadRD => exact hp2
            | wrRetAck => rw [hqp]; exact hp2
            | wrRetFail => rw [hck]; exact hp2
            | wrCheckRes | wrCheckCP =>
                rcases hp2 with ⟨hres, hcp⟩
                refine ⟨hqp ▸ hres, fun hne => let ⟨ht, hf⟩ := hcp (hqp ▸ hne); ⟨?_, ?_⟩⟩
                · intro h1; simpa [hqp, hql, hr1s, Alg1SnapMatch] using ht (hql ▸ h1)
                · intro h0; simpa [hqp, hql] using hf (hql ▸ h0)
            | wrReadR | wrSetA _ | wrFlipT | wrSetRes =>
                rcases hp2 with ⟨h1, h2, h3, h4, h5⟩
                exact ⟨hql ▸ h1, by simpa [hqp, hql, hr1s] using h2, hsm_up h3, hqp ▸ h4, hqp ▸ h5⟩
            | wrReadA q' => rcases hp2 with ⟨h1, h2, h3, h4, h5⟩
                            exact ⟨hql ▸ h1, by simpa [hqp, hql, hr1s] using h2, hsm_up h3, hqp ▸ h4, hqp ▸ h5.1,
                              hql ▸ h5.2.1, hr1s ▸ h5.2.2.1,
                              fun ht => hr1s ▸ harr_keep _ (hr1s ▸ h5.2.2.1) (h5.2.2.2 (hwr ▸ ht))⟩
            | wrSetCP2 =>
                rcases hp2 with ⟨h1, h2, h3, h4, h5⟩
                refine ⟨hql ▸ h1, by simpa [hqp, hql, hr1s] using h2, hsm_up h3, hqp ▸ h4,
                  fun hf => hreg_ne (h5.1 (hwr ▸ hf)), ?_⟩
                rcases h5.2 with ⟨k, hk⟩ | ⟨hkn, tw, htw1, htw2⟩
                · exact Or.inl ⟨k, hck ▸ hk⟩
                · rcases hch_up idq tw hidq htw1 htw2 with ⟨tw', ht1, ht2⟩
                  exact Or.inr ⟨hck ▸ hkn, tw', ht1, ht2⟩
            | _ => exact False.elim hp2

private theorem alg1Inv_sameMem {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g g' : Alg1Ghost N Val} (p : Fin N) (hinv : Alg1Inv st g)
    (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st')
    (htime : st.time ≤ st'.time) (hhist : st'.hist = st.hist)
    (hregR : st'.cfg.shared.regR = st.cfg.shared.regR) (hlin : g'.lin = g.lin) (hrver : g'.rVer = g.rVer)
    (hq : ∀ q ≠ p, st'.cfg.priv q = st.cfg.priv q ∧ st'.cfg.localVar q = st.cfg.localVar q ∧
      st'.cfg.status q = st.cfg.status q ∧ g'.r1Ver q = g.r1Ver q ∧ g'.r1Snap q = g.r1Snap q ∧
      g'.changedAfterR1 q = g.changedAfterR1 q ∧ g'.curKey q = g.curKey q ∧ g'.wroteRInCur q = g.wroteRInCur q)
    (hr1sub : ∀ q tw, g'.changedAfterR1 q = some tw → g.changedAfterR1 q = some tw)
    (harr_keep : ∀ q r b, q ≠ p → st.cfg.shared.arrA q r b = true → st'.cfg.shared.arrA q r b = true)
    (harr_gain : ∀ q r b, q ≠ p → st.cfg.shared.arrA q r b = false → st'.cfg.shared.arrA q r b = true →
      st.cfg.shared.regR.2 ≠ (some r, !b))
    (hpastR2_q : ∀ q, q ≠ p → (g.r1Snap q).2.1 = some p → (st.cfg.shared.arrA q p (!(g.r1Snap q).2.2) = true ∨
        ((st.cfg.priv p).toggle = !(g.r1Snap q).2.2 ∧ ¬ Alg1QAtOrPastWFlip st p q (!(g.r1Snap q).2.2)) ∨
        Alg1QBeforeFlip st g p (g.r1Snap q).2.2) →
      (st'.cfg.shared.arrA q p (!(g.r1Snap q).2.2) = true ∨ ((st'.cfg.priv p).toggle = !(g.r1Snap q).2.2 ∧
        ¬ Alg1QAtOrPastWFlip st' p q (!(g.r1Snap q).2.2)) ∨ Alg1QBeforeFlip st' g' p (g.r1Snap q).2.2))
    (htog_p : ∀ qt, st.cfg.shared.regR.2 = (some p, qt) → (st'.cfg.priv p).toggle = !qt ∨ Alg1QBeforeFlip st' g' p qt)
    (hreg_p : Alg1RegRMarkerP st' g' p) (hproc_p : Alg1ProcInv st' g' p) : Alg1Inv st' g' := by
  have hqb : ∀ r qt, r ≠ p → (Alg1QBeforeFlip st g r qt ↔ Alg1QBeforeFlip st' g' r qt) := fun _ _ hrp => by
    rcases hq _ hrp with ⟨hpv, hloc, hst, _, _, _, _, hwr⟩; simp [Alg1QBeforeFlip, hpv, hloc, hst, hwr]
  have hqf : ∀ r x b, r ≠ p → (Alg1QAtOrPastWFlip st r x b ↔ Alg1QAtOrPastWFlip st' r x b) := fun _ _ _ hrp => by
    rcases hq _ hrp with ⟨_, hloc, hst, _⟩; simp [Alg1QAtOrPastWFlip, hloc, hst]
  have hpast_q : ∀ q, q ≠ p → Alg1WritePastR2 st g q → Alg1WritePastR2 st' g' q := fun q hqp hpast =>
    alg1WritePastR2_frame_sameArr hpast (hq q hqp).2.2.2.2.1 (fun r _ h => harr_keep q r _ hqp h)
      (fun r hrp => ⟨by rw [(hq r hrp).1], fun _ h => (hqf r q _ hrp).2 h, fun _ h => (hqb r _ hrp).1 h⟩)
      (hpastR2_q q hqp)
  refine ⟨hwf', hlin ▸ hinv.lin_sorted, hlin ▸ hinv.lin_nodup, hlin ▸ hinv.lin_stepOK,
    by simpa [hlin, hregR] using hinv.lin_fold,
    (fun item hm => let ⟨hlt, h1, h2, h3, h4, h5, h6⟩ := hinv.lin_items item (hlin ▸ hm)
      ⟨hhist ▸ hlt, by simpa [hhist] using h1, by simpa [hhist] using h2, lt_of_lt_of_le h3 htime,
        lt_of_lt_of_le h4 htime, by simpa [hhist] using h5, by simpa [hlin] using h6⟩),
    (fun i hi r hr => by simpa [hlin] using hinv.hist_ok i (hhist ▸ hi) r (by simpa [hhist] using hr)),
    (fun i hi hf => by simpa [hlin] using hinv.hist_fail i (hhist ▸ hi) (by simpa [hhist] using hf)),
    (fun i hi he => by simpa [hhist] using hinv.hist_incomplete i (hhist ▸ hi) (by simpa [hhist] using he)),
    (fun h0 => by simpa [hregR] using hinv.rVer_none (hrver ▸ h0)),
    (fun h0 => by simpa [hregR] using hinv.rVer_some (hrver ▸ h0)),
    (fun w hw => by simpa [hrver] using hinv.rVer_pos_of_write w (hlin ▸ hw)),
    (fun q qt hq2 => by rw [hregR] at hq2; by_cases hqp : q = p; subst q; exact htog_p qt hq2
                        exact (hinv.toggle_regR q qt hq2).elim (fun h1 => Or.inl ((hq q hqp).1.symm ▸ h1))
                          (fun h2 => Or.inr ((hqb q qt hqp).1 h2))),
    (fun q => by by_cases hqp : q = p; subst q; exact hreg_p
                 rcases hq q hqp with ⟨hpv, hloc, hst, _, _, _, _, hwr⟩; have hm := hinv.regR_marker q
                 cases hsq : st.cfg.status q <;>
                   simp only [Alg1RegRMarkerP, hsq, hst, hpv, hloc, hwr, hregR] at hm ⊢ <;> exact hm),
    (fun q tw hq2 => by simpa [hlin] using hinv.writer_marker_r1 q tw (hr1sub q tw hq2)),
    (fun q => by
      by_cases hqp : q = p; subst q; exact hproc_p
      rcases hq q hqp with ⟨hpv, hloc, hst, hr1v, hrs, hchr, hck, hwr⟩
      refine alg1Inv_frame_proc (hinv.proc_inv q) hst hpv hloc hr1v hrs hck hwr (le_of_eq hrver.symm)
        (fun x hx _ => hlin ▸ hx) (fun x hx _ => hlin ▸ hx) (fun h => by simpa [hregR] using h) ?_
        (fun _ tw _ htw hlt => ⟨tw, hchr.symm ▸ htw, by simpa [hhist] using hlt⟩) (hpast_q q hqp)
        (fun r _ h => harr_keep q r _ hqp h) (fun _ _ f r hr hreq =>
          harr_keep q r _ hqp (f r hr (by simpa [hregR, hrs] using hreq)))
      intro _ b _ hpre; refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · have ⟨ha, hb⟩ := hpre.1 (by simpa [hr1v, hrver] using heq)
        refine ⟨by simpa [hregR, hrs] using ha, fun hcb r hr => ?_⟩; rw [hrs] at hr
        cases hpre_a : st.cfg.shared.arrA q r (!(g.r1Snap q).2.2) with
        | true => have := hb hcb r hr; rw [hpre_a] at this; cases this
        | false => cases hpost_a : st'.cfg.shared.arrA q r (!(g.r1Snap q).2.2) with
          | false => rw [hrs]; exact hpost_a
          | true =>
              exact False.elim
                (harr_gain q r _ hqp hpre_a hpost_a (Prod.ext (by rw [ha, hr]) (by rw [ha]; simp)))
      · rcases hpre.2 (by simpa [hr1v, hrver] using hlt) with ⟨hn, tw, htw1, htw2⟩
        exact ⟨by simpa [hregR] using hn, tw, hchr.symm ▸ htw1, by simpa [hhist] using htw2⟩)⟩

private theorem alg1Inv_privStep {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (p : Fin N) (hinv : Alg1Inv st g)
    (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st') (htime : st.time ≤ st'.time)
    (hhist : st'.hist = st.hist) (hsh : st'.cfg.shared = st.cfg.shared)
    (hq : ∀ q ≠ p, st'.cfg.priv q = st.cfg.priv q ∧ st'.cfg.localVar q = st.cfg.localVar q ∧
      st'.cfg.status q = st.cfg.status q)
    (hpastR2_q : ∀ q, q ≠ p → (g.r1Snap q).2.1 = some p → (st.cfg.shared.arrA q p (!(g.r1Snap q).2.2) = true ∨
        ((st.cfg.priv p).toggle = !(g.r1Snap q).2.2 ∧ ¬ Alg1QAtOrPastWFlip st p q (!(g.r1Snap q).2.2)) ∨
        Alg1QBeforeFlip st g p (g.r1Snap q).2.2) →
      (st'.cfg.shared.arrA q p (!(g.r1Snap q).2.2) = true ∨ ((st'.cfg.priv p).toggle = !(g.r1Snap q).2.2 ∧
        ¬ Alg1QAtOrPastWFlip st' p q (!(g.r1Snap q).2.2)) ∨ Alg1QBeforeFlip st' g p (g.r1Snap q).2.2))
    (htog_p : ∀ qt, st.cfg.shared.regR.2 = (some p, qt) → (st'.cfg.priv p).toggle = !qt ∨ Alg1QBeforeFlip st' g p qt)
    (hreg_p : Alg1RegRMarkerP st' g p) (hproc_p : Alg1ProcInv st' g p) : Alg1Inv st' g :=
  alg1Inv_sameMem p hinv hwf' htime hhist (congrArg Alg1Shared.regR hsh) rfl rfl
    (fun q hqp => let ⟨a, b, c⟩ := hq q hqp; ⟨a, b, c, rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ h => h)
    (fun _ _ _ _ h => by simpa [hsh] using h) (fun _ _ _ _ h1 h2 => by simp [hsh, h1] at h2)
    hpastR2_q htog_p hreg_p hproc_p

private theorem alg1Inv_privBef {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (p : Fin N) (hinv : Alg1Inv st g)
    (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st') (htime : st.time ≤ st'.time)
    (hhist : st'.hist = st.hist) (hsh : st'.cfg.shared = st.cfg.shared)
    (htog_eq : (st'.cfg.priv p).toggle = (st.cfg.priv p).toggle)
    (hloc_no : ∀ q b, Alg1QAtOrPastWFlip st' p q b → Alg1QAtOrPastWFlip st p q b)
    (hbef_up : ∀ qt, Alg1QBeforeFlip st g p qt → Alg1QBeforeFlip st' g p qt)
    (hq : ∀ q ≠ p, st'.cfg.priv q = st.cfg.priv q ∧ st'.cfg.localVar q = st.cfg.localVar q ∧
      st'.cfg.status q = st.cfg.status q)
    (hreg_p : Alg1RegRMarkerP st' g p) (hproc_p : Alg1ProcInv st' g p) : Alg1Inv st' g :=
  alg1Inv_privStep p hinv hwf' htime hhist hsh hq
    (fun q _ _ hp => hp.elim (fun h1 => Or.inl (by simpa [hsh] using h1))
      (fun h2 => h2.elim (fun ⟨ha, hb⟩ => Or.inr (Or.inl ⟨htog_eq.symm ▸ ha, fun h => hb (hloc_no q _ h)⟩))
        (fun hb => Or.inr (Or.inr (hbef_up _ hb)))))
    (fun qt hq => (hinv.toggle_regR p qt hq).elim (fun h1 => Or.inl (htog_eq.symm ▸ h1)) (Or.inr ∘ hbef_up qt))
    hreg_p hproc_p

private theorem alg1QAtOrPastWFlip_false {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {p : Fin N}
    {ph' : ProcStatus (RWOp Val) Unit (Alg1Phase N)} (hst : st.cfg.status p = ph')
    (hph : match ph' with
      | .running (.write _) _ _ (.body (.wSetA _)) | .running (.write _) _ _ (.body .wFlipT)
      | .recovering (.write _) _ _ (.body (.wrSetA _)) | .recovering (.write _) _ _ (.body .wrFlipT) => False
      | _ => True) : ∀ q b, ¬ Alg1QAtOrPastWFlip st p q b := fun q b hat => by
  simp only [Alg1QAtOrPastWFlip, hst] at hat
  cases ph' with
  | idle | crashed _ _ _ => cases hat
  | running op _ _ ph | recovering op _ _ ph =>
      cases op with
      | read => cases hat
      | write _ =>
          cases ph with
          | opEntry | recEntry => cases hat
          | body pc => cases pc <;> first | exact False.elim hph | cases hat

private theorem alg1Inv_stepNoBef {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (p : Fin N) (hinv : Alg1Inv st g) (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st')
    (hsh : st'.cfg.shared = st.cfg.shared) (htog : (st'.cfg.priv p).toggle = (st.cfg.priv p).toggle)
    (hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt)
    {ph' : ProcStatus (RWOp Val) Unit (Alg1Phase N)} (hst_p : st'.cfg.status p = ph')
    (hph' : match ph' with
      | .running (.write _) _ _ (.body (.wSetA _)) | .running (.write _) _ _ (.body .wFlipT)
      | .recovering (.write _) _ _ (.body (.wrSetA _)) | .recovering (.write _) _ _ (.body .wrFlipT) => False
      | _ => True)
    (hq : ∀ q ≠ p, st'.cfg.priv q = st.cfg.priv q ∧ st'.cfg.localVar q = st.cfg.localVar q ∧
      st'.cfg.status q = st.cfg.status q)
    (hreg_p : Alg1RegRMarkerP st' g p) (hproc_p : Alg1ProcInv st' g p)
    (htime : st.time ≤ st'.time := by exact Nat.le_succ _) (hhist : st'.hist = st.hist := by rfl) :
    ∃ g', Alg1Inv st' g' :=
  ⟨g, alg1Inv_privBef p hinv hwf' htime hhist hsh htog
    (fun q b hat => False.elim (alg1QAtOrPastWFlip_false hst_p hph' q b hat))
    (fun qt hb => False.elim (hnb qt hb)) hq hreg_p hproc_p⟩

private theorem alg1Priv_updCp {N : ℕ} {Val : Type} (pv : Fin N → Alg1Priv N Val) (p : Fin N) (c : ℕ) :
    let pv' := Function.update pv p { pv p with cp := c } p
    pv'.cp = c ∧ pv'.toggle = (pv p).toggle ∧ pv'.rd = (pv p).rd ∧ pv'.result = (pv p).result := by
  simp [Function.update_self]

private theorem alg1Priv_updTog {N : ℕ} {Val : Type} (pv : Fin N → Alg1Priv N Val) (p : Fin N) (t : Bool) :
    let pv' := Function.update pv p { pv p with toggle := t } p
    pv'.toggle = t ∧ pv'.cp = (pv p).cp ∧ pv'.rd = (pv p).rd ∧ pv'.result = (pv p).result := by
  simp [Function.update_self]

private theorem alg1Priv_updRes {N : ℕ} {Val : Type} (pv : Fin N → Alg1Priv N Val)
    (p : Fin N) (r : Option (RWOutcome Val)) :
    let pv' := Function.update pv p { pv p with result := r } p
    pv'.result = r ∧ pv'.toggle = (pv p).toggle ∧ pv'.cp = (pv p).cp ∧ pv'.rd = (pv p).rd := by
  simp [Function.update_self]

private theorem alg1Priv_updRd {N : ℕ} {Val : Type} (pv : Fin N → Alg1Priv N Val)
    (p : Fin N) (r : Option (Bool × Val × Option (Fin N) × Bool)) :
    let pv' := Function.update pv p { pv p with rd := r } p
    pv'.rd = r ∧ pv'.toggle = (pv p).toggle ∧ pv'.cp = (pv p).cp ∧ pv'.result = (pv p).result := by
  simp [Function.update_self]

private theorem alg1Inv_inv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (hinv : Alg1Inv st g)
    {p : Fin N} {op : RWOp Val} (hev : execEvent (alg1DetectableRW N Val vInit) st (.inv p op ()) = some st') :
    ∃ g', Alg1Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  cases hsp : st.cfg.status p with
  | running _ _ _ _ | crashed _ _ _ | recovering _ _ _ _ => simp [execEvent, hsp] at hev
  | idle =>
      simp only [execEvent, hsp] at hev; injection hev with hev; subst hev
      let g' : Alg1Ghost N Val :=
        { g with curKey := Function.update g.curKey p none, wroteRInCur := Function.update g.wroteRInCur p false }
      have hnotin : st.hist.length ∉ g.lin.map KeyedLinItem.id := fun hm => by
        rcases List.mem_map.1 hm with ⟨x, hx, hid⟩; exact Nat.lt_irrefl _ (hid ▸ (hinv.lin_items x hx).1)
      have hup : ∀ r ≠ p, Function.update st.cfg.priv p ((alg1DetectableRW N Val vInit).onInvokePriv p op ()
            (st.cfg.priv p)) r = st.cfg.priv r ∧
          Function.update st.cfg.localVar p (alg1DetectableRW N Val vInit).initLocal r = st.cfg.localVar r ∧
          Function.update st.cfg.status p (.running op () st.hist.length
            (alg1DetectableRW N Val vInit).opInitPC) r = st.cfg.status r ∧
          Function.update g.wroteRInCur p false r = g.wroteRInCur r ∧
          Function.update g.curKey p none r = g.curKey r := fun _ hr =>
        ⟨Function.update_of_ne hr _ _, Function.update_of_ne hr _ _, Function.update_of_ne hr _ _,
         Function.update_of_ne hr _ _, Function.update_of_ne hr _ _⟩
      have hlt_h : ∀ {i}, i < st.hist.length + 1 → i < st.hist.length ∨ i = st.hist.length := fun hi => by omega
      refine ⟨g', hwf', hinv.lin_sorted, hinv.lin_nodup, hinv.lin_stepOK, hinv.lin_fold,
        (fun item hm => let ⟨hlt, h1, h2, h3, h4, h5, h6⟩ := hinv.lin_items item hm
          ⟨by simp; omega, by simpa [List.getElem_append_left hlt] using h1,
           by simpa [List.getElem_append_left hlt] using h2, Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4,
           fun et het => by
             simpa [List.getElem_append_left hlt] using h5 et (by simpa [List.getElem_append_left hlt] using het), h6⟩),
        (fun i hi r hr => (hlt_h (by simpa using hi)).elim
          (fun hlt => hinv.hist_ok i hlt r (by simpa [List.getElem_append_left hlt] using hr))
          (fun heq => by subst heq; simp at hr)),
        (fun i hi hf => (hlt_h (by simpa using hi)).elim
          (fun hlt => hinv.hist_fail i hlt (by simpa [List.getElem_append_left hlt] using hf))
          (fun heq => by subst heq; simp at hf)),
        (fun i hi he => (hlt_h (by simpa using hi)).elim
          (fun hlt => by dsimp only at he ⊢; rw [List.getElem_append_left hlt] at he ⊢
                         exact hinv.hist_incomplete i hlt he)
          (fun heq => by subst heq; simp)),
        hinv.rVer_none, hinv.rVer_some, hinv.rVer_pos_of_write, ?_, ?_, hinv.writer_marker_r1, ?_⟩
      · intro q qt hq; rcases hinv.toggle_regR q qt hq with h1 | h2
        · by_cases hqp : q = p
          · subst q; exact Or.inl (by dsimp only [alg1DetectableRW, alg1With]; rw [Function.update_self]; exact h1)
          · exact Or.inl (by dsimp only [alg1DetectableRW, alg1With]; rw [Function.update_of_ne hqp]; exact h1)
        · have hqp : q ≠ p := by rintro rfl; simp [Alg1QBeforeFlip, hsp] at h2
          rcases hup q hqp with ⟨hpv, hloc, hst, hwr, _⟩; exact Or.inr (by
            dsimp only [Alg1QBeforeFlip, g', alg1DetectableRW, alg1With] at *; rw [hpv, hloc, hst, hwr]; exact h2)
      · intro q; by_cases hqp : q = p
        · subst q; cases op <;> (
            dsimp only [Alg1RegRMarkerP, alg1DetectableRW, alg1With]; rw [Function.update_self]; simp)
        · rcases hup q hqp with ⟨hpv, hloc, hst, hwr, _⟩; have hmq := hinv.regR_marker q
          dsimp only [Alg1RegRMarkerP, g', alg1DetectableRW, alg1With] at hmq ⊢
          dsimp only [alg1DetectableRW, alg1With] at hpv hloc hst; rw [hpv, hloc, hst, hwr]; exact hmq
      · intro q; by_cases hqp : q = p
        · subst q; refine ⟨(hinv.proc_inv p).1, ?_⟩; cases op <;> (
            dsimp only [Alg1ProcInv, Alg1WriteCoreInv, alg1DetectableRW, alg1With, g']
            rw [Function.update_self, Function.update_self, Function.update_self]; simp [hnotin])
        · have hltq : ∀ idq, (st.cfg.status q).opId? = some idq → idq < st.hist.length := fun idq hid => by
            have hsv := hinv.wf.status_valid q; cases hsq' : st.cfg.status q <;>
              simp [hsq', ProcStatus.opId?] at hid hsv <;> (subst hid; exact hsv.1)
          rcases hup q hqp with ⟨hpv, hloc, hst, hwr, hck⟩
          exact alg1Inv_frame_proc (hinv.proc_inv q) hst hpv hloc rfl rfl hck hwr le_rfl (fun _ hx _ => hx)
            (fun _ hx _ => hx) id (fun idq _ hid hpre => ⟨hpre.1, fun hlt =>
              let ⟨hn, tw, htw1, htw2⟩ := hpre.2 hlt; ⟨hn, tw, htw1, fun e he => by
                rw [List.getElem?_append_left (hltq idq hid)] at he; exact htw2 e he⟩⟩)
            (fun idq tw hid htw hlt => ⟨tw, htw, fun e he => by
              rw [List.getElem?_append_left (hltq idq hid)] at he; exact hlt e he⟩)
            (fun hpast => alg1WritePastR2_frame_sameArr (p := p) hpast rfl (fun _ _ h => h)
              (fun r hrp => let ⟨hpv', hloc', hst', hwr', _⟩ := hup r hrp
                ⟨congrArg Alg1Priv.toggle hpv', fun _ h => by simpa [Alg1QAtOrPastWFlip, hloc', hst'] using h,
                 fun _ h => by
                   dsimp only [Alg1QBeforeFlip, g', alg1DetectableRW, alg1With]
                   dsimp only [alg1DetectableRW, alg1With] at hpv' hloc' hst'
                   rw [hpv', hloc', hst', hwr']; exact h⟩)
              (fun _ hp => hp.elim Or.inl (fun h2 => h2.elim (fun ⟨h2a, _⟩ => Or.inr (Or.inl
                  ⟨by dsimp only [alg1DetectableRW, alg1With]; rw [Function.update_self]; exact h2a,
                   fun h => by cases op <;> (dsimp only [Alg1QAtOrPastWFlip, alg1DetectableRW, alg1With] at h
                                             rw [Function.update_self] at h; simp at h)⟩))
                (fun h3 => by simp [Alg1QBeforeFlip, hsp] at h3))))
            (fun _ _ h => h) (fun _ _ f _ hr hreq => f _ hr hreq)

private theorem alg1Inv_crash {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (hinv : Alg1Inv st g)
    (hev : execEvent (alg1DetectableRW N Val vInit) st .crash = some st') : Alg1Inv st' g := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  let st1 : ExecState (alg1DetectableRW N Val vInit) :=
    { cfg :=
        { st.cfg with
          localVar := fun _ => (alg1DetectableRW N Val vInit).initLocal,
          status := fun r => match st.cfg.status r with
            | .idle => .idle
            | .running op arg id _ | .crashed op arg id | .recovering op arg id _ => .crashed op arg id },
      hist := st.hist, time := st.time + 1 }
  simp only [execEvent] at hev; injection hev with hst1
  have hst_eq : st1 = st' := by rw [← hst1]; dsimp only [st1]; congr 1; congr 1; funext r; cases st.cfg.status r <;> rfl
  rw [← hst_eq] at hwf' ⊢
  have hbef : ∀ q qt, Alg1QBeforeFlip st g q qt → Alg1QBeforeFlip st1 g q qt := fun q qt ⟨htog, hmat⟩ => by
    refine ⟨htog, ?_⟩; have hp := hinv.proc_inv q
    cases hsq : st.cfg.status q with
    | idle => simp [hsq] at hmat
    | running opq argq _ phq =>
        cases argq; cases opq with
        | read => simp [hsq] at hmat
        | write _ =>
            cases phq with
            | opEntry | recEntry => simp [hsq] at hmat
            | body _ =>
                simp only [st1, hsq] at hmat ⊢; simp only [Alg1ProcInv, hsq] at hp
                rcases hmat.1 with ⟨rfl, hcp1, hwr⟩ | ⟨_, rfl⟩ | rfl
                · exact ⟨Or.inr ⟨hcp1, hwr⟩, (hp.2.2.1.2.2.2.1 hcp1).1, _, _, _,
                    by simpa [hmat.2] using hp.2.2.2.2.1⟩
                all_goals (rcases hp.2.2.2 with ⟨_, hrd, hcp2, hres, _⟩
                           exact ⟨Or.inl hcp2, hres, _, _, _, by simpa [hmat.2] using hrd⟩)
    | crashed opq argq _ => cases argq; cases opq with
        | read => simp [hsq] at hmat | write _ => simpa [st1, hsq] using hmat
    | recovering opq argq _ _ => cases argq; cases opq with
        | read => simp [hsq] at hmat
        | write _ => simp only [st1, hsq] at hmat ⊢; rcases hmat with ⟨ha, hb2, qv, mq, qt', hrd, _⟩
                     exact ⟨ha, hb2, qv, mq, qt', hrd⟩
  have hcore_up : ∀ q valq idq, Alg1WriteCoreInv st g q valq idq → Alg1WriteCoreInv st1 g q valq idq :=
    fun q valq idq ⟨c1, c2, c0, c1p, c2p⟩ => ⟨c1, c2, c0, fun h1 => let ⟨a, b, c, d, hpast, f⟩ := c1p h1
      ⟨a, b, c, d, fun r hr => (hpast r hr).elim Or.inl (fun h => h.elim (fun ⟨h2a, _⟩ => Or.inr (Or.inl
        ⟨h2a, by simp only [Alg1QAtOrPastWFlip, st1]; cases st.cfg.status r <;> simp⟩))
        (fun h3' => Or.inr (Or.inr (hbef r _ h3')))), f⟩, c2p⟩
  refine ⟨hwf', hinv.lin_sorted, hinv.lin_nodup, hinv.lin_stepOK, hinv.lin_fold,
    (fun item hm => let ⟨hlt, h1, h2, h3, h4, h5, h6⟩ := hinv.lin_items item hm
      ⟨hlt, h1, h2, Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4, h5, h6⟩),
    hinv.hist_ok, hinv.hist_fail, hinv.hist_incomplete, hinv.rVer_none, hinv.rVer_some, hinv.rVer_pos_of_write,
    (fun q qt hq => (hinv.toggle_regR q qt hq).elim Or.inl (fun h => Or.inr (hbef q qt h))),
    ?_, hinv.writer_marker_r1, ?_⟩
  · intro q; have hm := hinv.regR_marker q; have hp := hinv.proc_inv q
    cases hsq : st.cfg.status q with
    | idle => simp [Alg1RegRMarkerP, st1, hsq]
    | crashed op arg _ | recovering op arg _ _ => cases arg; cases op with
      | read => simp [Alg1RegRMarkerP, st1, hsq] | write _ => simpa [Alg1RegRMarkerP, st1, hsq] using hm
    | running op arg _ ph =>
        cases arg; cases op with
        | read => simp [Alg1RegRMarkerP, st1, hsq]
        | write _ =>
            simp only [Alg1ProcInv, hsq] at hp; simp only [Alg1RegRMarkerP, st1, hsq] at hm ⊢; intro hcp
            have hp2 := hp.2.2.2
            cases ph with
            | recEntry => exact False.elim hp2
            | opEntry => have : (st.cfg.priv q).cp = 0 := hp2; rcases hcp with h2 | ⟨h1, _⟩ <;> omega
            | body pc => cases pc with
              | wReadR1 => have : (st.cfg.priv q).cp = 0 := hp2; rcases hcp with h2 | ⟨h1, _⟩ <;> omega
              | wResetA => have := hp2.1; rcases hcp with h2 | ⟨h1, _⟩ <;> omega
              | wReadT | wWriteRD | wReadR2 | wSetCP1 =>
                  have : (st.cfg.priv q).cp = 0 := by first | exact hp2.2.2.2 | exact hp2.2.2.2.1
                  rcases hcp with h2 | ⟨h1, _⟩ <;> omega
              | wWriteR => have hwr0 := hp2.2.1; rcases hcp with h2 | ⟨_, hwrt⟩ <;> [omega; simp [hwr0] at hwrt]
              | wSetCP2 | wSetA _ | wFlipT | wSetRes | wRet =>
                  rcases hp2 with ⟨_, hrd, _, _⟩; exact ⟨_, _, _, _, hrd, hm (by simp)⟩
              | _ => exact False.elim hp2
  · intro q; have hp := hinv.proc_inv q; refine ⟨hp.1, ?_⟩
    have hrres : ∀ {idq}, (st.cfg.priv q).result = none → (∃ tr item, g.curKey q = some (tr, 0, 0) ∧ item ∈ g.lin ∧
        item.id = idq ∧ item.key = (tr, 0, 0) ∧ item.op = .read ∧ item.resp = .readVal (st.cfg.localVar q).readRes) →
        Alg1ReadResInv st1 g q idq := fun hres ⟨tr, it, hm⟩ => by
      unfold Alg1ReadResInv; rw [hres]; exact Or.inr ⟨tr, it, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩
    cases hsq : st.cfg.status q with
    | idle => simp [st1, hsq]
    | crashed op arg _ =>
        simp only [Alg1ProcInv, hsq] at hp; cases arg; cases op with
        | write _ => simpa [Alg1ProcInv, hsq, st1] using hcore_up q _ _ hp.2
        | read => dsimp only [Alg1ProcInv, st1]; rw [hsq]; exact alg1ReadResInv_frame hp.2 rfl rfl (fun _ hx _ => hx) id
    | running op arg _ ph =>
        simp only [Alg1ProcInv, hsq] at hp; cases arg; cases op with
        | write _ => simpa [Alg1ProcInv, hsq, st1] using hcore_up q _ _ hp.2.2.1
        | read =>
            dsimp only [Alg1ProcInv, st1]; rw [hsq]; have h2 := hp.2.2
            cases ph with
            | recEntry => exact False.elim h2
            | opEntry => unfold Alg1ReadResInv; rw [h2.1]; exact Or.inl h2.2
            | body pc => cases pc with
              | rReadR => unfold Alg1ReadResInv; rw [h2.1]; exact Or.inl h2.2
              | rSetRes => exact hrres h2.1 h2.2
              | rRet => unfold Alg1ReadResInv; rw [h2.1]; exact h2.2
              | _ => exact False.elim h2
    | recovering op arg _ ph =>
        simp only [Alg1ProcInv, hsq] at hp; cases arg; cases op with
        | write _ => simpa [Alg1ProcInv, hsq, st1] using hcore_up q _ _ hp.2.2.1
        | read =>
            dsimp only [Alg1ProcInv, st1]; rw [hsq]; have h2 := hp.2.2
            cases ph with
            | opEntry => exact False.elim h2
            | recEntry => exact h2
            | body pc => cases pc with
              | rrCheckRes => exact h2
              | rReadR => exact h2.2
              | rSetRes => exact hrres h2.1 h2.2
              | rRet => unfold Alg1ReadResInv; rw [h2.1]; exact h2.2
              | _ => exact False.elim h2

private theorem alg1Inv_recover {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (hinv : Alg1Inv st g) {p : Fin N}
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.recover p) = some st') : Alg1Inv st' g := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  cases hsp : st.cfg.status p with
  | idle | running _ _ _ _ | recovering _ _ _ _ => simp [execEvent, hsp] at hev
  | crashed op arg _ =>
      cases arg; simp only [execEvent, hsp] at hev; injection hev with hev; subst hev; have hprev := hinv.proc_inv p
      refine alg1Inv_privBef p hinv hwf' (Nat.le_succ _) rfl rfl rfl (fun _ _ hat => by
          cases op <;> simp [Alg1QAtOrPastWFlip, alg1DetectableRW, alg1With, Function.update_self] at hat)
        (fun _ h2 => by
          cases op with
          | read => simp [Alg1QBeforeFlip, hsp] at h2
          | write _ =>
              exact alg1QBeforeFlip_rec_preserve h2 rfl rfl rfl rfl trivial
                (by dsimp only [alg1DetectableRW, alg1With]; rw [Function.update_self])
                (fun _ _ _ h => by simp [hsp] at h))
        (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩)
        (by
          have hm := hinv.regR_marker p
          cases op with
          | read => simp [Alg1RegRMarkerP, Function.update_self]
          | write _ => simpa [Alg1RegRMarkerP, hsp, Function.update_self] using hm)
        ⟨hprev.1, by
          cases op with
          | read =>
              simp only [Alg1ProcInv, alg1DetectableRW, alg1With, hsp, Function.update_self] at hprev ⊢
              exact ⟨(fun h => by cases h), hprev.2⟩
          | write _ =>
              simp only [Alg1ProcInv, alg1DetectableRW, alg1With, hsp, Function.update_self] at hprev ⊢
              refine ⟨(fun h => by cases h), alg1WriteCoreInv_frame hprev.2 rfl rfl rfl rfl (fun _ hx _ => hx)
                id id (fun h => h) (fun hpast => alg1WritePastR2_self_preserve hpast rfl rfl
                  (fun r hrp => ⟨rfl, Function.update_of_ne hrp _ _, Function.update_of_ne hrp _ _, rfl⟩) rfl
                  (fun _ hat => by simp [Alg1QAtOrPastWFlip, Function.update_self] at hat)
                  (fun _ h => alg1QBeforeFlip_rec_preserve h rfl rfl rfl rfl trivial
                    (by dsimp only; rw [Function.update_self]; rfl) (fun _ _ _ h0 => by simp [hsp] at h0)))
                (fun _ _ f _ hr hreq => f _ hr hreq), trivial⟩⟩

private theorem alg1Inv_ret {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (hinv : Alg1Inv st g) {p : Fin N} {opId : ℕ} (hop : (st.cfg.status p).opId? = some opId)
    (hlt_id : opId < st.hist.length) (out : RecOutcome (RWOutcome Val))
    (hout : match out with
      | .ok r => ∃ item ∈ g.lin, item.id = opId ∧ item.resp = r | .fail => opId ∉ g.lin.map KeyedLinItem.id)
    (htog : ∀ qt, st.cfg.shared.regR.2 = (some p, qt) → (st.cfg.priv p).toggle = !qt)
    (hnot_bef : ∀ qt, ¬ Alg1QBeforeFlip st g p qt) :
    let st' : ExecState (alg1DetectableRW N Val vInit) :=
      { cfg := { st.cfg with status := Function.update st.cfg.status p .idle }
        hist := st.hist.set opId { st.hist[opId]'hlt_id with outcome := some out, endTime := some (st.time + 1) }
        time := st.time + 1 }
    WellFormedState (alg1DetectableRW N Val vInit) st' → Alg1Inv st' g := by
  intro st' hwf'
  have hne : ∀ i ≠ opId, ∀ h1 h2, st'.hist[i]'h1 = st.hist[i]'h2 := fun _ h _ _ => by dsimp [st']; simp [h.symm]
  have hqne : ∀ i ≠ opId, st'.hist[i]? = st.hist[i]? := fun _ h => by dsimp [st']; simp [h.symm]
  have hpast_q : ∀ q, q ≠ p → Alg1WritePastR2 st g q → Alg1WritePastR2 st' g q := fun q _ hpast =>
    alg1WritePastR2_frame_sameArr hpast rfl (fun _ _ h => h)
      (fun r hrp => ⟨rfl, fun _ h => by simpa [Alg1QAtOrPastWFlip, st', Function.update_of_ne hrp] using h,
        fun _ h => by simpa [Alg1QBeforeFlip, st', Function.update_of_ne hrp] using h⟩)
      (fun _ hp => hp.elim Or.inl (fun h2 => h2.elim
        (fun ⟨h2a, _⟩ => Or.inr (Or.inl ⟨h2a, fun h => by simp [Alg1QAtOrPastWFlip, st', Function.update_self] at h⟩))
        (fun h3 => False.elim (hnot_bef _ h3))))
  refine ⟨hwf', hinv.lin_sorted, hinv.lin_nodup, hinv.lin_stepOK, hinv.lin_fold, ?_, ?_, ?_, ?_,
    hinv.rVer_none, hinv.rVer_some, hinv.rVer_pos_of_write, ?_, ?_, hinv.writer_marker_r1, ?_⟩
  · intro item hm; rcases hinv.lin_items item hm with ⟨hlt, h1, h2, h3, h4, h5, h6⟩
    have hlt' : item.id < st'.hist.length := by simpa [st'] using hlt
    refine ⟨hlt',
      (by by_cases heq : item.id = opId
          · subst heq; simpa [st'] using h1
          · simpa [st', hne _ heq hlt' hlt] using h1),
      (by by_cases heq : item.id = opId
          · subst heq; simpa [st'] using h2
          · simpa [st', hne _ heq hlt' hlt] using h2),
      Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4, ?_, h6⟩
    intro et het; by_cases heq : item.id = opId
    · subst heq; simp only [st', List.getElem_set_self, Option.some.injEq] at het ⊢
      rcases het with rfl; refine ⟨Nat.lt_succ_of_lt h3, ?_⟩; cases out with
      | fail => exact False.elim (hout (List.mem_map_of_mem hm))
      | ok r => rcases hout with ⟨x, hxm, hxid, hxr⟩
                rw [keyed_mem_eq_of_id_nodup hinv.lin_nodup hm hxm hxid.symm, hxr]; rfl
    · simpa [hne item.id heq hlt' hlt] using h5 et (by simpa [hne item.id heq hlt' hlt] using het)
  · intro i hi r hr; by_cases heq : i = opId
    · subst heq; simp only [st', List.getElem_set_self] at hr; cases out <;> [cases hr; (cases hr; exact hout)]
    · have hi' : i < st.hist.length := by simpa [st'] using hi
      rw [hne i heq hi hi'] at hr; exact hinv.hist_ok i hi' r hr
  · intro i hi hf; by_cases heq : i = opId
    · subst heq; simp only [st', List.getElem_set_self] at hf; cases out <;> [exact hout; cases hf]
    · have hi' : i < st.hist.length := by simpa [st'] using hi
      rw [hne i heq hi hi'] at hf; exact hinv.hist_fail i hi' hf
  · intro i hi he; by_cases heq : i = opId; subst heq; simp [st'] at he
    have hi' : i < st.hist.length := by simpa [st'] using hi
    rw [hne i heq hi hi'] at he ⊢; exact hinv.hist_incomplete i hi' he
  · intro q qt hq; by_cases hqp : q = p; subst q; exact Or.inl (htog qt hq)
    exact (hinv.toggle_regR q qt hq).elim Or.inl
      (fun h2 => Or.inr (by simpa [Alg1QBeforeFlip, st', Function.update_of_ne hqp] using h2))
  · intro q; by_cases hqp : q = p; subst q; simp [Alg1RegRMarkerP, st', Function.update_self]
    simpa [Alg1RegRMarkerP, st', Function.update_of_ne hqp] using hinv.regR_marker q
  · intro q; by_cases hqp : q = p; subst q; exact ⟨(hinv.proc_inv p).1, by simp [st', Function.update_self]⟩
    have hidq : ∀ idq, (st.cfg.status q).opId? = some idq → idq ≠ opId :=
      fun _ hid heq => hqp (opId?_inj hinv.wf hid (heq ▸ hop))
    exact alg1Inv_frame_proc (hinv.proc_inv q) (Function.update_of_ne hqp _ _) rfl rfl rfl rfl rfl rfl le_rfl
      (fun _ hx _ => hx) (fun _ hx _ => hx) id
      (fun idq _ hid hpre => ⟨hpre.1, fun hlt => let ⟨hn, tw, htw1, htw2⟩ := hpre.2 hlt
        ⟨hn, tw, htw1, fun e he => by rw [hqne idq (hidq idq hid)] at he; exact htw2 e he⟩⟩)
      (fun idq tw hid htw hlt => ⟨tw, htw, fun e he => by rw [hqne idq (hidq idq hid)] at he; exact hlt e he⟩)
      (hpast_q q hqp) (fun _ _ h => h) (fun _ _ f _ hr hreq => f _ hr hreq)

private theorem alg1Inv_rReadR {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (hinv : Alg1Inv st g) {p : Fin N} {opId : ℕ} (isRec : Bool)
    (hrec_id : if isRec = true then st.cfg.status p = .recovering .read () opId (.body .rReadR)
      else ∃ ph, st.cfg.status p = .running .read () opId ph ∧ (ph = .opEntry ∨ ph = .body .rReadR)) :
    let st' : ExecState (alg1DetectableRW N Val vInit) :=
      { cfg :=
          { st.cfg with
            localVar := Function.update st.cfg.localVar p
              ({ (st.cfg.localVar p : Alg1Local N Val) with readRes := st.cfg.shared.regR.1 } :
                (alg1DetectableRW N Val vInit).Local),
            status := Function.update st.cfg.status p (if isRec = true then .recovering .read () opId (.body .rSetRes)
              else .running .read () opId (.body .rSetRes)) },
        hist := st.hist, time := st.time + 1 }
    WellFormedState (alg1DetectableRW N Val vInit) st' → ∃ g', Alg1Inv st' g' := by
  intro st' hwf'
  let item : KeyedLinItem (RWOp Val) (RWOutcome Val) := ⟨(st.time, 0, 0), opId, .read, .readVal st.cfg.shared.regR.1⟩
  let l₁ := eraseById opId g.lin; let lin' := insertKeyed item l₁
  let g' : Alg1Ghost N Val := { g with lin := lin', curKey := Function.update g.curKey p (some (st.time, 0, 0)) }
  have ⟨hlt_id, hop_id, hend_id⟩ :
      ∃ hlt : opId < st.hist.length, st.hist[opId].op = .read ∧ st.hist[opId].endTime = none := by
    have hsv := hinv.wf.status_valid p; cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id
    · rcases hrec_id with ⟨_, hsp, _⟩; simp only [hsp] at hsv; exact ⟨hsv.1, hsv.2.2.1, hsv.2.2.2⟩
    · simp only [hrec_id] at hsv; exact ⟨hsv.1, hsv.2.2.1, hsv.2.2.2⟩
  have hlt_all : ∀ y ∈ l₁, LinKey.Lt y.key item.key :=
    fun y hy => Or.inl (hinv.lin_items y ((mem_eraseById_iff opId y g.lin).1 hy).1).2.2.2.1
  have hstep1 := rwSeqStepOK_erase_read vInit opId g.lin hinv.lin_stepOK fun x hx hxi =>
    ((by simpa [hxi] using (hinv.lin_items x hx).2.1 : st.hist[opId].op = x.op)).symm.trans hop_id
  have hstep' : RWSeqStepOK vInit lin' ∧ rwFold vInit lin' = st.cfg.shared.regR.1 := by
    dsimp only [lin']; rw [insertKeyed_eq_append item l₁ hlt_all]
    have ⟨hok, hfold⟩ := rwSeqStepOK_append vInit l₁ item hstep1.1
      (by simp only [item, applyRW]; rw [hstep1.2, hinv.lin_fold])
    exact ⟨hok, hfold.trans (by simp only [item, applyRW]; rw [hstep1.2, hinv.lin_fold])⟩
  have hsorted' := insertKeyed_sorted item (eraseById_sorted opId hinv.lin_sorted)
    fun y hy heq => by have hlt := hlt_all y hy; rw [heq] at hlt; exact linKey_not_lt_self _ hlt
  have hp_not_bef : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id
    · rcases hrec_id with ⟨_, hsp, _⟩; simp [hsp] at hm
    · simp [hrec_id] at hm
  have hloc_r : ∀ r ≠ p, st'.cfg.localVar r = st.cfg.localVar r := fun _ hr => Function.update_of_ne hr _ _
  have hst_r : ∀ r ≠ p, st'.cfg.status r = st.cfg.status r := fun _ hr => Function.update_of_ne hr _ _
  have hpast_q : ∀ q, q ≠ p → Alg1WritePastR2 st g q → Alg1WritePastR2 st' g' q := fun q _ hpast =>
    alg1WritePastR2_frame_sameArr (p := p) hpast rfl (fun _ _ h => h)
      (fun r hrp => ⟨rfl, fun _ h => by simpa [Alg1QAtOrPastWFlip, hloc_r _ hrp, hst_r _ hrp] using h,
        fun _ h => by simpa [Alg1QBeforeFlip, g', hloc_r _ hrp, hst_r _ hrp] using h⟩)
      (fun _ hp => hp.elim Or.inl (fun h2 => h2.elim (fun ⟨h2a, _⟩ => Or.inr (Or.inl ⟨h2a, fun h => by
        cases isRec <;> simp [Alg1QAtOrPastWFlip, st', Function.update_self] at h⟩))
        (fun h3 => False.elim (hp_not_bef _ h3))))
  refine ⟨g', hwf', hsorted', id_nodup_insertKeyed_erase item g.lin hinv.lin_nodup, hstep'.1, hstep'.2,
    ?_, ?_, ?_, hinv.hist_incomplete, hinv.rVer_none, hinv.rVer_some, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [mem_insertKeyed_iff, mem_eraseById_iff] at hx; rcases hx with rfl | ⟨hx, _⟩
    · refine ⟨hlt_id, hop_id, (hinv.wf.hist_valid opId hlt_id).2.1, Nat.lt_succ_self _, Nat.zero_lt_succ _,
        (fun _ het => by dsimp only [st', item] at het; rw [hend_id] at het; cases het), fun _ w hw heqw => ?_⟩
      rw [mem_insertKeyed_iff, mem_eraseById_iff] at hw; rcases hw with rfl | ⟨hwg, _⟩
      · simp [item] at heqw
      · have := (hinv.lin_items w hwg).2.2.2.1; dsimp only [item] at heqw; rw [heqw] at this; omega
    · rcases hinv.lin_items x hx with ⟨hlt, h1, h2, h3, h4, h5, h6⟩
      refine ⟨hlt, h1, h2, Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4, h5, fun hr w hw heqw => ?_⟩
      rw [mem_insertKeyed_iff, mem_eraseById_iff] at hw; rcases hw with rfl | ⟨hwg, _⟩
      · simp [item] at heqw
      · exact h6 hr w hwg heqw
  · intro i hi r hr
    have hne : i ≠ opId := fun heq => by subst heq; rw [hinv.hist_incomplete i hi hend_id] at hr; cases hr
    rcases hinv.hist_ok i hi r hr with ⟨x, hxm, hxid, hxr⟩
    exact ⟨x, (mem_insertKeyed_iff _ _ _).2 (Or.inr ((mem_eraseById_iff _ _ _).2 ⟨hxm, hxid.symm ▸ hne⟩)), hxid, hxr⟩
  · intro i hi hf hmem; rcases List.mem_map.1 hmem with ⟨x, hx, hid⟩
    rw [mem_insertKeyed_iff, mem_eraseById_iff] at hx; rcases hx with rfl | ⟨hx, _⟩
    · simp only [item] at hid; subst hid; rw [hinv.hist_incomplete opId hi hend_id] at hf; cases hf
    · exact hinv.hist_fail i hi hf (hid ▸ List.mem_map_of_mem hx)
  · intro w hw h1; rw [mem_insertKeyed_iff, mem_eraseById_iff] at hw
    rcases hw with rfl | ⟨hwg, _⟩; simp [item] at h1; exact hinv.rVer_pos_of_write w hwg h1
  · intro q qt hq; by_cases hqp : q = p
    · subst q; exact (hinv.toggle_regR p qt hq).elim Or.inl (fun h2 => False.elim (hp_not_bef qt h2))
    · exact (hinv.toggle_regR q qt hq).elim Or.inl
        (fun h2 => Or.inr (by simpa [Alg1QBeforeFlip, g', hloc_r _ hqp, hst_r _ hqp] using h2))
  · intro q; by_cases hqp : q = p; subst q; cases isRec <;> simp [Alg1RegRMarkerP, st', Function.update_self]
    simpa [Alg1RegRMarkerP, g', hloc_r _ hqp, hst_r _ hqp] using hinv.regR_marker q
  · intro q tw hq; rcases hinv.writer_marker_r1 q tw hq with ⟨⟨w, hwm, hwkey, vw, hwop⟩, hnor⟩
    have hwne : w.id ≠ opId := fun heq => by
      have hwi := (hinv.lin_items w hwm).2.1; simp only [heq] at hwi; rw [hop_id, hwop] at hwi; cases hwi
    refine ⟨⟨w, (mem_insertKeyed_iff _ _ _).2 (Or.inr ((mem_eraseById_iff _ _ _).2 ⟨hwm, hwne⟩)),
      hwkey, vw, hwop⟩, fun r hr hrop heqt => ?_⟩
    rw [mem_insertKeyed_iff, mem_eraseById_iff] at hr; rcases hr with rfl | ⟨hrg, _⟩
    · have := (hinv.lin_items w hwm).2.2.2.1; simp only [hwkey, item] at this heqt; omega
    · exact hnor r hrg hrop heqt
  · intro q; by_cases hqp : q = p
    · subst q; refine ⟨(hinv.proc_inv p).1, ?_⟩
      have hres_p : (st.cfg.priv p).result = none := by
        have hp := hinv.proc_inv p; cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id
        · rcases hrec_id with ⟨_, hsp, hph⟩; simp only [Alg1ProcInv, hsp] at hp
          rcases hph with rfl | rfl <;> exact hp.2.2.1
        · simp only [Alg1ProcInv, hrec_id] at hp; exact hp.2.2.1
      cases isRec <;>
        (dsimp only [Alg1ProcInv, st', g', alg1DetectableRW, alg1With]
         erw [Function.update_self, Function.update_self]; simp only [Bool.false_eq_true, ↓reduceIte]
         exact ⟨(fun h => by cases h), hres_p, st.time, item, Function.update_self _ _ _,
           (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, rfl, rfl, rfl⟩)
    · have hne_id : ∀ idq, (st.cfg.status q).opId? = some idq → idq ≠ opId := fun idq hid heq => by
        cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id
        · rcases hrec_id with ⟨_, hsp, _⟩; exact hqp (opId?_inj hinv.wf hid (by simp [hsp, ProcStatus.opId?, heq]))
        · exact hqp (opId?_inj hinv.wf hid (by simp [hrec_id, ProcStatus.opId?, heq]))
      exact alg1Inv_frame_proc (hinv.proc_inv q) (hst_r q hqp) rfl (hloc_r q hqp) rfl rfl
        (Function.update_of_ne hqp _ _) rfl le_rfl
        (fun x hx hid => (mem_insertKeyed_iff _ _ _).2 (Or.inr ((mem_eraseById_iff _ _ _).2 ⟨hx, hne_id x.id hid⟩)))
        (fun x hx hid => by
          dsimp only [g', lin', l₁] at hx; rw [mem_insertKeyed_iff, mem_eraseById_iff] at hx
          rcases hx with rfl | ⟨hxg, _⟩; exact False.elim (hne_id _ hid rfl); exact hxg)
        id (fun _ _ _ h => h) (fun _ tw _ h1 h2 => ⟨tw, h1, h2⟩) (hpast_q q hqp) (fun _ _ h => h)
        (fun _ _ f _ hr hreq => f _ hr hreq)

private theorem alg1Inv_rSetRes {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (isRec : Bool) (hinv : Alg1Inv st g) (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st')
    {p : Fin N} {opId : ℕ}
    (hsp : st.cfg.status p = if isRec = true then .recovering .read () opId (.body .rSetRes)
      else .running .read () opId (.body .rSetRes))
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st')
    (hr1 : g.r1Ver p ≤ g.rVer)
    (hitem : ∃ tr item, g.curKey p = some (tr, 0, 0) ∧ item ∈ g.lin ∧ item.id = opId ∧
      item.key = (tr, 0, 0) ∧ item.op = .read ∧ item.resp = .readVal (st.cfg.localVar p).readRes) :
    ∃ g', Alg1Inv st' g' := by
  have hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp <;> simp [hsp] at hm
  have hst_eq : st' = { cfg := { st.cfg with
      priv := Function.update st.cfg.priv p { st.cfg.priv p with result := some (.readVal (st.cfg.localVar p).readRes) }
      status := Function.update st.cfg.status p (if isRec = true then .recovering .read () opId (.body .rRet)
        else .running .read () opId (.body .rRet)) }, hist := st.hist, time := st.time + 1 } := by
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp ⊢ <;>
      simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, alg1RecStep,
        liftAlg1Action, Function.update_eq_self] at hev <;> injection hev with hev <;> exact hev.symm
  subst st'
  have ⟨hpv_res, hpv_tog, _, _⟩ := alg1Priv_updRes st.cfg.priv p (some (.readVal (st.cfg.localVar p).readRes))
  exact alg1Inv_stepNoBef p hinv hwf' rfl hpv_tog hnb (Function.update_self _ _ _) (by cases isRec <;> simp)
    (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _⟩)
    (by cases isRec <;> (dsimp only [Alg1RegRMarkerP]; rw [Function.update_self]; simp))
    ⟨hr1, by cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self] <;>
               exact ⟨(fun h => by cases h), hpv_res, hitem⟩⟩

private theorem alg1Inv_retOk {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (isRec : Bool) (hinv : Alg1Inv st g) (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st')
    {p : Fin N} {op : RWOp Val} {opId : ℕ} (hsp : st.cfg.status p = match op, isRec with
      | .read, false => .running .read () opId (.body .rRet) | .read, true => .recovering .read () opId (.body .rRet)
      | .write _, false => .running op () opId (.body .wRet)
      | .write _, true => .recovering op () opId (.body .wrRetAck))
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st') (hlt : opId < st.hist.length)
    (hitem : ∃ item ∈ g.lin, item.id = opId ∧ item.resp =
      match op with | .read => .readVal (st.cfg.localVar p).readRes | .write _ => .writeAck) :
    ∃ g', Alg1Inv st' g' := by
  have hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by cases op <;> cases isRec <;> simp [hsp] at hm
  cases op <;> cases isRec <;> dsimp only at hsp hitem <;>
    simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, alg1RecStep,
      liftAlg1Action, List.getElem?_eq_getElem hlt, id] at hev <;> injection hev with hev <;> subst hev <;>
    exact ⟨g, alg1Inv_ret hinv (by simp [hsp, ProcStatus.opId?]) hlt (.ok _) hitem
      (fun qt hq => (hinv.toggle_regR p qt hq).elim id (fun hb => False.elim (hnb qt hb))) hnb hwf'⟩

private theorem alg1WriteCoreInv_ackItem {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    {p : Fin N} {val : Val} {opId : ℕ} (hcore : Alg1WriteCoreInv st g p val opId)
    (hcp2 : (st.cfg.priv p).cp = 2) : ∃ item ∈ g.lin, item.id = opId ∧ item.resp = .writeAck := by
  rcases (hcore.2.2.2.2 hcp2).2.2.1 with ⟨k, hk⟩
  have := hcore.1; simp only [hk] at this; rcases this with ⟨x, hxm, hid, _, _, hrsp⟩; exact ⟨x, hxm, hid, hrsp⟩

private theorem alg1Inv_insertWriteItems {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (hinv : Alg1Inv st g) (item : KeyedLinItem (RWOp Val) (RWOutcome Val))
    (hlt_id : item.id < st.hist.length) (hop_id : st.hist[item.id].op = item.op)
    (hwrite : ∃ v, item.op = .write v) (hinvt : st.hist[item.id].invTime < item.key.1)
    (hend_id : st.hist[item.id].endTime = none) (hk_lt : item.key.1 < st.time + 1)
    (hk_t2 : item.key.2.2 < st.time + 1) (huniq : ∀ y ∈ g.lin, y.key ≠ item.key)
    (hnotin : item.id ∉ g.lin.map KeyedLinItem.id) (hnor : ∀ r ∈ g.lin, r.op = .read → item.key ≠ (r.key.1, 1, 0)) :
    KeyedSorted (insertKeyed item g.lin) ∧ ((insertKeyed item g.lin).map KeyedLinItem.id).Nodup ∧
    (∀ x ∈ insertKeyed item g.lin, ∃ hlt : x.id < st.hist.length, st.hist[x.id].op = x.op ∧
      st.hist[x.id].invTime < x.key.1 ∧ x.key.1 < st.time + 1 ∧ x.key.2.2 < st.time + 1 ∧
      (∀ et, st.hist[x.id].endTime = some et → x.key.1 < et ∧ st.hist[x.id].outcome = some (.ok x.resp)) ∧
      (x.op = .read → ∀ w ∈ insertKeyed item g.lin, w.key ≠ (x.key.1, 1, 0))) ∧
    (∀ i (hi : i < st.hist.length), ∀ r, st.hist[i].outcome = some (.ok r) →
      ∃ x ∈ insertKeyed item g.lin, x.id = i ∧ x.resp = r) ∧
    (∀ i (hi : i < st.hist.length), st.hist[i].outcome = some .fail →
      i ∉ (insertKeyed item g.lin).map KeyedLinItem.id) := by
  refine ⟨insertKeyed_sorted item hinv.lin_sorted huniq, id_nodup_insertKeyed item g.lin hinv.lin_nodup hnotin, ?_,
    fun i hi r hr => let ⟨x, hx, h1, h2⟩ := hinv.hist_ok i hi r hr
      ⟨x, (mem_insertKeyed_iff _ _ _).2 (Or.inr hx), h1, h2⟩, fun i hi hf hm => ?_⟩
  · intro x hx; rw [mem_insertKeyed_iff] at hx; rcases hx with rfl | hxg
    · exact ⟨hlt_id, hop_id, hinvt, hk_lt, hk_t2, (fun _ het => by rw [hend_id] at het; cases het),
        fun hrx => by rcases hwrite with ⟨_, hw⟩; rw [hw] at hrx; cases hrx⟩
    · rcases hinv.lin_items x hxg with ⟨hlt, h1, h2, h3, h4, h5, h6⟩
      refine ⟨hlt, h1, h2, Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4, h5, fun hr z hz heqz => ?_⟩
      rw [mem_insertKeyed_iff] at hz; rcases hz with rfl | hzg; exact hnor x hxg hr heqz; exact h6 hr z hzg heqz
  · rcases List.mem_map.1 hm with ⟨x, hx, hid⟩; rw [mem_insertKeyed_iff] at hx; rcases hx with rfl | hxg
    · subst hid; rw [hinv.hist_incomplete x.id hi hend_id] at hf; cases hf
    · exact hinv.hist_fail i hi hf (hid ▸ List.mem_map_of_mem hxg)

private theorem alg1Inv_insertOverwritten {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (hinv : Alg1Inv st g) {p : Fin N} {val : Val} {opId tw : ℕ} (isRec : Bool)
    (hrec_id : if isRec = true then st.cfg.status p = .recovering (.write val) () opId (.body .wrSetCP2)
      else st.cfg.status p = .running (.write val) () opId (.body .wSetCP2))
    (hnone : g.curKey p = none) (hwrf : g.wroteRInCur p = false)
    (htw : g.changedAfterR1 p = some tw) (hinvt : invTimeLt st.hist opId tw) :
    let st' : ExecState (alg1DetectableRW N Val vInit) :=
      { cfg :=
          { st.cfg with
            priv := Function.update st.cfg.priv p { st.cfg.priv p with cp := 2 }
            status := Function.update st.cfg.status p
              (if isRec = true then .recovering (.write val) () opId (.body (.wrSetA ⟨0, p.pos⟩))
               else .running (.write val) () opId (.body (.wSetA ⟨0, p.pos⟩))) }
        hist := st.hist, time := st.time + 1 }
    WellFormedState (alg1DetectableRW N Val vInit) st' → ∃ g', Alg1Inv st' g' := by
  intro st' hwf'
  let item : KeyedLinItem (RWOp Val) (RWOutcome Val) := ⟨(tw, 0, st.time), opId, .write val, .writeAck⟩
  let g' : Alg1Ghost N Val :=
    { g with lin := insertKeyed item g.lin, curKey := Function.update g.curKey p (some (tw, 0, st.time)) }
  have hp_info : (∃ hlt : opId < st.hist.length, st.hist[opId].op = .write val ∧ st.hist[opId].endTime = none) ∧
      opId ∉ g.lin.map KeyedLinItem.id ∧ (st.cfg.priv p).result = none ∧ st.cfg.shared.regR.2.1 ≠ some p ∧
      (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p) ∧ Alg1SnapMatch st g p ∧
      (isRec = false → (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle) ∧
      (isRec = true → (st.cfg.localVar p).hasRD = true) := by
    have hprev := hinv.proc_inv p; have hsv := hinv.wf.status_valid p
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id <;>
      simp only [hrec_id] at hsv <;> simp only [Alg1ProcInv, hrec_id] at hprev
    · rcases hprev.2 with ⟨_, hcore, hsm, hrd, _, hwrf_fn⟩; dsimp only [Alg1WriteCoreInv] at hcore; rw [hnone] at hcore
      rcases hwrf_fn hwrf with ⟨hcp0, _, hnoreg, hmt, _⟩
      exact ⟨⟨hsv.1, hsv.2.2.1, hsv.2.2.2⟩, hcore.1, (hcore.2.2.1 hcp0).1, hnoreg, hrd, hsm,
        fun _ => hmt, fun h => Bool.noConfusion h⟩
    · rcases hprev.2 with ⟨_, hcore, hhas, hrd, hsm, hres, hnoreg, _⟩
      dsimp only [Alg1WriteCoreInv] at hcore; rw [hnone] at hcore; exact ⟨⟨hsv.1, hsv.2.2.1, hsv.2.2.2⟩, hcore.1,
        hres, hnoreg hwrf, hrd, hsm, fun h => Bool.noConfusion h, fun _ => hhas⟩
  rcases hp_info with ⟨⟨hlt_id, hop_id, hend_id⟩, hnotin, hres_none, hnoreg, hrd_eq, hsm, hmt_nr, hhas_r⟩
  rcases hinv.writer_marker_r1 p tw htw with ⟨⟨w, hwm, hwkey, vw, hwop⟩, hnor⟩
  have hwt_lt : tw < st.time := by have := (hinv.lin_items w hwm).2.2.2.1; simpa [hwkey] using this
  have hstep' := rwSeqStepOK_insert_before_write vInit tw st.time val opId g.lin hinv.lin_stepOK
    hinv.lin_sorted ⟨w, hwm, hwkey, vw, hwop⟩ hnor
  have hl := alg1Inv_insertWriteItems hinv item hlt_id hop_id ⟨val, rfl⟩
    (hinvt _ (List.getElem?_eq_getElem hlt_id)) hend_id (Nat.lt_trans hwt_lt (Nat.lt_succ_self _)) (Nat.lt_succ_self _)
    (fun y hy heq => by have := (hinv.lin_items y hy).2.2.2.2.1; rw [heq] at this; exact Nat.lt_irrefl _ this)
    hnotin (fun _ _ _ h => by simp [item] at h)
  have hp_not_bef : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hmat⟩ => by
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id
    · simp [hrec_id, hwrf] at hmat
    · simp [hrec_id] at hmat; rcases hmat.1 with hcp2 | ⟨_, hwrt⟩
      · have hpv := hinv.proc_inv p; simp only [Alg1ProcInv, Alg1WriteCoreInv, hrec_id] at hpv
        rcases (hpv.2.2.1.2.2.2.2 hcp2).2.2.1 with ⟨k, hk⟩; rw [hnone] at hk; cases hk
      · simp [hwrf] at hwrt
  have hpriv_r : ∀ r ≠ p, st'.cfg.priv r = st.cfg.priv r := fun _ hr => Function.update_of_ne hr _ _
  have hst_r : ∀ r ≠ p, st'.cfg.status r = st.cfg.status r := fun _ hr => Function.update_of_ne hr _ _
  have hpriv_p : st'.cfg.priv p = { st.cfg.priv p with cp := 2 } := Function.update_self _ _ _
  have hst_p : st'.cfg.status p = (if isRec = true then .recovering (.write val) () opId (.body (.wrSetA ⟨0, p.pos⟩))
      else .running (.write val) () opId (.body (.wSetA ⟨0, p.pos⟩))) := Function.update_self _ _ _
  have hck_r : ∀ r ≠ p, g'.curKey r = g.curKey r := fun _ hr => Function.update_of_ne hr _ _
  refine ⟨g', hwf', hl.1, hl.2.1, hstep'.1, hstep'.2.trans hinv.lin_fold, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2,
    hinv.hist_incomplete, hinv.rVer_none, hinv.rVer_some,
    (fun w hw h1 => by rw [mem_insertKeyed_iff] at hw; rcases hw with rfl | hwg
                       · simp [item] at h1
                       · exact hinv.rVer_pos_of_write w hwg h1),
    (fun q qt hq => by by_cases hqp : q = p
                       · subst q; exact False.elim (hnoreg (congrArg Prod.fst hq))
                       · exact (hinv.toggle_regR q qt hq).elim (fun h1 => Or.inl (by rw [hpriv_r _ hqp]; exact h1))
                           (fun h2 => Or.inr
                             (by simpa [Alg1QBeforeFlip, g', hpriv_r _ hqp, hst_r _ hqp, hck_r _ hqp] using h2))),
    ?_, ?_, ?_⟩
  · intro q; by_cases hqp : q = p
    · subst q; cases isRec <;> simp only [Alg1RegRMarkerP, hpriv_p, hst_p, Bool.false_eq_true, ↓reduceIte]
      · exact fun _ hreg => False.elim (hnoreg hreg)
      · exact fun _ => ⟨_, _, _, _, hrd_eq, fun h => False.elim (hnoreg h)⟩
    · simpa [Alg1RegRMarkerP, hpriv_r _ hqp, hst_r _ hqp] using hinv.regR_marker q
  · intro q tw' htw'; rcases hinv.writer_marker_r1 q tw' htw' with ⟨⟨z, hzm, hzk, vz, hzop⟩, hnor'⟩
    refine ⟨⟨z, (mem_insertKeyed_iff _ _ _).2 (Or.inr hzm), hzk, vz, hzop⟩, fun r hr hrop heq => ?_⟩
    rw [mem_insertKeyed_iff] at hr; rcases hr with rfl | hrg; cases hrop; exact hnor' r hrg hrop heq
  · intro q; by_cases hqp : q = p
    · subst q; refine ⟨(hinv.proc_inv p).1, ?_⟩
      have hcore' : Alg1WriteCoreInv st' g' p val opId := by
        dsimp only [Alg1WriteCoreInv, g']; rw [hpriv_p, Function.update_self]
        exact ⟨⟨item, (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, rfl, rfl, rfl⟩, Or.inr (Or.inr rfl),
          (fun h => by cases h), (fun h => by cases h), fun _ =>
          ⟨fun _ => hnoreg, ⟨(st.cfg.localVar p).mtoggle, hrd_eq⟩, ⟨_, rfl⟩, Or.inl hres_none⟩⟩
      cases isRec <;> simp only [Alg1SnapMatch, hpriv_p, hst_p, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨(fun h => by cases h), hcore', hsm, hrd_eq, trivial, hres_none, hmt_nr rfl⟩
      · exact ⟨(fun h => by cases h), hcore', hhas_r rfl, hrd_eq, hsm, hres_none, trivial⟩
    · exact alg1Inv_frame_proc (hinv.proc_inv q) (hst_r q hqp) (hpriv_r q hqp) rfl rfl rfl (hck_r q hqp) rfl le_rfl
        (fun x hx _ => (mem_insertKeyed_iff _ _ _).2 (Or.inr hx)) (fun x hx hid => by
          rw [mem_insertKeyed_iff] at hx; rcases hx with rfl | hxg
          · exfalso; simp only [item] at hid; have := hinv.wf.active_inj q p
            cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id <;>
              cases hsq' : st.cfg.status q <;> simp [hsq', hrec_id, ProcStatus.opId?] at hid this <;>
              exact hqp (this hid)
          · exact hxg)
        id (fun _ _ _ h => h) (fun _ tw' _ h1 h2 => ⟨tw', h1, h2⟩)
        (fun hpast => alg1WritePastR2_frame_sameArr hpast rfl (fun _ _ h => h) (fun r hrp =>
            ⟨congrArg Alg1Priv.toggle (hpriv_r r hrp), fun _ h => by simpa [Alg1QAtOrPastWFlip, hst_r _ hrp] using h,
             fun _ h => by simpa [Alg1QBeforeFlip, g', hpriv_r _ hrp, hst_r _ hrp, hck_r _ hrp] using h⟩)
          (fun _ hp => hp.elim Or.inl (fun h2 => h2.elim (fun ⟨h2a, _⟩ => Or.inr (Or.inl
              ⟨by rw [hpriv_p]; exact h2a, fun h => by cases isRec <;> simp [Alg1QAtOrPastWFlip, hst_p] at h⟩))
            (fun h3 => False.elim (hp_not_bef _ h3)))))
        (fun _ _ h => h) (fun _ _ f _ hr hreq => f _ hr hreq)

private theorem alg1Inv_wWriteR {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (hinv : Alg1Inv st g) {p : Fin N} {val : Val} {opId : ℕ}
    (hsp : st.cfg.status p = .running (.write val) () opId (.body .wWriteR)) :
    let st' : ExecState (alg1DetectableRW N Val vInit) :=
      { cfg := { st.cfg with
          shared := { st.cfg.shared with regR := (val, some p, (st.cfg.localVar p).mtoggle) }
          status := Function.update st.cfg.status p (.running (.write val) () opId (.body .wSetCP2)) }
        hist := st.hist, time := st.time + 1 }
    WellFormedState (alg1DetectableRW N Val vInit) st' → ∃ g', Alg1Inv st' g' := by
  intro st' hwf'
  let item : KeyedLinItem (RWOp Val) (RWOutcome Val) := ⟨(st.time, 1, 0), opId, .write val, .writeAck⟩
  let lin' := insertKeyed item g.lin
  let g' : Alg1Ghost N Val :=
    { g with
      lin := lin', rVer := g.rVer + 1, curKey := Function.update g.curKey p (some (st.time, 1, 0)),
      changedAfterR1 := fun q => if g.r1Ver q = g.rVer then some st.time else g.changedAfterR1 q,
      wroteRInCur := Function.update g.wroteRInCur p true }
  have hsv := hinv.wf.status_valid p; simp only [hsp] at hsv
  have hprev_p := hinv.proc_inv p; simp only [Alg1ProcInv, hsp] at hprev_p
  rcases hprev_p.2 with ⟨_, hcore_p, hsm_p, hwrf_p, _, hcp1_p, hmt_p, hrd_p⟩
  have hc1_p := hcore_p.2.2.2.1 hcp1_p; have hck_p : g.curKey p = none := (hc1_p.2.2.1 hwrf_p).1
  have hnotin : opId ∉ g.lin.map KeyedLinItem.id := by simpa [hck_p] using hcore_p.1
  have hlt_all : ∀ y ∈ g.lin, LinKey.Lt y.key item.key := fun y hy => Or.inl (hinv.lin_items y hy).2.2.2.1
  have hstep' : RWSeqStepOK vInit lin' ∧ rwFold vInit lin' = val := by
    dsimp only [lin']; rw [insertKeyed_eq_append item g.lin hlt_all]
    exact rwSeqStepOK_append vInit g.lin item hinv.lin_stepOK rfl
  have hl := alg1Inv_insertWriteItems hinv item hsv.1 hsv.2.2.1 ⟨val, rfl⟩ (hinv.wf.hist_valid opId hsv.1).2.1
    hsv.2.2.2 (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
    (fun y hy heq => by have := (hinv.lin_items y hy).2.2.2.1; rw [heq] at this; exact Nat.lt_irrefl _ this)
    hnotin (fun r hr _ h => by have := (hinv.lin_items r hr).2.2.2.1; simp [item] at h; omega)
  have hst_p : Function.update st.cfg.status p (.running (.write val) () opId (.body .wSetCP2)) p =
      .running (.write val) () opId (.body .wSetCP2) := Function.update_self _ _ _
  have hst_r : ∀ r ≠ p, st'.cfg.status r = st.cfg.status r := fun _ hr => Function.update_of_ne hr _ _
  have hwr_r : ∀ r ≠ p, g'.wroteRInCur r = g.wroteRInCur r := fun _ hr => Function.update_of_ne hr _ _
  have hpast_up : ∀ q, Alg1WritePastR2 st g q → Alg1WritePastR2 st' g' q := fun _ hpast =>
    alg1WritePastR2_frame_sameArr (p := p) hpast rfl (fun _ _ h => h)
      (fun r hrp => ⟨rfl, fun _ h => by simpa [Alg1QAtOrPastWFlip, hst_r r hrp] using h,
        fun _ h => by simpa [Alg1QBeforeFlip, hst_r r hrp, hwr_r r hrp] using h⟩)
      (fun _ hp => hp.elim Or.inl (fun h2 => h2.elim
        (fun ⟨h2a, _⟩ => Or.inr (Or.inl ⟨h2a, by dsimp only [Alg1QAtOrPastWFlip, st']; rw [hst_p]; simp⟩))
        (fun h3 => False.elim (by rcases h3 with ⟨_, hm⟩; simp [hsp] at hm))))
  have harr_match : ∀ q, Alg1WritePastR2 st g q → ∀ r, (g.r1Snap q).2.1 = some r →
      st'.cfg.shared.regR = g.r1Snap q →
      st'.cfg.shared.arrA q r (!(g.r1Snap q).2.2) = true := fun q hpast r hr hreq => by
    have hrp : r = p := Option.some.inj (hr.symm.trans (congrArg (fun x => x.2.1) hreq.symm)); subst r
    have hqt : (g.r1Snap q).2.2 = (st.cfg.localVar p).mtoggle := by
      have := congrArg (fun x => x.2.2) hreq; simpa [st'] using this.symm
    rcases hpast p hr with h1 | ⟨h2a, _⟩ | ⟨_, hm⟩
    · exact h1
    · rw [hqt, ← hmt_p] at h2a; cases (st.cfg.priv p).toggle <;> simp at h2a
    · simp [hsp] at hm
  refine ⟨g', hwf', hl.1, hl.2.1, hstep'.1, hstep'.2, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2, hinv.hist_incomplete,
    (fun h0 => by simp [g'] at h0), (fun _ => rfl), (fun _ _ _ => Nat.zero_lt_succ _), ?_, ?_, ?_, ?_⟩
  · intro q qt hq
    have hqp : q = p ∧ qt = (st.cfg.localVar p).mtoggle := by simp [st'] at hq; exact ⟨hq.1.symm, hq.2.symm⟩
    rcases hqp with ⟨rfl, rfl⟩
    exact Or.inr ⟨hmt_p.symm, by dsimp only [Alg1QBeforeFlip, st', g']; rw [hst_p]; simp [hcp1_p]⟩
  · intro q; by_cases hqp : q = p
    · subst q; dsimp only [Alg1RegRMarkerP, st', g']; rw [hst_p]; simp
    · have hm := hinv.regR_marker q; cases hsq : st.cfg.status q with
      | idle => dsimp only [Alg1RegRMarkerP]; rw [hst_r q hqp, hsq]; exact trivial
      | running opq argq _ phq => cases opq with
        | read => dsimp only [Alg1RegRMarkerP]; rw [hst_r q hqp, hsq]; exact trivial
        | write _ => cases argq; cases phq with
          | opEntry | recEntry => dsimp only [Alg1RegRMarkerP]; rw [hst_r q hqp, hsq]; exact trivial
          | body _ =>
              dsimp only [Alg1RegRMarkerP]; rw [hst_r q hqp, hsq]
              exact fun _ hreg => by simp [st'] at hreg; exact absurd hreg.symm hqp
      | crashed opq _ _ | recovering opq _ _ _ => cases opq with
        | read => dsimp only [Alg1RegRMarkerP]; rw [hst_r q hqp, hsq]; exact trivial
        | write _ =>
            dsimp only [Alg1RegRMarkerP] at hm ⊢; rw [hsq] at hm; rw [hst_r q hqp, hsq, hwr_r q hqp]
            intro hcp; rcases hm hcp with ⟨mt, qv, mq, qt, hrd', _⟩
            exact ⟨mt, qv, mq, qt, hrd', fun hreg => by simp [st'] at hreg; exact absurd hreg.symm hqp⟩
  · intro q tw hq; by_cases heq : g.r1Ver q = g.rVer
    · simp only [g', heq, ite_true, Option.some.injEq] at hq; subst hq
      refine ⟨⟨item, (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, val, rfl⟩, fun r hr hrop heqt => ?_⟩
      rw [mem_insertKeyed_iff] at hr; rcases hr with rfl | hrg; cases hrop
      have := (hinv.lin_items r hrg).2.2.2.1; rw [heqt] at this; exact Nat.lt_irrefl _ this
    · simp only [g', heq, ite_false] at hq; rcases hinv.writer_marker_r1 q tw hq with ⟨⟨w, hwm, hwkey, vw, hwop⟩, hnor⟩
      refine ⟨⟨w, (mem_insertKeyed_iff _ _ _).2 (Or.inr hwm), hwkey, vw, hwop⟩, fun r hr hrop heqt => ?_⟩
      rw [mem_insertKeyed_iff] at hr; rcases hr with rfl | hrg; cases hrop; exact hnor r hrg hrop heqt
  · intro q; by_cases hqp : q = p
    · subst q; refine ⟨Nat.le_succ_of_le (hinv.proc_inv p).1, ?_⟩
      have hck_p' : g'.curKey p = some (st.time, 1, 0) := Function.update_self _ _ _
      dsimp only [Alg1ProcInv, Alg1WriteCoreInv, st']; rw [hst_p, hck_p']; dsimp only [g']
      refine ⟨(fun h => by cases h),
        ⟨⟨item, (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, rfl, rfl, rfl⟩, Or.inr (Or.inl hcp1_p),
          (fun h => by rw [hcp1_p] at h; cases h),
          fun _ => ⟨hc1_p.1, ⟨(st.cfg.localVar p).mtoggle, hrd_p⟩, fun h => by simp [Function.update_self] at h,
            fun _ => ⟨st.time, rfl⟩, hpast_up p hc1_p.2.2.2.2.1,
            fun _ r hr hreq => harr_match p hc1_p.2.2.2.2.1 r hr hreq⟩,
          (fun h => by rw [hcp1_p] at h; cases h)⟩,
        hsm_p, hrd_p, fun _ => ⟨hcp1_p, hmt_p⟩, fun h => by simp [Function.update_self] at h⟩
    · have hltq : ∀ {idq}, (st.cfg.status q).opId? = some idq → idq < st.hist.length := fun {idq} hid => by
        have := hinv.wf.status_valid q; cases hsq' : st.cfg.status q <;>
          simp [hsq', ProcStatus.opId?] at hid this <;> (subst hid; exact this.1)
      have hch_q : ∀ idq, (st.cfg.status q).opId? = some idq → ∀ tw, g.changedAfterR1 q = some tw →
          invTimeLt st.hist idq tw → ∃ tw', g'.changedAfterR1 q = some tw' ∧ invTimeLt st.hist idq tw' := by
        intro idq hid tw htw hlt'; by_cases heq : g.r1Ver q = g.rVer
        · refine ⟨st.time, by simp [g', heq], fun e he => ?_⟩
          rw [List.getElem?_eq_getElem (hltq hid)] at he; cases he; exact (hinv.wf.hist_valid idq (hltq hid)).2.1
        · exact ⟨tw, by simp [g', heq, htw], hlt'⟩
      refine alg1Inv_frame_proc (hinv.proc_inv q) (hst_r q hqp) rfl rfl rfl rfl (Function.update_of_ne hqp _ _)
        (hwr_r q hqp) (Nat.le_succ _) (fun x hx _ => (mem_insertKeyed_iff _ _ _).2 (Or.inr hx))
        (fun x hx hid => by
          rw [mem_insertKeyed_iff] at hx; rcases hx with rfl | hxg
          · exfalso; simp only [item] at hid; have := hinv.wf.active_inj q p
            cases hsq' : st.cfg.status q <;> simp [hsq', hsp, ProcStatus.opId?] at hid this <;> exact hqp (this hid)
          · exact hxg)
        (fun _ h => by simp [st'] at h; exact absurd h.symm hqp)
        (fun idq _ hid hpre => ⟨fun heq => by have := (hinv.proc_inv q).1; simp [g'] at heq; omega, fun _ =>
          ⟨by simp [st']; exact fun h => absurd h.symm hqp, by
            by_cases heq : g.r1Ver q = g.rVer
            · exact ⟨st.time, by simp [g', heq], fun e he => by
                rw [List.getElem?_eq_getElem (hltq hid)] at he; cases he; exact (hinv.wf.hist_valid idq (hltq hid)).2.1⟩
            · rcases hpre.2 (Nat.lt_of_le_of_ne (hinv.proc_inv q).1 heq) with ⟨_, tw, htw1, htw2⟩
              exact hch_q idq hid tw htw1 htw2⟩⟩)
        (fun idq tw hid htw hlt' => hch_q idq hid tw htw hlt')
        (hpast_up q) (fun _ _ h => h) (fun _ hpast _ => harr_match q hpast)

private theorem alg1Inv_step_read {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (hinv : Alg1Inv st g) {p : Fin N} {opId : ℕ} {ph : Alg1Phase N}
    (hsp : st.cfg.status p = .running .read () opId ph)
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st') : ∃ g', Alg1Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  have hprev := hinv.proc_inv p; simp only [Alg1ProcInv, hsp] at hprev
  have hsv := hinv.wf.status_valid p; simp only [hsp] at hsv; rcases hprev.2 with ⟨hne_rec, hp2⟩
  rcases ph with _ | _ | pc
  · simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With,
      alg1OpInitPC, alg1OpStep, liftAlg1Action] at hev
    injection hev with hev; subst hev; exact alg1Inv_rReadR hinv false ⟨.opEntry, hsp, Or.inl rfl⟩ hwf'
  · exact False.elim (hne_rec rfl)
  · cases pc with
    | rReadR =>
        simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, liftAlg1Action] at hev
        injection hev with hev; subst hev; exact alg1Inv_rReadR hinv false ⟨.body .rReadR, hsp, Or.inr rfl⟩ hwf'
    | rSetRes => exact alg1Inv_rSetRes false hinv hwf' hsp hev hprev.1 hp2.2
    | rRet =>
        rcases hp2 with ⟨_, _, item, _, hmem, hid, _, _, hrsp⟩
        exact alg1Inv_retOk (op := .read) false hinv hwf' hsp hev hsv.1 ⟨item, hmem, hid, hrsp⟩
    | _ => exact False.elim hp2

private theorem alg1Inv_setA_shared {N : ℕ} {Val : Type} [DecidableEq Val]
    (sh : Alg1Shared N Val) (idx p : Fin N) (mtoggle : Bool) (hmarker : sh.regR.2.1 = some p → sh.regR.2.2 = mtoggle) :
    let sh' := { sh with arrA := fun i j b => if i = idx ∧ j = p ∧ b = mtoggle then true else sh.arrA i j b }
    (∀ q r b, q ≠ p → sh.arrA q r b = true → sh'.arrA q r b = true) ∧
    (∀ q r b, q ≠ p → sh.arrA q r b = false → sh'.arrA q r b = true → sh.regR.2 ≠ (some r, !b)) := by
  refine ⟨fun _ _ _ _ ha => by dsimp; split_ifs <;> simp [ha], fun _ _ _ _ h1 h2 => ?_⟩
  dsimp at h2; split_ifs at h2 with hcond
  · rcases hcond with ⟨_, rfl, rfl⟩; intro hreg; have := hmarker (by simp [hreg]); simp [hreg] at this
  · rw [h1] at h2; cases h2

private theorem alg1WriteCoreInv_noBef {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    {p : Fin N} {val : Val} {opId : ℕ} (hcore : Alg1WriteCoreInv st g p val opId)
    (hsh : st'.cfg.shared = st.cfg.shared) (hhist : st'.hist = st.hist) (hqp : st'.cfg.priv p = st.cfg.priv p)
    (hq : ∀ r ≠ p, st'.cfg.priv r = st.cfg.priv r ∧ st'.cfg.localVar r = st.cfg.localVar r ∧
      st'.cfg.status r = st.cfg.status r)
    {ph' : ProcStatus (RWOp Val) Unit (Alg1Phase N)} (hst_p : st'.cfg.status p = ph')
    (hph' : match ph' with
      | .running (.write _) _ _ (.body (.wSetA _)) | .running (.write _) _ _ (.body .wFlipT)
      | .recovering (.write _) _ _ (.body (.wrSetA _)) | .recovering (.write _) _ _ (.body .wrFlipT) => False
      | _ => True)
    (hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt) : Alg1WriteCoreInv st' g p val opId :=
  alg1WriteCoreInv_samePriv hcore hsh hhist hqp hq
    (fun b hat => False.elim (alg1QAtOrPastWFlip_false hst_p hph' _ b hat)) (fun _ h => False.elim (hnb _ h))

private theorem alg1Inv_setA_step {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    {p idx : Fin N} {val : Val} {opId : ℕ} (isRec : Bool) (hinv : Alg1Inv st g)
    (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st')
    (hsp : st.cfg.status p = if isRec = true then .recovering (.write val) () opId (.body (.wrSetA idx))
      else .running (.write val) () opId (.body (.wSetA idx)))
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st')
    (hcp2 : (st.cfg.priv p).cp = 2) (hres : (st.cfg.priv p).result = none)
    (hrd : (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p))
    (hsm : Alg1SnapMatch st g p) (hcore : Alg1WriteCoreInv st g p val opId)
    (hmt : isRec = false → (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle)
    (hhas : isRec = true → (st.cfg.localVar p).hasRD = true) : ∃ g', Alg1Inv st' g' := by
  let sh' : Alg1Shared N Val := { st.cfg.shared with arrA := fun i j b =>
    if i = idx ∧ j = p ∧ b = (st.cfg.localVar p).mtoggle then true else st.cfg.shared.arrA i j b }
  let st1 : ExecState (alg1DetectableRW N Val vInit) := { cfg := { st.cfg with
    shared := sh', status := Function.update st.cfg.status p (if hlt : idx.1 + 1 < N then
      if isRec = true then .recovering (.write val) () opId (.body (.wrSetA ⟨idx.1 + 1, hlt⟩))
      else .running (.write val) () opId (.body (.wSetA ⟨idx.1 + 1, hlt⟩)) else
      if isRec = true then .recovering (.write val) () opId (.body .wrFlipT)
      else .running (.write val) () opId (.body .wFlipT)) }, hist := st.hist, time := st.time + 1 }
  have hst' : st' = st1 := by
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp ⊢ <;>
      (simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, alg1RecStep,
        liftAlg1Action] at hev; injection hev with hev) <;> (by_cases hlt : idx.1 + 1 < N <;>
        simp only [st1, sh', hlt, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Function.update_eq_self] at hev ⊢ <;>
        exact hev.symm)
  subst st'
  have hmarker : st.cfg.shared.regR.2.1 = some p → st.cfg.shared.regR.2.2 = (st.cfg.localVar p).mtoggle := by
    have hrm := hinv.regR_marker p
    cases isRec <;> simp only [Alg1RegRMarkerP, hsp, Bool.false_eq_true, ↓reduceIte] at hrm
    · exact hrm (Or.inr (Or.inl ⟨idx, rfl⟩))
    · rcases hrm (Or.inl hcp2) with ⟨_, _, _, _, hrd', hm'⟩; rw [hrd, Option.some.injEq] at hrd'
      intro hreq; exact (hm' hreq).trans (congrArg Prod.fst hrd').symm
  have hsh := alg1Inv_setA_shared st.cfg.shared idx p (st.cfg.localVar p).mtoggle hmarker
  have hbef : ∀ qt, Alg1QBeforeFlip st g p qt → Alg1QBeforeFlip st1 g p qt := fun qt ⟨h1, h2⟩ => by
    refine ⟨h1, ?_⟩; cases isRec <;> by_cases hlt : idx.1 + 1 < N <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsp <;>
      simp only [st1, hsp, Function.update_self, hlt, dite_true, dite_false, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    · exact ⟨Or.inr (Or.inl ⟨_, rfl⟩), h2.2⟩
    · exact ⟨Or.inr (Or.inr trivial), h2.2⟩
    all_goals (rcases h2.2.2 with ⟨qv, mq, qt', hqrd, _⟩; exact ⟨h2.1, h2.2.1, qv, mq, qt', hqrd, trivial⟩)
  refine ⟨g, alg1Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
    (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ _ h => h) hsh.1 hsh.2 (fun q _ _ hp => ?_)
    (fun qt hq => (hinv.toggle_regR p qt hq).elim Or.inl (fun h => Or.inr (hbef qt h))) ?_ ⟨(hinv.proc_inv p).1, ?_⟩⟩
  · rcases hp with h1 | ⟨h2a, h2b⟩ | h3
    · exact Or.inl (by dsimp [st1, sh']; split_ifs <;> simp [h1])
    · by_cases hidx : idx = q
      · subst q; by_cases hmteq : (st.cfg.localVar p).mtoggle = !(g.r1Snap idx).2.2
        · exact Or.inl (by dsimp [st1, sh']; simp [hmteq])
        · refine Or.inr (Or.inl ⟨h2a, fun hat => hmteq ?_⟩)
          by_cases hlt : idx.1 + 1 < N <;> cases isRec <;> simp only [Alg1QAtOrPastWFlip, st1, Function.update_self,
            hlt, dite_true, dite_false, Bool.false_eq_true, ↓reduceIte] at hat <;> first | exact hat.2 | exact hat
      · refine Or.inr (Or.inl ⟨h2a, fun hat => h2b ?_⟩); have hne : idx.1 ≠ q.1 := fun h => hidx (Fin.ext h)
        have hql := q.isLt; by_cases hlt : idx.1 + 1 < N <;> cases isRec <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hsp <;> simp only [Alg1QAtOrPastWFlip, st1,
            Function.update_self, hsp, hlt, dite_true, dite_false, Bool.false_eq_true, ↓reduceIte] at hat ⊢ <;>
          first | exact ⟨by omega, hat.2⟩ | exact ⟨by omega, hat⟩
    · exact Or.inr (Or.inr (hbef _ h3))
  · cases isRec <;> by_cases hlt : idx.1 + 1 < N <;> simp only [Alg1RegRMarkerP, st1, Function.update_self, hlt,
      dite_true, dite_false, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact fun _ => hmarker | exact fun _ => ⟨_, _, _, _, hrd, hmarker⟩
  · cases isRec <;> by_cases hlt : idx.1 + 1 < N <;> (
      simp only [st1, Function.update_self, hlt, dite_true, dite_false, Bool.false_eq_true, ↓reduceIte]
      first | exact ⟨(fun h => by cases h), alg1WriteCoreInv_cp2 hcore hcp2 rfl hcp2 rfl (Or.inl hres),
          hsm, hrd, hcp2, hres, hmt rfl⟩ | exact ⟨(fun h => by cases h),
          alg1WriteCoreInv_cp2 hcore hcp2 rfl hcp2 rfl (Or.inl hres), hhas rfl, hrd, hsm, hres, hcp2⟩)

private theorem alg1_not_atOrPastWFlip_of_toggle {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (hinv : Alg1Inv st g)
    {p q : Fin N} {b : Bool} (hq2 : st.cfg.shared.regR.2 = (some q, b))
    (hat : Alg1QAtOrPastWFlip st q p (!b)) : False := by
  have hm := hinv.regR_marker q; cases hsq : st.cfg.status q with
  | idle | crashed _ _ _ => simp [Alg1QAtOrPastWFlip, hsq] at hat
  | running opq _ _ phq => cases opq with
    | read => simp [Alg1QAtOrPastWFlip, hsq] at hat
    | write _ => cases phq with
      | opEntry | recEntry => simp [Alg1QAtOrPastWFlip, hsq] at hat
      | body pcq => cases pcq <;> simp only [Alg1QAtOrPastWFlip, hsq] at hat <;>
          (simp only [Alg1RegRMarkerP, hsq] at hm; have hreg := hm (by simp) (by simp [hq2])
           have hmt : (st.cfg.localVar q).mtoggle = !b := by first | exact hat.2 | exact hat
           rw [hq2, hmt] at hreg; cases b <;> simp at hreg)
  | recovering opq _ _ phq => cases opq with
    | read => simp [Alg1QAtOrPastWFlip, hsq] at hat
    | write _ => cases phq with
      | opEntry | recEntry => simp [Alg1QAtOrPastWFlip, hsq] at hat
      | body pcq => cases pcq <;> simp only [Alg1QAtOrPastWFlip, hsq] at hat <;>
          (have hqrec := hinv.proc_inv q; simp only [Alg1ProcInv, hsq] at hqrec
           rcases hqrec.2.2.2 with ⟨_, hqrd, _, _, hm2⟩; simp only [Alg1RegRMarkerP, hsq] at hm
           rcases hm (Or.inl hm2) with ⟨mt, _, _, _, hrd', heqg⟩; rw [hqrd, Option.some.injEq] at hrd'
           have hreg := heqg (by simp [hq2]); have hmt_eq : (st.cfg.localVar q).mtoggle = mt := congrArg Prod.fst hrd'
           rw [← hmt_eq] at hreg; have hmt : (st.cfg.localVar q).mtoggle = !b := by first | exact hat.2 | exact hat
           rw [hq2, hmt] at hreg; cases b <;> simp at hreg)

private theorem alg1Inv_updR2_fields {N : ℕ} {Val : Type} (loc : Fin N → Alg1Local N Val)
    (p : Fin N) (v : Val × Option (Fin N) × Bool) :
    let l' := Function.update loc p { loc p with r2 := v } p
    l'.qval = (loc p).qval ∧ l'.mq = (loc p).mq ∧ l'.qtoggle = (loc p).qtoggle ∧ l'.mtoggle = (loc p).mtoggle := by
  simp [Function.update_self]

private theorem alg1Inv_wReadR2 {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (hinv : Alg1Inv st g)
    (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st') {p : Fin N} {val : Val} {opId : ℕ}
    (hsp : st.cfg.status p = .running (.write val) () opId (.body .wReadR2))
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st') (hr1 : g.r1Ver p ≤ g.rVer)
    (hcore : Alg1WriteCoreInv st g p val opId) (hsm : Alg1SnapMatch st g p) (hwr : g.wroteRInCur p = false)
    (hpre : Alg1PreWriteR1Prop st g p opId true) (hcp0 : (st.cfg.priv p).cp = 0)
    (hmt : (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle)
    (hrd : (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p)) : ∃ g', Alg1Inv st' g' := by
  have hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by simp [hsp] at hm
  simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, liftAlg1Action] at hev
  by_cases heqR : st.cfg.shared.regR = ((st.cfg.localVar p).qval, (st.cfg.localVar p).mq, (st.cfg.localVar p).qtoggle)
  · simp only [heqR, ite_true] at hev; injection hev with hev; subst hev
    have hsnap : st.cfg.shared.regR = g.r1Snap p := by rw [heqR, hsm.1, hsm.2.1, hsm.2.2]
    have hpast_p : Alg1WritePastR2 st g p := fun q hr =>
      let hq2 : st.cfg.shared.regR.2 = (some q, (g.r1Snap p).2.2) := by rw [hsnap]; exact Prod.ext hr rfl
      (hinv.toggle_regR q (g.r1Snap p).2.2 hq2).elim
        (fun h1 => Or.inr (Or.inl ⟨h1, fun hat => alg1_not_atOrPastWFlip_of_toggle hinv hq2 hat⟩)) (Or.inr ∘ Or.inr)
    have hst_p : Function.update st.cfg.status p (.running (.write val) () opId (.body .wSetCP1)) p =
        .running (.write val) () opId (.body .wSetCP1) := Function.update_self _ _ _
    have ⟨hl1, hl2, hl3, hl4⟩ := alg1Inv_updR2_fields st.cfg.localVar p
      ((st.cfg.localVar p).qval, (st.cfg.localVar p).mq, (st.cfg.localVar p).qtoggle)
    exact alg1Inv_stepNoBef p hinv hwf' rfl rfl hnb hst_p trivial
      (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩)
      (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; intro h; rcases h with h | ⟨_, h⟩ | h | h | h <;> cases h)
      ⟨hr1, by dsimp only [Alg1ProcInv, Alg1SnapMatch]; erw [hst_p]; refine ⟨(fun h => by cases h),
                 alg1WriteCoreInv_noBef hcore rfl rfl rfl (fun _ h => ⟨rfl, Function.update_of_ne h _ _,
                   Function.update_of_ne h _ _⟩) hst_p trivial hnb,
                 ⟨hl1.trans hsm.1, hl2.trans hsm.2.1, hl3.trans hsm.2.2⟩, hwr, hpre, hcp0, hl4.trans hmt,
                 (by rw [hl4]; exact hrd), alg1WritePastR2_self_preserve hpast_p rfl rfl
                   (fun r hrp => ⟨rfl, Function.update_of_ne hrp _ _, Function.update_of_ne hrp _ _, rfl⟩) rfl
                   (fun _ hat => False.elim (by dsimp only [Alg1QAtOrPastWFlip] at hat; erw [hst_p] at hat; cases hat))
                   (fun _ h3 => False.elim (hnb _ h3))⟩⟩
  · simp only [heqR, ite_false] at hev; injection hev with hev; subst hev
    have hne_snap : st.cfg.shared.regR ≠ g.r1Snap p := fun h => heqR (by rw [h, hsm.1, hsm.2.1, hsm.2.2])
    have ⟨hnoreg, tw, htw1, htw2⟩ :=
      hpre.2 (by by_contra hge; exact hne_snap (hpre.1 (Nat.le_antisymm hr1 (Nat.le_of_not_lt hge))).1)
    have hst_p : Function.update st.cfg.status p (.running (.write val) () opId (.body .wSetCP2)) p =
        .running (.write val) () opId (.body .wSetCP2) := Function.update_self _ _ _
    have ⟨hl1, hl2, hl3, hl4⟩ := alg1Inv_updR2_fields st.cfg.localVar p st.cfg.shared.regR
    exact alg1Inv_stepNoBef p hinv hwf' rfl rfl hnb hst_p trivial
      (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩)
      (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; exact fun _ h => False.elim (hnoreg h))
      ⟨hr1, by dsimp only [Alg1ProcInv, Alg1SnapMatch]; erw [hst_p]; exact ⟨(fun h => by cases h),
                 alg1WriteCoreInv_noBef hcore rfl rfl rfl (fun _ h => ⟨rfl, Function.update_of_ne h _ _,
                   Function.update_of_ne h _ _⟩) hst_p trivial hnb, ⟨hl1.trans hsm.1, hl2.trans hsm.2.1,
                   hl3.trans hsm.2.2⟩, (by rw [hl4]; exact hrd), fun h => by simp [hwr] at h,
                 fun _ => ⟨hcp0, (hcore.2.2.1 hcp0).2.1, hnoreg, hl4.trans hmt, tw, htw1, htw2⟩⟩⟩

private theorem alg1Inv_wSetCP1 {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (hinv : Alg1Inv st g)
    (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st') {p : Fin N} {val : Val} {opId : ℕ}
    (hsp : st.cfg.status p = .running (.write val) () opId (.body .wSetCP1))
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st') (hr1 : g.r1Ver p ≤ g.rVer)
    (hcore : Alg1WriteCoreInv st g p val opId) (hsm : Alg1SnapMatch st g p) (hwr : g.wroteRInCur p = false)
    (hpre : Alg1PreWriteR1Prop st g p opId true) (hcp0 : (st.cfg.priv p).cp = 0)
    (hmt : (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle)
    (hrd : (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p))
    (hpast : Alg1WritePastR2 st g p) : ∃ g', Alg1Inv st' g' := by
  have hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by simp [hsp] at hm
  simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep,
    liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
  have hst_p : Function.update st.cfg.status p (.running (.write val) () opId (.body .wWriteR)) p =
      .running (.write val) () opId (.body .wWriteR) := Function.update_self _ _ _
  have ⟨hpv_cp, hpv_tog, hpv_rd, hpv_res⟩ := alg1Priv_updCp st.cfg.priv p 1
  exact alg1Inv_stepNoBef p hinv hwf' rfl hpv_tog hnb hst_p trivial
    (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _⟩)
    (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; intro h; rcases h with h | ⟨_, h⟩ | h | h | h <;> cases h)
    ⟨hr1, by dsimp only [Alg1ProcInv]; erw [hst_p]; refine ⟨(fun h => by cases h),
               alg1WriteCoreInv_cp1 hcore hcp0 hpv_cp (hpv_res.trans (hcore.2.2.1 hcp0).1)
                 ⟨(st.cfg.localVar p).mtoggle, hpv_rd.trans hrd⟩ hpre hwr
                 (alg1WritePastR2_self_preserve hpast rfl rfl (fun r hrp => ⟨Function.update_of_ne hrp _ _, rfl,
                   Function.update_of_ne hrp _ _, rfl⟩) hpv_tog (fun _ hat => False.elim (by
                   dsimp only [Alg1QAtOrPastWFlip] at hat; erw [hst_p] at hat; cases hat))
                   (fun _ h3 => False.elim (hnb _ h3))),
               hsm, hwr, hpre, hpv_cp, hmt.trans hpv_tog.symm, hpv_rd.trans hrd⟩⟩

private theorem alg1Inv_wSetCP2_wrote {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (hinv : Alg1Inv st g)
    (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st') {p : Fin N} {val : Val} {opId : ℕ}
    (hsp : st.cfg.status p = .running (.write val) () opId (.body .wSetCP2))
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st') (hr1 : g.r1Ver p ≤ g.rVer)
    (hcore : Alg1WriteCoreInv st g p val opId) (hsm : Alg1SnapMatch st g p)
    (hrd : (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p)) (hwr : g.wroteRInCur p = true)
    (hcp1 : (st.cfg.priv p).cp = 1) (hmt : (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle) :
    ∃ g', Alg1Inv st' g' := by
  have ⟨hres1, _, _, hck1, _, _⟩ := hcore.2.2.2.1 hcp1; rcases hck1 hwr with ⟨tw, htw⟩
  simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep,
    liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
  have hrm := hinv.regR_marker p; simp [Alg1RegRMarkerP, hsp] at hrm
  have hst_p : Function.update st.cfg.status p (.running (.write val) () opId (.body (.wSetA ⟨0, p.pos⟩))) p =
      .running (.write val) () opId (.body (.wSetA ⟨0, p.pos⟩)) := Function.update_self _ _ _
  have ⟨hpv_cp, hpv_tog, hpv_rd, hpv_res⟩ := alg1Priv_updCp st.cfg.priv p 2
  refine ⟨g, alg1Inv_privBef p hinv hwf' (Nat.le_succ _) rfl rfl hpv_tog
    (fun _ _ hat => False.elim (by
      dsimp only [Alg1QAtOrPastWFlip] at hat; erw [hst_p] at hat; exact Nat.not_lt_zero _ hat.1))
    (fun qt ⟨h3a, h3b⟩ => by
      simp only [hsp] at h3b; dsimp only [Alg1QBeforeFlip]; erw [hst_p]
      exact ⟨hpv_tog.trans h3a, Or.inr (Or.inl ⟨_, rfl⟩), h3b.2⟩)
    (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _⟩)
    (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; exact fun _ => hrm) ⟨hr1, by
      dsimp only [Alg1ProcInv]; erw [hst_p]; exact ⟨(fun h => by cases h),
        alg1WriteCoreInv_toCp2 hcore hpv_cp (fun h => by simp [hwr] at h)
          ⟨(st.cfg.localVar p).mtoggle, hpv_rd.trans hrd⟩ ⟨_, htw⟩ (Or.inl (hpv_res.trans hres1)),
        hsm, hpv_rd.trans hrd, hpv_cp, hpv_res.trans hres1, hmt.trans hpv_tog.symm⟩⟩⟩

private theorem alg1Inv_flipT_step {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (isRec : Bool) (hinv : Alg1Inv st g)
    (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st') {p : Fin N} {val : Val} {opId : ℕ}
    (hsp : st.cfg.status p = if isRec = true then .recovering (.write val) () opId (.body .wrFlipT)
      else .running (.write val) () opId (.body .wFlipT))
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st') (hr1 : g.r1Ver p ≤ g.rVer)
    (hcore : Alg1WriteCoreInv st g p val opId) (hsm : Alg1SnapMatch st g p)
    (hrd : (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p))
    (hcp2 : (st.cfg.priv p).cp = 2) (hres : (st.cfg.priv p).result = none)
    (hmt : isRec = false → (st.cfg.localVar p).mtoggle = (st.cfg.priv p).toggle)
    (hhas : isRec = true → (st.cfg.localVar p).hasRD = true) : ∃ g', Alg1Inv st' g' := by
  have hrm := hinv.regR_marker p
  have hmarker : ∃ mt qv mq qt, (st.cfg.priv p).rd = some (mt, qv, mq, qt) ∧
      (st.cfg.shared.regR.2.1 = some p → st.cfg.shared.regR.2.2 = mt) := by
    cases isRec <;> simp only [Alg1RegRMarkerP, hsp, Bool.false_eq_true, ↓reduceIte] at hrm
    · exact ⟨_, _, _, _, hrd, hrm (Or.inr (Or.inr (Or.inl trivial)))⟩
    · exact hrm (Or.inl hcp2)
  rcases hmarker with ⟨mt, qv, mq, qt, hrd', hm⟩; rw [hrd, Option.some.injEq] at hrd'
  have hm' : st.cfg.shared.regR.2.1 = some p → st.cfg.shared.regR.2.2 = (st.cfg.localVar p).mtoggle :=
    fun h => (hm h).trans (congrArg Prod.fst hrd').symm
  have ⟨hpv_tog, hpv_cp, hpv_rd, hpv_res⟩ := alg1Priv_updTog st.cfg.priv p (!(st.cfg.localVar p).mtoggle)
  have htog_p : ∀ q', st.cfg.shared.regR.2 = (some p, q') →
      (Function.update st.cfg.priv p { st.cfg.priv p with toggle := !(st.cfg.localVar p).mtoggle } p).toggle = !q' ∨
      Alg1QBeforeFlip st' g p q' :=
    fun _ hq => Or.inl (hpv_tog.trans (by rw [← hm' (by rw [hq]), congrArg Prod.snd hq]))
  cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  · simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep,
      liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
    have hst_p : Function.update st.cfg.status p (.running (.write val) () opId (.body .wSetRes)) p =
        .running (.write val) () opId (.body .wSetRes) := Function.update_self _ _ _
    refine ⟨g, alg1Inv_privStep p hinv hwf' (Nat.le_succ _) rfl rfl
      (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _⟩)
      (fun _ _ _ hp => hp.elim Or.inl (fun h2 => h2.elim
        (fun ⟨h2a, h2b⟩ => False.elim (h2b (by simp [Alg1QAtOrPastWFlip, hsp, hmt rfl, h2a])))
        (fun ⟨_, h3b⟩ => Or.inr (Or.inl ⟨hpv_tog.trans (congrArg Bool.not (by simp only [hsp] at h3b; exact h3b.2)),
          by dsimp only [Alg1QAtOrPastWFlip]; erw [hst_p]; intro h; cases h⟩))))
      htog_p (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; exact fun _ => hm') ⟨hr1, by
        dsimp only [Alg1ProcInv]; erw [hst_p]; exact ⟨(fun h => by cases h),
          alg1WriteCoreInv_cp2 hcore hcp2 rfl (hpv_cp.trans hcp2) hpv_rd (Or.inl (hpv_res.trans hres)),
          hsm, hpv_rd.trans hrd, hpv_cp.trans hcp2, hpv_res.trans hres⟩⟩⟩
  · simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep,
      liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
    have hst_p : Function.update st.cfg.status p (.recovering (.write val) () opId (.body .wrSetRes)) p =
        .recovering (.write val) () opId (.body .wrSetRes) := Function.update_self _ _ _
    refine ⟨g, alg1Inv_privStep p hinv hwf' (Nat.le_succ _) rfl rfl
      (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _⟩)
      (fun q _ _ hp => hp.elim Or.inl (fun h2 => h2.elim
        (fun ⟨_, h2b⟩ => by
          by_cases hmteq : (st.cfg.localVar p).mtoggle = !(g.r1Snap q).2.2
          · exact False.elim (h2b (by simp [Alg1QAtOrPastWFlip, hsp, hmteq]))
          · have hnot : ∀ a b : Bool, a ≠ !b → a = b := by decide
            exact Or.inr (Or.inl ⟨hpv_tog.trans (congrArg Bool.not (hnot _ _ hmteq)),
              by dsimp only [Alg1QAtOrPastWFlip]; erw [hst_p]; intro h; cases h⟩))
        (fun ⟨_, h3b⟩ => by
          simp only [hsp] at h3b; rcases h3b with ⟨_, _, _, _, _, hrd'', _⟩; rw [hrd, Option.some.injEq] at hrd''
          exact Or.inr (Or.inl ⟨hpv_tog.trans (congrArg Bool.not (congrArg Prod.fst hrd'')),
            by dsimp only [Alg1QAtOrPastWFlip]; erw [hst_p]; intro h; cases h⟩))))
      htog_p (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; exact fun _ => ⟨_, _, _, _, hpv_rd.trans hrd, hm'⟩)
      ⟨hr1, by dsimp only [Alg1ProcInv]; erw [hst_p]; exact ⟨(fun h => by cases h),
                 alg1WriteCoreInv_cp2 hcore hcp2 rfl (hpv_cp.trans hcp2) hpv_rd (Or.inl (hpv_res.trans hres)),
                 hhas rfl, hpv_rd.trans hrd, hsm, hpv_res.trans hres, hpv_cp.trans hcp2⟩⟩⟩

private theorem alg1Inv_setRes_step {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} (isRec : Bool) (hinv : Alg1Inv st g)
    (hwf' : WellFormedState (alg1DetectableRW N Val vInit) st') {p : Fin N} {val : Val} {opId : ℕ}
    (hsp : st.cfg.status p = if isRec = true then .recovering (.write val) () opId (.body .wrSetRes)
      else .running (.write val) () opId (.body .wSetRes))
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st') (hr1 : g.r1Ver p ≤ g.rVer)
    (hcore : Alg1WriteCoreInv st g p val opId) (hsm : Alg1SnapMatch st g p)
    (hrd : (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p))
    (hcp2 : (st.cfg.priv p).cp = 2) : ∃ g', Alg1Inv st' g' := by
  have hrm := hinv.regR_marker p
  have hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp <;> simp [hsp] at hm
  have ⟨hpv_res, hpv_tog, hpv_cp, hpv_rd⟩ := alg1Priv_updRes st.cfg.priv p (some .writeAck)
  let st1 : ExecState (alg1DetectableRW N Val vInit) := { cfg := { st.cfg with
      priv := Function.update st.cfg.priv p { st.cfg.priv p with result := some .writeAck },
      status := Function.update st.cfg.status p (if isRec = true then .recovering (.write val) () opId (.body .wrRetAck)
        else .running (.write val) () opId (.body .wRet)) }, hist := st.hist, time := st.time + 1 }
  have hst_eq : st' = st1 := by
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp ⊢ <;>
      simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, alg1RecStep,
        liftAlg1Action, Function.update_eq_self] at hev <;> injection hev with hev <;> exact hev.symm
  rw [hst_eq] at hwf' ⊢
  have hst_p : Function.update st.cfg.status p (if isRec = true then .recovering (.write val) () opId (.body .wrRetAck)
      else .running (.write val) () opId (.body .wRet)) p = if isRec = true then
      .recovering (.write val) () opId (.body .wrRetAck) else .running (.write val) () opId (.body .wRet) :=
    Function.update_self _ _ _
  refine alg1Inv_stepNoBef (st' := st1) p hinv hwf' rfl hpv_tog hnb hst_p (by cases isRec <;> simp)
    (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _⟩) ?_ ?_
  · cases isRec with
    | false => simp only [Alg1RegRMarkerP, hsp, Bool.false_eq_true, ↓reduceIte] at hrm
               dsimp only [Alg1RegRMarkerP, st1]; erw [hst_p]; simp only [Bool.false_eq_true, ↓reduceIte]
               exact fun _ => hrm (Or.inr (Or.inr (Or.inr (Or.inl trivial))))
    | true =>
        simp only [Alg1RegRMarkerP, hsp, ↓reduceIte] at hrm
        dsimp only [Alg1RegRMarkerP, st1]; erw [hst_p]; simp only [↓reduceIte]
        rcases hrm (Or.inl hcp2) with ⟨mt, qv, mq, qt, hrd', hm⟩; exact fun _ => ⟨mt, qv, mq, qt, hpv_rd.trans hrd', hm⟩
  · have hc' : Alg1WriteCoreInv st1 g p val opId :=
      alg1WriteCoreInv_cp2 hcore hcp2 rfl (hpv_cp.trans hcp2) hpv_rd (Or.inr hpv_res)
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hst_p ⊢ <;>
      (dsimp only [Alg1ProcInv, st1]; erw [hst_p]; first
       | exact ⟨hr1, (fun h => by cases h), hc', hsm, hpv_rd.trans hrd, hpv_cp.trans hcp2, hpv_res⟩
       | exact ⟨hr1, (fun h => by cases h), hc', hpv_cp.trans hcp2, hpv_res⟩)

private theorem alg1Inv_step_write {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (hinv : Alg1Inv st g) {p : Fin N} {val : Val} {opId : ℕ} {ph : Alg1Phase N}
    (hsp : st.cfg.status p = .running (.write val) () opId ph)
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st') : ∃ g', Alg1Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev; have hprev := hinv.proc_inv p; simp only [Alg1ProcInv, hsp] at hprev
  have hsv := hinv.wf.status_valid p; simp only [hsp] at hsv; rcases hprev.2 with ⟨hne_rec, hcore, hp2⟩
  have hnb : (st.cfg.priv p).cp = 0 → ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun h0 qt ⟨_, hm⟩ => by
    simp only [hsp] at hm; rcases ph with _ | _ | pc <;> [cases hm; cases hm; skip]
    cases pc <;> simp at hm; · rw [hm.1.1] at h0; cases h0
    all_goals (have h2 := hinv.proc_inv p; simp only [Alg1ProcInv, hsp] at h2; rw [h2.2.2.2.2.2.1] at h0; cases h0)
  let loc1 : Alg1Local N Val := { st.cfg.localVar p with
    qval := st.cfg.shared.regR.1, mq := st.cfg.shared.regR.2.1, qtoggle := st.cfg.shared.regR.2.2 }
  let st1 : ExecState (alg1DetectableRW N Val vInit) :=
    { cfg :=
        { st.cfg with
          localVar := Function.update st.cfg.localVar p loc1,
          status := Function.update st.cfg.status p (.running (.write val) () opId (.body .wResetA)) },
      hist := st.hist, time := st.time + 1 }
  have hdo_readR1 : (st.cfg.priv p).cp = 0 →
      WellFormedState (alg1DetectableRW N Val vInit) st1 → ∃ g', Alg1Inv st1 g' := fun hcp0 hwf1 => by
    let g' : Alg1Ghost N Val :=
      { g with
        r1Ver := Function.update g.r1Ver p g.rVer,
        r1Snap := Function.update g.r1Snap p st.cfg.shared.regR,
        changedAfterR1 := Function.update g.changedAfterR1 p none }
    rcases hcore.2.2.1 hcp0 with ⟨_, _, hwr⟩
    have hst1_p : st1.cfg.status p = .running (.write val) () opId (.body .wResetA) := Function.update_self _ _ _
    have hloc1_p : st1.cfg.localVar p = loc1 := Function.update_self _ _ _
    refine ⟨g', alg1Inv_sameMem p hinv hwf1 (Nat.le_succ _) rfl rfl rfl rfl
      (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _, Function.update_of_ne h _ _,
        Function.update_of_ne h _ _, Function.update_of_ne h _ _, rfl, rfl⟩)
      (fun q _ htw => by by_cases hqp : q = p <;> [subst q; skip]; simp [g'] at htw; simpa [g', hqp] using htw)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h1 h2 => by rw [h1] at h2; cases h2)
      (fun _ _ _ hp => hp.elim Or.inl (fun h2 => Or.inr (h2.elim (fun ⟨ha, _⟩ =>
        Or.inl ⟨ha, by simp [Alg1QAtOrPastWFlip, hst1_p]⟩) (fun hb => False.elim (hnb hcp0 _ hb)))))
      (fun qt hq => (hinv.toggle_regR p qt hq).elim Or.inl (fun hb => False.elim (hnb hcp0 qt hb)))
      (by simp [Alg1RegRMarkerP, hst1_p]) ⟨by simp [g', Function.update_self], by
        dsimp only [Alg1ProcInv, Alg1PreWriteR1Prop, Alg1SnapMatch, st1, loc1, g', alg1DetectableRW, alg1With]
        simp only [Function.update_self]
        exact ⟨(fun h => by cases h), ⟨hcore.1, hcore.2.1, hcore.2.2.1, (fun h1 => by rw [hcp0] at h1; cases h1),
          (fun h2 => by rw [hcp0] at h2; cases h2)⟩, hcp0, hwr, ⟨trivial, trivial, trivial⟩,
          ⟨fun _ => ⟨trivial, fun h => by cases h⟩, fun hlt => False.elim (Nat.lt_irrefl _ hlt)⟩⟩⟩⟩
  rcases ph with _ | _ | pc
  · simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpInitPC, alg1OpStep,
      liftAlg1Action] at hev; injection hev with hev; subst hev; exact hdo_readR1 hp2 hwf'
  · exact False.elim (hne_rec rfl)
  · cases pc with
    | wReadR1 =>
        simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, liftAlg1Action] at hev
        injection hev with hev; subst hev; exact hdo_readR1 hp2 hwf'
    | wResetA =>
        rcases hp2 with ⟨hcp0, hwr, hsm, hpre⟩
        have hst_p : Function.update st.cfg.status p (.running (.write val) () opId (.body .wReadT)) p =
            .running (.write val) () opId (.body .wReadT) := Function.update_self _ _ _
        cases hmq : (st.cfg.localVar p).mq with
        | none =>
            simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, hmq,
              liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
            refine alg1Inv_stepNoBef p hinv hwf' rfl rfl (hnb hcp0) hst_p trivial
              (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _⟩)
              (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; intro h; rcases h with h | ⟨_, h⟩ | h | h | h <;> cases h)
              ⟨hprev.1, by dsimp only [Alg1ProcInv]; erw [hst_p]; refine ⟨(fun h => by cases h),
                alg1WriteCoreInv_noBef hcore rfl rfl rfl (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _⟩)
                  hst_p trivial (hnb hcp0), hsm, hwr,
                ⟨fun heq => ⟨(hpre.1 heq).1, fun _ _ hr => by rw [← hsm.2.1, hmq] at hr; cases hr⟩, hpre.2⟩, hcp0⟩⟩
        | some rq =>
            simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, hmq,
              liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
            refine ⟨g, alg1Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
              (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl, rfl⟩)
              (fun _ _ h => h) (fun _ _ _ hqp ha => by simp [hqp, ha])
              (fun _ _ _ hqp h1 h2 => False.elim (by simp [hqp, h1] at h2))
              (fun _ hqp _ hp => hp.elim (fun h1 => Or.inl (by simp [hqp, h1])) (fun h2 => h2.elim
                (fun ⟨h2a, _⟩ => Or.inr (Or.inl ⟨h2a, by simp [Alg1QAtOrPastWFlip, Function.update_self]⟩))
                (fun h3 => False.elim (hnb hcp0 _ h3))))
              (fun qt hq => (hinv.toggle_regR p qt hq).elim Or.inl (fun hb => False.elim (hnb hcp0 qt hb)))
              (by simp [Alg1RegRMarkerP, Function.update_self]) ⟨hprev.1, by
                dsimp only [Alg1ProcInv]; erw [hst_p]
                refine ⟨(fun h => by cases h), ⟨hcore.1, Or.inl hcp0, hcore.2.2.1,
                    (fun h1 => by rw [hcp0] at h1; cases h1), (fun h2 => by rw [hcp0] at h2; cases h2)⟩,
                  hsm, hwr, ⟨fun heq => ⟨(hpre.1 heq).1, fun _ q hr => ?_⟩, hpre.2⟩, hcp0⟩
                rw [← hsm.2.1, hmq, Option.some.injEq] at hr; subst q; simp [← hsm.2.2]⟩⟩
    | wReadT =>
        rcases hp2 with ⟨hsm, hwr, hpre, hcp0⟩
        simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep,
          liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
        have hst_p : Function.update st.cfg.status p (.running (.write val) () opId (.body .wWriteRD)) p =
            .running (.write val) () opId (.body .wWriteRD) := Function.update_self _ _ _
        have hloc_p : Function.update st.cfg.localVar p { st.cfg.localVar p with mtoggle := (st.cfg.priv p).toggle } p =
            { st.cfg.localVar p with mtoggle := (st.cfg.priv p).toggle } := Function.update_self _ _ _
        exact alg1Inv_stepNoBef p hinv hwf' rfl rfl (hnb hcp0) hst_p trivial
          (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩)
          (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; intro h; rcases h with h | ⟨_, h⟩ | h | h | h <;> cases h)
          ⟨hprev.1, by dsimp only [Alg1ProcInv, Alg1SnapMatch]; erw [hst_p, hloc_p]
                       exact ⟨(fun h => by cases h), alg1WriteCoreInv_noBef hcore rfl rfl rfl
                         (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩)
                         hst_p trivial (hnb hcp0), hsm, hwr, hpre, hcp0, rfl⟩⟩
    | wWriteRD =>
        rcases hp2 with ⟨hsm, hwr, hpre, hcp0, hmt⟩
        simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep,
          liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
        have hst_p : Function.update st.cfg.status p (.running (.write val) () opId (.body .wReadR2)) p =
            .running (.write val) () opId (.body .wReadR2) := Function.update_self _ _ _
        have ⟨hpv_rd, hpv_tog, hpv_cp, hpv_res⟩ := alg1Priv_updRd st.cfg.priv p (some
          ((st.cfg.localVar p).mtoggle, (st.cfg.localVar p).qval, (st.cfg.localVar p).mq, (st.cfg.localVar p).qtoggle))
        exact alg1Inv_stepNoBef p hinv hwf' rfl hpv_tog (hnb hcp0) hst_p trivial
          (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _⟩)
          (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; intro h; rcases h with h | ⟨_, h⟩ | h | h | h <;> cases h)
          ⟨hprev.1, by dsimp only [Alg1ProcInv]; erw [hst_p]
                       refine ⟨(fun h => by cases h), alg1WriteCoreInv_rd0 hcore hcp0 (hpv_cp.trans hcp0)
                         (hpv_res.trans (hcore.2.2.1 hcp0).1), hsm, hwr, hpre, hpv_cp.trans hcp0,
                         hmt.trans hpv_tog.symm, by erw [hpv_rd]; simp [hsm.1, hsm.2.1, hsm.2.2]⟩⟩
    | wReadR2 => rcases hp2 with ⟨hsm, hwr, hpre, hcp0, hmt, hrd⟩
                 exact alg1Inv_wReadR2 hinv hwf' hsp hev hprev.1 hcore hsm hwr hpre hcp0 hmt hrd
    | wSetCP1 => rcases hp2 with ⟨hsm, hwr, hpre, hcp0, hmt, hrd, hpast⟩
                 exact alg1Inv_wSetCP1 hinv hwf' hsp hev hprev.1 hcore hsm hwr hpre hcp0 hmt hrd hpast
    | wWriteR =>
        simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep,
          liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
        exact alg1Inv_wWriteR hinv hsp hwf'
    | wSetCP2 =>
        rcases hp2 with ⟨hsm, hrd, hwrt, hwrf⟩; by_cases hwr : g.wroteRInCur p = true
        · rcases hwrt hwr with ⟨hcp1, hmt⟩
          exact alg1Inv_wSetCP2_wrote hinv hwf' hsp hev hprev.1 hcore hsm hrd hwr hcp1 hmt
        · have hwrf' := Bool.eq_false_iff.mpr hwr; rcases hwrf hwrf' with ⟨hcp0, hckn, _, _, tw, htw1, htw2⟩
          simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1OpStep, liftAlg1Action,
            Function.update_eq_self] at hev; injection hev with hev; subst hev
          have hi := alg1Inv_insertOverwritten hinv false hsp hckn hwrf' htw1 htw2
          simp only [Bool.false_eq_true, ↓reduceIte] at hi; exact hi hwf'
    | wSetA _ =>
        exact alg1Inv_setA_step false hinv hwf' hsp hev hp2.2.2.1 hp2.2.2.2.1 hp2.2.1 hp2.1 hcore
          (fun _ => hp2.2.2.2.2) (fun h => Bool.noConfusion h)
    | wFlipT =>
        exact alg1Inv_flipT_step false hinv hwf' hsp hev hprev.1 hcore hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2.1
          (fun _ => hp2.2.2.2.2) (fun h => Bool.noConfusion h)
    | wSetRes => exact alg1Inv_setRes_step false hinv hwf' hsp hev hprev.1 hcore hp2.1 hp2.2.1 hp2.2.2.1
    | wRet =>
        exact alg1Inv_retOk (op := .write val) false hinv hwf' hsp hev hsv.1 (alg1WriteCoreInv_ackItem hcore hp2.2.2.1)
    | _ => exact False.elim hp2

private theorem alg1Inv_recBef_core {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    {p : Fin N} {val : Val} {opId : ℕ} {ph0 : Alg1Phase N} {pc' : Alg1PC N} {loc' : Fin N → Alg1Local N Val}
    (hinv : Alg1Inv st g) (hsp : st.cfg.status p = .recovering (.write val) () opId ph0)
    (hcore : Alg1WriteCoreInv st g p val opId)
    (hph : match pc' with | .wrSetA _ | .wrFlipT | .wrSetRes | .wrRetAck | .wrRetFail => False | _ => True)
    (hloc : ∀ q ≠ p, loc' q = st.cfg.localVar q) :
    let st' : ExecState (alg1DetectableRW N Val vInit) :=
      { cfg :=
          { st.cfg with
            localVar := loc',
            status := Function.update st.cfg.status p (.recovering (.write val) () opId (.body pc')) }
        hist := st.hist, time := st.time + 1 }
    WellFormedState (alg1DetectableRW N Val vInit) st' →
    (st'.cfg.status p = .recovering (.write val) () opId (.body pc') →
      Alg1WriteCoreInv st' g p val opId → Alg1ProcInv st' g p) → Alg1Inv st' g := by
  intro st' hwf' hproc
  have hph2 : match Alg1Phase.body pc' with
      | .body .wrSetRes | .body .wrRetAck | .body .wrRetFail => False | _ => True := by
    cases pc' with | wrSetRes | wrRetAck | wrRetFail => exact hph | _ => trivial
  have hno_at : ∀ q b, ¬ Alg1QAtOrPastWFlip st' p q b := fun q b hat => by
    simp only [Alg1QAtOrPastWFlip, st', Function.update_self] at hat
    cases pc' with | wrSetA _ | wrFlipT => exact False.elim hph | _ => cases hat
  have hm := hinv.regR_marker p; simp only [Alg1RegRMarkerP, hsp] at hm
  have hst' : st'.cfg.status p = .recovering (.write val) () opId (.body pc') := Function.update_self _ _ _
  have hnot_run : ∀ v id pc, st.cfg.status p ≠ .running (.write v) () id (.body pc) := fun _ _ _ h => by simp [hsp] at h
  have hcore' : Alg1WriteCoreInv st' g p val opId := alg1WriteCoreInv_samePriv hcore rfl rfl rfl
    (fun _ h => ⟨rfl, hloc _ h, Function.update_of_ne h _ _⟩) (fun _ hat => False.elim (hno_at _ _ hat))
    (fun _ h => alg1QBeforeFlip_rec_preserve h rfl rfl rfl rfl hph2 hst' hnot_run)
  exact alg1Inv_privBef p hinv hwf' (Nat.le_succ _) rfl rfl rfl (fun _ _ hat => False.elim (hno_at _ _ hat))
    (fun _ h => alg1QBeforeFlip_rec_preserve h rfl rfl rfl rfl hph2 hst' hnot_run)
    (fun _ h => ⟨rfl, hloc _ h, Function.update_of_ne h _ _⟩)
    (by simpa [Alg1RegRMarkerP, st', Function.update_self] using hm) (hproc hst' hcore')

private theorem alg1Inv_wrToRetFail {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    {p : Fin N} {val : Val} {opId : ℕ} {ph0 : Alg1Phase N}
    (hinv : Alg1Inv st g) (hsp : st.cfg.status p = .recovering (.write val) () opId ph0)
    (hcore : Alg1WriteCoreInv st g p val opId) (hckn : g.curKey p = none)
    (hcp01 : (st.cfg.priv p).cp = 0 ∨ ((st.cfg.priv p).cp = 1 ∧ g.wroteRInCur p = false)) :
    let st' : ExecState (alg1DetectableRW N Val vInit) :=
      { cfg := { st.cfg with
          status := Function.update st.cfg.status p (.recovering (.write val) () opId (.body .wrRetFail)) }
        hist := st.hist, time := st.time + 1 }
    WellFormedState (alg1DetectableRW N Val vInit) st' → ∃ g', Alg1Inv st' g' := by
  intro st' hwf'
  have hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by
    simp only [hsp] at hm; rcases hcp01 with h0 | ⟨_, hwr⟩ <;> rcases hm.1 with h2 | ⟨h1, hwr1⟩ <;> simp_all
  have hst_p : st'.cfg.status p = .recovering (.write val) () opId (.body .wrRetFail) := Function.update_self _ _ _
  exact alg1Inv_stepNoBef p hinv hwf' rfl rfl hnb hst_p trivial (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _⟩)
    (by simp only [Alg1RegRMarkerP, st', Function.update_self]; intro hcp
        rcases hcp01 with h0 | ⟨_, hwr⟩ <;> rcases hcp with h2 | ⟨h1, hwr1⟩ <;> simp_all)
    ⟨(hinv.proc_inv p).1, by
      dsimp only [Alg1ProcInv, st']; rw [Function.update_self]
      refine ⟨(fun h => by cases h), alg1WriteCoreInv_frame hcore rfl rfl rfl rfl (fun _ hx _ => hx) id id (fun h => h)
          (fun hpast => alg1WritePastR2_self_preserve hpast rfl rfl
            (fun r hrp => ⟨rfl, rfl, Function.update_of_ne hrp _ _, rfl⟩) rfl
            (fun _ hat => by simp [Alg1QAtOrPastWFlip, Function.update_self] at hat)
            (fun _ h3 => False.elim (hnb _ h3))) (fun _ _ f _ hr hreq => f _ hr hreq), hckn⟩⟩

private theorem alg1Inv_wrToSetCP2 {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    {p : Fin N} {val : Val} {opId : ℕ} {ph0 : Alg1Phase N}
    (hinv : Alg1Inv st g) (hsp : st.cfg.status p = .recovering (.write val) () opId ph0)
    (hcore : Alg1WriteCoreInv st g p val opId) (hhas : (st.cfg.localVar p).hasRD = true)
    (hrd : (st.cfg.priv p).rd = some ((st.cfg.localVar p).mtoggle, g.r1Snap p))
    (hsm : Alg1SnapMatch st g p) (hres : (st.cfg.priv p).result = none)
    (hnoreg : g.wroteRInCur p = false → st.cfg.shared.regR.2.1 ≠ some p)
    (hck : (∃ k, g.curKey p = some k) ∨
      (g.curKey p = none ∧ ∃ tw, g.changedAfterR1 p = some tw ∧ invTimeLt st.hist opId tw)) :
    let st' : ExecState (alg1DetectableRW N Val vInit) :=
      { cfg := { st.cfg with
          status := Function.update st.cfg.status p (.recovering (.write val) () opId (.body .wrSetCP2)) }
        hist := st.hist, time := st.time + 1 }
    WellFormedState (alg1DetectableRW N Val vInit) st' → ∃ g', Alg1Inv st' g' := fun hwf' =>
  ⟨g, alg1Inv_recBef_core hinv hsp hcore trivial (fun _ _ => rfl) hwf' fun _ hcore' =>
    ⟨(hinv.proc_inv p).1, by
      dsimp only [Alg1ProcInv]; erw [Function.update_self]
      exact ⟨(fun h => by cases h), hcore', hhas, hrd, hsm, hres, hnoreg, hck⟩⟩⟩

private theorem alg1_recWriteMismatch_ck {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val} {p : Fin N} {opId : ℕ}
    (hpre_f : g.wroteRInCur p = false → g.curKey p = none ∧ Alg1PreWriteR1Prop st g p opId true)
    (hck_t : g.wroteRInCur p = true → ∃ tw, g.curKey p = some (tw, 1, 0))
    (hlt : g.wroteRInCur p = false → g.r1Ver p < g.rVer) :
    (g.wroteRInCur p = false → st.cfg.shared.regR.2.1 ≠ some p) ∧
    ((∃ k, g.curKey p = some k) ∨
      (g.curKey p = none ∧ ∃ tw, g.changedAfterR1 p = some tw ∧ invTimeLt st.hist opId tw)) := by
  by_cases hwr : g.wroteRInCur p = true
  · rcases hck_t hwr with ⟨tw, htw⟩; exact ⟨fun hf => by simp [hwr] at hf, Or.inl ⟨(tw, 1, 0), htw⟩⟩
  · have hwrf := Bool.eq_false_iff.mpr hwr; rcases hpre_f hwrf with ⟨hckn, hpre⟩
    rcases hpre.2 (hlt hwrf) with ⟨hnoreg, tw, htw1, htw2⟩; exact ⟨fun _ => hnoreg, Or.inr ⟨hckn, tw, htw1, htw2⟩⟩

private theorem alg1WriteCoreInv_rd_of_pos {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    {p : Fin N} {val : Val} {opId : ℕ} (hcore : Alg1WriteCoreInv st g p val opId)
    (hne0 : (st.cfg.priv p).cp ≠ 0) : ∃ mt, (st.cfg.priv p).rd = some (mt, g.r1Snap p) := by
  rcases hcore.2.1 with h0 | h1 | h2; contradiction; exact (hcore.2.2.2.1 h1).2.1; exact (hcore.2.2.2.2 h2).2.1

private theorem alg1Inv_step_rec {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg1DetectableRW N Val vInit)} {g : Alg1Ghost N Val}
    (hinv : Alg1Inv st g) {p : Fin N} {op : RWOp Val} {opId : ℕ} {ph : Alg1Phase N}
    (hsp : st.cfg.status p = .recovering op () opId ph)
    (hev : execEvent (alg1DetectableRW N Val vInit) st (.step p) = some st') : ∃ g', Alg1Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev; have hprev := hinv.proc_inv p
  have hsv := hinv.wf.status_valid p; simp only [hsp] at hsv
  cases op with
  | read =>
      simp only [Alg1ProcInv, hsp] at hprev; rcases hprev.2 with ⟨hne_op, hp2⟩
      have hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by simp [hsp] at hm
      have hdo_rr : ∀ (_h : ph = .recEntry ∨ ph = .body .rrCheckRes),
          Alg1ReadResInv st g p opId → ∃ g', Alg1Inv st' g' := fun hph hri => by
        have hpc_rr : (match ph with | .opEntry => .rrCheckRes | .recEntry => .rrCheckRes | .body c => c) =
            Alg1PC.rrCheckRes := by rcases hph with rfl | rfl <;> rfl
        cases hres : (st.cfg.priv p).result with
        | none =>
            simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, hpc_rr, alg1RecStep,
              liftAlg1Action, hres, Function.update_eq_self] at hev; injection hev with hev; subst hev
            simp only [Alg1ReadResInv, hres] at hri
            exact alg1Inv_stepNoBef p hinv hwf' rfl rfl hnb (Function.update_self _ _ _) trivial
              (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _⟩) (by simp [Alg1RegRMarkerP, Function.update_self])
              ⟨hprev.1, by simp only [Function.update_self]; exact
                ⟨(fun h => by cases h), hres, by simpa [Alg1ReadResInv, hres] using hri⟩⟩
        | some rv => cases rv with
          | writeAck => simp [Alg1ReadResInv, hres] at hri
          | readVal v =>
              simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, hpc_rr, alg1RecStep,
                liftAlg1Action, hres] at hev; injection hev with hev; subst hev; simp only [Alg1ReadResInv, hres] at hri
              exact alg1Inv_stepNoBef p hinv hwf' rfl (by simp [Function.update_self]) hnb
                (Function.update_self _ _ _) trivial
                (fun _ h => ⟨Function.update_of_ne h _ _, Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩)
                (by simp [Alg1RegRMarkerP, Function.update_self])
                ⟨hprev.1, by simp only [Function.update_self]; exact ⟨(fun h => by cases h), hres, hri⟩⟩
      rcases ph with _ | _ | pc
      · exact False.elim (hne_op rfl)
      · exact hdo_rr (Or.inl rfl) hp2
      · cases pc with
        | rrCheckRes => exact hdo_rr (Or.inr rfl) hp2
        | rReadR => simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep,
                      liftAlg1Action] at hev; injection hev with hev; subst hev; exact alg1Inv_rReadR hinv true hsp hwf'
        | rSetRes => exact alg1Inv_rSetRes true hinv hwf' hsp hev hprev.1 hp2.2
        | rRet => rcases hp2 with ⟨_, _, item, _, hmem, hid, _, _, hrsp⟩
                  exact alg1Inv_retOk (op := .read) true hinv hwf' hsp hev hsv.1 ⟨item, hmem, hid, hrsp⟩
        | _ => exact False.elim hp2
  | write val =>
      simp only [Alg1ProcInv, hsp] at hprev; rcases hprev.2 with ⟨hne_op, hcore, hp2⟩
      have hdo_wrRD : ∀ (_h : ph = .recEntry ∨ ph = .body .wrReadRD), ∃ g', Alg1Inv st' g' := fun hph => by
        have hpc_rd : (match ph with | .opEntry => .wrReadRD | .recEntry => .wrReadRD | .body c => c) =
            Alg1PC.wrReadRD := by rcases hph with rfl | rfl <;> rfl
        let loc' : Alg1Local N Val := match (st.cfg.priv p).rd with
          | some (mt, qv, mq, qt) =>
              { st.cfg.localVar p with mtoggle := mt, qval := qv, mq := mq, qtoggle := qt, hasRD := true }
          | none => { st.cfg.localVar p with hasRD := false }
        have hloc_eq : Function.update st.cfg.localVar p loc' p = loc' := Function.update_self _ _ _
        have hst'_eq : st' =
            { cfg :=
                { st.cfg with
                  localVar := Function.update st.cfg.localVar p loc',
                  status := Function.update st.cfg.status p (.recovering (.write val) () opId (.body .wrCheckRes)) },
              hist := st.hist, time := st.time + 1 } := by
          cases hrd : (st.cfg.priv p).rd with
          | none => simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, hpc_rd, alg1RecStep,
                      liftAlg1Action, hrd, Function.update_eq_self] at hev
                    injection hev with hev; rw [← hev]; simp [loc', hrd]; rfl
          | some q4 => rcases q4 with ⟨mt, qv, mq, qt⟩
                       simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, hpc_rd, alg1RecStep,
                         liftAlg1Action, hrd, Function.update_eq_self] at hev
                       injection hev with hev; rw [← hev]; simp [loc', hrd]; rfl
        rw [hst'_eq]; rw [hst'_eq] at hwf'
        refine ⟨g, alg1Inv_recBef_core hinv hsp hcore trivial (fun _ h => Function.update_of_ne h _ _) hwf'
          fun _ hcore1 => ⟨hprev.1, ?_⟩⟩
        dsimp only [Alg1ProcInv, Alg1SnapMatch]; erw [Function.update_self, hloc_eq]
        refine ⟨(fun h => by cases h), hcore1, trivial, fun hcp => ⟨fun hhas => ?_, fun hhasf => ?_⟩⟩
        · cases hrd : (st.cfg.priv p).rd with
          | none => simp [loc', hrd] at hhas
          | some q4 => rcases alg1WriteCoreInv_rd_of_pos hcore hcp with ⟨_, hrd'⟩
                       rw [hrd, Option.some.injEq] at hrd'; have hsnd : q4.2 = g.r1Snap p := congrArg Prod.snd hrd'
                       simp only [loc', hrd, hsnd]; exact ⟨congrArg some (Prod.ext rfl hsnd), trivial, trivial, trivial⟩
        · cases hrd : (st.cfg.priv p).rd with | none => rfl | some q4 => simp [loc', hrd] at hhasf
      rcases ph with _ | _ | pc
      · exact False.elim (hne_op rfl)
      · exact hdo_wrRD (Or.inl rfl)
      · cases pc with
        | wrReadRD => exact hdo_wrRD (Or.inr rfl)
        | wrCheckRes =>
            rcases hp2 with ⟨_, hhas_t⟩; cases hres : (st.cfg.priv p).result with
            | some rv =>
                simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, hres,
                  liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
                have hcp2 : (st.cfg.priv p).cp = 2 := by
                  rcases hcore.2.1 with h0 | h1 | h2
                  · exact False.elim (by rw [(hcore.2.2.1 h0).1] at hres; cases hres)
                  · exact False.elim (by rw [(hcore.2.2.2.1 h1).1] at hres; cases hres)
                  · exact h2
                have hrv : rv = .writeAck := by
                  rcases (hcore.2.2.2.2 hcp2).2.2.2 with h | h <;> rw [hres] at h <;> cases h; rfl
                subst rv; have hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by simp [hsp, hres] at hm
                have hm := hinv.regR_marker p; simp only [Alg1RegRMarkerP, hsp] at hm
                have hst_p : Function.update st.cfg.status p (.recovering (.write val) () opId (.body .wrRetAck)) p =
                    .recovering (.write val) () opId (.body .wrRetAck) := Function.update_self _ _ _
                exact alg1Inv_stepNoBef p hinv hwf' rfl rfl hnb hst_p trivial
                  (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _⟩)
                  (by simpa [Alg1RegRMarkerP, Function.update_self] using hm)
                  ⟨hprev.1, by dsimp only [Alg1ProcInv]; erw [hst_p]; exact ⟨(fun h => by cases h),
                    alg1WriteCoreInv_cp2 hcore hcp2 rfl hcp2 rfl (Or.inr hres), hcp2, hres⟩⟩
            | none =>
                simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, hres,
                  liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
                exact ⟨g, alg1Inv_recBef_core hinv hsp hcore trivial (fun _ _ => rfl) hwf' fun _ hcore' => ⟨hprev.1, by
                  dsimp only [Alg1ProcInv]; erw [Function.update_self]
                  exact ⟨(fun h => by cases h), hcore', hres, hhas_t⟩⟩⟩
        | wrCheckCP =>
            rcases hp2 with ⟨hres, hhas_fn⟩; by_cases hcp0 : (st.cfg.priv p).cp = 0
            · simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, hcp0,
                beq_self_eq_true, ite_true, liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev
              subst hev; exact alg1Inv_wrToRetFail hinv hsp hcore (hcore.2.2.1 hcp0).2.1 (Or.inl hcp0) hwf'
            · have hne0 := beq_false_of_ne hcp0; have ⟨hrd_t, hrd_f⟩ := hhas_fn hcp0
              have hhas_true : (st.cfg.localVar p).hasRD = true := by
                by_contra hf; rcases alg1WriteCoreInv_rd_of_pos hcore hcp0 with ⟨_, hm⟩
                rw [hrd_f (Bool.eq_false_iff.mpr hf)] at hm; cases hm
              have ⟨hrd_eq, hsm⟩ := hrd_t hhas_true; by_cases hcp1 : (st.cfg.priv p).cp = 1
              · simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, hcp1,
                  (by decide : (1 == 0) = false), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hhas_true,
                  liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
                exact ⟨g, alg1Inv_recBef_core hinv hsp hcore trivial (fun _ _ => rfl) hwf' fun _ hcore' => ⟨hprev.1, by
                  dsimp only [Alg1ProcInv]; erw [Function.update_self]
                  exact ⟨(fun h => by cases h), hcore', hhas_true, hrd_eq, hsm, hres, hcp1⟩⟩⟩
              · have hcp2 : (st.cfg.priv p).cp = 2 := by
                  rcases hcore.2.1 with _ | _ | h2 <;> [contradiction; contradiction; exact h2]
                have ⟨hnoreg, _, hck, _⟩ := hcore.2.2.2.2 hcp2
                simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, hne0,
                  beq_false_of_ne hcp1, Bool.false_eq_true, ↓reduceIte, hhas_true, liftAlg1Action,
                  Function.update_eq_self] at hev; injection hev with hev; subst hev
                exact alg1Inv_wrToSetCP2 hinv hsp hcore hhas_true hrd_eq hsm hres hnoreg (Or.inl hck) hwf'
        | wrReadR =>
            rcases hp2 with ⟨hhas, hrd, hsm, hres, hcp1⟩; have ⟨_, _, hpre_f, hck_t, _, harr_t⟩ := hcore.2.2.2.1 hcp1
            by_cases heqR :
                st.cfg.shared.regR = ((st.cfg.localVar p).qval, (st.cfg.localVar p).mq, (st.cfg.localVar p).qtoggle)
            · have hsnap : st.cfg.shared.regR = g.r1Snap p := by rw [heqR, hsm.1, hsm.2.1, hsm.2.2]
              cases hmq : (st.cfg.localVar p).mq with
              | none =>
                  simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, heqR, hmq,
                    ite_true, liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
                  have hwrf : g.wroteRInCur p = false := by
                    by_contra ht; rcases hck_t (Bool.eq_true_of_not_eq_false ht) with ⟨tw, htw⟩
                    have hmem := hcore.1; simp only [htw] at hmem; rcases hmem with ⟨w, hwm, _, hwkey, _⟩
                    have hsome := hinv.rVer_some (hinv.rVer_pos_of_write w hwm (by simp [hwkey]))
                    rw [hsnap, ← hsm.2.1, hmq] at hsome; cases hsome
                  exact alg1Inv_wrToRetFail hinv hsp hcore (hpre_f hwrf).1 (Or.inr ⟨hcp1, hwrf⟩) hwf'
              | some q =>
                  simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, heqR, hmq,
                    ite_true, liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
                  have hsnap_q : (g.r1Snap p).2.1 = some q := by rw [← hsm.2.1, hmq]
                  exact ⟨g, alg1Inv_recBef_core hinv hsp hcore trivial (fun _ _ => rfl) hwf' fun _ hcore' =>
                    ⟨hprev.1, by
                      dsimp only [Alg1ProcInv]; erw [Function.update_self]
                      exact ⟨(fun h => by cases h), hcore', hhas, hrd, hsm, hres, hcp1, hmq, hsnap_q,
                        fun hwt => harr_t hwt q hsnap_q hsnap⟩⟩⟩
            · simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, heqR, ite_false,
                liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
              have hne_snap : st.cfg.shared.regR ≠ g.r1Snap p := fun h => heqR (by rw [h, hsm.1, hsm.2.1, hsm.2.2])
              have hno_ck := alg1_recWriteMismatch_ck hpre_f hck_t (fun hwrf => by
                by_contra hge; exact hne_snap ((hpre_f hwrf).2.1 (Nat.le_antisymm hprev.1 (Nat.le_of_not_lt hge))).1)
              exact alg1Inv_wrToSetCP2 hinv hsp hcore hhas hrd hsm hres hno_ck.1 hno_ck.2 hwf'
        | wrReadA q =>
            rcases hp2 with ⟨hhas, hrd, hsm, hres, hcp1, hmq, hsnap_q, harr_wt⟩
            have ⟨_, _, hpre_f, hck_t, _, _⟩ := hcore.2.2.2.1 hcp1
            by_cases hfalse : st.cfg.shared.arrA p q (!(st.cfg.localVar p).qtoggle) = false
            · simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, hfalse, ite_true,
                liftAlg1Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
              have hwrf : g.wroteRInCur p = false := by
                by_contra ht; have := harr_wt (Bool.eq_true_of_not_eq_false ht)
                rw [← hsm.2.2, hfalse] at this; cases this
              exact alg1Inv_wrToRetFail hinv hsp hcore (hpre_f hwrf).1 (Or.inr ⟨hcp1, hwrf⟩) hwf'
            · have htrue := Bool.eq_true_of_not_eq_false hfalse
              simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, htrue,
                Bool.true_eq_false, ite_false, liftAlg1Action, Function.update_eq_self] at hev
              injection hev with hev; subst hev
              have hno_ck := alg1_recWriteMismatch_ck hpre_f hck_t (fun hwrf => by
                by_contra hge; have hfa := ((hpre_f hwrf).2.1 (Nat.le_antisymm hprev.1 (Nat.le_of_not_lt hge))).2 rfl
                  q hsnap_q; rw [← hsm.2.2] at hfa; rw [hfa] at htrue; cases htrue)
              exact alg1Inv_wrToSetCP2 hinv hsp hcore hhas hrd hsm hres hno_ck.1 hno_ck.2 hwf'
        | wrSetCP2 =>
            rcases hp2 with ⟨hhas, hrd, hsm, hres, hnoreg, hck_disj⟩
            rcases hck_disj with ⟨k, hk⟩ | ⟨hckn, tw, htw1, htw2⟩
            · simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action,
                Function.update_eq_self] at hev; injection hev with hev; subst hev
              have hrm := hinv.regR_marker p; simp only [Alg1RegRMarkerP, hsp] at hrm
              have hmarker : ∃ mt qv mq qt, (st.cfg.priv p).rd = some (mt, qv, mq, qt) ∧
                  (st.cfg.shared.regR.2.1 = some p → st.cfg.shared.regR.2.2 = mt) := by
                by_cases hwr : g.wroteRInCur p = true
                · rcases hcore.2.1 with h0 | h1 | h2
                  · exact False.elim (by rw [(hcore.2.2.1 h0).2.2] at hwr; cases hwr)
                  · exact hrm (Or.inr ⟨h1, hwr⟩)
                  · exact hrm (Or.inl h2)
                · exact ⟨(st.cfg.localVar p).mtoggle, (g.r1Snap p).1, (g.r1Snap p).2.1, (g.r1Snap p).2.2, hrd,
                    fun h => False.elim (hnoreg (Bool.eq_false_iff.mpr hwr) h)⟩
              have hst_p : Function.update st.cfg.status p
                  (.recovering (.write val) () opId (.body (.wrSetA ⟨0, p.pos⟩))) p =
                  .recovering (.write val) () opId (.body (.wrSetA ⟨0, p.pos⟩)) := Function.update_self _ _ _
              have ⟨hpv_cp, hpv_tog, hpv_rd, hpv_res⟩ := alg1Priv_updCp st.cfg.priv p 2
              refine ⟨g, alg1Inv_privBef p hinv hwf' (Nat.le_succ _) rfl rfl hpv_tog
                (fun _ _ hat => False.elim (by
                  dsimp only [Alg1QAtOrPastWFlip] at hat; erw [hst_p] at hat; exact Nat.not_lt_zero _ hat.1))
                (fun qt ⟨h3a, h3b⟩ => by
                  simp only [hsp] at h3b; dsimp only [Alg1QBeforeFlip]; erw [hst_p]
                  rcases h3b with ⟨_, _, qv, mq, qt', hrd', _⟩
                  exact ⟨hpv_tog.trans h3a, Or.inl hpv_cp, hpv_res.trans hres, qv, mq, qt',
                    hpv_rd.trans hrd', trivial⟩)
                (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _⟩)
                (by dsimp only [Alg1RegRMarkerP]; erw [hst_p]; intro _
                    rcases hmarker with ⟨mt, qv, mq, qt, hrd', hm⟩; exact ⟨mt, qv, mq, qt, hpv_rd.trans hrd', hm⟩)
                ⟨hprev.1, by dsimp only [Alg1ProcInv]; erw [hst_p]; exact ⟨(fun h => by cases h),
                  alg1WriteCoreInv_toCp2 hcore hpv_cp hnoreg ⟨(st.cfg.localVar p).mtoggle, hpv_rd.trans hrd⟩
                    ⟨k, hk⟩ (Or.inl (hpv_res.trans hres)), hhas, hpv_rd.trans hrd, hsm, hpv_res.trans hres, hpv_cp⟩⟩⟩
            · have hwrf : g.wroteRInCur p = false := by
                by_contra ht; have hwt := Bool.eq_true_of_not_eq_false ht; rcases hcore.2.1 with h0 | h1 | h2
                · rw [(hcore.2.2.1 h0).2.2] at hwt; cases hwt
                · rcases (hcore.2.2.2.1 h1).2.2.2.1 hwt with ⟨_, hk⟩; rw [hckn] at hk; cases hk
                · rcases (hcore.2.2.2.2 h2).2.2.1 with ⟨_, hk⟩; rw [hckn] at hk; cases hk
              simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action,
                Function.update_eq_self] at hev; injection hev with hev; subst hev
              have hi := alg1Inv_insertOverwritten hinv true hsp hckn hwrf htw1 htw2
              simp only [↓reduceIte] at hi; exact hi hwf'
        | wrSetA _ =>
            exact alg1Inv_setA_step true hinv hwf' hsp hev hp2.2.2.2.2 hp2.2.2.2.1 hp2.2.1 hp2.2.2.1 hcore
              (fun h => Bool.noConfusion h) (fun _ => hp2.1)
        | wrFlipT =>
            exact alg1Inv_flipT_step true hinv hwf' hsp hev hprev.1 hcore hp2.2.2.1 hp2.2.1 hp2.2.2.2.2
              hp2.2.2.2.1 (fun h => Bool.noConfusion h) (fun _ => hp2.1)
        | wrSetRes => exact alg1Inv_setRes_step true hinv hwf' hsp hev hprev.1 hcore hp2.2.2.1 hp2.2.1 hp2.2.2.2.2
        | wrRetAck =>
            exact alg1Inv_retOk (op := .write val) true hinv hwf' hsp hev hsv.1 (alg1WriteCoreInv_ackItem hcore hp2.1)
        | wrRetFail =>
            have hnb : ∀ qt, ¬ Alg1QBeforeFlip st g p qt := fun qt ⟨_, hm⟩ => by simp [hsp] at hm
            have hnotin : opId ∉ g.lin.map KeyedLinItem.id := by simpa [hp2] using hcore.1
            simp only [execEvent, hsp, applyStepAction, alg1DetectableRW, alg1With, alg1RecStep, liftAlg1Action,
              List.getElem?_eq_getElem hsv.1, id] at hev; injection hev with hev; subst hev
            exact ⟨g, alg1Inv_ret hinv (by simp [hsp, ProcStatus.opId?]) hsv.1 .fail hnotin
              (fun qt hq => (hinv.toggle_regR p qt hq).elim id (fun hb => False.elim (hnb qt hb))) hnb hwf'⟩
        | _ => exact False.elim hp2

private theorem alg1Inv_reachable (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val)
    {st : ExecState (alg1DetectableRW N Val vInit)} (hreach : Reachable (alg1DetectableRW N Val vInit) st) :
    ∃ g : Alg1Ghost N Val, Alg1Inv st g := by
  rcases hreach with ⟨s, hs⟩
  have hgen : ∀ (s' : List (SchedEvent N (RWOp Val) Unit)) (st₀ : ExecState (alg1DetectableRW N Val vInit)),
      (∃ g₀, Alg1Inv st₀ g₀) → runSched (alg1DetectableRW N Val vInit) st₀ s' = some st → ∃ g, Alg1Inv st g := by
    intro s'; induction s' with
    | nil => intro st₀ hg₀ hrun; simp only [runSched, Option.some.injEq] at hrun; subst hrun; exact hg₀
    | cons ev rest ih =>
        intro st₀ ⟨g₀, hg₀⟩ hrun; simp only [runSched] at hrun
        cases hev : execEvent (alg1DetectableRW N Val vInit) st₀ ev with
        | none => rw [hev] at hrun; cases hrun
        | some st₁ =>
            rw [hev] at hrun; refine ih st₁ ?_ hrun
            cases ev with
            | inv p op arg => exact alg1Inv_inv hg₀ hev
            | crash => exact ⟨g₀, alg1Inv_crash hg₀ hev⟩
            | recover p => exact ⟨g₀, alg1Inv_recover hg₀ hev⟩
            | step p => cases hsp : st₀.cfg.status p with
              | idle | crashed _ _ _ => simp [execEvent, hsp] at hev
              | running op arg _ _ =>
                  cases arg; cases op with
                  | read => exact alg1Inv_step_read hg₀ hsp hev
                  | write _ => exact alg1Inv_step_write hg₀ hsp hev
              | recovering op arg _ _ =>
                  cases arg; exact alg1Inv_step_rec hg₀ hsp hev
  exact hgen s (initExecState (alg1DetectableRW N Val vInit)) ⟨_, alg1Inv_init N Val vInit⟩ hs

/-- **Lemma 1 (Ben-Baruch, Hendler, Rusanovsky 2020 — Repaired Algorithm 1 Correctness):**
`alg1DetectableRW N Val vInit` (with the `[BBHR20-E1]` `Option (Fin N)` sentinel and
`[BBHR20-P2-1]` strict left-to-right `wrReadR`-before-`wrReadA` Line 20 evaluation) is durably
linearizable and detectable (`DLinAndDetectable`). -/
theorem alg1_dlin_and_detectable (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) :
    DLinAndDetectable (alg1DetectableRW N Val vInit) := by
  intro st hreach; rcases alg1Inv_reachable N Val vInit hreach with ⟨g, hinv⟩
  refine ⟨g.lin.map KeyedLinItem.id, hinv.lin_nodup,
    fun _ hm => let ⟨_, hmem, hid⟩ := List.mem_map.1 hm; hid ▸ (hinv.lin_items _ hmem).1, ?_, ?_⟩
  · intro i; cases hout : st.hist[i].outcome with
    | none => trivial
    | some out => have hout' : st.hist[i.1].outcome = some out := hout; cases out with
      | fail => dsimp only; exact hinv.hist_fail i.1 i.isLt hout'
      | ok r =>
          rcases hinv.hist_ok i.1 i.isLt r hout' with ⟨item, hmem, hid, hresp⟩
          have hseq := seqEval_keyed_correct (fun j => match st.hist[j]? with | some e => e.op | none => st.hist[i].op)
            g.lin (rwAbsObj Val vInit).init
            (fun x hx => by have ⟨hlt, hop, _⟩ := hinv.lin_items x hx; simp [List.getElem?_eq_getElem hlt, hop])
            (fun j hj => rwSeqStepOK_to_take vInit g.lin hinv.lin_stepOK j hj) item hmem
          rw [hid, hresp] at hseq; dsimp only; convert hseq <;> first | rfl | (rename_i j; cases st.hist[j]? <;> rfl)
  · intro a b ha hb hab h₁ h₂ ⟨et, het, hle⟩
    have ha' : a < g.lin.length := by simpa using ha
    have hb' : b < g.lin.length := by simpa using hb
    have ⟨_, _, hinv_lt, _⟩ := hinv.lin_items g.lin[a] (List.getElem_mem ha')
    have ⟨_, _, _, _, _, hend_fn, _⟩ := hinv.lin_items g.lin[b] (List.getElem_mem hb')
    have hkey_le := keyedSorted_lt_fst_of_idx_lt hinv.lin_sorted ha' hb' hab
    have hlt_et := (hend_fn et (by
      simpa [(List.getElem_map _ : (g.lin.map KeyedLinItem.id)[b] = g.lin[b].id)] using het)).1
    have hle' : et ≤ st.hist[g.lin[a].id].invTime := by
      simpa [(List.getElem_map _ : (g.lin.map KeyedLinItem.id)[a] = g.lin[a].id)] using hle
    omega

end Algorithm1

end PNP.BenBaruchHR20DetectableRWTheorem
