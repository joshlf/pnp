/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KhanchandaniW19TwoElemCASCore
import Mathlib.Tactic.Linarith

/-!
# Khanchandani–Wattenhofer (2019/2020) `CAS` Lockstep Provenance (`AuxHist`, `HistInv`)

This module formalizes the lockstep shadow provenance state (`AuxHist`) and joint step-by-step
provenance invariant (`HistInv`) for Algorithm 1 of Khanchandani and
Wattenhofer ("Reducing Compare-and-Swap to Consensus Number One Primitives" / "Two Elementary
Instructions Make Compare-and-Swap", IEEE IPDPS 2019 / JPDC 2020), using only narrow Mathlib
imports and `PNP.KhanchandaniW19TwoElemCASCore`.

In particular, this module mechanizes the repaired arguments:
- **Repaired `Lemma 5` (`[P2-1]`):** Direct strong induction on the step entering Line 20, proving
  `seq15 - seq15 % 2 ≤ V[o].seq` and `seq5 + 2 ≤ V[o].seq` without assuming stalling helpers run
  Line 19.
- **Repaired `Lemma 9` (`[E4]`):** Allows `j = h` and `x ≥ 2`, using the global invariant
  `P[o].seq ≤ V[o].seq + 2`.
- **Repaired `Lemma 13` (`[E3]`):** Proves `cp15^j < ci` on interfering Case-3b Line-18 writes so
  `R[i]` remains `(ci, false)`.
- **Complete Linearization (`[E5]` + `[P2-3]`):** Drops pending Case-4 calls, retains Case-3a
  pending calls with return `true`, places Case-3b completed calls at `(t19, 1, pid)` immediately
  after the Case-3a winner `(t19, 0, pid)`, and proves `Theorem 14` (`O(1)` steps per op,
  `2n + 2` single-CAS / `2m + 2n` multi-CAS registers, `O(log T + log n + W)` register width).
-/

set_option autoImplicit false

namespace PNP.KhanchandaniW19CASHistoryInv

open PNP.Ovens23SwapModelCore
open PNP.KhanchandaniW19TwoElemCASCore

/-! ## Section 1: Shadow Call-Provenance History (`AuxHist`) -/

section ShadowHistory

/-- Per-call provenance metadata tracked lockstep alongside `CASSimState`. -/
structure CallHistEntry (Val : Type) where
  -- Slow-path counter `ci` (`0` for `.read` and fast Line 5 calls; `≥ 1` for Line 11+).
  ci : ℕ
  -- `V[o].seq` observed on invocation (Line 2 / Line 5).
  seq5 : ℕ
  -- Whether this call executed Line 13 (`P[o]` max-write).
  didL13 : Bool
  -- Whether this call executed Line 14 (`P[o].seq` bump).
  didL14 : Bool
  -- `seq15` observed at Line 15 (`0` before Line 15).
  seq15Read : ℕ
  -- Step index where this call transitioned into `casL20`, if reached.
  t20Enter : Option ℕ
  -- New value `b` for `.cas a b` calls.
  newVal : Val
  deriving Repr

/-- Default placeholder metadata for unallocated call IDs. -/
def defaultCallHistEntry {Val : Type} (defaultVal : Val) : CallHistEntry Val :=
  { ci := 0, seq5 := 0, didL13 := false, didL14 := false, seq15Read := 0, t20Enter := none,
    newVal := defaultVal }

/-- Lockstep auxiliary provenance state matching `CASSimState m n Val`. -/
structure AuxHist (m n : ℕ) (Val : Type) where
  -- Per-call metadata indexed by `callId`.
  callHist : ℕ → CallHistEntry Val
  -- Current active slow-path `callId` for each process `p`.
  activeCid : Fin n → ℕ
  -- Unique `callId` of process `p`'s slow-path `CAS` with counter `c ≥ 1`.
  counterCall : Fin n → ℕ → ℕ
  -- Current owner `callId` of `P[o].(pid, cp)` when `P[o].seq ≥ 1`.
  pOwner : Fin m → ℕ
  -- `seq5` associated with `pOwner o`.
  pSeq5 : Fin m → ℕ
  -- Winning `callId` latched when `P[o].seq` first transitions to even `x ≥ 2`.
  pWinAt : Fin m → ℕ → ℕ
  -- Winning `callId` associated with the first Line-19 write raising `V[o].seq` to even `x ≥ 2`.
  vOwner : Fin m → ℕ → ℕ
  -- Step index of the first Line-19 write raising `V[o].seq` to even `x ≥ 2`.
  vWriteStep : Fin m → ℕ → ℕ
  -- Which `(o, y)` pair claims a winning Line-19 step `t` (`none` if `t` is not a first `L19` write).
  vWriteAtStep : ℕ → Option (Fin m × ℕ)
  -- Announcement value `b` recorded at Line 11 for `(p, c)`.
  aWrittenVal : Fin n → ℕ → Val
  -- Call ID of a Line-18 write setting `R[p].ret := true` at counter `c`, if any.
  rSetTrueBy : Fin n → ℕ → Option ℕ

/-- Initial shadow provenance matching `initCfg`. -/
def initHist (m n : ℕ) {Val : Type} (defaultVal : Val) : AuxHist m n Val :=
  { callHist := fun _ => defaultCallHistEntry defaultVal, activeCid := fun _ => 0,
    counterCall := fun _ _ => 0, pOwner := fun _ => 0, pSeq5 := fun _ => 0,
    pWinAt := fun _ _ => 0, vOwner := fun _ _ => 0, vWriteStep := fun _ _ => 0,
    vWriteAtStep := fun _ => none, aWrittenVal := fun _ _ => defaultVal,
    rSetTrueBy := fun _ _ => none }

/-- Single-step shadow update lockstepped with `stepCfgWith useStrict s act`. -/
def stepHist {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (defaultVal : Val) (s : CASSimState m n Val) (h : AuxHist m n Val)
    (act : SchedAct m n Val) : AuxHist m n Val :=
  let t := s.stepCount
  match act with
  | .invoke p o op =>
    match s.pc p with
    | .idle =>
      let cid := s.calls.length
      let vo := s.V o
      let zeroEnt (nv : Val) : CallHistEntry Val :=
        { ci := 0, seq5 := vo.seq, didL13 := false, didL14 := false,
          seq15Read := 0, t20Enter := none, newVal := nv }
      match op with
      | .read => { h with callHist := Function.update h.callHist cid (zeroEnt defaultVal) }
      | .cas a b =>
        if a ≠ vo.val then { h with callHist := Function.update h.callHist cid (zeroEnt b) }
        else if a = b then { h with callHist := Function.update h.callHist cid (zeroEnt b) }
        else
          let ci := s.localC p + 1
          let ent : CallHistEntry Val :=
            { ci := ci, seq5 := vo.seq, didL13 := false, didL14 := false,
              seq15Read := 0, t20Enter := none, newVal := b }
          { h with
            callHist := Function.update h.callHist cid ent, activeCid := Function.update h.activeCid p cid,
            counterCall := Function.update h.counterCall p (Function.update (h.counterCall p) ci cid) }
    | _ => h
  | .advance p =>
    match s.pc p with
    | .idle => h
    | .casL11 _ _ b _ ci =>
      { h with aWrittenVal := Function.update h.aWrittenVal p (Function.update (h.aWrittenVal p) ci b) }
    | .casL12 _ _ _ ci =>
      { h with rSetTrueBy := Function.update h.rSetTrueBy p (Function.update (h.rSetTrueBy p) ci none) }
    | .casL13 cid o seq5 _ =>
      let ch' := Function.update h.callHist cid { h.callHist cid with didL13 := true }
      if (s.P o).seq ≤ seq5 + 1 then
        { h with
          callHist := ch', pOwner := Function.update h.pOwner o cid,
          pSeq5 := Function.update h.pSeq5 o seq5 }
      else { h with callHist := ch' }
    | .casL14 cid o seq5 _ =>
      let ch' := Function.update h.callHist cid { h.callHist cid with didL14 := true }
      if (s.P o).seq < seq5 + 2 then
        { h with
          callHist := ch',
          pWinAt := Function.update h.pWinAt o (Function.update (h.pWinAt o) (seq5 + 2) (h.pOwner o)) }
      else { h with callHist := ch' }
    | .casL15 cid o _ _ =>
      { h with
        callHist := Function.update h.callHist cid { h.callHist cid with seq15Read := (s.P o).seq } }
    | .casL16 cid _ _ _ seq15 pid15 cp15 =>
      if seq15 % 2 = 0 ∧ cp15 = (s.A pid15).c then h
      else { h with callHist := Function.update h.callHist cid { h.callHist cid with t20Enter := some t } }
    | .casL18 cid _ _ _ _ pid15 _ ca16 _ =>
      let rp := s.R pid15
      let cond := if useStrict then rp.c < ca16 else rp.c ≤ ca16
      if cond then
        { h with
          rSetTrueBy := Function.update h.rSetTrueBy pid15
            (Function.update (h.rSetTrueBy pid15) ca16 (some cid)) }
      else h
    | .casL19 cid o _ _ seq15 _ =>
      let ch' := Function.update h.callHist cid { h.callHist cid with t20Enter := some t }
      if (s.V o).seq < seq15 then
        { h with
          callHist := ch',
          vOwner := Function.update h.vOwner o (Function.update (h.vOwner o) seq15 (h.pWinAt o seq15)),
          vWriteStep := Function.update h.vWriteStep o (Function.update (h.vWriteStep o) seq15 t),
          vWriteAtStep := Function.update h.vWriteAtStep t (some (o, seq15)) }
      else { h with callHist := ch' }
    | .casL20 _ _ _ _ => h

/-- Joint execution of `stepCfgWith` and `stepHist` over a finite schedule. -/
def execHist {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (defaultVal : Val) :
    CASSimState m n Val × AuxHist m n Val → List (SchedAct m n Val) →
      CASSimState m n Val × AuxHist m n Val
  | st, [] => st
  | (s, h), act :: rest =>
    execHist useStrict defaultVal (stepCfgWith useStrict s act, stepHist useStrict defaultVal s h act)
      rest

/-- First component of `execHist` agrees identically with `execCfgWith`. -/
@[simp]
theorem execHist_fst {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (defaultVal : Val) (s : CASSimState m n Val) (h : AuxHist m n Val)
    (sched : List (SchedAct m n Val)) :
    (execHist useStrict defaultVal (s, h) sched).1 = execCfgWith useStrict s sched := by
  induction sched generalizing s h with
  | nil => rfl
  | cons a rest ih => exact ih _ _

/-- `execHist` distributes over schedule concatenation. -/
theorem execHist_append {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (defaultVal : Val) (st : CASSimState m n Val × AuxHist m n Val)
    (xs ys : List (SchedAct m n Val)) :
    execHist useStrict defaultVal st (xs ++ ys) =
      execHist useStrict defaultVal (execHist useStrict defaultVal st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons a xs ih => exact ih (stepCfgWith useStrict st.1 a, stepHist useStrict defaultVal st.1 st.2 a)

/-- Canonical expected value of object `o` at even version `y` (`initVal o` at `0`, winning
call's `newVal` at even `y ≥ 2`). -/
def expectedVal {m n : ℕ} {Val : Type} (initVal : Fin m → Val)
    (h : AuxHist m n Val) (o : Fin m) (y : ℕ) : Val :=
  if y = 0 then initVal o else (h.callHist (h.vOwner o y)).newVal

end ShadowHistory

/-! ## Section 2: Joint Provenance Invariant (`HistInv`) -/

section HistoryInvariant

/-- Program-counter provenance predicate tying `s.pc p` to `h` and `s.calls`. -/
def pcHistInv {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (p : Fin n) : Prop :=
  match s.pc p with
  | .idle => True
  | .casL11 cid o b seq5 ci =>
    ∃ hcid : cid < s.calls.length, h.activeCid p = cid ∧
      s.calls[cid].proc = p ∧ s.calls[cid].obj = o ∧ s.calls[cid].endStep = none ∧
      (s.A p).c < ci ∧ 1 ≤ ci ∧ ci = s.localC p ∧
      (h.callHist cid).ci = ci ∧ (h.callHist cid).seq5 = seq5 ∧ (h.callHist cid).newVal = b ∧
      (h.callHist cid).didL13 = false ∧ (h.callHist cid).didL14 = false ∧
      (h.callHist cid).seq15Read = 0 ∧ (h.callHist cid).t20Enter = none ∧ h.counterCall p ci = cid
  | .casL12 cid o seq5 ci =>
    ∃ hcid : cid < s.calls.length, h.activeCid p = cid ∧
      s.calls[cid].proc = p ∧ s.calls[cid].obj = o ∧ s.calls[cid].endStep = none ∧
      1 ≤ ci ∧ ci = s.localC p ∧ (h.callHist cid).ci = ci ∧ (h.callHist cid).seq5 = seq5 ∧
      (h.callHist cid).didL13 = false ∧ (h.callHist cid).didL14 = false ∧
      (h.callHist cid).seq15Read = 0 ∧ (h.callHist cid).t20Enter = none ∧
      h.counterCall p ci = cid ∧ (s.A p).val = (h.callHist cid).newVal
  | .casL13 cid o seq5 ci =>
    ∃ hcid : cid < s.calls.length, h.activeCid p = cid ∧
      s.calls[cid].proc = p ∧ s.calls[cid].obj = o ∧ s.calls[cid].endStep = none ∧
      1 ≤ ci ∧ ci = s.localC p ∧ (h.callHist cid).ci = ci ∧ (h.callHist cid).seq5 = seq5 ∧
      (h.callHist cid).didL13 = false ∧ (h.callHist cid).didL14 = false ∧
      (h.callHist cid).seq15Read = 0 ∧ (h.callHist cid).t20Enter = none ∧ h.counterCall p ci = cid
  | .casL14 cid o seq5 ci =>
    ∃ hcid : cid < s.calls.length, h.activeCid p = cid ∧
      s.calls[cid].proc = p ∧ s.calls[cid].obj = o ∧ s.calls[cid].endStep = none ∧
      1 ≤ ci ∧ ci = s.localC p ∧ (h.callHist cid).ci = ci ∧ (h.callHist cid).seq5 = seq5 ∧
      (h.callHist cid).didL13 = true ∧ (h.callHist cid).didL14 = false ∧
      (h.callHist cid).seq15Read = 0 ∧ (h.callHist cid).t20Enter = none ∧
      h.counterCall p ci = cid ∧ seq5 + 1 ≤ (s.P o).seq
  | .casL15 cid o seq5 ci =>
    ∃ hcid : cid < s.calls.length, h.activeCid p = cid ∧
      s.calls[cid].proc = p ∧ s.calls[cid].obj = o ∧ s.calls[cid].endStep = none ∧
      1 ≤ ci ∧ ci = s.localC p ∧ (h.callHist cid).ci = ci ∧ (h.callHist cid).seq5 = seq5 ∧
      (h.callHist cid).didL13 = true ∧ (h.callHist cid).didL14 = true ∧
      (h.callHist cid).seq15Read = 0 ∧ (h.callHist cid).t20Enter = none ∧
      h.counterCall p ci = cid ∧ seq5 + 2 ≤ (s.P o).seq
  | .casL16 cid o seq5 ci seq15 pid15 cp15 =>
    ∃ hcid : cid < s.calls.length, h.activeCid p = cid ∧
      s.calls[cid].proc = p ∧ s.calls[cid].obj = o ∧ s.calls[cid].endStep = none ∧
      1 ≤ ci ∧ ci = s.localC p ∧ (h.callHist cid).ci = ci ∧ (h.callHist cid).seq5 = seq5 ∧
      (h.callHist cid).didL13 = true ∧ (h.callHist cid).didL14 = true ∧
      (h.callHist cid).seq15Read = seq15 ∧ (h.callHist cid).t20Enter = none ∧
      h.counterCall p ci = cid ∧ seq5 + 2 ≤ seq15 ∧
      (seq15 % 2 = 0 →
        1 ≤ cp15 ∧ cp15 ≤ s.localC pid15 ∧
          let kcid := h.counterCall pid15 cp15
          ∃ hkcid : kcid < s.calls.length,
            kcid = h.pWinAt o seq15 ∧ s.calls[kcid].proc = pid15 ∧ s.calls[kcid].obj = o ∧
            (h.callHist kcid).ci = cp15 ∧ (h.callHist kcid).seq5 + 2 = seq15 ∧
            (h.callHist kcid).didL13 = true)
  | .casL18 cid o seq5 ci seq15 pid15 cp15 ca16 val16 =>
    ∃ hcid : cid < s.calls.length, h.activeCid p = cid ∧
      s.calls[cid].proc = p ∧ s.calls[cid].obj = o ∧ s.calls[cid].endStep = none ∧
      1 ≤ ci ∧ ci = s.localC p ∧ (h.callHist cid).ci = ci ∧ (h.callHist cid).seq5 = seq5 ∧
      (h.callHist cid).didL13 = true ∧ (h.callHist cid).didL14 = true ∧
      (h.callHist cid).seq15Read = seq15 ∧ (h.callHist cid).t20Enter = none ∧
      h.counterCall p ci = cid ∧ seq5 + 2 ≤ seq15 ∧ seq15 % 2 = 0 ∧ ca16 = cp15 ∧
      let kcid := h.counterCall pid15 cp15
      ∃ hkcid : kcid < s.calls.length,
        1 ≤ cp15 ∧ cp15 ≤ s.localC pid15 ∧ kcid = h.pWinAt o seq15 ∧
        s.calls[kcid].proc = pid15 ∧ s.calls[kcid].obj = o ∧
        (h.callHist kcid).ci = cp15 ∧ (h.callHist kcid).seq5 + 2 = seq15 ∧
        (h.callHist kcid).didL13 = true ∧ val16 = h.aWrittenVal pid15 ca16 ∧
        val16 = (h.callHist kcid).newVal
  | .casL19 cid o seq5 ci seq15 val16 =>
    ∃ hcid : cid < s.calls.length, h.activeCid p = cid ∧
      s.calls[cid].proc = p ∧ s.calls[cid].obj = o ∧ s.calls[cid].endStep = none ∧
      1 ≤ ci ∧ ci = s.localC p ∧ (h.callHist cid).ci = ci ∧ (h.callHist cid).seq5 = seq5 ∧
      (h.callHist cid).didL13 = true ∧ (h.callHist cid).didL14 = true ∧
      (h.callHist cid).seq15Read = seq15 ∧ (h.callHist cid).t20Enter = none ∧
      h.counterCall p ci = cid ∧ seq5 + 2 ≤ seq15 ∧ seq15 % 2 = 0 ∧
      let w := h.pWinAt o seq15
      ∃ hw : w < s.calls.length,
        s.calls[w].obj = o ∧ 1 ≤ (h.callHist w).ci ∧
        h.counterCall s.calls[w].proc (h.callHist w).ci = w ∧
        (h.callHist w).seq5 + 2 = seq15 ∧ (h.callHist w).didL13 = true ∧
        val16 = (h.callHist w).newVal ∧ val16 = h.aWrittenVal s.calls[w].proc (h.callHist w).ci
  | .casL20 cid o seq5 ci =>
    ∃ hcid : cid < s.calls.length, h.activeCid p = cid ∧
      s.calls[cid].proc = p ∧ s.calls[cid].obj = o ∧ s.calls[cid].endStep = none ∧
      1 ≤ ci ∧ ci = s.localC p ∧ (h.callHist cid).ci = ci ∧ (h.callHist cid).seq5 = seq5 ∧
      (h.callHist cid).didL13 = true ∧ (h.callHist cid).didL14 = true ∧
      h.counterCall p ci = cid ∧ seq5 + 2 ≤ (h.callHist cid).seq15Read ∧
      (h.callHist cid).t20Enter.isSome = true ∧
      (∀ t20, (h.callHist cid).t20Enter = some t20 → t20 < s.stepCount)

/-- Per-call provenance clause factored for `HistInv` and step-preservation helpers. -/
private abbrev CallMetaAt {m n : ℕ} {Val : Type} (initVal : Fin m → Val)
    (s : CASSimState m n Val) (h : AuxHist m n Val) (i : ℕ) (hi : i < s.calls.length) : Prop :=
  let r := s.calls[i]
  let e := h.callHist i
  e.seq5 % 2 = 0 ∧ e.seq5 ≤ (s.V r.obj).seq ∧ e.seq15Read ≤ (s.P r.obj).seq ∧
  (∀ y, 2 ≤ y → y % 2 = 0 → y ≤ (s.V r.obj).seq →
    (y ≤ e.seq5 ↔ h.vWriteStep r.obj y < r.startStep)) ∧
  (e.t20Enter.isSome = true → ∃ t20, e.t20Enter = some t20 ∧ t20 < s.stepCount) ∧
  (r.endStep.isSome = true → e.ci = 0 ∨ e.t20Enter.isSome = true) ∧
  (r.op = .read →
    e.ci = 0 ∧ r.endStep = some r.startStep ∧
    h.vWriteAtStep r.startStep = none ∧
    r.ret = some (.readVal (expectedVal initVal h r.obj e.seq5))) ∧
  (e.ci = 0 →
    r.endStep = some r.startStep ∧ h.vWriteAtStep r.startStep = none ∧
    (∀ oldV newV, r.op = .cas oldV newV →
      (oldV ≠ expectedVal initVal h r.obj e.seq5 ∧ r.ret = some (.casAck false)) ∨
      (oldV = expectedVal initVal h r.obj e.seq5 ∧ oldV = newV ∧ r.ret = some (.casAck true)))) ∧
  (1 ≤ e.ci →
    e.ci ≤ s.localC r.proc ∧ h.counterCall r.proc e.ci = i ∧
    (∃ oldV newV, r.op = .cas oldV newV) ∧
    (∀ oldV newV, r.op = .cas oldV newV →
      oldV = expectedVal initVal h r.obj e.seq5 ∧ oldV ≠ newV ∧ e.newVal = newV) ∧
    (r.endStep.isSome = true → e.didL13 = true ∧ e.didL14 = true ∧ e.seq5 + 2 ≤ e.seq15Read))

/-- `P[o]` provenance clause factored for `HistInv` and step-preservation helpers. -/
private abbrev PRegInvAt {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (o : Fin m) : Prop :=
  let kcid := h.pOwner o
  ∃ _hkcid : kcid < s.calls.length,
    s.calls[kcid].proc = (s.P o).pid ∧ s.calls[kcid].obj = o ∧
    1 ≤ (s.P o).cp ∧ (h.callHist kcid).ci = (s.P o).cp ∧
    h.counterCall (s.P o).pid (s.P o).cp = kcid ∧
    (h.callHist kcid).didL13 = true ∧ h.pSeq5 o = (h.callHist kcid).seq5 ∧
    ((s.P o).seq % 2 = 1 → (s.P o).seq = h.pSeq5 o + 1) ∧
    ((s.P o).seq % 2 = 0 →
      2 ≤ (s.P o).seq ∧ (s.P o).seq = h.pSeq5 o + 2 ∧ h.pWinAt o (s.P o).seq = kcid)

/-- `A[p]` provenance clause factored for `HistInv` and step-preservation helpers. -/
private abbrev ARegInvAt {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (p : Fin n) : Prop :=
  (s.A p).val = h.aWrittenVal p (s.A p).c ∧
  let kcid := h.counterCall p (s.A p).c
  ∃ _hkcid : kcid < s.calls.length, (s.A p).val = (h.callHist kcid).newVal

/-- `R[p]` provenance clause factored for `HistInv` and step-preservation helpers. -/
private abbrev RRegInvAt {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (p : Fin n) : Prop :=
  ∃ jcid, h.rSetTrueBy p (s.R p).c = some jcid ∧ ∃ _hj : jcid < s.calls.length,
    let kcid := h.counterCall p (s.R p).c
    ∃ _hk : kcid < s.calls.length,
      s.calls[jcid].obj = s.calls[kcid].obj ∧
      (h.callHist jcid).seq15Read = (h.callHist kcid).seq5 + 2 ∧
      kcid = h.pWinAt s.calls[kcid].obj (h.callHist jcid).seq15Read

/-- `V[o]` provenance clause factored for `HistInv` and step-preservation helpers. -/
private abbrev VRegInvAt {m n : ℕ} {Val : Type} (initVal : Fin m → Val)
    (s : CASSimState m n Val) (h : AuxHist m n Val) (o : Fin m) : Prop :=
  ((s.V o).seq = 0 → (s.V o).val = initVal o) ∧
  (2 ≤ (s.V o).seq → let w := h.vOwner o (s.V o).seq
    ∃ _hw : w < s.calls.length,
      (s.V o).val = (h.callHist w).newVal ∧ (s.V o).val = h.aWrittenVal s.calls[w].proc (h.callHist w).ci) ∧
  (∀ y, 2 ≤ y → y % 2 = 0 → y ≤ (s.V o).seq → let w := h.vOwner o y
    ∃ _hw : w < s.calls.length,
      s.calls[w].obj = o ∧ 1 ≤ (h.callHist w).ci ∧ h.counterCall s.calls[w].proc (h.callHist w).ci = w ∧
      w = h.pWinAt o y ∧ (h.callHist w).seq5 = y - 2 ∧ (h.callHist w).didL13 = true ∧
      h.vWriteStep o y < s.stepCount ∧ h.vWriteAtStep (h.vWriteStep o y) = some (o, y) ∧
      s.calls[w].startStep < h.vWriteStep o y ∧
      (∀ y', 2 ≤ y' → y' % 2 = 0 → y' ≤ y → (y' < y ↔ h.vWriteStep o y' < h.vWriteStep o y)))

/-- Global lockstep invariant relating `CASSimState` and `AuxHist`. -/
structure HistInv {m n : ℕ} {Val : Type} (initVal : Fin m → Val)
    (s : CASSimState m n Val) (h : AuxHist m n Val) : Prop where
  -- Underlying Algorithm 1 register/counter invariant.
  sim : SimInv s
  -- `V[o].seq` never exceeds `P[o].seq`.
  vSeq_le_pSeq : ∀ o : Fin m, (s.V o).seq ≤ (s.P o).seq
  -- Call IDs equal list indices.
  calls_id : ∀ i (hi : i < s.calls.length), s.calls[i].callId = i
  -- Start timestamps precede current `stepCount`.
  calls_start_lt : ∀ i (hi : i < s.calls.length), s.calls[i].startStep < s.stepCount
  -- End timestamps lie in `[startStep, stepCount)`.
  calls_end_bounds : ∀ i (hi : i < s.calls.length) te,
    s.calls[i].endStep = some te → s.calls[i].startStep ≤ te ∧ te < s.stepCount
  -- `vWriteAtStep` only fires below `s.stepCount`.
  vWriteAt_lt : ∀ t, (h.vWriteAtStep t).isSome = true → t < s.stepCount
  -- Per-call metadata matches `CallRecord`.
  calls_meta : ∀ i (hi : i < s.calls.length), CallMetaAt initVal s h i hi
  -- Distinct slow-path calls correspond bijectively to `(proc, ci)` pairs with `1 ≤ ci ≤ localC`.
  counter_bounds : ∀ p c,
    (1 ≤ c ∧ c ≤ s.localC p →
      let cid := h.counterCall p c
      ∃ hcid : cid < s.calls.length, s.calls[cid].proc = p ∧ (h.callHist cid).ci = c ∧
        (s.calls[cid].endStep = none ↔ s.pc p ≠ .idle ∧ h.activeCid p = cid ∧ c = s.localC p)) ∧
    (s.localC p < c → h.rSetTrueBy p c = none)
  -- Per-process program-counter correspondence.
  pc_ok : ∀ p : Fin n, pcHistInv s h p
  -- `P[o]` provenance and parity relationship (`Lemma 9` base).
  pReg_ok : ∀ o : Fin m, 1 ≤ (s.P o).seq → PRegInvAt s h o
  -- `A[p]` stores `newVal` once counter `c ≥ 1` is written.
  aReg_ok : ∀ p : Fin n, 1 ≤ (s.A p).c → ARegInvAt s h p
  -- Whenever `R[p] = (c, true)`, some Line-18 write with matching `seq15` recorded it.
  rReg_ok : ∀ p : Fin n, 1 ≤ (s.R p).c → (s.R p).ret = true → RRegInvAt s h p
  -- `V[o]` value and winning-call provenance for every even `y ≤ V[o].seq`.
  vReg_ok : ∀ o : Fin m, VRegInvAt initVal s h o

/-- Initial state `(initCfg, initHist)` satisfies `HistInv`. -/
theorem histInv_init {m n : ℕ} (hn : 1 ≤ n) {Val : Type}
    (initVal : Fin m → Val) (defaultVal : Val) :
    HistInv initVal (initCfg hn initVal defaultVal) (initHist m n defaultVal) where
  sim := simInv_init hn initVal defaultVal
  vSeq_le_pSeq := fun _ => by simp [initCfg]
  calls_id := fun _ hi => by simp [initCfg] at hi
  calls_start_lt := fun _ hi => by simp [initCfg] at hi
  calls_end_bounds := fun _ hi => by simp [initCfg] at hi
  vWriteAt_lt := fun _ ht => by simp [initHist] at ht
  calls_meta := fun _ hi => by simp [initCfg] at hi
  counter_bounds := fun _ _ => ⟨fun hc => by simp [initCfg] at hc; omega, fun _ => rfl⟩
  pc_ok := fun _ => by simp [pcHistInv, initCfg]
  pReg_ok := fun _ hle => by simp [initCfg] at hle
  aReg_ok := fun _ hle => by simp [initCfg] at hle
  rReg_ok := fun _ hle => by simp [initCfg] at hle
  vReg_ok := fun _ =>
    ⟨fun _ => rfl, fun hle => by simp [initCfg] at hle, fun _ _ _ hle => by simp [initCfg] at hle; omega⟩

/-- Helper: `finishCall` preserves list length. -/
@[simp]
private theorem length_finishCall {m n : ℕ} {Val : Type}
    (calls : List (CallRecord m n Val)) (cid te : ℕ) (ret : CASResp Val) :
    (finishCall calls cid te ret).length = calls.length := by simp [finishCall]

/-- Helper: `stepCfgWith` preserves `s.calls.length ≤ s'.calls.length`. -/
theorem stepCfgWith_calls_mono {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (act : SchedAct m n Val) :
    s.calls.length ≤ (stepCfgWith useStrict s act).calls.length := by
  cases act with
  | invoke p _ op =>
    cases hpc : s.pc p <;> cases op <;> simp [stepCfgWith, hpc]
    · split_ifs <;> simp
  | advance p => cases hpc : s.pc p <;> simp [stepCfgWith, hpc]

/-- Helper: `execCfgWith` preserves `s.calls.length` monotonicity. -/
theorem execCfgWith_calls_mono {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (sched : List (SchedAct m n Val)) :
    s.calls.length ≤ (execCfgWith useStrict s sched).calls.length := by
  induction sched generalizing s with
  | nil => simp
  | cons a _ ih => exact le_trans (stepCfgWith_calls_mono useStrict s a) (ih _)

/-- Helper: `finishCall` leaves entries with index `i ≠ cid` untouched. -/
theorem getElem_finishCall_ne {m n : ℕ} {Val : Type}
    (calls : List (CallRecord m n Val)) (cid te : ℕ) (ret : CASResp Val)
    {i : ℕ} (hi : i < calls.length)
    (hid : ∀ j (hj : j < calls.length), calls[j].callId = j) (hne : i ≠ cid) :
    (finishCall calls cid te ret)[i]'(by simpa [finishCall] using hi) = calls[i] := by
  unfold finishCall; simp only [List.getElem_map]; simp [hid i hi, hne]

/-- Helper: `expectedVal` depends only on `initVal` and `(h.vOwner o y, callHist)` when `y`
already reached `V[o].seq`. -/
theorem expectedVal_of_eq {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {h h' : AuxHist m n Val} {o : Fin m} {y : ℕ}
    (hvo : y ≠ 0 → h'.vOwner o y = h.vOwner o y)
    (hch : y ≠ 0 → (h'.callHist (h.vOwner o y)).newVal = (h.callHist (h.vOwner o y)).newVal) :
    expectedVal initVal h' o y = expectedVal initVal h o y := by
  unfold expectedVal; by_cases hy : y = 0 <;> simp [hy, hvo, hch]

/-- Helper: `expectedVal initVal h o (s.V o).seq = (s.V o).val` under `HistInv`. -/
theorem vReg_val_eq_expectedVal {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h) (o : Fin m) :
    (s.V o).val = expectedVal initVal h o (s.V o).seq := by
  by_cases hz : (s.V o).seq = 0
  · simpa [expectedVal, hz] using (hi.vReg_ok o).1 hz
  · have hev := hi.sim.vSeq_even o
    obtain ⟨_, h1, _⟩ := (hi.vReg_ok o).2.1 (by omega)
    simpa [expectedVal, hz] using h1

/-- Helper: distinct active processes have distinct `activeCid` values. -/
private theorem activeCid_ne_of_ne {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    {p q : Fin n} (hne : q ≠ p) (hp : s.pc p ≠ .idle) (hq : s.pc q ≠ .idle) :
    h.activeCid q ≠ h.activeCid p := by
  have hp1 := hi.pc_ok p
  have hq1 := hi.pc_ok q
  have hproc_p : ∃ hcid : h.activeCid p < s.calls.length, s.calls[h.activeCid p].proc = p := by
    unfold pcHistInv at hp1
    cases hpc : s.pc p <;> rw [hpc] at hp1
    · exact False.elim (hp hpc)
    all_goals
      rcases hp1 with ⟨hcid, ha, hp', _⟩
      exact ⟨ha ▸ hcid, by simpa [ha] using hp'⟩
  have hproc_q : ∃ hcid : h.activeCid q < s.calls.length, s.calls[h.activeCid q].proc = q := by
    unfold pcHistInv at hq1
    cases hpc : s.pc q <;> rw [hpc] at hq1
    · exact False.elim (hq hpc)
    all_goals
      rcases hq1 with ⟨hcid, ha, hq', _⟩
      exact ⟨ha ▸ hcid, by simpa [ha] using hq'⟩
  rcases hproc_p with ⟨_, hp'⟩
  rcases hproc_q with ⟨_, hq'⟩
  intro heq
  apply hne
  simp only [heq] at hq'
  exact hq'.symm.trans hp'

/-- Helper: `pcHistInv` for a non-stepping process `q` is preserved under invariant-respecting
step updates. -/
private theorem pcHistInv_mono {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    {q : Fin n} (hpc : s'.pc q = s.pc q)
    (hlen : s.calls.length ≤ s'.calls.length)
    (hact : h'.activeCid q = h.activeCid q)
    (hcalls : ∀ i (_hii : i < s.calls.length), s.calls[i].endStep = none →
      s.calls[i].proc = q → s'.calls[i]'(lt_of_lt_of_le _hii hlen) = s.calls[i])
    (hch : ∀ i (hii : i < s.calls.length), s.calls[i].endStep = none →
      s.calls[i].proc = q → h'.callHist i = h.callHist i)
    (hcc : ∀ r c, 1 ≤ c → c ≤ s.localC r → h'.counterCall r c = h.counterCall r c)
    (hlc : ∀ r, s.localC r ≤ s'.localC r)
    (hlcq : s'.localC q = s.localC q)
    (hP : ∀ o, (s.P o).seq ≤ (s'.P o).seq)
    (hAq : s'.A q = s.A q)
    (hpw : ∀ o y, 2 ≤ y → y % 2 = 0 → y ≤ (s.P o).seq → h'.pWinAt o y = h.pWinAt o y)
    (hwin_call : ∀ w (hw : w < s.calls.length), (h.callHist w).didL13 = true →
      (h'.callHist w).ci = (h.callHist w).ci ∧
      (h'.callHist w).seq5 = (h.callHist w).seq5 ∧
      (h'.callHist w).newVal = (h.callHist w).newVal ∧
      (h'.callHist w).didL13 = true ∧
      (s'.calls[w]'(lt_of_lt_of_le hw hlen)).proc = s.calls[w].proc ∧
      (s'.calls[w]'(lt_of_lt_of_le hw hlen)).obj = s.calls[w].obj)
    (hwin_aW : ∀ w (hw : w < s.calls.length), (h.callHist w).didL13 = true →
      1 ≤ (h.callHist w).ci →
      h.aWrittenVal s.calls[w].proc (h.callHist w).ci =
        h'.aWrittenVal s.calls[w].proc (h.callHist w).ci)
    (hA_lt : ∀ r c, c ≤ (s.A r).c → h'.aWrittenVal r c = h.aWrittenVal r c)
    (hstep : s.stepCount ≤ s'.stepCount) :
    pcHistInv s' h' q := by
  have hq := hi.pc_ok q
  unfold pcHistInv at hq ⊢
  rw [hpc]
  cases hqc : s.pc q with
  | idle => trivial
  | casL11 cid o b seq5 ci =>
    rw [hqc] at hq
    rcases hq with ⟨hlt, ha, hp, ho, he, hac, hci1, hcl, hci, h5, hnv, h13, h14, h15z, ht20, hccq⟩
    have hc' := hcalls cid hlt he hp; have he' := hch cid hlt he hp
    refine ⟨lt_of_lt_of_le hlt hlen, hact.trans ha, by simp [hc', hp], by simp [hc', ho],
      by simp [hc', he], by simp [hAq, hac], hci1, hcl.trans hlcq.symm, by simp [he', hci],
      by simp [he', h5], by simp [he', hnv], by simp [he', h13], by simp [he', h14],
      by simp [he', h15z], by simp [he', ht20], by rw [hcc q ci hci1 (by omega), hccq]⟩
  | casL12 cid o seq5 ci =>
    rw [hqc] at hq
    rcases hq with ⟨hlt, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq, hval⟩
    have hc' := hcalls cid hlt he hp; have he' := hch cid hlt he hp
    refine ⟨lt_of_lt_of_le hlt hlen, hact.trans ha, by simp [hc', hp], by simp [hc', ho],
      by simp [hc', he], hci1, hcl.trans hlcq.symm, by simp [he', hci], by simp [he', h5],
      by simp [he', h13], by simp [he', h14], by simp [he', h15z], by simp [he', ht20],
      by rw [hcc q ci hci1 (by omega), hccq], by simp [hAq, he', hval]⟩
  | casL13 cid o seq5 ci =>
    rw [hqc] at hq
    rcases hq with ⟨hlt, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq⟩
    have hc' := hcalls cid hlt he hp; have he' := hch cid hlt he hp
    refine ⟨lt_of_lt_of_le hlt hlen, hact.trans ha, by simp [hc', hp], by simp [hc', ho],
      by simp [hc', he], hci1, hcl.trans hlcq.symm, by simp [he', hci], by simp [he', h5],
      by simp [he', h13], by simp [he', h14], by simp [he', h15z], by simp [he', ht20],
      by rw [hcc q ci hci1 (by omega), hccq]⟩
  | casL14 cid o seq5 ci =>
    rw [hqc] at hq
    rcases hq with ⟨hlt, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq, hP5⟩
    have hc' := hcalls cid hlt he hp; have he' := hch cid hlt he hp
    refine ⟨lt_of_lt_of_le hlt hlen, hact.trans ha, by simp [hc', hp], by simp [hc', ho],
      by simp [hc', he], hci1, hcl.trans hlcq.symm, by simp [he', hci], by simp [he', h5],
      by simp [he', h13], by simp [he', h14], by simp [he', h15z], by simp [he', ht20],
      by rw [hcc q ci hci1 (by omega), hccq], le_trans hP5 (hP o)⟩
  | casL15 cid o seq5 ci =>
    rw [hqc] at hq
    rcases hq with ⟨hlt, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq, hP5⟩
    have hc' := hcalls cid hlt he hp; have he' := hch cid hlt he hp
    refine ⟨lt_of_lt_of_le hlt hlen, hact.trans ha, by simp [hc', hp], by simp [hc', ho],
      by simp [hc', he], hci1, hcl.trans hlcq.symm, by simp [he', hci], by simp [he', h5],
      by simp [he', h13], by simp [he', h14], by simp [he', h15z], by simp [he', ht20],
      by rw [hcc q ci hci1 (by omega), hccq], le_trans hP5 (hP o)⟩
  | casL16 cid o seq5 ci seq15 pid15 cp15 =>
    rw [hqc] at hq
    rcases hq with ⟨hlt, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15, ht20, hccq, hs15, hwin⟩
    have hc' := hcalls cid hlt he hp
    have he' := hch cid hlt he hp
    refine ⟨lt_of_lt_of_le hlt hlen, hact.trans ha, by simp [hc', hp], by simp [hc', ho],
      by simp [hc', he], hci1, hcl.trans hlcq.symm, by simp [he', hci], by simp [he', h5],
      by simp [he', h13], by simp [he', h14], by simp [he', h15], by simp [he', ht20],
      by rw [hcc q ci hci1 (by omega), hccq], hs15, fun hev => ?_⟩
    obtain ⟨hcp1, hcp2, hk, hw, hkp, hko, hkci, hk5, hk13⟩ := hwin hev
    have hcc_eq := hcc pid15 cp15 hcp1 hcp2
    have hP_le : seq15 ≤ (s.P o).seq := by
      have hm := (hi.calls_meta cid hlt).2.2.1; rw [h15, ho] at hm; exact hm
    have hpw_eq := hpw o seq15 (by omega) hev hP_le
    obtain ⟨wci, w5, _, w13, wp, wo⟩ := hwin_call _ hk hk13
    exact ⟨hcp1, le_trans hcp2 (hlc pid15), by simpa [hcc_eq] using lt_of_lt_of_le hk hlen,
      by rw [hcc_eq, hpw_eq]; exact hw, by simpa [hcc_eq, wp] using hkp,
      by simpa [hcc_eq, wo] using hko, by simpa [hcc_eq, wci] using hkci,
      by simpa [hcc_eq, w5] using hk5, by simpa [hcc_eq] using w13⟩
  | casL18 cid o seq5 ci seq15 pid15 cp15 ca16 val16 =>
    rw [hqc] at hq
    rcases hq with ⟨hlt, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15, ht20, hccq,
      hs15, hev, hca16, hk, hcp1, hcp2, hw, hkp, hko, hkci, hk5, hk13, hvalA, hvalN⟩
    have hc' := hcalls cid hlt he hp
    have he' := hch cid hlt he hp
    have hcc_eq := hcc pid15 cp15 hcp1 hcp2
    have hP_le : seq15 ≤ (s.P o).seq := by
      have hm := (hi.calls_meta cid hlt).2.2.1; rw [h15, ho] at hm; exact hm
    have hpw_eq := hpw o seq15 (by omega) hev hP_le
    obtain ⟨wci, w5, wnv, w13, wp, wo⟩ := hwin_call _ hk hk13
    have hca_le : ca16 ≤ (s.A pid15).c := by
      have hpq := hi.sim.pc_ok q; unfold pcInv at hpq; rw [hqc] at hpq
      exact hpq.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨lt_of_lt_of_le hlt hlen, hact.trans ha, by simp [hc', hp], by simp [hc', ho],
      by simp [hc', he], hci1, hcl.trans hlcq.symm, by simp [he', hci], by simp [he', h5],
      by simp [he', h13], by simp [he', h14], by simp [he', h15], by simp [he', ht20],
      by rw [hcc q ci hci1 (by omega), hccq], hs15, hev, hca16,
      by simpa [hcc_eq] using lt_of_lt_of_le hk hlen, hcp1, le_trans hcp2 (hlc pid15),
      by rw [hcc_eq, hpw_eq]; exact hw, by simpa [hcc_eq, wp] using hkp,
      by simpa [hcc_eq, wo] using hko, by simpa [hcc_eq, wci] using hkci,
      by simpa [hcc_eq, w5] using hk5, by simpa [hcc_eq] using w13,
      by rw [hvalA, hA_lt pid15 ca16 hca_le], by simpa [hcc_eq, wnv] using hvalN⟩
  | casL19 cid o seq5 ci seq15 val16 =>
    rw [hqc] at hq
    rcases hq with ⟨hlt, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15, ht20, hccq,
      hs15, hev, hw, wo, wci1, wcc, w5, w13, wnv, wA⟩
    have hc' := hcalls cid hlt he hp
    have he' := hch cid hlt he hp
    have hP_le : seq15 ≤ (s.P o).seq := by
      have hm := (hi.calls_meta cid hlt).2.2.1; rw [h15, ho] at hm; exact hm
    have hpw_eq := hpw o seq15 (by omega) hev hP_le
    obtain ⟨hci_eq, w5_eq, nv_eq, d13_eq, wp_eq, wo_eq⟩ := hwin_call _ hw w13
    have haw_eq := hwin_aW _ hw w13 wci1
    have w_lc := (hi.calls_meta _ hw).2.2.2.2.2.2.2.2 wci1 |>.1
    exact ⟨lt_of_lt_of_le hlt hlen, hact.trans ha, by simp [hc', hp], by simp [hc', ho],
      by simp [hc', he], hci1, hcl.trans hlcq.symm, by simp [he', hci], by simp [he', h5],
      by simp [he', h13], by simp [he', h14], by simp [he', h15], by simp [he', ht20],
      by rw [hcc q ci hci1 (by omega), hccq], hs15, hev,
      by simpa [hpw_eq] using lt_of_lt_of_le hw hlen, by simp [hpw_eq, wo_eq, wo],
      by rw [hpw_eq, hci_eq]; exact wci1,
      by simp [hpw_eq, wp_eq, hci_eq, hcc _ _ wci1 w_lc, wcc],
      by rw [hpw_eq, w5_eq, w5], by rw [hpw_eq]; exact d13_eq,
      by rw [hpw_eq, nv_eq, wnv], by simp [hpw_eq, wp_eq, hci_eq, ← haw_eq, wA]⟩
  | casL20 cid o seq5 ci =>
    rw [hqc] at hq
    rcases hq with ⟨hlt, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, hccq, h15, ht20s, ht20lt⟩
    have hc' := hcalls cid hlt he hp
    have he' := hch cid hlt he hp
    exact ⟨lt_of_lt_of_le hlt hlen, hact.trans ha, by simp [hc', hp], by simp [hc', ho],
      by simp [hc', he], hci1, hcl.trans hlcq.symm, by simp [he', hci], by simp [he', h5],
      by simp [he', h13], by simp [he', h14], by rw [hcc q ci hci1 (by omega), hccq],
      by simp [he', h15], by simp [he', ht20s],
      fun t20 ht20 => by rw [he'] at ht20; exact lt_of_lt_of_le (ht20lt t20 ht20) hstep⟩

/-- Helper: `calls_meta` at any pre-existing index `i < s.calls.length` whose `calls[i]` and
`callHist i` did not change. -/
private theorem calls_meta_old_of_step {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    {i : ℕ} (hlt : i < s.calls.length) (hii : i < s'.calls.length)
    (hcall : s'.calls[i]'hii = s.calls[i])
    (hch : h'.callHist i = h.callHist i) (hstep : s.stepCount ≤ s'.stepCount)
    (hV : ∀ o, (s.V o).seq ≤ (s'.V o).seq) (hP : ∀ o, (s.P o).seq ≤ (s'.P o).seq)
    (hlc : ∀ r, s.localC r ≤ s'.localC r)
    (hcc : ∀ r c, 1 ≤ c → c ≤ s.localC r → h'.counterCall r c = h.counterCall r c)
    (hvst_eq : ∀ o y, 2 ≤ y → y % 2 = 0 → y ≤ (s.V o).seq → h'.vWriteStep o y = h.vWriteStep o y)
    (hvst_new : ∀ o y, 2 ≤ y → y % 2 = 0 → (s.V o).seq < y → y ≤ (s'.V o).seq →
      s.stepCount ≤ h'.vWriteStep o y)
    (hvo_eq : ∀ o y, 2 ≤ y → y % 2 = 0 → y ≤ (s.V o).seq → h'.vOwner o y = h.vOwner o y)
    (hvat_old : ∀ t, t < s.stepCount → h'.vWriteAtStep t = h.vWriteAtStep t)
    (hnv_old : ∀ w < s.calls.length, (h'.callHist w).newVal = (h.callHist w).newVal) :
    CallMetaAt initVal s' h' i hii := by
  obtain ⟨h5e, h5V, h15P, hwin, ht20, hend, hrd, h0, h1⟩ := hi.calls_meta i hlt
  have hst := hi.calls_start_lt i hlt
  have hexp : expectedVal initVal h' s.calls[i].obj (h.callHist i).seq5 =
      expectedVal initVal h s.calls[i].obj (h.callHist i).seq5 := by
    apply expectedVal_of_eq
    · intro hne
      exact hvo_eq _ _ (by omega) h5e h5V
    · intro hne
      have hw := ((hi.vReg_ok s.calls[i].obj).2.2 _ (by omega) h5e h5V).1
      exact hnv_old _ hw
  unfold CallMetaAt; simp only [hcall, hch, hexp]
  refine ⟨h5e, le_trans h5V (hV _), le_trans h15P (hP _), ?_, ?_, hend, ?_, ?_, ?_⟩
  · intro y hy2 hye hyV
    by_cases hyOld : y ≤ (s.V s.calls[i].obj).seq
    · rw [hvst_eq _ y hy2 hye hyOld]
      exact hwin y hy2 hye hyOld
    · have hy_lt : (s.V s.calls[i].obj).seq < y := by omega
      have hnew := hvst_new _ y hy2 hye hy_lt hyV
      constructor
      · intro hle; omega
      · intro hlt'; omega
  · intro hs
    obtain ⟨t20, ht, htlt⟩ := ht20 hs
    exact ⟨t20, ht, lt_of_lt_of_le htlt hstep⟩
  · intro hop
    obtain ⟨hci0, he, hvw, hret⟩ := hrd hop
    exact ⟨hci0, he, by rw [hvat_old _ hst]; exact hvw, hret⟩
  · intro hci0
    obtain ⟨he, hvw, hcas⟩ := h0 hci0
    exact ⟨he, by rw [hvat_old _ hst]; exact hvw, hcas⟩
  · intro hci1
    obtain ⟨hcl, hcc', hex, hcas, hed⟩ := h1 hci1
    exact ⟨le_trans hcl (hlc _), by rw [hcc _ _ hci1 hcl, hcc'], hex, hcas, hed⟩

/-- Helper: preserve `pReg_ok` when `P`, `pOwner`, `pSeq5`, and `pWinAt` are unchanged. -/
private theorem pReg_ok_mono {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    (hlen : s.calls.length ≤ s'.calls.length) (hP : s'.P = s.P)
    (hpO : h'.pOwner = h.pOwner) (hp5 : h'.pSeq5 = h.pSeq5) (hpW : h'.pWinAt = h.pWinAt)
    (hl13 : ∀ k (hk : k < s.calls.length), (h.callHist k).didL13 = true →
      (s'.calls[k]'(lt_of_lt_of_le hk hlen)).proc = s.calls[k].proc ∧
      (s'.calls[k]'(lt_of_lt_of_le hk hlen)).obj = s.calls[k].obj ∧
      (h'.callHist k).ci = (h.callHist k).ci ∧
      (h'.callHist k).seq5 = (h.callHist k).seq5 ∧
      (h'.callHist k).didL13 = true)
    (hcc : ∀ r c, 1 ≤ c → c ≤ s.localC r → h'.counterCall r c = h.counterCall r c)
    (hlc : ∀ k (hk : k < s.calls.length), 1 ≤ (h.callHist k).ci →
      (h.callHist k).ci ≤ s.localC s.calls[k].proc) :
    ∀ o : Fin m, 1 ≤ (s'.P o).seq → PRegInvAt s' h' o := by
  intro o hseq
  rw [hP] at hseq
  obtain ⟨hk, hkp, hko, hcp1, hci, hcck, hd13, hp5e, hodd, heven⟩ := hi.pReg_ok o hseq
  obtain ⟨hp', ho', hci', h5', hd13'⟩ := hl13 _ hk hd13
  have hk_lc : (h.callHist (h.pOwner o)).ci ≤ s.localC s.calls[h.pOwner o].proc :=
    hlc _ hk (hci ▸ hcp1)
  have hk' : h'.pOwner o < s'.calls.length := by simpa [hpO] using lt_of_lt_of_le hk hlen
  refine ⟨hk', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hpO, hP, hp'] using hkp
  · simpa [hpO, ho'] using hko
  · simpa [hP] using hcp1
  · simpa [hpO, hP, hci'] using hci
  · rw [hP, hpO, ← hkp, ← hci, hcc _ _ (hci ▸ hcp1) hk_lc, hci, hkp, hcck]
  · simpa [hpO] using hd13'
  · simpa [hpO, hp5, h5'] using hp5e
  · intro ho1; simpa [hP, hp5] using hodd (by simpa [hP] using ho1)
  · intro ho0
    simpa [hP, hp5, hpW, hpO] using heven (by simpa [hP] using ho0)

/-- Specialize `pReg_ok_mono` when `calls`, `P`, `pOwner`, `pSeq5`, `pWinAt`, and `counterCall`
are unchanged. -/
private theorem pReg_ok_mono_sameCalls {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    (hcalls : s'.calls = s.calls) (hP : s'.P = s.P)
    (hpO : h'.pOwner = h.pOwner) (hp5 : h'.pSeq5 = h.pSeq5) (hpW : h'.pWinAt = h.pWinAt)
    (hcc : h'.counterCall = h.counterCall) (hci : ∀ w, (h'.callHist w).ci = (h.callHist w).ci)
    (h5 : ∀ w, (h'.callHist w).seq5 = (h.callHist w).seq5)
    (hd13 : ∀ w, (h.callHist w).didL13 = true → (h'.callHist w).didL13 = true) :
    ∀ o : Fin m, 1 ≤ (s'.P o).seq → PRegInvAt s' h' o :=
  pReg_ok_mono hi (by simp [hcalls]) hP hpO hp5 hpW
    (fun k _ hd => ⟨by simp [hcalls], by simp [hcalls], hci k, h5 k, hd13 k hd⟩)
    (fun _ _ _ _ => by rw [hcc]) (fun k hk hci1 => (hi.calls_meta k hk).2.2.2.2.2.2.2.2 hci1 |>.1)

/-- Helper: preserve `aReg_ok` when `A` and `aWrittenVal` are unchanged. -/
private theorem aReg_ok_mono {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    (hlen : s.calls.length ≤ s'.calls.length)
    (hA : s'.A = s.A) (haW : h'.aWrittenVal = h.aWrittenVal)
    (hcc : ∀ r c, 1 ≤ c → c ≤ s.localC r → h'.counterCall r c = h.counterCall r c)
    (hnv : ∀ k, k < s.calls.length → (h'.callHist k).newVal = (h.callHist k).newVal) :
    ∀ p : Fin n, 1 ≤ (s'.A p).c → ARegInvAt s' h' p := by
  intro p hac
  rw [hA] at hac
  obtain ⟨h1, hk, h2⟩ := hi.aReg_ok p hac
  have hle : (s.A p).c ≤ s.localC p := hi.sim.aC_le_localC p
  have hcc_eq : h'.counterCall p (s.A p).c = h.counterCall p (s.A p).c := hcc p _ hac hle
  refine ⟨by simpa [hA, haW] using h1, by simpa [hA, hcc_eq] using lt_of_lt_of_le hk hlen, ?_⟩
  simpa [hA, hcc_eq, hnv _ hk] using h2

/-- Helper: preserve `vReg_ok` when `V`, `vOwner`, `vWriteStep`, and old `vWriteAtStep` are
unchanged. -/
private theorem vReg_ok_mono {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    (hlen : s.calls.length ≤ s'.calls.length) (hstep : s.stepCount ≤ s'.stepCount)
    (hV : s'.V = s.V) (hvO : h'.vOwner = h.vOwner) (hvS : h'.vWriteStep = h.vWriteStep)
    (hvat : ∀ t, t < s.stepCount → h'.vWriteAtStep t = h.vWriteAtStep t)
    (hpW : ∀ o y, 2 ≤ y → y % 2 = 0 → y ≤ (s.V o).seq → h'.pWinAt o y = h.pWinAt o y)
    (hcall : ∀ w (hw : w < s.calls.length), (h.callHist w).didL13 = true →
      (s'.calls[w]'(lt_of_lt_of_le hw hlen)).proc = s.calls[w].proc ∧
      (s'.calls[w]'(lt_of_lt_of_le hw hlen)).obj = s.calls[w].obj ∧
      (s'.calls[w]'(lt_of_lt_of_le hw hlen)).startStep = s.calls[w].startStep ∧
      (h'.callHist w).ci = (h.callHist w).ci ∧
      (h'.callHist w).seq5 = (h.callHist w).seq5 ∧
      (h'.callHist w).newVal = (h.callHist w).newVal ∧
      (h'.callHist w).didL13 = true)
    (hcc : ∀ r c, 1 ≤ c → c ≤ s.localC r → h'.counterCall r c = h.counterCall r c)
    (haW : ∀ w (hw : w < s.calls.length), (h.callHist w).didL13 = true →
      h'.aWrittenVal s.calls[w].proc (h.callHist w).ci =
        h.aWrittenVal s.calls[w].proc (h.callHist w).ci) :
    ∀ o : Fin m, VRegInvAt initVal s' h' o := by
  intro o
  obtain ⟨hv0, hv2, hvy⟩ := hi.vReg_ok o
  refine ⟨fun h0 => by simpa [hV] using hv0 (by simpa [hV] using h0), ?_, ?_⟩
  · intro hge2
    rw [hV] at hge2
    obtain ⟨hw, h1, h2⟩ := hv2 hge2
    have hev := hi.sim.vSeq_even o
    obtain ⟨_, _, _, _, _, _, hd13, _⟩ := hvy _ hge2 hev le_rfl
    obtain ⟨hp', _, _, hci', _, hnv', _⟩ := hcall _ hw hd13
    have haw' := haW _ hw hd13
    refine ⟨by simpa [hV, hvO] using lt_of_lt_of_le hw hlen, ?_, ?_⟩
    · simpa [hV, hvO, hnv'] using h1
    · simp only [hV, hvO, hp', hci', haw']; exact h2
  · intro y hy2 hye hyV
    rw [hV] at hyV
    obtain ⟨hw, ho', hci1, hccw, hpw, h5, hd13, hlt, hwat, hst, hy'⟩ :=
      hvy y hy2 hye hyV
    obtain ⟨hp', ho'', hst', hci', h5', _, hd13'⟩ := hcall _ hw hd13
    have hw_lc : (h.callHist (h.vOwner o y)).ci ≤ s.localC s.calls[h.vOwner o y].proc :=
      (hi.calls_meta _ hw).2.2.2.2.2.2.2.2 hci1 |>.1
    refine ⟨by simpa [hvO] using lt_of_lt_of_le hw hlen,
      by simp [hvO, ho'', ho'], by simpa [hvO, hci'] using hci1,
      ?_, ?_, by simpa [hvO, h5'] using h5, by simpa [hvO] using hd13',
      lt_of_lt_of_le (by simpa [hvS] using hlt) hstep,
      by simpa [hvS, hvat _ hlt] using hwat, by simp [hvO, hvS, hst', hst],
      fun y' hy2' hye' hy'le => by simpa [hvS] using hy' y' hy2' hye' hy'le⟩
    · simp only [hvO, hp', hci', hcc _ _ hci1 hw_lc, hccw]
    · rw [hvO, hpW o y hy2 hye hyV]; exact hpw

/-- Helper: preserve `rReg_ok` when `R` and `rSetTrueBy` are unchanged. -/
private theorem rReg_ok_mono {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    (hlen : s.calls.length ≤ s'.calls.length)
    (hR : s'.R = s.R) (hrS : h'.rSetTrueBy = h.rSetTrueBy)
    (hcc : ∀ r c, 1 ≤ c → c ≤ s.localC r → h'.counterCall r c = h.counterCall r c)
    (hpW : ∀ o y, 2 ≤ y → y % 2 = 0 → y ≤ (s.P o).seq → h'.pWinAt o y = h.pWinAt o y)
    (hcalls_old : ∀ k (hk : k < s.calls.length),
      (s'.calls[k]'(lt_of_lt_of_le hk hlen)).obj = s.calls[k].obj ∧
      (h'.callHist k).seq5 = (h.callHist k).seq5 ∧
      (h'.callHist k).seq15Read = (h.callHist k).seq15Read) :
    ∀ p : Fin n, 1 ≤ (s'.R p).c → (s'.R p).ret = true → RRegInvAt s' h' p := by
  intro p hrc hret
  rw [hR] at hrc hret
  obtain ⟨jcid, hrj, hj, hk, hobj, heq, hpw⟩ := hi.rReg_ok p hrc hret
  have hrc_lc : (s.R p).c ≤ s.localC p := hi.sim.rC_le_localC p
  have hcc_eq : h'.counterCall p (s.R p).c = h.counterCall p (s.R p).c := hcc p _ hrc hrc_lc
  obtain ⟨hjo, _, hj15⟩ := hcalls_old jcid hj
  obtain ⟨hko, hk5, _⟩ := hcalls_old _ hk
  have hev15 : (h.callHist jcid).seq15Read % 2 = 0 := by
    have hk5e := (hi.calls_meta _ hk).1
    omega
  have hle15 : (h.callHist jcid).seq15Read ≤ (s.P s.calls[h.counterCall p (s.R p).c].obj).seq := by
    have hk_p := (hi.calls_meta jcid hj).2.2.1
    rwa [← hobj]
  refine ⟨jcid, by simpa [hR, hrS] using hrj, lt_of_lt_of_le hj hlen,
    by simpa [hR, hcc_eq] using lt_of_lt_of_le hk hlen, ?_, ?_, ?_⟩
  · simpa [hR, hcc_eq, hjo, hko] using hobj
  · simpa [hR, hcc_eq, hj15, hk5] using heq
  · have hpw_eq := hpW _ (h.callHist jcid).seq15Read (by omega) hev15 hle15
    simp only [hR, hcc_eq, hko, hj15, hpw_eq]
    exact hpw

/-- Helper: preserve `counter_bounds` when `calls`, `localC`, `counterCall`, `activeCid`, `pc`
idleness, and high `rSetTrueBy` are unchanged. -/
private theorem counter_bounds_unchanged_calls {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    (hcalls : s'.calls = s.calls) (hlc : s'.localC = s.localC)
    (hcc : h'.counterCall = h.counterCall) (hact : h'.activeCid = h.activeCid)
    (hpc_idle : ∀ q, s'.pc q = .idle ↔ s.pc q = .idle)
    (hch_ci : ∀ cid, cid < s.calls.length → (h'.callHist cid).ci = (h.callHist cid).ci)
    (hrS : ∀ p c, s.localC p < c → h'.rSetTrueBy p c = h.rSetTrueBy p c) :
    ∀ p c,
      (1 ≤ c ∧ c ≤ s'.localC p →
        let cid := h'.counterCall p c
        ∃ _hcid : cid < s'.calls.length, s'.calls[cid].proc = p ∧ (h'.callHist cid).ci = c ∧
          (s'.calls[cid].endStep = none ↔
            s'.pc p ≠ .idle ∧ h'.activeCid p = cid ∧ c = s'.localC p)) ∧
      (s'.localC p < c → h'.rSetTrueBy p c = none) := by
  intro p c
  refine ⟨?_, ?_⟩
  · intro hc
    rw [hlc] at hc
    obtain ⟨hcid, hp, hci, heq⟩ := (hi.counter_bounds p c).1 hc
    refine ⟨by simpa [hcalls, hcc] using hcid, by simp [hcalls, hcc, hp],
      by simp [hcc, hch_ci _ hcid, hci], ?_⟩
    simp only [hcalls, hcc, hact, hlc, ne_eq, hpc_idle p]
    exact heq
  · intro hlt
    rw [hlc] at hlt
    rw [hrS p c hlt]
    exact (hi.counter_bounds p c).2 hlt

/-- Helper: preserve `HistInv` across a pure `stepCount := s.stepCount + 1` bump. -/
private theorem histInv_step_bump_only {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (hsim' : SimInv { s with stepCount := s.stepCount + 1 }) :
    HistInv initVal { s with stepCount := s.stepCount + 1 } h where
  sim := hsim'
  vSeq_le_pSeq := hi.vSeq_le_pSeq
  calls_id := hi.calls_id
  calls_start_lt := fun i hii => by dsimp only; have := hi.calls_start_lt i hii; omega
  calls_end_bounds := fun i hii te hte => by
    dsimp only; have := hi.calls_end_bounds i hii te hte; omega
  vWriteAt_lt := fun t ht => by dsimp only; have := hi.vWriteAt_lt t ht; omega
  calls_meta := fun i hii => calls_meta_old_of_step hi hii hii rfl rfl (by simp)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ h1 h2 => False.elim (Nat.not_lt.2 h2 h1))
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  counter_bounds := hi.counter_bounds
  pc_ok := fun q => pcHistInv_mono hi rfl le_rfl rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ => le_rfl) rfl (fun _ => le_rfl) rfl (fun _ _ _ _ _ => rfl)
    (fun _ _ hd => ⟨rfl, rfl, rfl, hd, rfl, rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simp)
  pReg_ok := pReg_ok_mono_sameCalls hi rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ hd => hd)
  aReg_ok := aReg_ok_mono hi le_rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  rReg_ok := rReg_ok_mono hi le_rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl, rfl⟩)
  vReg_ok := vReg_ok_mono hi le_rfl (by simp) rfl rfl rfl (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ hd => ⟨rfl, rfl, rfl, rfl, rfl, rfl, hd⟩) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

private def fastInvokeState {m n : ℕ} {Val : Type} (s : CASSimState m n Val)
    (p : Fin n) (o : Fin m) (op : CASOp Val) (retVal : CASResp Val) : CASSimState m n Val :=
  { s with
    calls := s.calls ++
      [{ callId := s.calls.length, proc := p, obj := o, op := op,
         startStep := s.stepCount, endStep := some s.stepCount, ret := some retVal }]
    stepCount := s.stepCount + 1 }

private def fastInvokeHist {m n : ℕ} {Val : Type} (s : CASSimState m n Val)
    (h : AuxHist m n Val) (o : Fin m) (nv : Val) : AuxHist m n Val :=
  { h with
    callHist := Function.update h.callHist s.calls.length
      { ci := 0, seq5 := (s.V o).seq, didL13 := false, didL14 := false,
        seq15Read := 0, t20Enter := none, newVal := nv } }

/-- Shared helper for fast-path invocations (`read`, Line 5 mismatch, Line 5 `a = b`). -/
private theorem histInv_step_fast_invoke {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (o : Fin m) (op : CASOp Val) (retVal : CASResp Val) (nv : Val)
    (hsim' : SimInv (fastInvokeState s p o op retVal))
    (hrd : op = .read → retVal = .readVal (s.V o).val)
    (hcas : ∀ a b, op = .cas a b →
      (a ≠ (s.V o).val ∧ retVal = .casAck false) ∨
      (a = (s.V o).val ∧ a = b ∧ retVal = .casAck true)) :
    HistInv initVal (fastInvokeState s p o op retVal) (fastInvokeHist s h o nv) := by
  have hlen : s.calls.length ≤ (fastInvokeState s p o op retVal).calls.length := by simp [fastInvokeState]
  have hold : ∀ i (hi' : i < s.calls.length),
      (fastInvokeState s p o op retVal).calls[i]'(lt_of_lt_of_le hi' hlen) = s.calls[i] :=
    fun i hi' => by simp [fastInvokeState, List.getElem_append_left hi']
  have hch_old : ∀ w, w < s.calls.length → (fastInvokeHist s h o nv).callHist w = h.callHist w :=
    fun w hw => by simp [fastInvokeHist, Function.update_of_ne (ne_of_lt hw)]
  refine
    { sim := hsim'
      vSeq_le_pSeq := fun o => by simp [fastInvokeState, hi.vSeq_le_pSeq o]
      calls_id := fun i hii => by
        by_cases hlt : i < s.calls.length
        · simp [hold i hlt, hi.calls_id i hlt]
        · have heq : i = s.calls.length := by simp [fastInvokeState] at hii; omega
          subst heq; simp [fastInvokeState]
      calls_start_lt := fun i hii => by
        by_cases hlt : i < s.calls.length
        · simp only [hold i hlt]; dsimp only [fastInvokeState]; have := hi.calls_start_lt i hlt; omega
        · have heq : i = s.calls.length := by simp [fastInvokeState] at hii; omega
          subst heq; simp [fastInvokeState]
      calls_end_bounds := fun i hii te hte => by
        by_cases hlt : i < s.calls.length
        · simp only [hold i hlt] at hte ⊢; dsimp only [fastInvokeState]
          obtain ⟨h1, h2⟩ := hi.calls_end_bounds i hlt te hte; exact ⟨h1, by omega⟩
        · have heq : i = s.calls.length := by simp [fastInvokeState] at hii; omega
          subst heq; simp [fastInvokeState] at hte ⊢; omega
      vWriteAt_lt := fun t ht => by
        dsimp only [fastInvokeState, fastInvokeHist] at ht ⊢; have := hi.vWriteAt_lt t ht; omega
      calls_meta := fun i hii => by
        by_cases hlt : i < s.calls.length
        · exact calls_meta_old_of_step hi hlt hii (hold i hlt) (hch_old i hlt) (by simp [fastInvokeState])
            (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ => rfl)
            (fun _ _ _ _ _ => rfl) (fun _ _ _ _ h1 h2 => False.elim (Nat.not_lt.2 h2 h1))
            (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun w hw => by rw [hch_old w hw])
        · have heq : i = s.calls.length := by simp [fastInvokeState] at hii; omega
          subst heq; have hvev := hi.sim.vSeq_even o
          have hvat : h.vWriteAtStep s.stepCount = none := by
            by_contra hne
            exact Nat.lt_irrefl _ (hi.vWriteAt_lt _ (by cases h0 : h.vWriteAtStep s.stepCount <;> simp_all))
          have hexp : expectedVal initVal (fastInvokeHist s h o nv) o (s.V o).seq = (s.V o).val := by
            rw [vReg_val_eq_expectedVal hi o]
            exact expectedVal_of_eq (fun _ => rfl)
              (fun _ => congrArg CallHistEntry.newVal
                (hch_old _ ((hi.vReg_ok o).2.2 _ (by omega) hvev le_rfl).1))
          dsimp only [fastInvokeHist] at hexp
          unfold CallMetaAt
          simp only [fastInvokeState, fastInvokeHist, List.getElem_append_right (le_refl _),
            Nat.sub_self, List.getElem_singleton, Function.update_self]
          refine ⟨hvev, le_rfl, Nat.zero_le _, fun y hy2 hye hyV => ?_, by simp, fun _ => Or.inl trivial,
            fun hop => ⟨trivial, trivial, hvat, by simp [hexp, hrd hop]⟩,
            fun _ => ⟨trivial, hvat, fun a b hop => by simpa [hexp] using hcas a b hop⟩, fun h1 => by omega⟩
          have hw := (hi.vReg_ok o).2.2 y hy2 hye hyV; exact ⟨fun _ => hw.2.2.2.2.2.2.2.1, fun _ => hyV⟩
      counter_bounds := fun q c => ⟨fun hc => by
        obtain ⟨hcid, hqp, hci, heq⟩ := (hi.counter_bounds q c).1 hc
        have hltc : (fastInvokeHist s h o nv).counterCall q c < s.calls.length := hcid
        refine ⟨lt_of_lt_of_le hltc hlen, ?_, ?_, ?_⟩
        · change (fastInvokeState s p o op retVal).calls[h.counterCall q c].proc = q; rw [hold _ hcid, hqp]
        · change ((fastInvokeHist s h o nv).callHist (h.counterCall q c)).ci = c; rw [hch_old _ hcid, hci]
        · simpa [fastInvokeHist, fastInvokeState, List.getElem_append_left hcid] using heq,
        (hi.counter_bounds q c).2⟩
      pc_ok := fun q => pcHistInv_mono hi rfl hlen rfl (fun i hii _ _ => hold i hii)
        (fun i hii _ _ => hch_old i hii) (fun _ _ _ _ => rfl) (fun _ => le_rfl) rfl (fun _ => le_rfl) rfl
        (fun _ _ _ _ _ => rfl) (fun w hw hd => by simp [hold w hw, hch_old w hw, hd])
        (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simp [fastInvokeState])
      pReg_ok := pReg_ok_mono hi hlen rfl rfl rfl rfl
        (fun k hk hd => by simp [hold k hk, hch_old k hk, hd]) (fun _ _ _ _ => rfl)
        (fun k hk hci1 => (hi.calls_meta k hk).2.2.2.2.2.2.2.2 hci1 |>.1)
      aReg_ok := aReg_ok_mono hi hlen rfl rfl (fun _ _ _ _ => rfl) (fun k hk => by rw [hch_old k hk])
      rReg_ok := rReg_ok_mono hi hlen rfl rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun k hk => by simp [hold k hk, hch_old k hk])
      vReg_ok := vReg_ok_mono hi hlen (by simp [fastInvokeState]) rfl rfl rfl (fun _ _ => rfl)
        (fun _ _ _ _ _ => rfl) (fun w hw hd => by simp [hold w hw, hch_old w hw, hd])
        (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) }

private def slowInvokeState {m n : ℕ} {Val : Type} (s : CASSimState m n Val)
    (p : Fin n) (o : Fin m) (a b : Val) : CASSimState m n Val :=
  let ci' := s.localC p + 1
  let cid := s.calls.length
  { s with
    pc := Function.update s.pc p (.casL11 cid o b (s.V o).seq ci'),
    localC := Function.update s.localC p ci',
    calls := s.calls ++
      [{ callId := cid, proc := p, obj := o, op := .cas a b,
         startStep := s.stepCount, endStep := none, ret := none }],
    stepCount := s.stepCount + 1 }

private def slowInvokeHist {m n : ℕ} {Val : Type} (s : CASSimState m n Val)
    (h : AuxHist m n Val) (p : Fin n) (o : Fin m) (b : Val) : AuxHist m n Val :=
  let ci' := s.localC p + 1
  let cid := s.calls.length
  { h with
    activeCid := Function.update h.activeCid p cid,
    counterCall := Function.update h.counterCall p (Function.update (h.counterCall p) ci' cid),
    callHist := Function.update h.callHist cid
      { ci := ci', seq5 := (s.V o).seq, didL13 := false, didL14 := false,
        seq15Read := 0, t20Enter := none, newVal := b } }

/-- Helper: preserve `HistInv` across `.invoke p o op`. -/
private theorem histInv_step_invoke {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {initVal : Fin m → Val} {defaultVal : Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (o : Fin m) (op : CASOp Val) :
    HistInv initVal (stepCfgWith useStrict s (.invoke p o op))
      (stepHist useStrict defaultVal s h (.invoke p o op)) := by
  have hsim' := simInv_step useStrict hi.sim (.invoke p o op)
  cases hpc : s.pc p
  · cases op with
    | read =>
      dsimp [stepCfgWith] at hsim' ⊢
      dsimp [stepHist]
      rw [hpc] at hsim' ⊢
      dsimp at hsim' ⊢
      exact histInv_step_fast_invoke hi p o .read (.readVal (s.V o).val) defaultVal
        (by simpa [fastInvokeState] using hsim')
        (fun _ => rfl) (fun a b hop => by cases hop)
    | cas a b =>
      dsimp [stepCfgWith] at hsim' ⊢
      dsimp [stepHist]
      rw [hpc] at hsim' ⊢
      dsimp at hsim' ⊢
      by_cases hneq : a ≠ (s.V o).val
      · simp only [ite_eq_left hneq] at hsim' ⊢
        exact histInv_step_fast_invoke hi p o (.cas a b) (.casAck false) b
          (by simpa [fastInvokeState] using hsim')
          (fun hop => by cases hop) (fun a' b' hop => by cases hop; exact Or.inl ⟨hneq, rfl⟩)
      · by_cases heq : a = b
        · simp only [ite_eq_right hneq, ite_eq_left heq] at hsim' ⊢
          have ha_eq : a = (s.V o).val := not_ne_iff.mp hneq
          exact histInv_step_fast_invoke hi p o (.cas a b) (.casAck true) b
            (by simpa [fastInvokeState] using hsim')
            (fun hop => by cases hop) (fun a' b' hop => by
              cases hop; exact Or.inr ⟨ha_eq, heq, rfl⟩)
        · simp only [ite_eq_right hneq, ite_eq_right heq] at hsim' ⊢
          let ci' := s.localC p + 1
          have hlen : s.calls.length ≤ (slowInvokeState s p o a b).calls.length := by simp [slowInvokeState]
          have ha_eq : a = (s.V o).val := not_ne_iff.mp hneq
          have hcc_old : ∀ r c, 1 ≤ c → c ≤ s.localC r →
              (slowInvokeHist s h p o b).counterCall r c = h.counterCall r c := fun r c _ hcl => by
            dsimp only [slowInvokeHist]; by_cases hrp : r = p
            · subst hrp; rw [Function.update_self, Function.update_of_ne (by omega)]
            · rw [Function.update_of_ne hrp]
          have hcalls_old : ∀ i (hi' : i < s.calls.length),
              (slowInvokeState s p o a b).calls[i]'(lt_of_lt_of_le hi' hlen) = s.calls[i] :=
            fun i hi' => by simp [slowInvokeState, List.getElem_append_left hi']
          have hch_old : ∀ w, w < s.calls.length → (slowInvokeHist s h p o b).callHist w = h.callHist w :=
            fun w hw => by simp [slowInvokeHist, Function.update_of_ne (ne_of_lt hw)]
          have hlc_mono : ∀ r, s.localC r ≤ (slowInvokeState s p o a b).localC r := fun r => by
            dsimp only [slowInvokeState]; by_cases hrp : r = p <;> simp [hrp]
          change SimInv (slowInvokeState s p o a b) at hsim'
          change HistInv initVal (slowInvokeState s p o a b) (slowInvokeHist s h p o b)
          refine
            { sim := hsim', vSeq_le_pSeq := fun o => by simp [slowInvokeState, hi.vSeq_le_pSeq o]
              calls_id := fun i hii => by
                by_cases hlt : i < s.calls.length
                · simp [hcalls_old i hlt, hi.calls_id i hlt]
                · have heq' : i = s.calls.length := by simp [slowInvokeState] at hii; omega
                  subst heq'; simp [slowInvokeState]
              calls_start_lt := fun i hii => by
                by_cases hlt : i < s.calls.length
                · simp only [hcalls_old i hlt]; dsimp only [slowInvokeState]
                  have := hi.calls_start_lt i hlt; omega
                · have heq' : i = s.calls.length := by simp [slowInvokeState] at hii; omega
                  subst heq'; simp [slowInvokeState]
              calls_end_bounds := fun i hii te hte => by
                by_cases hlt : i < s.calls.length
                · simp only [hcalls_old i hlt] at hte ⊢; dsimp only [slowInvokeState]
                  obtain ⟨h1, h2⟩ := hi.calls_end_bounds i hlt te hte; exact ⟨h1, by omega⟩
                · have heq' : i = s.calls.length := by simp [slowInvokeState] at hii; omega
                  subst heq'; simp [slowInvokeState] at hte
              vWriteAt_lt := fun t ht => by
                dsimp only [slowInvokeState, slowInvokeHist] at ht ⊢; have := hi.vWriteAt_lt t ht; omega
              calls_meta := fun i hii => by
                by_cases hlt : i < s.calls.length
                · exact calls_meta_old_of_step hi hlt hii (hcalls_old i hlt) (hch_old i hlt)
                    (by simp [slowInvokeState]) (fun _ => le_rfl) (fun _ => le_rfl) hlc_mono hcc_old
                    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ h1 h2 => False.elim (Nat.not_lt.2 h2 h1))
                    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun w hw => by rw [hch_old w hw])
                · have heq' : i = s.calls.length := by simp [slowInvokeState] at hii; omega
                  subst heq'; have hvev := hi.sim.vSeq_even o
                  have hexp : expectedVal initVal (slowInvokeHist s h p o b) o (s.V o).seq = (s.V o).val := by
                    rw [vReg_val_eq_expectedVal hi o]
                    exact expectedVal_of_eq (fun _ => rfl)
                      (fun _ => congrArg CallHistEntry.newVal
                        (hch_old _ ((hi.vReg_ok o).2.2 _ (by omega) hvev le_rfl).1))
                  dsimp only [slowInvokeHist] at hexp
                  unfold CallMetaAt
                  simp only [slowInvokeState, slowInvokeHist, List.getElem_append_right (le_refl _),
                    Nat.sub_self, List.getElem_singleton, Function.update_self]
                  refine ⟨hvev, le_rfl, Nat.zero_le _, fun y hy2 hye hyV => ?_, by simp, by simp,
                    (fun hop => by cases hop), (fun h0 => by omega), fun _ => ?_⟩
                  · have hw := (hi.vReg_ok o).2.2 y hy2 hye hyV; exact ⟨fun _ => hw.2.2.2.2.2.2.2.1, fun _ => hyV⟩
                  · refine ⟨by simp, by simp, ⟨a, b, rfl⟩, fun a' b' hop => by
                      cases hop; exact ⟨by rw [hexp]; exact ha_eq, heq, rfl⟩, by simp⟩
              counter_bounds := fun q c => ⟨fun hc => by
                by_cases hqp : q = p
                · subst hqp; dsimp only [slowInvokeState, slowInvokeHist] at hc ⊢
                  rw [Function.update_self] at hc ⊢
                  by_cases hc_eq : c = ci'
                  · subst hc_eq; simp only [ci', Function.update_self, List.length_append, List.length_singleton]
                    exact ⟨by omega, by simp, by simp, by simp [List.getElem_append_right]⟩
                  · obtain ⟨hcid, hqp', hci, heq'⟩ := (hi.counter_bounds q c).1 ⟨hc.1, by omega⟩
                    rw [Function.update_of_ne hc_eq, Function.update_of_ne (ne_of_lt hcid)]
                    refine ⟨lt_of_lt_of_le hcid hlen, by simp [List.getElem_append_left hcid, hqp'], hci, ?_⟩
                    simp only [List.getElem_append_left hcid, ne_eq, Function.update_self]
                    exact ⟨fun hn => by rw [heq'] at hn; exact False.elim (hn.1 hpc), fun hne => by omega⟩
                · dsimp only [slowInvokeState, slowInvokeHist] at hc ⊢; rw [Function.update_of_ne hqp] at hc ⊢
                  obtain ⟨hcid, hqp', hci, heq'⟩ := (hi.counter_bounds q c).1 hc
                  refine ⟨lt_of_lt_of_le hcid hlen, by simp [List.getElem_append_left hcid, hqp'],
                    by simp [Function.update_of_ne (ne_of_lt hcid), hci], ?_⟩
                  simpa [List.getElem_append_left hcid, Function.update_of_ne hqp] using heq',
                fun hlt => by
                  by_cases hqp : q = p
                  · subst hqp; dsimp only [slowInvokeState, slowInvokeHist] at hlt ⊢
                    rw [Function.update_self] at hlt; exact (hi.counter_bounds q c).2 (by omega)
                  · dsimp only [slowInvokeState, slowInvokeHist] at hlt ⊢
                    rw [Function.update_of_ne hqp] at hlt; exact (hi.counter_bounds q c).2 hlt⟩
              pc_ok := fun q => by
                by_cases hqp : q = p
                · subst hqp; unfold pcHistInv; dsimp only [slowInvokeState, slowInvokeHist]
                  simp only [Function.update_self]
                  have hac_lt : (s.A q).c < ci' := by have := hi.sim.aC_le_localC q; omega
                  exact ⟨by simp, trivial, by simp, by simp, by simp, hac_lt, by omega, trivial,
                    by simp, by simp, by simp, by simp, by simp, by simp, by simp, trivial⟩
                · exact pcHistInv_mono hi (by simp [slowInvokeState, Function.update_of_ne hqp]) hlen
                    (by simp [slowInvokeHist, Function.update_of_ne hqp])
                    (fun i hii _ _ => hcalls_old i hii) (fun i hii _ _ => hch_old i hii) hcc_old hlc_mono
                    (by simp [slowInvokeState, Function.update_of_ne hqp]) (fun _ => le_rfl) rfl
                    (fun _ _ _ _ _ => rfl) (fun w hw hd => by simp [hch_old w hw, hcalls_old w hw, hd])
                    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simp [slowInvokeState])
              pReg_ok := pReg_ok_mono hi hlen rfl rfl rfl rfl
                (fun k hk hd => by simp [hcalls_old k hk, hch_old k hk, hd]) hcc_old
                (fun k hk hci1 => (hi.calls_meta k hk).2.2.2.2.2.2.2.2 hci1 |>.1)
              aReg_ok := aReg_ok_mono hi hlen rfl rfl hcc_old (fun k hk => by rw [hch_old k hk])
              rReg_ok := rReg_ok_mono hi hlen rfl rfl hcc_old (fun _ _ _ _ _ => rfl)
                (fun k hk => by simp [hcalls_old k hk, hch_old k hk])
              vReg_ok := vReg_ok_mono hi hlen (by simp [slowInvokeState]) rfl rfl rfl
                (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
                (fun w hw hd => by simp [hcalls_old w hw, hch_old w hw, hd]) hcc_old (fun _ _ _ => rfl) }
  all_goals
    dsimp [stepCfgWith] at hsim' ⊢; dsimp [stepHist]; rw [hpc] at hsim' ⊢; dsimp at hsim' ⊢
    exact histInv_step_bump_only hi hsim'


/-- Helper: package `HistInv` for an `.advance p` step whose `calls`, `localC`, `activeCid`,
and `counterCall` do not change (`casL11`–`casL19`). -/
private theorem histInv_advance_sameCalls {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    (hsim' : SimInv s') (hvsp : ∀ o, (s'.V o).seq ≤ (s'.P o).seq)
    (hcalls : s'.calls = s.calls) (hstep : s'.stepCount = s.stepCount + 1)
    (hlc : s'.localC = s.localC) (hact : h'.activeCid = h.activeCid)
    (hcc : h'.counterCall = h.counterCall)
    (hpc_idle : ∀ q, s'.pc q = .idle ↔ s.pc q = .idle)
    (hch_ci : ∀ cid, cid < s.calls.length → (h'.callHist cid).ci = (h.callHist cid).ci)
    (hrS_high : ∀ r c, s.localC r < c → h'.rSetTrueBy r c = h.rSetTrueBy r c)
    (hvat_lt : ∀ t, (h'.vWriteAtStep t).isSome = true → t < s'.stepCount)
    (hmeta : ∀ i (hi' : i < s'.calls.length), CallMetaAt initVal s' h' i hi')
    (hpc_ok : ∀ q, pcHistInv s' h' q) (hpReg : ∀ o : Fin m, 1 ≤ (s'.P o).seq → PRegInvAt s' h' o)
    (haReg : ∀ p : Fin n, 1 ≤ (s'.A p).c → ARegInvAt s' h' p)
    (hrReg : ∀ p : Fin n, 1 ≤ (s'.R p).c → (s'.R p).ret = true → RRegInvAt s' h' p)
    (hvReg : ∀ o : Fin m, VRegInvAt initVal s' h' o) :
    HistInv initVal s' h' where
  sim := hsim'
  vSeq_le_pSeq := hvsp
  calls_id := fun i hii => by simp [hcalls] at hii ⊢; exact hi.calls_id i hii
  calls_start_lt := fun i hii => by
    simp only [hcalls] at hii ⊢; have := hi.calls_start_lt i hii; omega
  calls_end_bounds := fun i hii te hte => by
    simp only [hcalls] at hii hte ⊢
    obtain ⟨h1, h2⟩ := hi.calls_end_bounds i hii te hte; exact ⟨h1, by omega⟩
  vWriteAt_lt := hvat_lt
  calls_meta := hmeta
  counter_bounds :=
    counter_bounds_unchanged_calls hi hcalls hlc hcc hact hpc_idle hch_ci hrS_high
  pc_ok := hpc_ok
  pReg_ok := hpReg
  aReg_ok := haReg
  rReg_ok := hrReg
  vReg_ok := hvReg

/-- Helper: prove `calls_meta` when `calls`, `V`, `vOwner`, `vWriteStep`, `vWriteAtStep`
do not change, `P` only grows, and `callHist` changes at most at an active call `cid`. -/
private theorem calls_meta_sameV_of_cid {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    {cid : ℕ} (hcid : cid < s.calls.length) (hend : s.calls[cid].endStep = none)
    (hci1 : 1 ≤ (h.callHist cid).ci) (hcalls : s'.calls = s.calls)
    (hstep : s'.stepCount = s.stepCount + 1)
    (hV : s'.V = s.V) (hP : ∀ o, (s.P o).seq ≤ (s'.P o).seq)
    (hlc : s'.localC = s.localC) (hcc : h'.counterCall = h.counterCall)
    (hvo : h'.vOwner = h.vOwner) (hvst : h'.vWriteStep = h.vWriteStep)
    (hvat : h'.vWriteAtStep = h.vWriteAtStep)
    (hch_ne : ∀ u, u ≠ cid → h'.callHist u = h.callHist u)
    (hch_ci : (h'.callHist cid).ci = (h.callHist cid).ci)
    (hch_seq5 : (h'.callHist cid).seq5 = (h.callHist cid).seq5)
    (hch_nv : ∀ w, w < s.calls.length → (h'.callHist w).newVal = (h.callHist w).newVal)
    (hch_15 : (h'.callHist cid).seq15Read ≤ (s'.P s.calls[cid].obj).seq)
    (hch_t20 : (h'.callHist cid).t20Enter.isSome = true →
      ∃ t20, (h'.callHist cid).t20Enter = some t20 ∧ t20 < s'.stepCount) :
    ∀ i (hii : i < s'.calls.length), CallMetaAt initVal s' h' i hii := by
  intro i hii
  by_cases hic : i = cid
  · subst hic
    obtain ⟨h5e, h5V, _, hwin, _, _, hrd, h0, h1⟩ := hi.calls_meta i hcid
    have hexp : expectedVal initVal h' s.calls[i].obj (h.callHist i).seq5 =
        expectedVal initVal h s.calls[i].obj (h.callHist i).seq5 :=
      expectedVal_of_eq (fun _ => by rw [hvo]) (fun _ => hch_nv _ (by
        have := ((hi.vReg_ok _).2.2 _ (by omega) (by omega) h5V).1; exact this))
    dsimp only [CallMetaAt]
    simp only [hcalls, hV, hlc, hcc, hvst, hvat, hch_seq5, hch_ci, hexp]
    refine ⟨h5e, h5V, hch_15, hwin, hch_t20, fun hbad => by simp [hend] at hbad,
      fun hop => by obtain ⟨hc0, _⟩ := hrd hop; omega, fun hc0 => by omega, fun h1' => ?_⟩
    obtain ⟨hcl', hcc', hex, hcas, _⟩ := h1 h1'
    refine ⟨hcl', hcc', hex, ?_, fun hbad => by simp [hend] at hbad⟩
    intro oldV newV hop
    obtain ⟨h1a, hne, hnv⟩ := hcas oldV newV hop
    exact ⟨h1a, hne, by rw [hch_nv i hcid]; exact hnv⟩
  · refine calls_meta_old_of_step hi (by simp [hcalls] at hii; exact hii) hii
      (by simp [hcalls]) (hch_ne i hic) (by omega)
      (fun _ => by rw [hV]) hP (fun _ => by rw [hlc]) (fun _ _ _ _ => by rw [hcc])
      (fun _ _ _ _ _ => by rw [hvst])
      (fun o' y _ _ h1 h2 => by rw [hV] at h2; omega)
      (fun _ _ _ _ _ => by rw [hvo]) (fun _ _ => by rw [hvat]) hch_nv

/-- Helper: any call `w` with `didL13 = true` cannot collide with `(p, ci)` of a call `cid`
whose `didL13 = false`. -/
private theorem proc_ci_ne_of_didL13_false {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    {p : Fin n} {ci cid w : ℕ} (hcc : h.counterCall p ci = cid)
    (h13f : (h.callHist cid).didL13 = false) (hw : w < s.calls.length)
    (hw13 : (h.callHist w).didL13 = true) (hw1 : 1 ≤ (h.callHist w).ci) :
    s.calls[w].proc ≠ p ∨ (h.callHist w).ci ≠ ci := by
  by_contra hcon
  rw [not_or] at hcon
  have h1 := ((hi.calls_meta w hw).2.2.2.2.2.2.2.2 hw1).2.1
  rw [not_ne_iff.mp hcon.1, not_ne_iff.mp hcon.2, hcc] at h1
  subst h1
  rw [h13f] at hw13
  cases hw13

/-- Helper: extract per-field preservation facts for a single-entry `Function.update` on
`callHist`. -/
private theorem callHist_update_mono {Val : Type} {ch ch' : ℕ → CallHistEntry Val}
    {cid : ℕ} {e : CallHistEntry Val} (hch : ∀ u, ch' u = Function.update ch cid e u)
    (hci : e.ci = (ch cid).ci) (h5 : e.seq5 = (ch cid).seq5)
    (hnv : e.newVal = (ch cid).newVal)
    (hd13 : (ch cid).didL13 = true → e.didL13 = true) :
    (∀ u, u ≠ cid → ch' u = ch u) ∧ (∀ w, (ch' w).ci = (ch w).ci) ∧
    (∀ w, (ch' w).seq5 = (ch w).seq5) ∧ (∀ w, (ch' w).newVal = (ch w).newVal) ∧
    (∀ w, (ch w).didL13 = true → (ch' w).didL13 = true) :=
  ⟨fun u hu => by rw [hch u, Function.update_of_ne hu],
   fun w => by rw [hch w]; by_cases hw : w = cid <;> simp [hw, hci],
   fun w => by rw [hch w]; by_cases hw : w = cid <;> simp [hw, h5],
   fun w => by rw [hch w]; by_cases hw : w = cid <;> simp [hw, hnv],
   fun w hd => by
     rw [hch w]; by_cases hw : w = cid
     · subst hw; simp [hd13 hd]
     · simp [hw, hd]⟩

/-- Helper: preserve `pcHistInv q` for `q ≠ p` across a same-calls `.advance p` step whose
`A`, `activeCid`, `counterCall`, and `aWrittenVal` are unchanged. -/
private theorem pcHistInv_other_sameCalls {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    {p q : Fin n} {cid : ℕ} (hqp : q ≠ p) (hcid : cid < s.calls.length) (hp : s.calls[cid].proc = p)
    (hpc : s'.pc q = s.pc q) (hcalls : s'.calls = s.calls)
    (hstep : s.stepCount ≤ s'.stepCount) (hlc : s'.localC = s.localC)
    (hA : s'.A = s.A) (hact : h'.activeCid = h.activeCid) (hcc : h'.counterCall = h.counterCall)
    (haW : h'.aWrittenVal = h.aWrittenVal)
    (hP : ∀ o, (s.P o).seq ≤ (s'.P o).seq)
    (hpw : ∀ o y, 2 ≤ y → y % 2 = 0 → y ≤ (s.P o).seq → h'.pWinAt o y = h.pWinAt o y)
    (hch_ne : ∀ u, u ≠ cid → h'.callHist u = h.callHist u)
    (hwin_call : ∀ w, (h.callHist w).didL13 = true →
      (h'.callHist w).ci = (h.callHist w).ci ∧ (h'.callHist w).seq5 = (h.callHist w).seq5 ∧
      (h'.callHist w).newVal = (h.callHist w).newVal ∧ (h'.callHist w).didL13 = true) :
    pcHistInv s' h' q :=
  pcHistInv_mono hi hpc (by simp [hcalls]) (congrFun hact q)
    (fun _ _ _ _ => by simp [hcalls])
    (fun i _ _ hpr => hch_ne i (fun heqc => by subst heqc; exact hqp (hpr.symm.trans hp)))
    (fun _ _ _ _ => by rw [hcc]) (fun _ => by rw [hlc]) (by rw [hlc]) hP (by rw [hA]) hpw
    (fun w _ hd =>
      ⟨(hwin_call w hd).1, (hwin_call w hd).2.1, (hwin_call w hd).2.2.1,
       (hwin_call w hd).2.2.2, by simp [hcalls], by simp [hcalls]⟩)
    (fun _ _ _ _ => by rw [haW]) (fun _ _ _ => by rw [haW]) hstep

/-- Helper: preserve `HistInv` across a same-`V`/same-`A`/same-`R`/same-`calls` `.advance p`
step that only modifies `pc p`, possibly `P`/`pOwner`/`pSeq5`/`pWinAt`, and `callHist cid`. -/
private theorem histInv_advance_sameV_cid {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    {p : Fin n} {cid : ℕ} (hcid : cid < s.calls.length) (hp : s.calls[cid].proc = p)
    (hend : s.calls[cid].endStep = none) (hci1 : 1 ≤ (h.callHist cid).ci)
    (hsim' : SimInv s') (hvsp : ∀ o, (s'.V o).seq ≤ (s'.P o).seq)
    (hcalls : s'.calls = s.calls) (hstep : s'.stepCount = s.stepCount + 1)
    (hlc : s'.localC = s.localC) (hV : s'.V = s.V) (hA : s'.A = s.A)
    (hP : ∀ o, (s.P o).seq ≤ (s'.P o).seq)
    (hact : h'.activeCid = h.activeCid) (hcc : h'.counterCall = h.counterCall)
    (hpw : ∀ o y, y ≤ (s.P o).seq → h'.pWinAt o y = h.pWinAt o y)
    (hvo : h'.vOwner = h.vOwner) (hvst : h'.vWriteStep = h.vWriteStep)
    (hvat : h'.vWriteAtStep = h.vWriteAtStep)
    (haW : h'.aWrittenVal = h.aWrittenVal) (hrS : h'.rSetTrueBy = h.rSetTrueBy)
    (hpc_step : ∀ q, s'.pc q = .idle ↔ s.pc q = .idle)
    (hch_ne : ∀ u, u ≠ cid → h'.callHist u = h.callHist u)
    (hch_ci : ∀ w, (h'.callHist w).ci = (h.callHist w).ci)
    (hch_5 : ∀ w, (h'.callHist w).seq5 = (h.callHist w).seq5)
    (hch_nv : ∀ w, (h'.callHist w).newVal = (h.callHist w).newVal)
    (hch_d13 : ∀ w, (h.callHist w).didL13 = true → (h'.callHist w).didL13 = true)
    (hch_15_cid : (h'.callHist cid).seq15Read ≤ (s'.P s.calls[cid].obj).seq)
    (hch_t20 : (h'.callHist cid).t20Enter.isSome = true →
      ∃ t20, (h'.callHist cid).t20Enter = some t20 ∧ t20 < s'.stepCount)
    (hpc_other : ∀ q, q ≠ p → s'.pc q = s.pc q) (hpc_p : pcHistInv s' h' p)
    (hpReg : ∀ o : Fin m, 1 ≤ (s'.P o).seq → PRegInvAt s' h' o)
    (hrReg : ∀ r : Fin n, 1 ≤ (s'.R r).c → (s'.R r).ret = true → RRegInvAt s' h' r) :
    HistInv initVal s' h' :=
  histInv_advance_sameCalls hi hsim' hvsp hcalls hstep hlc hact hcc hpc_step
    (fun cid' _ => hch_ci cid') (fun _ _ _ => by rw [hrS])
    (fun t ht => by rw [hvat] at ht; have := hi.vWriteAt_lt t ht; omega)
    (calls_meta_sameV_of_cid hi hcid hend hci1 hcalls hstep hV hP hlc hcc hvo hvst hvat
      hch_ne (hch_ci cid) (hch_5 cid) (fun w _ => hch_nv w) hch_15_cid hch_t20)
    (fun q => by
      by_cases hqp : q = p
      · rcases hqp with rfl; exact hpc_p
      · exact pcHistInv_other_sameCalls hi hqp hcid hp (hpc_other q hqp) hcalls (by omega)
          hlc hA hact hcc haW hP (fun o' y _ _ hy => hpw o' y hy) hch_ne
          (fun w hd => ⟨hch_ci w, hch_5 w, hch_nv w, hch_d13 w hd⟩))
    hpReg
    (aReg_ok_mono hi (by simp [hcalls]) hA haW (fun _ _ _ _ => by rw [hcc]) (fun k _ => hch_nv k))
    hrReg
    (vReg_ok_mono hi (by simp [hcalls]) (by omega) hV hvo hvst
      (fun _ _ => by rw [hvat])
      (fun o' y _ _ hyV => hpw o' y (le_trans hyV (hi.vSeq_le_pSeq o')))
      (fun w _ hd => ⟨by simp [hcalls], by simp [hcalls], by simp [hcalls],
        hch_ci w, hch_5 w, hch_nv w, hch_d13 w hd⟩)
      (fun _ _ _ _ => by rw [hcc]) (fun _ _ _ => by rw [haW]))

/-- Specialization of `histInv_advance_sameV_cid` when `P`, `R`, `pOwner`, `pSeq5`, and `pWinAt`
are also unchanged (`casL15`, `casL16`, `casL19` no-write branch). -/
private theorem histInv_advance_samePRV_cid {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s s' : CASSimState m n Val} {h h' : AuxHist m n Val} (hi : HistInv initVal s h)
    {p : Fin n} {cid : ℕ} (hcid : cid < s.calls.length) (hp : s.calls[cid].proc = p)
    (hend : s.calls[cid].endStep = none) (hci1 : 1 ≤ (h.callHist cid).ci) (hsim' : SimInv s')
    (hcalls : s'.calls = s.calls) (hstep : s'.stepCount = s.stepCount + 1)
    (hlc : s'.localC = s.localC) (hP : s'.P = s.P) (hV : s'.V = s.V) (hA : s'.A = s.A)
    (hact : h'.activeCid = h.activeCid) (hcc : h'.counterCall = h.counterCall)
    (hpO : h'.pOwner = h.pOwner) (hp5 : h'.pSeq5 = h.pSeq5) (hpW : h'.pWinAt = h.pWinAt)
    (hvo : h'.vOwner = h.vOwner) (hvst : h'.vWriteStep = h.vWriteStep)
    (hvat : h'.vWriteAtStep = h.vWriteAtStep) (haW : h'.aWrittenVal = h.aWrittenVal)
    (hrS : h'.rSetTrueBy = h.rSetTrueBy) (hpc_step : ∀ q, s'.pc q = .idle ↔ s.pc q = .idle)
    (hch_ne : ∀ u, u ≠ cid → h'.callHist u = h.callHist u) (hch_ci : ∀ w, (h'.callHist w).ci = (h.callHist w).ci)
    (hch_5 : ∀ w, (h'.callHist w).seq5 = (h.callHist w).seq5)
    (hch_nv : ∀ w, (h'.callHist w).newVal = (h.callHist w).newVal)
    (hch_d13 : ∀ w, (h.callHist w).didL13 = true → (h'.callHist w).didL13 = true)
    (hch_15_cid : (h'.callHist cid).seq15Read ≤ (s'.P s.calls[cid].obj).seq)
    (hch_t20 : (h'.callHist cid).t20Enter.isSome = true →
      ∃ t20, (h'.callHist cid).t20Enter = some t20 ∧ t20 < s'.stepCount)
    (hpc_other : ∀ q, q ≠ p → s'.pc q = s.pc q) (hpc_p : pcHistInv s' h' p)
    (hrReg : ∀ r : Fin n, 1 ≤ (s'.R r).c → (s'.R r).ret = true → RRegInvAt s' h' r) :
    HistInv initVal s' h' :=
  histInv_advance_sameV_cid hi hcid hp hend hci1 hsim' (fun o => by rw [hV, hP]; exact hi.vSeq_le_pSeq o)
    hcalls hstep hlc hV hA (fun o => by rw [hP]) hact hcc (fun _ _ _ => by rw [hpW])
    hvo hvst hvat haW hrS hpc_step hch_ne hch_ci hch_5 hch_nv hch_d13 hch_15_cid hch_t20
    hpc_other hpc_p (pReg_ok_mono_sameCalls hi hcalls hP hpO hp5 hpW hcc hch_ci hch_5 hch_d13) hrReg

private def casL11State {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (p : Fin n)
    (cid : ℕ) (o : Fin m) (b : Val) (seq5 ci : ℕ) : CASSimState m n Val :=
  { s with
    A := Function.update s.A p ⟨ci, b⟩,
    pc := Function.update s.pc p (.casL12 cid o seq5 ci),
    stepCount := s.stepCount + 1 }

private def casL11Hist {m n : ℕ} {Val : Type} (h : AuxHist m n Val) (p : Fin n)
    (ci : ℕ) (b : Val) : AuxHist m n Val :=
  { h with
    aWrittenVal := Function.update h.aWrittenVal p (Function.update (h.aWrittenVal p) ci b) }

/-- Helper: preserve `HistInv` across `.advance p` from `.casL11`. -/
private theorem histInv_step_casL11 {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (cid : ℕ) (o : Fin m) (b : Val) (seq5 ci : ℕ)
    (hpc : s.pc p = .casL11 cid o b seq5 ci)
    (hsim' : SimInv (casL11State s p cid o b seq5 ci)) :
    HistInv initVal (casL11State s p cid o b seq5 ci) (casL11Hist h p ci b) := by
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, ha, hp, ho, he, hac, hci1, hcl, hci, h5, hnv, h13, h14, h15z, ht20, hccq⟩
  have haw_same : ∀ w (hw : w < s.calls.length), (h.callHist w).didL13 = true →
      1 ≤ (h.callHist w).ci →
      (casL11Hist h p ci b).aWrittenVal s.calls[w].proc (h.callHist w).ci =
        h.aWrittenVal s.calls[w].proc (h.callHist w).ci := by
    intro w hw hw13 hw1
    rcases proc_ci_ne_of_didL13_false hi hccq h13 hw hw13 hw1 with hnp | hnc
    · simp [casL11Hist, Function.update_of_ne hnp]
    · by_cases hr : s.calls[w].proc = p
      · rw [hr]; simp [casL11Hist, Function.update_self, Function.update_of_ne hnc]
      · simp [casL11Hist, Function.update_of_ne hr]
  refine histInv_advance_sameCalls hi hsim' hi.vSeq_le_pSeq rfl rfl rfl rfl rfl
    (fun q => by by_cases hqp : q = p <;> simp [casL11State, Function.update_of_ne, hqp, hpc])
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun t ht => by dsimp only [casL11State]; have := hi.vWriteAt_lt t ht; omega)
    (calls_meta_sameV_of_cid hi hcid he (by omega) rfl rfl rfl (fun _ => le_rfl) rfl rfl rfl rfl
      rfl (fun _ _ => rfl) rfl rfl (fun _ _ => rfl)
      (by simp [casL11State]; exact (hi.calls_meta cid hcid).2.2.1)
      (fun hs => by
        obtain ⟨t20, ht, hlt⟩ := (hi.calls_meta cid hcid).2.2.2.2.1 hs
        exact ⟨t20, ht, by dsimp only [casL11State]; omega⟩))
    (fun q => by
      by_cases hqp : q = p
      · rcases hqp with rfl
        unfold pcHistInv; dsimp only [casL11State, casL11Hist]; simp only [Function.update_self]
        exact ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq, by simp [hnv]⟩
      · exact pcHistInv_mono hi (by simp [casL11State, Function.update_of_ne hqp]) le_rfl rfl
          (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => le_rfl) rfl
          (fun _ => le_rfl) (by simp [casL11State, Function.update_of_ne hqp]) (fun _ _ _ _ _ => rfl)
          (fun _ _ hd => ⟨rfl, rfl, rfl, hd, rfl, rfl⟩) (fun w hw hd hw1 => (haw_same w hw hd hw1).symm)
          (fun r c hrc => by
            by_cases hrp : r = p
            · subst hrp; simp [casL11Hist, Function.update_self, Function.update_of_ne (by omega : c ≠ ci)]
            · simp [casL11Hist, Function.update_of_ne hrp]) (by simp [casL11State]))
    (pReg_ok_mono_sameCalls hi rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ hd => hd))
    (fun r hrc => by
      dsimp only [ARegInvAt, casL11State, casL11Hist] at hrc ⊢
      by_cases hrp : r = p
      · subst hrp; simp only [Function.update_self] at hrc ⊢
        exact ⟨trivial, by rw [hccq]; exact hcid, by rw [hccq, hnv]⟩
      · simp only [Function.update_of_ne hrp] at hrc ⊢; exact hi.aReg_ok r hrc)
    (rReg_ok_mono hi le_rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩))
    (vReg_ok_mono hi le_rfl (by simp [casL11State]) rfl rfl rfl (fun _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ _ hd => ⟨rfl, rfl, rfl, rfl, rfl, rfl, hd⟩) (fun _ _ _ _ => rfl)
      (fun w hw hd => by
        by_cases hw0 : (h.callHist w).ci = 0
        · by_cases hrp : s.calls[w].proc = p
          · rw [hrp, hw0]; simp [casL11Hist, Function.update_self, Function.update_of_ne (by omega : 0 ≠ ci)]
          · simp [casL11Hist, Function.update_of_ne hrp]
        · exact haw_same w hw hd (by omega)))

private def casL12State {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (p : Fin n)
    (cid : ℕ) (o : Fin m) (seq5 ci : ℕ) : CASSimState m n Val :=
  { s with
    R := Function.update s.R p ⟨ci, false⟩,
    pc := Function.update s.pc p (.casL13 cid o seq5 ci),
    stepCount := s.stepCount + 1 }

private def casL12Hist {m n : ℕ} {Val : Type} (h : AuxHist m n Val) (p : Fin n)
    (ci : ℕ) : AuxHist m n Val :=
  { h with
    rSetTrueBy := Function.update h.rSetTrueBy p (Function.update (h.rSetTrueBy p) ci none) }

/-- Helper: preserve `HistInv` across `.advance p` from `.casL12`. -/
private theorem histInv_step_casL12 {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (cid : ℕ) (o : Fin m) (seq5 ci : ℕ)
    (hpc : s.pc p = .casL12 cid o seq5 ci)
    (hsim' : SimInv (casL12State s p cid o seq5 ci)) :
    HistInv initVal (casL12State s p cid o seq5 ci) (casL12Hist h p ci) := by
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq, _⟩
  refine histInv_advance_sameCalls hi hsim' hi.vSeq_le_pSeq rfl rfl rfl rfl rfl
    (fun q => by by_cases hqp : q = p <;> simp [casL12State, Function.update_of_ne, hqp, hpc])
    (fun _ _ => rfl)
    (fun r c hlt => by
      by_cases hrp : r = p
      · subst hrp; simp [casL12Hist, Function.update_self, Function.update_of_ne (by omega : c ≠ ci)]
      · simp [casL12Hist, Function.update_of_ne hrp])
    (fun t ht => by dsimp only [casL12State]; have := hi.vWriteAt_lt t ht; omega)
    (calls_meta_sameV_of_cid hi hcid he (by omega) rfl rfl rfl (fun _ => le_rfl) rfl rfl rfl rfl
      rfl (fun _ _ => rfl) rfl rfl (fun _ _ => rfl)
      (by simp [casL12State]; exact (hi.calls_meta cid hcid).2.2.1)
      (fun hs => by
        obtain ⟨t20, ht, hlt⟩ := (hi.calls_meta cid hcid).2.2.2.2.1 hs
        exact ⟨t20, ht, by dsimp only [casL12State]; omega⟩))
    (fun q => by
      by_cases hqp : q = p
      · rcases hqp with rfl
        unfold pcHistInv; dsimp only [casL12State, casL12Hist]; simp only [Function.update_self]
        exact ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq⟩
      · exact pcHistInv_other_sameCalls hi hqp hcid hp (by simp [casL12State, Function.update_of_ne hqp])
          rfl (by dsimp [casL12State]; omega) rfl rfl rfl rfl rfl (fun _ => le_rfl)
          (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ hd => ⟨rfl, rfl, rfl, hd⟩))
    (pReg_ok_mono_sameCalls hi rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ hd => hd))
    (aReg_ok_mono hi le_rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl))
    (fun r hrc hret => by
      dsimp only [RRegInvAt, casL12State, casL12Hist] at hrc hret ⊢
      by_cases hrp : r = p
      · subst hrp; simp [Function.update_self] at hret
      · simp only [Function.update_of_ne hrp] at hrc hret ⊢; exact hi.rReg_ok r hrc hret)
    (vReg_ok_mono hi le_rfl (by simp [casL12State]) rfl rfl rfl (fun _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ _ hd => ⟨rfl, rfl, rfl, rfl, rfl, rfl, hd⟩)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl))

private def casL13State {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (p : Fin n)
    (cid : ℕ) (o : Fin m) (seq5 ci : ℕ) : CASSimState m n Val :=
  let po := s.P o
  let po' := if po.seq ≤ seq5 + 1 then ⟨seq5 + 1, p, ci⟩ else po
  { s with
    P := Function.update s.P o po',
    pc := Function.update s.pc p (.casL14 cid o seq5 ci),
    stepCount := s.stepCount + 1 }

private def casL13Hist {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (cid : ℕ) (o : Fin m) (seq5 : ℕ) : AuxHist m n Val :=
  let callHist' := Function.update h.callHist cid { h.callHist cid with didL13 := true }
  if (s.P o).seq ≤ seq5 + 1 then
    { h with
      callHist := callHist',
      pOwner := Function.update h.pOwner o cid,
      pSeq5 := Function.update h.pSeq5 o seq5 }
  else
    { h with callHist := callHist' }

/-- Helper: preserve `HistInv` across `.advance p` from `.casL13`. -/
private theorem histInv_step_casL13 {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (cid : ℕ) (o : Fin m) (seq5 ci : ℕ)
    (hpc : s.pc p = .casL13 cid o seq5 ci)
    (hsim' : SimInv (casL13State s p cid o seq5 ci)) :
    HistInv initVal (casL13State s p cid o seq5 ci) (casL13Hist s h cid o seq5) := by
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq⟩
  have h5ev : seq5 % 2 = 0 := by have hm := (hi.calls_meta cid hcid).1; rwa [h5] at hm
  have hP_mono : ∀ o', (s.P o').seq ≤ ((casL13State s p cid o seq5 ci).P o').seq := fun o' => by
    dsimp only [casL13State]
    by_cases hoo : o' = o
    · rcases hoo with rfl; simp only [Function.update_self]; split_ifs <;> (simp; try omega)
    · simp [Function.update_of_ne hoo]
  have hch_eq : ∀ u, (casL13Hist s h cid o seq5).callHist u =
      Function.update h.callHist cid { h.callHist cid with didL13 := true } u := fun u => by
    dsimp only [casL13Hist]; split_ifs <;> rfl
  rcases callHist_update_mono hch_eq rfl rfl rfl (fun _ => rfl) with ⟨hch_ne, hch_ci, hch_5, hch_nv, hch_d13⟩
  have hch_15 : ∀ w, ((casL13Hist s h cid o seq5).callHist w).seq15Read = (h.callHist w).seq15Read :=
    fun w => by rw [hch_eq]; by_cases hw : w = cid <;> simp [hw]
  have hs_same : (casL13Hist s h cid o seq5).activeCid = h.activeCid ∧
      (casL13Hist s h cid o seq5).counterCall = h.counterCall ∧
      (casL13Hist s h cid o seq5).pWinAt = h.pWinAt ∧
      (casL13Hist s h cid o seq5).vOwner = h.vOwner ∧
      (casL13Hist s h cid o seq5).vWriteStep = h.vWriteStep ∧
      (casL13Hist s h cid o seq5).vWriteAtStep = h.vWriteAtStep ∧
      (casL13Hist s h cid o seq5).aWrittenVal = h.aWrittenVal ∧
      (casL13Hist s h cid o seq5).rSetTrueBy = h.rSetTrueBy := by
    dsimp only [casL13Hist]; split_ifs <;> simp
  refine histInv_advance_sameV_cid hi hcid hp he (by omega) hsim'
    (fun o' => le_trans (hi.vSeq_le_pSeq o') (hP_mono o')) rfl rfl rfl rfl rfl hP_mono
    hs_same.1 hs_same.2.1 (fun _ _ _ => by rw [hs_same.2.2.1])
    hs_same.2.2.2.1 hs_same.2.2.2.2.1 hs_same.2.2.2.2.2.1 hs_same.2.2.2.2.2.2.1 hs_same.2.2.2.2.2.2.2
    (fun q => by by_cases hqp : q = p <;> simp [casL13State, Function.update_of_ne, hqp, hpc])
    hch_ne hch_ci hch_5 hch_nv hch_d13
    (by rw [hch_15]; exact le_trans (hi.calls_meta cid hcid).2.2.1 (by rw [ho]; exact hP_mono o))
    (fun hs => by
      rw [hch_eq, Function.update_self] at hs ⊢
      obtain ⟨t20, ht, hlt⟩ := (hi.calls_meta cid hcid).2.2.2.2.1 hs
      exact ⟨t20, ht, by dsimp only [casL13State]; omega⟩)
    (fun q hqp => by simp [casL13State, Function.update_of_ne hqp])
    (by
      unfold pcHistInv; dsimp only [casL13State]; simp only [Function.update_self]
      rw [hs_same.1, hs_same.2.1, hch_eq, Function.update_self]
      refine ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, rfl, h14, h15z, ht20, hccq, ?_⟩
      split_ifs <;> (simp; try omega))
    (fun o' hge1 => by
      dsimp only [PRegInvAt]
      by_cases hoo : o' = o
      · rw [hoo] at hge1 ⊢
        by_cases hle : (s.P o).seq ≤ seq5 + 1
        · have hpo' : (casL13Hist s h cid o seq5).pOwner o = cid := by
            dsimp only [casL13Hist]; simp [ite_eq_left hle, Function.update_self]
          have hp5' : (casL13Hist s h cid o seq5).pSeq5 o = seq5 := by
            dsimp only [casL13Hist]; simp [ite_eq_left hle, Function.update_self]
          dsimp only [casL13State]; simp only [Function.update_self, ite_eq_left hle]
          rw [hpo', hp5', hs_same.2.1]
          exact ⟨hcid, hp, ho, hci1, by rw [hch_ci, hci], hccq, by rw [hch_eq, Function.update_self],
            by rw [hch_5, h5], fun _ => by simp, fun hev => by omega⟩
        · exact pReg_ok_mono_sameCalls (s' := casL13State s p cid o seq5 ci)
            (h' := casL13Hist s h cid o seq5) hi rfl (by simp [casL13State, ite_eq_right hle])
            (by simp [casL13Hist, ite_eq_right hle]) (by simp [casL13Hist, ite_eq_right hle])
            hs_same.2.2.1 hs_same.2.1 hch_ci hch_5 hch_d13 o hge1
      · have hP' : (casL13State s p cid o seq5 ci).P o' = s.P o' := by
          simp [casL13State, Function.update_of_ne hoo]
        have ho_eq : (casL13Hist s h cid o seq5).pOwner o' = h.pOwner o' ∧
            (casL13Hist s h cid o seq5).pSeq5 o' = h.pSeq5 o' := by
          dsimp only [casL13Hist]; split_ifs <;> simp [Function.update_of_ne hoo]
        rw [hP'] at hge1
        obtain ⟨hkc, hkp, hko, hcp1, hci', hcc', hd13, hp5', hodd, heven⟩ := hi.pReg_ok o' hge1
        rw [hP', ho_eq.1, ho_eq.2, hs_same.2.2.1, hs_same.2.1]
        exact ⟨hkc, hkp, hko, hcp1, by rw [hch_ci]; exact hci', hcc', hch_d13 _ hd13,
          by rw [hch_5]; exact hp5', hodd, heven⟩)
    (rReg_ok_mono hi le_rfl rfl hs_same.2.2.2.2.2.2.2 (fun _ _ _ _ => by rw [hs_same.2.1])
      (fun _ _ _ _ _ => by rw [hs_same.2.2.1]) (fun k _ => ⟨rfl, hch_5 k, hch_15 k⟩))

private def casL14State {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (p : Fin n)
    (cid : ℕ) (o : Fin m) (seq5 ci : ℕ) : CASSimState m n Val :=
  let po := s.P o
  let po' := if po.seq ≤ seq5 + 2 then { po with seq := seq5 + 2 } else po
  { s with
    P := Function.update s.P o po',
    pc := Function.update s.pc p (.casL15 cid o seq5 ci),
    stepCount := s.stepCount + 1 }

private def casL14Hist {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (cid : ℕ) (o : Fin m) (seq5 : ℕ) : AuxHist m n Val :=
  let callHist' := Function.update h.callHist cid { h.callHist cid with didL14 := true }
  if (s.P o).seq < seq5 + 2 then
    { h with
      callHist := callHist',
      pWinAt := Function.update h.pWinAt o (Function.update (h.pWinAt o) (seq5 + 2) (h.pOwner o)) }
  else
    { h with callHist := callHist' }

/-- Helper: preserve `HistInv` across `.advance p` from `.casL14`. -/
private theorem histInv_step_casL14 {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (cid : ℕ) (o : Fin m) (seq5 ci : ℕ)
    (hpc : s.pc p = .casL14 cid o seq5 ci)
    (hsim' : SimInv (casL14State s p cid o seq5 ci)) :
    HistInv initVal (casL14State s p cid o seq5 ci) (casL14Hist s h cid o seq5) := by
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq, hP5⟩
  have h5ev : seq5 % 2 = 0 := by have hm := (hi.calls_meta cid hcid).1; rwa [h5] at hm
  have hP_mono : ∀ o', (s.P o').seq ≤ ((casL14State s p cid o seq5 ci).P o').seq := fun o' => by
    dsimp only [casL14State]
    by_cases hoo : o' = o
    · rcases hoo with rfl; simp only [Function.update_self]; split_ifs <;> (simp; try omega)
    · simp [Function.update_of_ne hoo]
  have hch_eq : ∀ u, (casL14Hist s h cid o seq5).callHist u =
      Function.update h.callHist cid { h.callHist cid with didL14 := true } u := fun u => by
    dsimp only [casL14Hist]; split_ifs <;> rfl
  have hpw_le : ∀ o' y, y ≤ (s.P o').seq → (casL14Hist s h cid o seq5).pWinAt o' y = h.pWinAt o' y := by
    intro o' y hy; dsimp only [casL14Hist]; split_ifs with hltP
    · by_cases hoo : o' = o
      · rcases hoo with rfl; simp [Function.update_self, Function.update_of_ne (by omega : y ≠ seq5 + 2)]
      · simp [Function.update_of_ne hoo]
    · rfl
  rcases callHist_update_mono hch_eq rfl rfl rfl (fun hd => hd) with
    ⟨hch_ne, hch_ci, hch_5, hch_nv, hch_d13⟩
  have hch_15 : ∀ w, ((casL14Hist s h cid o seq5).callHist w).seq15Read = (h.callHist w).seq15Read :=
    fun w => by rw [hch_eq]; by_cases hw : w = cid <;> simp [hw]
  have hs_same : (casL14Hist s h cid o seq5).activeCid = h.activeCid ∧
      (casL14Hist s h cid o seq5).counterCall = h.counterCall ∧
      (casL14Hist s h cid o seq5).pOwner = h.pOwner ∧
      (casL14Hist s h cid o seq5).pSeq5 = h.pSeq5 ∧
      (casL14Hist s h cid o seq5).vOwner = h.vOwner ∧
      (casL14Hist s h cid o seq5).vWriteStep = h.vWriteStep ∧
      (casL14Hist s h cid o seq5).vWriteAtStep = h.vWriteAtStep ∧
      (casL14Hist s h cid o seq5).aWrittenVal = h.aWrittenVal ∧
      (casL14Hist s h cid o seq5).rSetTrueBy = h.rSetTrueBy := by
    dsimp only [casL14Hist]; split_ifs <;> simp
  refine histInv_advance_sameV_cid hi hcid hp he (by omega) hsim'
    (fun o' => le_trans (hi.vSeq_le_pSeq o') (hP_mono o')) rfl rfl rfl rfl rfl hP_mono
    hs_same.1 hs_same.2.1 hpw_le
    hs_same.2.2.2.2.1 hs_same.2.2.2.2.2.1 hs_same.2.2.2.2.2.2.1
    hs_same.2.2.2.2.2.2.2.1 hs_same.2.2.2.2.2.2.2.2
    (fun q => by by_cases hqp : q = p <;> simp [casL14State, Function.update_of_ne, hqp, hpc])
    hch_ne hch_ci hch_5 hch_nv hch_d13
    (by rw [hch_15]; exact le_trans (hi.calls_meta cid hcid).2.2.1 (by rw [ho]; exact hP_mono o))
    (fun hs => by
      rw [hch_eq, Function.update_self] at hs ⊢
      obtain ⟨t20, ht, hlt⟩ := (hi.calls_meta cid hcid).2.2.2.2.1 hs
      exact ⟨t20, ht, by dsimp only [casL14State]; omega⟩)
    (fun q hqp => by simp [casL14State, Function.update_of_ne hqp])
    (by
      unfold pcHistInv; dsimp only [casL14State]; simp only [Function.update_self]
      rw [hs_same.1, hs_same.2.1, hch_eq, Function.update_self]
      refine ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, rfl, h15z, ht20, hccq, ?_⟩
      split_ifs <;> (try dsimp only) <;> omega)
    (fun o' hge1 => by
      have hpReg_same : ∀ o'' (hge'' : 1 ≤ ((casL14State s p cid o seq5 ci).P o'').seq),
          (casL14State s p cid o seq5 ci).P o'' = s.P o'' →
          PRegInvAt (casL14State s p cid o seq5 ci) (casL14Hist s h cid o seq5) o'' := by
        intro o'' hge'' hP_unch; dsimp only [PRegInvAt]; rw [hP_unch] at hge'' ⊢
        obtain ⟨hkc, hkp, hko, hcp1, hci', hcc', hd13, hp5', hodd, heven⟩ := hi.pReg_ok o'' hge''
        rw [hs_same.2.2.1, hs_same.2.2.2.1, hs_same.2.1]
        exact ⟨hkc, hkp, hko, hcp1, by rw [hch_ci]; exact hci', hcc', hch_d13 _ hd13,
          by rw [hch_5]; exact hp5', hodd, fun hev => by
            obtain ⟨h1, h2, hpw⟩ := heven hev; exact ⟨h1, h2, by rw [hpw_le o'' _ le_rfl, hpw]⟩⟩
      dsimp only [PRegInvAt]
      by_cases hoo : o' = o
      · rw [hoo] at hge1 ⊢
        by_cases hltP : (s.P o).seq < seq5 + 2
        · obtain ⟨hkc, hkp, hko, hcp1, hci', hcc', hd13, hp5', hodd, _⟩ := hi.pReg_ok o (by omega)
          have hp5_eq' : h.pSeq5 o = seq5 := by have h1 := hodd (by omega); omega
          have hP' : (casL14State s p cid o seq5 ci).P o = { s.P o with seq := seq5 + 2 } := by
            dsimp only [casL14State]; simp [Function.update_self, show (s.P o).seq ≤ seq5 + 2 by omega]
          have hpw' : (casL14Hist s h cid o seq5).pWinAt o (seq5 + 2) = h.pOwner o := by
            dsimp only [casL14Hist]; simp [hltP, Function.update_self]
          rw [hP', hs_same.2.2.1, hs_same.2.2.2.1, hs_same.2.1]
          exact ⟨hkc, hkp, hko, hcp1, by rw [hch_ci]; exact hci', hcc', hch_d13 _ hd13,
            by rw [hch_5]; exact hp5', fun ho1 => by dsimp only at ho1; omega,
            fun _ => ⟨by dsimp only; omega, by dsimp only; omega, hpw'⟩⟩
        · refine hpReg_same o hge1 ?_; dsimp only [casL14State]; rw [Function.update_self]
          by_cases hle : (s.P o).seq ≤ seq5 + 2
          · have heqP : (s.P o).seq = seq5 + 2 := by omega
            rw [ite_eq_left hle]; cases hp0 : s.P o; simp only [hp0] at heqP; simp [heqP]
          · simp [ite_eq_right hle]
      · exact hpReg_same o' hge1 (by dsimp only [casL14State]; simp [Function.update_of_ne hoo]))
    (rReg_ok_mono hi le_rfl rfl hs_same.2.2.2.2.2.2.2.2 (fun _ _ _ _ => by rw [hs_same.2.1])
      (fun o' y _ _ hy => hpw_le o' y hy) (fun k _ => ⟨rfl, hch_5 k, hch_15 k⟩))

private def casL15State {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (p : Fin n)
    (cid : ℕ) (o : Fin m) (seq5 ci : ℕ) : CASSimState m n Val :=
  let po := s.P o
  { s with
    pc := Function.update s.pc p (.casL16 cid o seq5 ci po.seq po.pid po.cp),
    stepCount := s.stepCount + 1 }

private def casL15Hist {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (cid : ℕ) (o : Fin m) : AuxHist m n Val :=
  { h with
    callHist := Function.update h.callHist cid { h.callHist cid with seq15Read := (s.P o).seq } }

/-- Helper: preserve `HistInv` across `.advance p` from `.casL15`. -/
private theorem histInv_step_casL15 {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (cid : ℕ) (o : Fin m) (seq5 ci : ℕ)
    (hpc : s.pc p = .casL15 cid o seq5 ci)
    (hsim' : SimInv (casL15State s p cid o seq5 ci)) :
    HistInv initVal (casL15State s p cid o seq5 ci) (casL15Hist s h cid o) := by
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15z, ht20, hccq, hP5⟩
  have hch_eq : ∀ u, (casL15Hist s h cid o).callHist u =
      Function.update h.callHist cid { h.callHist cid with seq15Read := (s.P o).seq } u := fun _ => rfl
  rcases callHist_update_mono hch_eq rfl rfl rfl (fun hd => hd) with ⟨hch_ne, hch_ci, hch_5, hch_nv, hch_d13⟩
  refine histInv_advance_samePRV_cid hi hcid hp he (by omega) hsim' rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl
    (fun q => by by_cases hqp : q = p <;> simp [casL15State, Function.update_of_ne, hqp, hpc])
    hch_ne hch_ci hch_5 hch_nv hch_d13 (by simp [casL15State, casL15Hist, Function.update_self, ho])
    (fun hs => by
      simp [casL15Hist, Function.update_self] at hs ⊢
      obtain ⟨t20, ht, hlt⟩ := (hi.calls_meta cid hcid).2.2.2.2.1 hs
      exact ⟨t20, ht, by dsimp only [casL15State]; omega⟩)
    (fun q hqp => by simp [casL15State, Function.update_of_ne hqp])
    (by
      have hseq15' : ((casL15Hist s h cid o).callHist cid).seq15Read = (s.P o).seq := by
        dsimp only [casL15Hist]; simp [Function.update_self]
      unfold pcHistInv; dsimp only [casL15State]; simp only [Function.update_self]; rw [hseq15']
      refine ⟨hcid, ha, hp, ho, he, hci1, hcl, by rw [hch_ci, hci], by rw [hch_5, h5], hch_d13 cid h13,
        by dsimp only [casL15Hist]; simp [Function.update_self, h14], rfl,
        by dsimp only [casL15Hist]; simpa using ht20, hccq, hP5, fun hev => ?_⟩
      rw [show (casL15Hist s h cid o).counterCall = h.counterCall from rfl,
        show (casL15Hist s h cid o).pWinAt = h.pWinAt from rfl]
      obtain ⟨_, hkp, hko, hcp1, hci', hcc', hd13, _, _, heven⟩ := hi.pReg_ok o (by omega)
      obtain ⟨_, _, hpw⟩ := heven hev
      exact ⟨hcp1, hi.sim.pCp_le_localC o, by rwa [hcc'], by rw [hcc', hpw],
        by simpa [hcc'] using hkp, by simpa [hcc'] using hko, by rw [hcc', hch_ci]; exact hci',
        by rw [hcc', hch_5]; omega, by rw [hcc']; exact hch_d13 _ hd13⟩)
    (fun r hrc hret => by
      dsimp only [casL15State] at hrc hret ⊢
      obtain ⟨jcid, hrj, hj, hk, hobj, heq, hpw⟩ := hi.rReg_ok r hrc hret
      have hne : jcid ≠ cid := by intro hjeq; subst hjeq; rw [h15z] at heq; omega
      exact ⟨jcid, hrj, hj, hk, hobj, by rw [hch_ne jcid hne, hch_5]; exact heq,
        by rw [hch_ne jcid hne]; exact hpw⟩)

private def casL16State {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (p : Fin n)
    (cid : ℕ) (o : Fin m) (seq5 ci seq15 : ℕ) (pid15 : Fin n) (cp15 : ℕ) :
    CASSimState m n Val :=
  let ap := s.A pid15
  let pc' :=
    if seq15 % 2 = 0 ∧ cp15 = ap.c then
      .casL18 cid o seq5 ci seq15 pid15 cp15 ap.c ap.val
    else
      .casL20 cid o seq5 ci
  { s with pc := Function.update s.pc p pc', stepCount := s.stepCount + 1 }

private def casL16Hist {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (cid : ℕ) (seq15 : ℕ) (pid15 : Fin n) (cp15 : ℕ) : AuxHist m n Val :=
  if seq15 % 2 = 0 ∧ cp15 = (s.A pid15).c then
    h
  else
    { h with
      callHist := Function.update h.callHist cid { h.callHist cid with t20Enter := some s.stepCount } }

/-- Helper: preserve `HistInv` across `.advance p` from `.casL16`. -/
private theorem histInv_step_casL16 {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (cid : ℕ) (o : Fin m) (seq5 ci seq15 : ℕ) (pid15 : Fin n) (cp15 : ℕ)
    (hpc : s.pc p = .casL16 cid o seq5 ci seq15 pid15 cp15)
    (hsim' : SimInv (casL16State s p cid o seq5 ci seq15 pid15 cp15)) :
    HistInv initVal (casL16State s p cid o seq5 ci seq15 pid15 cp15)
      (casL16Hist s h cid seq15 pid15 cp15) := by
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15, ht20, hccq, hs15, hwin⟩
  have hch_eq : ∀ u, (casL16Hist s h cid seq15 pid15 cp15).callHist u =
      Function.update h.callHist cid (if seq15 % 2 = 0 ∧ cp15 = (s.A pid15).c then
        h.callHist cid else { h.callHist cid with t20Enter := some s.stepCount }) u := fun u => by
    dsimp only [casL16Hist]; split_ifs <;> simp
  rcases callHist_update_mono hch_eq (by split_ifs <;> rfl) (by split_ifs <;> rfl)
    (by split_ifs <;> rfl) (fun hd => by split_ifs <;> exact hd) with
    ⟨hch_ne, hch_ci, hch_5, hch_nv, hch_d13⟩
  have hch_15 : ∀ w, ((casL16Hist s h cid seq15 pid15 cp15).callHist w).seq15Read = (h.callHist w).seq15Read :=
    fun w => by
      rw [hch_eq]; by_cases hw : w = cid
      · simp [hw]; split_ifs <;> rfl
      · simp [hw]
  have hs_same : (casL16Hist s h cid seq15 pid15 cp15).activeCid = h.activeCid ∧
      (casL16Hist s h cid seq15 pid15 cp15).counterCall = h.counterCall ∧
      (casL16Hist s h cid seq15 pid15 cp15).pOwner = h.pOwner ∧
      (casL16Hist s h cid seq15 pid15 cp15).pSeq5 = h.pSeq5 ∧
      (casL16Hist s h cid seq15 pid15 cp15).pWinAt = h.pWinAt ∧
      (casL16Hist s h cid seq15 pid15 cp15).vOwner = h.vOwner ∧
      (casL16Hist s h cid seq15 pid15 cp15).vWriteStep = h.vWriteStep ∧
      (casL16Hist s h cid seq15 pid15 cp15).vWriteAtStep = h.vWriteAtStep ∧
      (casL16Hist s h cid seq15 pid15 cp15).aWrittenVal = h.aWrittenVal ∧
      (casL16Hist s h cid seq15 pid15 cp15).rSetTrueBy = h.rSetTrueBy := by
    dsimp only [casL16Hist]; split_ifs <;> simp
  refine histInv_advance_samePRV_cid hi hcid hp he (by omega) hsim' rfl rfl rfl rfl rfl rfl
    hs_same.1 hs_same.2.1 hs_same.2.2.1 hs_same.2.2.2.1 hs_same.2.2.2.2.1
    hs_same.2.2.2.2.2.1 hs_same.2.2.2.2.2.2.1 hs_same.2.2.2.2.2.2.2.1
    hs_same.2.2.2.2.2.2.2.2.1 hs_same.2.2.2.2.2.2.2.2.2
    (fun q => by
      dsimp only [casL16State]; by_cases hqp : q = p
      · rcases hqp with rfl; rw [Function.update_self, hpc]; split_ifs <;> simp
      · simp [Function.update_of_ne hqp])
    hch_ne hch_ci hch_5 hch_nv hch_d13 (by rw [hch_15]; exact (hi.calls_meta cid hcid).2.2.1)
    (fun hs => by
      dsimp only [casL16Hist] at hs ⊢; split_ifs at hs ⊢
      · obtain ⟨t20, ht, hlt⟩ := (hi.calls_meta cid hcid).2.2.2.2.1 hs
        exact ⟨t20, ht, by dsimp only [casL16State]; omega⟩
      · simp only [Function.update_self] at hs ⊢; exact ⟨s.stepCount, rfl, by dsimp only [casL16State]; omega⟩)
    (fun q hqp => by simp [casL16State, Function.update_of_ne hqp])
    (by
      unfold pcHistInv; dsimp only [casL16State]; rw [Function.update_self]
      by_cases hbr : seq15 % 2 = 0 ∧ cp15 = (s.A pid15).c
      · rw [ite_eq_left hbr]; dsimp only [casL16Hist]; rw [ite_eq_left hbr]
        obtain ⟨hcp1, hcp2, hk, hw, hkp, hko, hkci, hk5, hk13⟩ := hwin hbr.1
        obtain ⟨hvalA, _, hvalN⟩ := hi.aReg_ok pid15 (by omega)
        have hca_eq : (s.A pid15).c = cp15 := hbr.2.symm; rw [hca_eq] at hvalN
        exact ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15, ht20, hccq, hs15, hbr.1,
          hca_eq, hk, hcp1, hcp2, hw, hkp, hko, hkci, hk5, hk13, hvalA, hvalN⟩
      · rw [ite_eq_right hbr]; dsimp only [casL16Hist]; rw [ite_eq_right hbr]
        refine ⟨hcid, ha, hp, ho, he, hci1, hcl, by simp [Function.update_self, hci],
          by simp [Function.update_self, h5], by simp [Function.update_self, h13],
          by simp [Function.update_self, h14], hccq, by simp [Function.update_self, h15, hs15],
          by simp [Function.update_self], fun t20 ht => ?_⟩
        simp [Function.update_self] at ht; cases ht; exact Nat.lt_succ_self _)
    (rReg_ok_mono hi le_rfl rfl hs_same.2.2.2.2.2.2.2.2.2 (fun _ _ _ _ => by rw [hs_same.2.1])
      (fun _ _ _ _ _ => by rw [hs_same.2.2.2.2.1]) (fun k _ => ⟨rfl, hch_5 k, hch_15 k⟩))

private def casL18State {m n : ℕ} {Val : Type} (useStrict : Bool) (s : CASSimState m n Val)
    (p : Fin n) (cid : ℕ) (o : Fin m) (seq5 ci seq15 : ℕ) (pid15 : Fin n) (ca16 : ℕ)
    (val16 : Val) : CASSimState m n Val :=
  let rp := s.R pid15
  let cond := if useStrict then rp.c < ca16 else rp.c ≤ ca16
  let rp' := if cond then ⟨ca16, true⟩ else rp
  { s with
    R := Function.update s.R pid15 rp',
    pc := Function.update s.pc p (.casL19 cid o seq5 ci seq15 val16),
    stepCount := s.stepCount + 1 }

private def casL18Hist {m n : ℕ} {Val : Type} (useStrict : Bool) (s : CASSimState m n Val)
    (h : AuxHist m n Val) (cid : ℕ) (pid15 : Fin n) (ca16 : ℕ) : AuxHist m n Val :=
  let rp := s.R pid15
  let cond := if useStrict then rp.c < ca16 else rp.c ≤ ca16
  if cond then
    { h with
      rSetTrueBy := Function.update h.rSetTrueBy pid15
        (Function.update (h.rSetTrueBy pid15) ca16 (some cid)) }
  else
    h

/-- Helper: preserve `HistInv` across `.advance p` from `.casL18`. -/
private theorem histInv_step_casL18 {m n : ℕ} {Val : Type} (useStrict : Bool)
    {initVal : Fin m → Val} {s : CASSimState m n Val} {h : AuxHist m n Val}
    (hi : HistInv initVal s h)
    (p : Fin n) (cid : ℕ) (o : Fin m) (seq5 ci seq15 : ℕ) (pid15 : Fin n) (cp15 ca16 : ℕ)
    (val16 : Val) (hpc : s.pc p = .casL18 cid o seq5 ci seq15 pid15 cp15 ca16 val16)
    (hsim' : SimInv (casL18State useStrict s p cid o seq5 ci seq15 pid15 ca16 val16)) :
    HistInv initVal (casL18State useStrict s p cid o seq5 ci seq15 pid15 ca16 val16)
      (casL18Hist useStrict s h cid pid15 ca16) := by
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15, ht20, hccq,
    hs15, hev, hca, hk, hcp1, hcp2, hw, hkp, hko, hkci, hk5, hk13, hvalA, hvalN⟩
  have hh_same : (casL18Hist useStrict s h cid pid15 ca16).callHist = h.callHist ∧
      (casL18Hist useStrict s h cid pid15 ca16).activeCid = h.activeCid ∧
      (casL18Hist useStrict s h cid pid15 ca16).counterCall = h.counterCall ∧
      (casL18Hist useStrict s h cid pid15 ca16).pOwner = h.pOwner ∧
      (casL18Hist useStrict s h cid pid15 ca16).pSeq5 = h.pSeq5 ∧
      (casL18Hist useStrict s h cid pid15 ca16).pWinAt = h.pWinAt ∧
      (casL18Hist useStrict s h cid pid15 ca16).vOwner = h.vOwner ∧
      (casL18Hist useStrict s h cid pid15 ca16).vWriteStep = h.vWriteStep ∧
      (casL18Hist useStrict s h cid pid15 ca16).vWriteAtStep = h.vWriteAtStep ∧
      (casL18Hist useStrict s h cid pid15 ca16).aWrittenVal = h.aWrittenVal := by
    dsimp only [casL18Hist]; split_ifs <;> simp
  refine histInv_advance_sameCalls hi hsim' hi.vSeq_le_pSeq rfl rfl rfl hh_same.2.1 hh_same.2.2.1
    (fun q => by by_cases hqp : q = p <;> simp [casL18State, Function.update_of_ne, hqp, hpc])
    (fun _ _ => by rw [hh_same.1])
    (fun r c hlt => by
      dsimp only [casL18Hist]
      by_cases hcond : (if useStrict then (s.R pid15).c < ca16 else (s.R pid15).c ≤ ca16)
      · simp only [hcond, ite_true]
        by_cases hrp : r = pid15
        · rw [hrp] at hlt ⊢
          simp [Function.update_self, Function.update_of_ne (by omega : c ≠ ca16)]
        · simp [Function.update_of_ne hrp]
      · simp only [hcond, ite_false])
    (fun t ht => by
      rw [hh_same.2.2.2.2.2.2.2.2.1] at ht; dsimp only [casL18State]; have := hi.vWriteAt_lt t ht; omega)
    (calls_meta_sameV_of_cid hi hcid he (by omega) rfl rfl rfl (fun _ => le_rfl) rfl hh_same.2.2.1
      hh_same.2.2.2.2.2.2.1 hh_same.2.2.2.2.2.2.2.1 hh_same.2.2.2.2.2.2.2.2.1
      (fun u _ => by rw [hh_same.1]) (by rw [hh_same.1]) (by rw [hh_same.1])
      (fun _ _ => by rw [hh_same.1]) (by rw [hh_same.1]; exact (hi.calls_meta cid hcid).2.2.1)
      (fun hs => by
        rw [hh_same.1] at hs ⊢
        obtain ⟨t20, ht, hlt⟩ := (hi.calls_meta cid hcid).2.2.2.2.1 hs
        exact ⟨t20, ht, by dsimp only [casL18State]; omega⟩))
    (fun q => by
      by_cases hqp : q = p
      · rcases hqp with rfl
        unfold pcHistInv; dsimp only [casL18State]; simp only [Function.update_self]
        rw [hh_same.1, hh_same.2.1, hh_same.2.2.1, hh_same.2.2.2.2.2.1, hh_same.2.2.2.2.2.2.2.2.2]
        refine ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15, ht20, hccq, hs15, hev,
          by rwa [← hw], by simp only [← hw]; exact hko, by simp only [← hw, hkci]; exact hcp1,
          by simp only [← hw, hkp, hkci], by simp only [← hw]; exact hk5,
          by simp only [← hw]; exact hk13, by simp only [← hw]; exact hvalN,
          by simp only [← hw, hkp, hkci]; rw [← hca]; exact hvalA⟩
      · exact pcHistInv_other_sameCalls hi hqp hcid hp (by simp [casL18State, Function.update_of_ne hqp])
          rfl (by dsimp [casL18State]; omega) rfl rfl hh_same.2.1 hh_same.2.2.1
          hh_same.2.2.2.2.2.2.2.2.2 (fun _ => le_rfl)
          (fun _ _ _ _ _ => by rw [hh_same.2.2.2.2.2.1]) (fun _ _ => by rw [hh_same.1])
          (fun _ hd => by rw [hh_same.1]; exact ⟨rfl, rfl, rfl, hd⟩))
    (pReg_ok_mono_sameCalls hi rfl rfl hh_same.2.2.2.1 hh_same.2.2.2.2.1 hh_same.2.2.2.2.2.1
      hh_same.2.2.1 (fun _ => by rw [hh_same.1]) (fun _ => by rw [hh_same.1])
      (fun _ hd => by rw [hh_same.1]; exact hd))
    (aReg_ok_mono hi le_rfl rfl hh_same.2.2.2.2.2.2.2.2.2
      (fun _ _ _ _ => by rw [hh_same.2.2.1]) (fun _ _ => by rw [hh_same.1]))
    (fun r hrc hret => by
      dsimp only [RRegInvAt, casL18State, casL18Hist] at hrc hret ⊢
      by_cases hcond : (if useStrict then (s.R pid15).c < ca16 else (s.R pid15).c ≤ ca16)
      · simp only [hcond, ite_true] at hrc hret ⊢
        by_cases hrp : r = pid15
        · rw [hrp] at hrc hret ⊢; simp only [Function.update_self] at hrc hret ⊢
          refine ⟨cid, by simp, hcid, by rw [hca]; exact hk,
            by rw [ho]; simp only [hca, hko], by rw [h15]; simp only [hca, hk5],
            by simp only [hca, hko, h15]; exact hw⟩
        · simp only [Function.update_of_ne hrp] at hrc hret ⊢; exact hi.rReg_ok r hrc hret
      · simp only [hcond, ite_false, Function.update_eq_self] at hrc hret ⊢
        exact hi.rReg_ok r hrc hret)
    (vReg_ok_mono hi le_rfl (by simp [casL18State]) rfl hh_same.2.2.2.2.2.2.1
      hh_same.2.2.2.2.2.2.2.1 (fun _ _ => by rw [hh_same.2.2.2.2.2.2.2.2.1])
      (fun _ _ _ _ _ => by rw [hh_same.2.2.2.2.2.1])
      (fun _ _ hd => by rw [hh_same.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hd⟩)
      (fun _ _ _ _ => by rw [hh_same.2.2.1])
      (fun _ _ _ => by rw [hh_same.2.2.2.2.2.2.2.2.2]))

private def casL19State {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (p : Fin n)
    (cid : ℕ) (o : Fin m) (seq5 ci seq15 : ℕ) (val16 : Val) : CASSimState m n Val :=
  let vo := s.V o
  let vo' := if vo.seq ≤ seq15 then ⟨seq15, val16⟩ else vo
  { s with
    V := Function.update s.V o vo',
    pc := Function.update s.pc p (.casL20 cid o seq5 ci),
    stepCount := s.stepCount + 1 }

private def casL19Hist {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (cid : ℕ) (o : Fin m) (seq15 : ℕ) : AuxHist m n Val :=
  let callHist' := Function.update h.callHist cid { h.callHist cid with t20Enter := some s.stepCount }
  if (s.V o).seq < seq15 then
    let w := h.pWinAt o seq15
    { h with
      callHist := callHist',
      vOwner := Function.update h.vOwner o (Function.update (h.vOwner o) seq15 w),
      vWriteStep := Function.update h.vWriteStep o
        (Function.update (h.vWriteStep o) seq15 s.stepCount),
      vWriteAtStep := Function.update h.vWriteAtStep s.stepCount (some (o, seq15)) }
  else
    { h with callHist := callHist' }

/-- Helper: preserve `HistInv` across `.advance p` from `.casL19`. -/
private theorem histInv_step_casL19 {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (cid : ℕ) (o : Fin m) (seq5 ci seq15 : ℕ) (val16 : Val)
    (hpc : s.pc p = .casL19 cid o seq5 ci seq15 val16)
    (hsim' : SimInv (casL19State s p cid o seq5 ci seq15 val16)) :
    HistInv initVal (casL19State s p cid o seq5 ci seq15 val16) (casL19Hist s h cid o seq15) := by
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, h15, ht20, hccq,
    hs15, h15ev, hw, wo, wci1, wcc, w5, w13, wnv, wA⟩
  have h15_le_P : seq15 ≤ (s.P o).seq := by
    have hm := (hi.calls_meta cid hcid).2.2.1; rwa [h15, ho] at hm
  have hch_eq : ∀ u, (casL19Hist s h cid o seq15).callHist u =
      Function.update h.callHist cid { h.callHist cid with t20Enter := some s.stepCount } u := by
    intro u; dsimp only [casL19Hist]; split_ifs <;> rfl
  rcases callHist_update_mono hch_eq rfl rfl rfl (fun hd => hd) with
    ⟨hch_ne, hch_ci, hch_5, hch_nv, hch_d13⟩
  have hch_15 : ∀ u, ((casL19Hist s h cid o seq15).callHist u).seq15Read =
      (h.callHist u).seq15Read := fun u => by rw [hch_eq]; by_cases hu : u = cid <;> simp [hu]
  have h_unch : (casL19Hist s h cid o seq15).activeCid = h.activeCid ∧
      (casL19Hist s h cid o seq15).counterCall = h.counterCall ∧
      (casL19Hist s h cid o seq15).pOwner = h.pOwner ∧
      (casL19Hist s h cid o seq15).pSeq5 = h.pSeq5 ∧
      (casL19Hist s h cid o seq15).pWinAt = h.pWinAt ∧
      (casL19Hist s h cid o seq15).aWrittenVal = h.aWrittenVal ∧
      (casL19Hist s h cid o seq15).rSetTrueBy = h.rSetTrueBy := by
    dsimp only [casL19Hist]; split_ifs <;> simp
  have hpc_p : pcHistInv (casL19State s p cid o seq5 ci seq15 val16)
      (casL19Hist s h cid o seq15) p := by
    unfold pcHistInv; dsimp only [casL19State]; simp only [Function.update_self]
    rw [h_unch.1, h_unch.2.1]
    refine ⟨hcid, ha, hp, ho, he, hci1, hcl, by rw [hch_ci, hci], by rw [hch_5, h5],
      hch_d13 cid h13, by rw [hch_eq, Function.update_self]; exact h14, hccq,
      by rw [hch_15, h15]; exact hs15, by simp [hch_eq], fun t20 ht => ?_⟩
    rw [hch_eq, Function.update_self] at ht; cases ht; exact Nat.lt_succ_self _
  have hpc_all : ∀ q, pcHistInv (casL19State s p cid o seq5 ci seq15 val16)
      (casL19Hist s h cid o seq15) q := fun q => by
    by_cases hqp : q = p
    · rcases hqp with rfl; exact hpc_p
    · exact pcHistInv_other_sameCalls hi hqp hcid hp (by simp [casL19State, Function.update_of_ne hqp])
        rfl (by dsimp [casL19State]; omega) rfl rfl h_unch.1 h_unch.2.1 h_unch.2.2.2.2.2.1 (fun _ => le_rfl)
        (fun _ _ _ _ _ => by rw [h_unch.2.2.2.2.1]) hch_ne
        (fun w hd => ⟨hch_ci w, hch_5 w, hch_nv w, hch_d13 w hd⟩)
  by_cases hltV : (s.V o).seq < seq15
  · have hP_bd := hi.sim.pSeq_le_vSeq_add_two o
    have hVev := hi.sim.vSeq_even o
    have hseq15_eq : seq15 = (s.V o).seq + 2 := by omega
    have hV_update : (casL19State s p cid o seq5 ci seq15 val16).V o = ⟨seq15, val16⟩ := by
      dsimp only [casL19State]; simp [Function.update_self, show (s.V o).seq ≤ seq15 by omega]
    have hVo_ne : ∀ o', o' ≠ o →
        (casL19State s p cid o seq5 ci seq15 val16).V o' = s.V o' := by
      intro o' hne; dsimp only [casL19State]; simp [Function.update_of_ne hne]
    have hV_mono : ∀ o', (s.V o').seq ≤ ((casL19State s p cid o seq5 ci seq15 val16).V o').seq :=
      fun o' => by by_cases hoo : o' = o <;> simp [hoo, hV_update, hVo_ne]; omega
    have hv_old_entry : ∀ o' y, y ≤ (s.V o').seq →
        (casL19Hist s h cid o seq15).vOwner o' y = h.vOwner o' y ∧
        (casL19Hist s h cid o seq15).vWriteStep o' y = h.vWriteStep o' y := by
      intro o' y hy; dsimp only [casL19Hist]; rw [ite_eq_left hltV]
      by_cases hoo : o' = o
      · subst hoo; simp [Function.update_self, Function.update_of_ne (by omega : y ≠ seq15)]
      · simp [Function.update_of_ne hoo]
    have hvat_old : ∀ t, t < s.stepCount →
        (casL19Hist s h cid o seq15).vWriteAtStep t = h.vWriteAtStep t := fun t ht => by
      dsimp only [casL19Hist]; rw [ite_eq_left hltV]; exact Function.update_of_ne (by omega : t ≠ s.stepCount) _ _
    refine histInv_advance_sameCalls hi hsim'
      (fun o' => by
        by_cases hoo : o' = o
        · rw [hoo, hV_update]; exact h15_le_P
        · rw [hVo_ne o' hoo]; exact hi.vSeq_le_pSeq o')
      rfl rfl rfl h_unch.1 h_unch.2.1
      (fun q => by by_cases hqp : q = p <;> simp [casL19State, Function.update_of_ne, hqp, hpc])
      (fun u _ => hch_ci u) (fun _ _ _ => by rw [h_unch.2.2.2.2.2.2])
      (fun t ht => by
        dsimp only [casL19Hist] at ht; rw [ite_eq_left hltV] at ht; dsimp only at ht
        dsimp only [casL19State]; by_cases hteq : t = s.stepCount
        · omega
        · rw [Function.update_of_ne hteq] at ht; have := hi.vWriteAt_lt t ht; omega)
      (fun i hii => by
        by_cases hic : i = cid
        · subst hic; dsimp only [casL19State] at hii ⊢
          obtain ⟨h5e, h5V, h15P, hwin, _, _, hrd, h0, h1⟩ := hi.calls_meta i hcid
          have hexp : expectedVal initVal (casL19Hist s h i o seq15) s.calls[i].obj (h.callHist i).seq5 =
              expectedVal initVal h s.calls[i].obj (h.callHist i).seq5 :=
            expectedVal_of_eq (fun _ => by simp only [ho]; exact (hv_old_entry o _ (by simpa [ho] using h5V)).1)
              (fun _ => hch_nv _)
          dsimp only [CallMetaAt]
          rw [hch_5, hch_15, hch_ci, hexp, h_unch.2.1]
          refine ⟨h5e, le_trans h5V (hV_mono _), h15P, fun y hy2 hye hyV => ?_,
            fun _ => ⟨s.stepCount, by rw [hch_eq, Function.update_self], Nat.lt_succ_self _⟩,
            fun hbad => by have hbad' : s.calls[i].endStep.isSome = true := hbad; simp [he] at hbad',
            fun hop => by obtain ⟨hc0, _⟩ := hrd hop; omega, fun hc0 => by omega, fun h1' => ?_⟩
          · simp only [ho] at hyV ⊢
            by_cases hyold : y ≤ (s.V o).seq
            · rw [(hv_old_entry o y hyold).2]; simpa only [ho] using hwin y hy2 hye (by simpa only [ho] using hyold)
            · have hy_eq : y = seq15 := by
                simp only [Function.update_self, show (s.V o).seq ≤ seq15 by omega, ite_true] at hyV; omega
              rw [hy_eq, show (casL19Hist s h i o seq15).vWriteStep o seq15 = s.stepCount by
                dsimp only [casL19Hist]; rw [ite_eq_left hltV]; simp [Function.update_self]]
              have := hi.calls_start_lt i hcid; constructor <;> intro hbad <;> (rw [h5] at *; omega)
          · obtain ⟨hcl', hcc', hex, hcas, _⟩ := h1 h1'
            exact ⟨hcl', hcc', hex, fun a b hop => by
              obtain ⟨h1a, hne, hnv⟩ := hcas a b hop; exact ⟨h1a, hne, by rw [hch_nv i]; exact hnv⟩,
              fun hbad => by have hbad' : s.calls[i].endStep.isSome = true := hbad; simp [he] at hbad'⟩
        · refine calls_meta_old_of_step hi hii hii rfl (hch_ne i hic) (by simp [casL19State])
            hV_mono (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ => by rw [h_unch.2.1])
            (fun o' y _ _ hyV => (hv_old_entry o' y hyV).2)
            (fun o' y hy2 hye hyLt hyV' => by
              have hoo : o' = o := by by_contra hne; rw [hVo_ne o' hne] at hyV'; omega
              rcases hoo with rfl; rw [hV_update] at hyV'
              have hy_eq : y = seq15 := by dsimp only at hyV'; omega
              subst hy_eq; dsimp only [casL19Hist]; rw [ite_eq_left hltV]; simp [Function.update_self])
            (fun o' y _ _ hyV => (hv_old_entry o' y hyV).1) hvat_old (fun w _ => hch_nv w))
      hpc_all
      (pReg_ok_mono_sameCalls hi rfl rfl h_unch.2.2.1 h_unch.2.2.2.1 h_unch.2.2.2.2.1 h_unch.2.1
        hch_ci hch_5 hch_d13)
      (aReg_ok_mono hi le_rfl rfl h_unch.2.2.2.2.2.1 (fun _ _ _ _ => by rw [h_unch.2.1]) (fun k _ => hch_nv k))
      (rReg_ok_mono hi le_rfl rfl h_unch.2.2.2.2.2.2 (fun _ _ _ _ => by rw [h_unch.2.1])
        (fun _ _ _ _ _ => by rw [h_unch.2.2.2.2.1]) (fun k _ => ⟨rfl, hch_5 k, hch_15 k⟩))
      (fun o' => by
        unfold VRegInvAt
        by_cases hoo : o' = o
        · rw [hoo]
          have hself : (casL19Hist s h cid o seq15).vOwner o seq15 = h.pWinAt o seq15 ∧
              (casL19Hist s h cid o seq15).vWriteStep o seq15 = s.stepCount ∧
              (casL19Hist s h cid o seq15).vWriteAtStep s.stepCount = some (o, seq15) := by
            dsimp only [casL19Hist]; rw [ite_eq_left hltV]; simp [Function.update_self]
          rw [hV_update]; dsimp only
          refine ⟨fun h0 => by omega, fun _ => ?_, fun y hy2 hye hyV => ?_⟩
          · rw [hself.1]; dsimp only [casL19State]
            exact ⟨hw, by rw [hch_nv, wnv], by rw [h_unch.2.2.2.2.2.1, hch_ci, wA]⟩
          · by_cases hyold : y ≤ (s.V o).seq
            · obtain ⟨hw', ho', hci', hccw, hpw', h5', hd13', hlt', hwat', hst', hy'⟩ :=
                (hi.vReg_ok o).2.2 y hy2 hye hyold
              rw [(hv_old_entry o y hyold).1, (hv_old_entry o y hyold).2]
              exact ⟨hw', ho', by rw [hch_ci]; exact hci', by rw [h_unch.2.1, hch_ci]; exact hccw,
                by rw [h_unch.2.2.2.2.1]; exact hpw', by rw [hch_5]; exact h5', hch_d13 _ hd13',
                by dsimp only [casL19State]; omega, by rw [hvat_old _ hlt']; exact hwat', hst',
                fun y' hy2' hye' hy'le => by
                  rw [(hv_old_entry o y' (le_trans hy'le hyold)).2]; exact hy' y' hy2' hye' hy'le⟩
            · have hy_eq : y = seq15 := by omega
              rw [hy_eq, hself.1, hself.2.1]
              refine ⟨hw, wo, by rw [hch_ci]; exact wci1, by rw [h_unch.2.1, hch_ci]; exact wcc,
                by rw [h_unch.2.2.2.2.1], by rw [hch_5]; omega, hch_d13 _ w13,
                by dsimp only [casL19State]; omega, hself.2.2, hi.calls_start_lt _ hw,
                fun y' hy2' hye' hy'le => ?_⟩
              by_cases hy'lt : y' < seq15
              · have hy'old : y' ≤ (s.V o).seq := by omega
                have hlt'' := ((hi.vReg_ok o).2.2 y' hy2' hye' hy'old).2.2.2.2.2.2.2.1
                rw [(hv_old_entry o y' hy'old).2]; constructor <;> intro _ <;> omega
              · have hy'eq : y' = seq15 := by omega
                subst hy'eq; rw [hself.2.1]
                exact ⟨fun hlt => absurd hlt (Nat.lt_irrefl _), fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
        · rw [hVo_ne o' hoo]; obtain ⟨hv0, hv2, hvy⟩ := hi.vReg_ok o'
          refine ⟨hv0, fun hge2 => ?_, fun y hy2 hye hyV => ?_⟩
          · obtain ⟨hw', h1, h2⟩ := hv2 hge2; rw [(hv_old_entry o' _ le_rfl).1]
            exact ⟨hw', by rw [hch_nv]; exact h1, by rw [h_unch.2.2.2.2.2.1, hch_ci]; exact h2⟩
          · obtain ⟨hw', ho', hci', hccw, hpw', h5', hd13', hlt', hwat', hst', hy'⟩ := hvy y hy2 hye hyV
            rw [(hv_old_entry o' y hyV).1, (hv_old_entry o' y hyV).2]
            exact ⟨hw', ho', by rw [hch_ci]; exact hci', by rw [h_unch.2.1, hch_ci]; exact hccw,
              by rw [h_unch.2.2.2.2.1]; exact hpw', by rw [hch_5]; exact h5', hch_d13 _ hd13',
              by dsimp only [casL19State]; omega, by rw [hvat_old _ hlt']; exact hwat', hst',
              fun y' hy2' hye' hy'le => by
                rw [(hv_old_entry o' y' (le_trans hy'le hyV)).2]; exact hy' y' hy2' hye' hy'le⟩)
  · have hV_unch : (casL19State s p cid o seq5 ci seq15 val16).V = s.V := by
      funext o'; dsimp only [casL19State]; by_cases hoo : o' = o
      · rw [hoo, Function.update_self]; by_cases hle : (s.V o).seq ≤ seq15
        · have heqV : (s.V o).seq = seq15 := by omega
          rw [ite_eq_left hle]; obtain ⟨_, hvval, _⟩ := (hi.vReg_ok o).2.1 (by omega)
          have hpw' : h.vOwner o (s.V o).seq = h.pWinAt o seq15 := by
            simpa [heqV] using ((hi.vReg_ok o).2.2 _ (by omega) (hi.sim.vSeq_even o) le_rfl).2.2.2.2.1
          have hval_eq : val16 = (s.V o).val := by rw [wnv, ← hpw', ← hvval]
          cases hvo0 : s.V o; simp only [hvo0] at heqV hval_eq; simp [heqV, hval_eq]
        · rw [ite_eq_right hle]
      · simp [Function.update_of_ne hoo]
    have hh_t20 : (casL19Hist s h cid o seq15).vOwner = h.vOwner ∧
        (casL19Hist s h cid o seq15).vWriteStep = h.vWriteStep ∧
        (casL19Hist s h cid o seq15).vWriteAtStep = h.vWriteAtStep := by
      dsimp only [casL19Hist]; rw [ite_eq_right hltV]; simp
    exact histInv_advance_samePRV_cid hi hcid hp he (by omega) hsim' rfl rfl rfl rfl hV_unch rfl
      h_unch.1 h_unch.2.1 h_unch.2.2.1 h_unch.2.2.2.1 h_unch.2.2.2.2.1 hh_t20.1 hh_t20.2.1 hh_t20.2.2
      h_unch.2.2.2.2.2.1 h_unch.2.2.2.2.2.2
      (fun q => by by_cases hqp : q = p <;> simp [casL19State, Function.update_of_ne, hqp, hpc])
      hch_ne hch_ci hch_5 hch_nv hch_d13 (by rw [hch_15]; exact (hi.calls_meta cid hcid).2.2.1)
      (fun hs => by
        rw [hch_eq, Function.update_self] at hs ⊢
        exact ⟨s.stepCount, rfl, by dsimp only [casL19State]; omega⟩)
      (fun q hqp => by simp [casL19State, Function.update_of_ne hqp]) hpc_p
      (rReg_ok_mono hi le_rfl rfl h_unch.2.2.2.2.2.2 (fun _ _ _ _ => by rw [h_unch.2.1])
        (fun _ _ _ _ _ => by rw [h_unch.2.2.2.2.1]) (fun k _ => ⟨rfl, hch_5 k, hch_15 k⟩))

private theorem getElem_finishCall_eq {m n : ℕ} {Val : Type}
    (calls : List (CallRecord m n Val)) (cid t : ℕ) (ret : CASResp Val)
    (hids : ∀ i (hi : i < calls.length), calls[i].callId = i) (hcid : cid < calls.length) :
    (finishCall calls cid t ret)[cid]'(by simp [hcid]) =
      { calls[cid] with endStep := some t, ret := some ret } := by
  simp [finishCall, List.getElem_map, hids cid hcid]

private def casL20State {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (p : Fin n)
    (cid : ℕ) : CASSimState m n Val :=
  { s with
    pc := Function.update s.pc p .idle, stepCount := s.stepCount + 1,
    calls := finishCall s.calls cid s.stepCount (.casAck (s.R p).ret) }

/-- Helper: preserve `HistInv` across `.advance p` from `.casL20`. -/
private theorem histInv_step_casL20 {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (p : Fin n) (cid : ℕ) (o : Fin m) (seq5 ci : ℕ)
    (hpc : s.pc p = .casL20 cid o seq5 ci)
    (hsim' : SimInv (casL20State s p cid)) :
    HistInv initVal (casL20State s p cid) h := by
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, ha, hp, ho, he, hci1, hcl, hci, h5, h13, h14, hccq, h15, ht20s, ht20lt⟩
  have hfin_cid : ∀ (hlt : cid < (casL20State s p cid).calls.length),
      (casL20State s p cid).calls[cid]'hlt =
        { s.calls[cid] with endStep := some s.stepCount, ret := some (.casAck (s.R p).ret) } :=
    fun _ => getElem_finishCall_eq s.calls cid s.stepCount (.casAck (s.R p).ret) hi.calls_id hcid
  have hfin_ne : ∀ i (hii : i < s.calls.length) (_ : i ≠ cid) (hlt : i < (casL20State s p cid).calls.length),
      (casL20State s p cid).calls[i]'hlt = s.calls[i] :=
    fun i hii hne _ => getElem_finishCall_ne s.calls cid s.stepCount (.casAck (s.R p).ret) hii hi.calls_id hne
  have hlen : s.calls.length ≤ (casL20State s p cid).calls.length := by simp [casL20State]
  have h_static : ∀ i (hii : i < s.calls.length),
      let c' := (casL20State s p cid).calls[i]'(lt_of_lt_of_le hii hlen)
      c'.callId = s.calls[i].callId ∧ c'.proc = s.calls[i].proc ∧ c'.obj = s.calls[i].obj ∧
      c'.op = s.calls[i].op ∧ c'.startStep = s.calls[i].startStep := fun i hii => by
    by_cases hic : i = cid
    · subst hic; simp [hfin_cid _]
    · simp [hfin_ne i hii hic _]
  refine
    { sim := hsim', vSeq_le_pSeq := hi.vSeq_le_pSeq
      calls_id := fun i hii => by
        rw [(h_static i (by simp [casL20State] at hii; exact hii)).1, hi.calls_id i _]
      calls_start_lt := fun i hii => by
        rw [(h_static i (by simp [casL20State] at hii; exact hii)).2.2.2.2]
        have := hi.calls_start_lt i (by simp [casL20State] at hii; exact hii)
        dsimp only [casL20State]; omega
      calls_end_bounds := fun i hii te' hte' => by
        have hii' : i < s.calls.length := by simp [casL20State] at hii; exact hii
        by_cases hic : i = cid
        · have hfin : (casL20State s p cid).calls[i]'hii =
              { s.calls[cid] with endStep := some s.stepCount, ret := some (.casAck (s.R p).ret) } := by
            subst hic; exact hfin_cid _
          rw [hfin] at hte' ⊢; simp at hte'; subst hte'
          have := hi.calls_start_lt cid hcid; dsimp only [casL20State]; exact ⟨by omega, Nat.lt_succ_self _⟩
        · rw [hfin_ne i hii' hic hii] at hte' ⊢
          obtain ⟨h1, h2⟩ := hi.calls_end_bounds i hii' te' hte'; dsimp only [casL20State]; exact ⟨h1, by omega⟩
      vWriteAt_lt := fun t ht => by dsimp only [casL20State]; have := hi.vWriteAt_lt t ht; omega
      calls_meta := fun i hii => by
        have hii' : i < s.calls.length := by simp [casL20State] at hii; exact hii
        by_cases hic : i = cid
        · obtain ⟨h5e, h5V, h15P, hwin, ht20m, _, hrd, h0, h1⟩ := hi.calls_meta i (by rwa [hic])
          have hfin : (casL20State s p cid).calls[i]'hii =
              { s.calls[i] with endStep := some s.stepCount, ret := some (.casAck (s.R p).ret) } := by
            subst hic; exact hfin_cid _
          dsimp only [CallMetaAt] at *; rw [hfin]; dsimp only [casL20State]
          refine ⟨h5e, h5V, h15P, hwin, fun hs => by obtain ⟨t20, ht, hlt⟩ := ht20m hs; exact ⟨t20, ht, by omega⟩,
            fun _ => Or.inr (by rw [hic]; exact ht20s),
            fun hop => by obtain ⟨hc0, _⟩ := hrd hop; rw [hic] at hc0; omega,
            fun hc0 => by rw [hic] at hc0; omega, fun h1' => ?_⟩
          obtain ⟨hcl', hcc', hex, hcas, _⟩ := h1 h1'
          exact ⟨hcl', hcc', hex, hcas, fun _ => by rw [hic, h5]; exact ⟨h13, h14, h15⟩⟩
        · refine calls_meta_old_of_step hi hii' hii
            (getElem_finishCall_ne s.calls cid s.stepCount (.casAck (s.R p).ret) hii' hi.calls_id hic)
            rfl (by simp [casL20State]) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
            (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
            (fun _ _ _ _ h1 h2 => False.elim (Nat.not_lt.2 h2 h1))
            (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      counter_bounds := fun q c => ⟨fun hc => by
        obtain ⟨hcid', hqp, hci', heq'⟩ := (hi.counter_bounds q c).1 hc
        refine ⟨by simpa [casL20State] using hcid', by rw [(h_static _ hcid').2.1, hqp], hci', ?_⟩
        by_cases hcc_eq : h.counterCall q c = cid
        · have hqp_eq : q = p := by simp only [hcc_eq] at hqp; exact hqp.symm.trans hp
          have hfin : (casL20State s p cid).calls[h.counterCall q c]'(by simpa [casL20State] using hcid') =
              { s.calls[cid] with endStep := some s.stepCount, ret := some (.casAck (s.R p).ret) } := by
            dsimp only [casL20State]; simp only [hcc_eq]
            exact getElem_finishCall_eq s.calls cid s.stepCount (.casAck (s.R p).ret) hi.calls_id hcid
          rw [hfin, hqp_eq]; dsimp only [casL20State]; simp [Function.update_self]
        · have hne_c : (casL20State s p cid).calls[h.counterCall q c]'(by simpa [casL20State] using hcid') =
              s.calls[h.counterCall q c] := by
            dsimp only [casL20State]
            exact getElem_finishCall_ne s.calls cid s.stepCount (.casAck (s.R p).ret) hcid' hi.calls_id hcc_eq
          rw [hne_c, heq']; dsimp only [casL20State]; by_cases hqp_eq : q = p
          · rw [hqp_eq] at hcc_eq ⊢
            have hact_ne : h.activeCid p ≠ h.counterCall p c := by rw [ha]; exact Ne.symm hcc_eq
            simp [Function.update_self, hpc, hact_ne]
          · simp [Function.update_of_ne hqp_eq], (hi.counter_bounds q c).2⟩
      pc_ok := fun q => by
        by_cases hqp : q = p
        · rcases hqp with rfl; simp [pcHistInv, casL20State, Function.update_self]
        · exact pcHistInv_mono hi (by simp [casL20State, Function.update_of_ne hqp]) hlen rfl
            (fun i hii _ hpr => getElem_finishCall_ne s.calls cid s.stepCount (.casAck (s.R p).ret)
              hii hi.calls_id (fun heqc => by subst heqc; exact hqp (hpr.symm.trans hp)))
            (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => le_rfl) rfl
            (fun _ => le_rfl) (by simp [casL20State]) (fun _ _ _ _ _ => rfl)
            (fun w hw hd => ⟨rfl, rfl, rfl, hd, (h_static w hw).2.1, (h_static w hw).2.2.1⟩)
            (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simp [casL20State])
      pReg_ok := pReg_ok_mono hi hlen rfl rfl rfl rfl
        (fun k hk hd => ⟨(h_static k hk).2.1, (h_static k hk).2.2.1, rfl, rfl, hd⟩)
        (fun _ _ _ _ => rfl) (fun k hk hci1' => (hi.calls_meta k hk).2.2.2.2.2.2.2.2 hci1' |>.1)
      aReg_ok := aReg_ok_mono hi hlen rfl rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      rReg_ok := rReg_ok_mono hi hlen rfl rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun k hk => ⟨(h_static k hk).2.2.1, rfl, rfl⟩)
      vReg_ok := vReg_ok_mono hi hlen (by simp [casL20State]) rfl rfl rfl (fun _ _ => rfl)
        (fun _ _ _ _ _ => rfl) (fun w hw hd => ⟨(h_static w hw).2.1, (h_static w hw).2.2.1,
          (h_static w hw).2.2.2.2, rfl, rfl, rfl, hd⟩)
        (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) }

/-- Helper: preserve `HistInv` across `.advance p` for all 10 program counter states. -/
private theorem histInv_step_advance {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {initVal : Fin m → Val} {defaultVal : Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h) (p : Fin n) :
    HistInv initVal (stepCfgWith useStrict s (.advance p))
      (stepHist useStrict defaultVal s h (.advance p)) := by
  have hsim' := simInv_step useStrict hi.sim (.advance p)
  cases hpc : s.pc p <;>
    (dsimp [stepCfgWith] at hsim' ⊢; dsimp [stepHist]; rw [hpc] at hsim' ⊢; dsimp at hsim' ⊢)
  · exact histInv_step_bump_only hi hsim'
  · exact histInv_step_casL11 hi p _ _ _ _ _ hpc hsim'
  · exact histInv_step_casL12 hi p _ _ _ _ hpc hsim'
  · exact histInv_step_casL13 hi p _ _ _ _ hpc hsim'
  · exact histInv_step_casL14 hi p _ _ _ _ hpc hsim'
  · exact histInv_step_casL15 hi p _ _ _ _ hpc hsim'
  · exact histInv_step_casL16 hi p _ _ _ _ _ _ _ hpc hsim'
  · exact histInv_step_casL18 useStrict hi p _ _ _ _ _ _ _ _ _ hpc hsim'
  · exact histInv_step_casL19 hi p _ _ _ _ _ _ hpc hsim'
  · exact histInv_step_casL20 hi p _ _ _ _ hpc hsim'

/-- `HistInv` is preserved by every single transition of `stepCfgWith` and `stepHist`. -/
theorem histInv_step {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {initVal : Fin m → Val} {defaultVal : Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (act : SchedAct m n Val) :
    HistInv initVal (stepCfgWith useStrict s act) (stepHist useStrict defaultVal s h act) := by
  cases act
  · exact histInv_step_invoke useStrict hi _ _ _
  · exact histInv_step_advance useStrict hi _

/-- `HistInv` holds after any finite schedule from `(initCfg, initHist)`. -/
theorem histInv_exec {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (initVal : Fin m → Val) (defaultVal : Val)
    (sched : List (SchedAct m n Val)) :
    let st := execHist useStrict defaultVal
      (initCfg hn initVal defaultVal, initHist m n defaultVal) sched
    HistInv initVal st.1 st.2 := by
  suffices h : ∀ s h0, HistInv initVal s h0 →
      HistInv initVal (execHist useStrict defaultVal (s, h0) sched).1
        (execHist useStrict defaultVal (s, h0) sched).2 from
    h _ _ (histInv_init hn initVal defaultVal)
  induction sched with
  | nil => exact fun _ _ hi => hi
  | cons act _ ih => exact fun s h0 hi => ih _ _ (histInv_step useStrict hi act)

end HistoryInvariant

/-! ## Section 3: Paper `Lemmas 5–13` (`[P2-1]`, `[E3]`, `[E4]`) -/

end PNP.KhanchandaniW19CASHistoryInv
