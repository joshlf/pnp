/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import PNP.Ovens23SwapModelCore
import PNP.Qadri16AsyncObjectModelCore

/-!
# Trace Extraction and Record Synchronization for Composed Implementations (Qadri 2016 Core)

Trace-slicing invariants (`ExtractInv`) and execution-history synchronization lemmas
supporting compositional linearizability and wait-freedom for `composeImpl`:
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70,
  Art. 27 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version in *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

1. **Trace Extraction (`Section 1`):**
   - `subActionOf`, `subTimeOf`, `ExtractInv`, and `extractInv_exec`.
2. **Schedule & Record Synchronization (`Section 2`):**
   - `trace_record_history`, `execTrace_log_take`, `execTrace_take_records`,
     `execTrace_prefix_records_sync`, and `pairwise_filter_lt_succ`.
-/

set_option autoImplicit false

namespace PNP.Qadri16TraceExtractionCore

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore

/-! ## Section 1: Trace Extraction and Record Synchronization -/

section TraceExtraction


/-- Extract the `ImplAction` induced on intermediate object `b` by a composed `StepLog`. -/
def subActionOf {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    {I : ObjImpl n midNum midObj Target} {subNum : Fin midNum → ℕ}
    {subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec}
    {Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b)}
    (b : Fin midNum) :
    StepLog (composeImpl I subNum subBase Sub) → Option (ImplAction n (midObj b))
  | .localStep _ _ p (.outer s) (.inner _ _ _) _ =>
    match I.nextAct p s with
    | some ⟨b', mop⟩ => if h : b' = b then some (.invoke p (h ▸ mop)) else none
    | none => none
  | .localStep _ _ p (.inner _ b' _) _ _ =>
    if b' = b then some (.step p) else none
  | .objStep _ _ p _ _ _ (.inner _ b' _) _ _ =>
    if b' = b then some (.step p) else none
  | _ => none

/-- Global step index of a composed log entry inducing an action on `b`. -/
def subTimeOf {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    {I : ObjImpl n midNum midObj Target} {subNum : Fin midNum → ℕ}
    {subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec}
    {Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b)}
    (b : Fin midNum) (e : StepLog (composeImpl I subNum subBase Sub)) : Option ℕ :=
  (subActionOf b e).map (fun _ => e.stepIdx)

/-- The filtered sub-timestamps and sub-actions for `b` have equal lengths. -/
theorem subTimes_length_eq {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Target : ObjSpec} {I : ObjImpl n midNum midObj Target} {subNum : Fin midNum → ℕ}
    {subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec}
    {Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b)}
    (b : Fin midNum) (l : List (StepLog (composeImpl I subNum subBase Sub))) :
    (l.filterMap (subTimeOf b)).length = (l.filterMap (subActionOf b)).length := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [List.filterMap_cons, subTimeOf]
    cases subActionOf b e <;> simp [ih]

/-- Two records in a `Nodup`-`opId` list with equal `opId` are identical. -/
theorem opRecord_eq_of_opId_eq {n : ℕ} {Target : ObjSpec}
    {recs : List (OpRecord n Target)} (hnd : (recs.map OpRecord.opId).Nodup)
    {r1 r2 : OpRecord n Target} (hr1 : r1 ∈ recs) (hr2 : r2 ∈ recs)
    (hid : r1.opId = r2.opId) : r1 = r2 := by
  induction recs with
  | nil => cases hr1
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hr1 with rfl | hr1' <;> rcases List.mem_cons.1 hr2 with rfl | hr2'
    · rfl
    · exact absurd (hid ▸ List.mem_map_of_mem (f := OpRecord.opId) hr2') hnd.1
    · exact absurd (hid.symm ▸ List.mem_map_of_mem (f := OpRecord.opId) hr1') hnd.1
    · exact ih hnd.2 hr1' hr2'

/-- Structural well-formedness predicate for each `StepLog` entry of `composeImpl`. -/
def compLogShape {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (e : StepLog (composeImpl I subNum subBase Sub)) : Prop :=
  match e with
  | .localStep _ _ p (.outer s) (.inner s' b' sub') ret =>
    s' = s ∧ ret = none ∧ ∃ mop, I.nextAct p s = some ⟨b', mop⟩ ∧ sub' = (Sub b').startOp p mop
  | .localStep _ _ p (.outer s) (.outer s') ret =>
    I.nextAct p s = none ∧ s' = I.stepLocal p s ∧ ret = I.result s'
  | .localStep _ _ p (.inner s b _sub) sAfter ret =>
    (∃ s' b' sub', sAfter = .inner s' b' sub' ∧ s' = s ∧ b' = b ∧ ret = none) ∨
    (∃ r s', sAfter = .outer s' ∧ s' = I.stepObj p s b r ∧ ret = I.result s')
  | .objStep _ _ _ _ _ _ (.outer _) _ _ => False
  | .objStep _ _ p _ _ _ (.inner s b _sub) sAfter ret =>
    (∃ s' b' sub', sAfter = .inner s' b' sub' ∧ s' = s ∧ b' = b ∧ ret = none) ∨
    (∃ r s', sAfter = .outer s' ∧ s' = I.stepObj p s b r ∧ ret = I.result s')
  | _ => True

/-- Trace extraction invariant linking a `composeImpl` trace with each `Sub b` trace. -/
structure ExtractInv {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop)
    (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → I.State → Prop)
    (st : ImplTraceState (composeImpl I subNum subBase Sub)) : Prop where
  comp_trace : TraceInv validTargetOp st
  sub_val : ∀ b, ValidSched (Sub b) (validSubOp b) (st.log.filterMap (subActionOf b))
  base_match : ∀ b j,
    (execTrace (Sub b) (st.log.filterMap (subActionOf b))).baseVal j =
      cast (congrArg ObjSpec.Dom (flatBaseObj_pack b j)) (st.baseVal (flatPack b j))
  proc_outer : ∀ p inv s, st.proc p = some inv → inv.localSt = .outer s →
    ProcInv p s ∧ ∀ b, (execTrace (Sub b) (st.log.filterMap (subActionOf b))).proc p = none
  proc_none : ∀ p, st.proc p = none →
    ∀ b, (execTrace (Sub b) (st.log.filterMap (subActionOf b))).proc p = none
  proc_inner : ∀ p inv s b sub, st.proc p = some inv → inv.localSt = .inner s b sub →
    ProcInv p s ∧
    (∀ b', b' ≠ b → (execTrace (Sub b') (st.log.filterMap (subActionOf b'))).proc p = none) ∧
    ∃ invB, (execTrace (Sub b) (st.log.filterMap (subActionOf b))).proc p = some invB ∧
      invB.localSt = sub ∧ I.nextAct p s = some ⟨b, invB.op⟩
  log_shape : ∀ e ∈ st.log, compLogShape I subNum subBase Sub e
  subTimes_lt : ∀ b,
    List.Pairwise (· < ·) (st.log.filterMap (subTimeOf b)) ∧
    ∀ t ∈ st.log.filterMap (subTimeOf b), t < st.stepIdx
  sub_recs_sync : ∀ b recB,
    recB ∈ (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records →
    let times := st.log.filterMap (subTimeOf b)
    (∃ tStart s0 sub0 cId, times[recB.startTime]? = some tStart ∧
      st.log[tStart]? = some (StepLog.localStep (I := composeImpl I subNum subBase Sub)
        tStart cId recB.proc (.outer s0) (.inner s0 b sub0) none) ∧
      I.nextAct recB.proc s0 = some ⟨b, recB.op⟩) ∧
    (∀ kr r, recB.retInfo = some (kr, r) →
      ∃ tRet cId s1 sub1, times[kr]? = some tRet ∧
        (st.log[tRet]? = some (StepLog.localStep (I := composeImpl I subNum subBase Sub)
          tRet cId recB.proc (.inner s1 b sub1)
          (.outer (I.stepObj recB.proc s1 b r)) (I.result (I.stepObj recB.proc s1 b r))) ∨
         ∃ o bop br, st.log[tRet]? = some (StepLog.objStep (I := composeImpl I subNum subBase Sub)
          tRet cId recB.proc o bop br (.inner s1 b sub1)
          (.outer (I.stepObj recB.proc s1 b r)) (I.result (I.stepObj recB.proc s1 b r)))))

private theorem cast_objSpec_init {A B : ObjSpec} (h : A = B) :
    A.init = cast (congrArg ObjSpec.Dom h.symm) B.init := by
  subst h; rfl

private theorem extractInv_init {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop)
    (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → I.State → Prop) :
    ExtractInv I subNum subBase Sub validTargetOp validSubOp ProcInv
      (initTraceState (composeImpl I subNum subBase Sub)) where
  comp_trace := traceInv_init _ _
  sub_val := fun _ => by simp [initTraceState, ValidSched, ValidScheduleFrom]
  base_match := fun b j => by
    simp only [initTraceState, List.filterMap_nil, execTrace, execTraceFrom]
    exact cast_objSpec_init (flatBaseObj_pack b j).symm
  proc_outer := fun _ _ _ h => by simp [initTraceState] at h
  proc_none := fun _ _ _ => rfl
  proc_inner := fun _ _ _ _ _ h => by simp [initTraceState] at h
  log_shape := fun _ h => by simp [initTraceState] at h
  subTimes_lt := fun _ => by simp [initTraceState]
  sub_recs_sync := fun _ _ h => by simp [initTraceState, execTrace, execTraceFrom] at h

private theorem cast_dom_flatPack_update {midNum : ℕ} {subNum : Fin midNum → ℕ}
    {subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec}
    (baseVal : (o : Fin (flatSum subNum)) → (flatBaseObj subNum subBase o).Dom)
    (b : Fin midNum) (j : Fin (subNum b)) (dNew : (subBase b j).Dom) :
    let dCast : (flatBaseObj subNum subBase (flatPack b j)).Dom :=
      cast (congrArg ObjSpec.Dom (flatBaseObj_pack b j).symm) dNew
    let baseVal' : (o' : Fin (flatSum subNum)) → (flatBaseObj subNum subBase o').Dom :=
      fun o' => if h : o' = flatPack b j then h ▸ dCast else baseVal o'
    (cast (congrArg ObjSpec.Dom (flatBaseObj_pack b j)) (baseVal' (flatPack b j)) = dNew) ∧
    (∀ b' j', (⟨b', j'⟩ : Σ c : Fin midNum, Fin (subNum c)) ≠ ⟨b, j⟩ →
      cast (congrArg ObjSpec.Dom (flatBaseObj_pack b' j')) (baseVal' (flatPack b' j')) =
        cast (congrArg ObjSpec.Dom (flatBaseObj_pack b' j')) (baseVal (flatPack b' j'))) := by
  intro dCast baseVal'
  constructor
  · have hif : baseVal' (flatPack b j) = dCast := by simp [baseVal']
    rw [hif]
    have hc : ∀ (A B : ObjSpec) (h : A = B) (x : B.Dom),
        cast (congrArg ObjSpec.Dom h) (cast (congrArg ObjSpec.Dom h.symm) x) = x := by
      intro A B h x; subst h; rfl
    exact hc _ _ (flatBaseObj_pack b j) dNew
  · intro b' j' hne
    have hfp : flatPack b' j' ≠ flatPack b j := fun heq => hne (flatPack_eq_iff heq)
    have hif : baseVal' (flatPack b' j') = baseVal (flatPack b' j') := by simp [baseVal', hfp]
    rw [hif]

private theorem validSched_append_singleton {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (validOp : Fin n → Target.Op → Prop) (sc : List (ImplAction n Target))
    (hs : ValidSched I validOp sc) (a : ImplAction n Target)
    (ha : ValidAction validOp (execTrace I sc) a) :
    ValidSched I validOp (sc ++ [a]) := by
  rw [ValidSched, validScheduleFrom_append]
  exact ⟨hs, ha, trivial⟩

private theorem getElem?_append_left_of_lt {α : Type*} (l r : List α) {i : ℕ}
    (hi : i < l.length) : (l ++ r)[i]? = l[i]? := by
  rw [List.getElem?_append_left hi]

private theorem subTimes_lt_append_singleton (ts : List ℕ) (t : ℕ)
    (h : List.Pairwise (· < ·) ts ∧ ∀ x ∈ ts, x < t) :
    List.Pairwise (· < ·) (ts ++ [t]) ∧ ∀ x ∈ ts ++ [t], x < t + 1 := by
  refine ⟨List.pairwise_append.2 ⟨h.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩
  · intro x hx y hy
    rcases List.mem_singleton.1 hy with rfl
    exact h.2 x hx
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Nat.lt_succ_of_lt (h.2 x hx)
    · rcases List.mem_singleton.1 hx with heq
      subst heq
      exact Nat.lt_succ_self _

-- Helper: shared inner-step preservation theorem for both `.localStep` and `.objStep` of `Sub b0`.
private theorem extractInv_step_inner_aux {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop)
    (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → I.State → Prop)
    (hinv_obj : ∀ p s b r, ProcInv p s → ProcInv p (I.stepObj p s b r))
    {st : ImplTraceState (composeImpl I subNum subBase Sub)}
    (hinv : ExtractInv I subNum subBase Sub validTargetOp validSubOp ProcInv st)
    (p : Fin n) (inv : ActiveInv (composeImpl I subNum subBase Sub))
    (hpinv : st.proc p = some inv) (s : I.State) (b0 : Fin midNum) (sub : (Sub b0).State)
    (hst : inv.localSt = .inner s b0 sub) (hPs : ProcInv p s)
    (hother_none : ∀ b', b' ≠ b0 →
      (execTrace (Sub b') (st.log.filterMap (subActionOf b'))).proc p = none)
    (invB : ActiveInv (Sub b0))
    (hpinvB : (execTrace (Sub b0) (st.log.filterMap (subActionOf b0))).proc p = some invB)
    (_hlocB : invB.localSt = sub) (hna_s : I.nextAct p s = some ⟨b0, invB.op⟩)
    (sub' : (Sub b0).State)
    (baseVal' : (o : Fin (flatSum subNum)) → (flatBaseObj subNum subBase o).Dom)
    (subBaseVal' : (j : Fin (subNum b0)) → (subBase b0 j).Dom)
    (hbase_step : ∀ j, subBaseVal' j =
      cast (congrArg ObjSpec.Dom (flatBaseObj_pack b0 j)) (baseVal' (flatPack b0 j)))
    (hbase_other : ∀ b j, b ≠ b0 →
      cast (congrArg ObjSpec.Dom (flatBaseObj_pack b j)) (baseVal' (flatPack b j)) =
        cast (congrArg ObjSpec.Dom (flatBaseObj_pack b j)) (st.baseVal (flatPack b j)))
    (logNew : StepLog (composeImpl I subNum subBase Sub))
    (logNewSub : StepLog (Sub b0))
    (hact_b0 : subActionOf b0 logNew = some (.step p))
    (hact_ne : ∀ b, b ≠ b0 → subActionOf b logNew = none)
    (hstep_eq : stepTrace (composeImpl I subNum subBase Sub) st (.step p) =
      let sAfter : CompImplState I subNum subBase Sub :=
        match (Sub b0).result sub' with
        | none => .inner s b0 sub'
        | some r => .outer (I.stepObj p s b0 r)
      let ret := (composeImpl I subNum subBase Sub).result sAfter
      { stepIdx := st.stepIdx + 1
        baseVal := baseVal'
        proc := match ret with
          | none => Function.update st.proc p (some ⟨inv.opId, inv.op, sAfter⟩)
          | some _ => Function.update st.proc p none
        activeSteps := match ret with
          | none => Function.update st.activeSteps p (st.activeSteps p + 1)
          | some _ => Function.update st.activeSteps p 0
        records := match ret with
          | none => st.records
          | some r => st.records.map (fun rec =>
              if rec.opId = inv.opId then { rec with retInfo := some (st.stepIdx, r) } else rec)
        log := st.log ++ [logNew] })
    (hsub_step_eq : stepTrace (Sub b0) (execTrace (Sub b0) (st.log.filterMap (subActionOf b0)))
        (.step p) =
      let subSt := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
      let retB := (Sub b0).result sub'
      { stepIdx := subSt.stepIdx + 1
        baseVal := subBaseVal'
        proc := match retB with
          | none => Function.update subSt.proc p (some ⟨invB.opId, invB.op, sub'⟩)
          | some _ => Function.update subSt.proc p none
        activeSteps := match retB with
          | none => Function.update subSt.activeSteps p (subSt.activeSteps p + 1)
          | some _ => Function.update subSt.activeSteps p 0
        records := match retB with
          | none => subSt.records
          | some r => subSt.records.map (fun rec =>
              if rec.opId = invB.opId then { rec with retInfo := some (subSt.stepIdx, r) } else rec)
        log := subSt.log ++ [logNewSub] })
    (hlog_idx : logNew.stepIdx = st.stepIdx)
    (hlog_shape_new : compLogShape I subNum subBase Sub logNew)
    (hlog_ret_new : ∀ r, (Sub b0).result sub' = some r →
      (logNew = .localStep st.stepIdx inv.opId p (.inner s b0 sub)
        (.outer (I.stepObj p s b0 r)) (I.result (I.stepObj p s b0 r)) ∨
       ∃ o bop br, logNew = .objStep st.stepIdx inv.opId p o bop br (.inner s b0 sub)
        (.outer (I.stepObj p s b0 r)) (I.result (I.stepObj p s b0 r))))
    (htr' : TraceInv validTargetOp (stepTrace (composeImpl I subNum subBase Sub) st (.step p))) :
    ExtractInv I subNum subBase Sub validTargetOp validSubOp ProcInv
      (stepTrace (composeImpl I subNum subBase Sub) st (.step p)) := by
  let subSt := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
  have hsub_tr0 := traceInv_exec (Sub b0) (validSubOp b0) (hinv.sub_val b0)
  have hfilt_b0 : (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap
      (subActionOf b0) = st.log.filterMap (subActionOf b0) ++ [.step p] := by
    rw [hstep_eq]; simp [List.filterMap_append, hact_b0]
  have hfilt_t_b0 : (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap
      (subTimeOf b0) = st.log.filterMap (subTimeOf b0) ++ [st.stepIdx] := by
    rw [hstep_eq]; simp [List.filterMap_append, subTimeOf, hact_b0, hlog_idx]
  have hfilt_ne : ∀ b, b ≠ b0 →
      (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap (subActionOf b) =
        st.log.filterMap (subActionOf b) := fun b hb => by
    rw [hstep_eq]; simp [List.filterMap_append, hact_ne b hb]
  have hfilt_t_ne : ∀ b, b ≠ b0 →
      (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap (subTimeOf b) =
        st.log.filterMap (subTimeOf b) := fun b hb => by
    rw [hstep_eq]; simp [List.filterMap_append, subTimeOf, hact_ne b hb]
  have hsub0_step : execTrace (Sub b0) (st.log.filterMap (subActionOf b0) ++ [.step p]) =
      stepTrace (Sub b0) subSt (.step p) := by
    simp [subSt, execTrace, execTraceFrom_append, execTraceFrom]
  refine ⟨htr', fun b => ?_, fun b j => ?_, fun q invq sq hq hsq => ?_, fun q hq b => ?_,
    fun q invq sq b subq hq hsq => ?_, fun e he => ?_, fun b => ?_, fun b recB hrecB => ?_⟩
  · by_cases hb : b = b0
    · subst hb; rw [hfilt_b0]
      exact validSched_append_singleton (Sub b) (validSubOp b) _ (hinv.sub_val b) (.step p)
        (by simp [ValidAction, hpinvB])
    · rw [hfilt_ne b hb]; exact hinv.sub_val b
  · by_cases hb : b = b0
    · subst hb
      rw [hfilt_b0, hsub0_step, hsub_step_eq, hstep_eq]
      exact hbase_step j
    · rw [hfilt_ne b hb, hstep_eq]
      dsimp only
      rw [hinv.base_match b j]
      exact (hbase_other b j hb).symm
  · rw [hstep_eq] at hq
    cases hretB : (Sub b0).result sub' with
    | none =>
      have hresC : (composeImpl I subNum subBase Sub).result (.inner s b0 sub') = none := rfl
      simp only [hretB, hresC] at hq
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
        subst hq; simp only at hsq; cases hsq
      · simp only [Function.update_of_ne hqp] at hq
        obtain ⟨hPq, hnoneq⟩ := hinv.proc_outer q invq sq hq hsq
        refine ⟨hPq, fun b => ?_⟩
        by_cases hb : b = b0
        · subst hb; rw [hfilt_b0, hsub0_step, hsub_step_eq]
          simp [hretB, Function.update_of_ne hqp, hnoneq b]
        · rw [hfilt_ne b hb]; exact hnoneq b
    | some r =>
      by_cases hqp : q = p
      · subst hqp
        cases hresC : I.result (I.stepObj q s b0 r) with
        | none =>
          have hres' : (composeImpl I subNum subBase Sub).result
              (.outer (I.stepObj q s b0 r)) = none := hresC
          simp only [hretB, hres', Function.update_self, Option.some.injEq] at hq
          subst hq; simp only at hsq
          have heq := CompImplState.outer.inj hsq; subst heq
          refine ⟨hinv_obj q s b0 r hPs, fun b => ?_⟩
          by_cases hb : b = b0
          · subst hb; rw [hfilt_b0, hsub0_step, hsub_step_eq]
            simp [hretB, Function.update_self]
          · rw [hfilt_ne b hb]; exact hother_none b hb
        | some rC =>
          have hres' : (composeImpl I subNum subBase Sub).result
              (.outer (I.stepObj q s b0 r)) = some rC := hresC
          simp only [hretB, hres', Function.update_self] at hq
          cases hq
      · cases hresC : I.result (I.stepObj p s b0 r) with
        | none =>
          have hres' : (composeImpl I subNum subBase Sub).result
              (.outer (I.stepObj p s b0 r)) = none := hresC
          simp only [hretB, hres', Function.update_of_ne hqp] at hq
          obtain ⟨hPq, hnoneq⟩ := hinv.proc_outer q invq sq hq hsq
          refine ⟨hPq, fun b => ?_⟩
          by_cases hb : b = b0
          · subst hb; rw [hfilt_b0, hsub0_step, hsub_step_eq]
            simp [hretB, Function.update_of_ne hqp, hnoneq b]
          · rw [hfilt_ne b hb]; exact hnoneq b
        | some rC =>
          have hres' : (composeImpl I subNum subBase Sub).result
              (.outer (I.stepObj p s b0 r)) = some rC := hresC
          simp only [hretB, hres', Function.update_of_ne hqp] at hq
          obtain ⟨hPq, hnoneq⟩ := hinv.proc_outer q invq sq hq hsq
          refine ⟨hPq, fun b => ?_⟩
          by_cases hb : b = b0
          · subst hb; rw [hfilt_b0, hsub0_step, hsub_step_eq]
            simp [hretB, Function.update_of_ne hqp, hnoneq b]
          · rw [hfilt_ne b hb]; exact hnoneq b
  · rw [hstep_eq] at hq
    by_cases hqp : q = p
    · subst hqp
      cases hretB : (Sub b0).result sub' with
      | none =>
        have hresC : (composeImpl I subNum subBase Sub).result (.inner s b0 sub') = none := rfl
        simp [hretB, hresC, Function.update] at hq
      | some r =>
        by_cases hb : b = b0
        · subst hb; rw [hfilt_b0, hsub0_step, hsub_step_eq]
          simp [hretB, Function.update_self]
        · rw [hfilt_ne b hb]; exact hother_none b hb
    · have hq0 : st.proc q = none := by
        cases hretB : (Sub b0).result sub' with
        | none =>
          have hresC : (composeImpl I subNum subBase Sub).result (.inner s b0 sub') = none := rfl
          simpa [hretB, hresC, Function.update_of_ne hqp] using hq
        | some r =>
          cases hresC : I.result (I.stepObj p s b0 r) with
          | none =>
            have hres' : (composeImpl I subNum subBase Sub).result
                (.outer (I.stepObj p s b0 r)) = none := hresC
            simpa [hretB, hres', Function.update_of_ne hqp] using hq
          | some rC =>
            have hres' : (composeImpl I subNum subBase Sub).result
                (.outer (I.stepObj p s b0 r)) = some rC := hresC
            simpa [hretB, hres', Function.update_of_ne hqp] using hq
      by_cases hb : b = b0
      · subst hb; rw [hfilt_b0, hsub0_step, hsub_step_eq]
        cases (Sub b).result sub' <;> simp [Function.update_of_ne hqp, hinv.proc_none q hq0 b]
      · rw [hfilt_ne b hb]; exact hinv.proc_none q hq0 b
  · rw [hstep_eq] at hq
    by_cases hqp : q = p
    · subst hqp
      cases hretB : (Sub b0).result sub' with
      | none =>
        have hresC : (composeImpl I subNum subBase Sub).result (.inner s b0 sub') = none := rfl
        simp only [hretB, hresC, Function.update_self, Option.some.injEq] at hq
        subst hq; simp only at hsq
        cases hsq
        refine ⟨hPs, fun b' hb' => ?_, ?_⟩
        · rw [hfilt_ne b' hb']; exact hother_none b' hb'
        · rw [hfilt_b0, hsub0_step, hsub_step_eq]
          simp only [hretB, Function.update_self]
          exact ⟨⟨invB.opId, invB.op, sub'⟩, rfl, rfl, hna_s⟩
      | some r =>
        cases hresC : I.result (I.stepObj q s b0 r) with
        | none =>
          have hres' : (composeImpl I subNum subBase Sub).result
              (.outer (I.stepObj q s b0 r)) = none := hresC
          simp only [hretB, hres', Function.update_self, Option.some.injEq] at hq
          subst hq; simp only at hsq; cases hsq
        | some rC =>
          have hres' : (composeImpl I subNum subBase Sub).result
              (.outer (I.stepObj q s b0 r)) = some rC := hresC
          simp [hretB, hres', Function.update_self] at hq
    · have hq0 : st.proc q = some invq := by
        cases hretB : (Sub b0).result sub' with
        | none =>
          have hresC : (composeImpl I subNum subBase Sub).result (.inner s b0 sub') = none := rfl
          simpa [hretB, hresC, Function.update_of_ne hqp] using hq
        | some r =>
          cases hresC : I.result (I.stepObj p s b0 r) with
          | none =>
            have hres' : (composeImpl I subNum subBase Sub).result
                (.outer (I.stepObj p s b0 r)) = none := hresC
            simpa [hretB, hres', Function.update_of_ne hqp] using hq
          | some rC =>
            have hres' : (composeImpl I subNum subBase Sub).result
                (.outer (I.stepObj p s b0 r)) = some rC := hresC
            simpa [hretB, hres', Function.update_of_ne hqp] using hq
      obtain ⟨hPq, hothq, invBq, hpBq, hlocBq, hnaq⟩ := hinv.proc_inner q invq sq b subq hq0 hsq
      refine ⟨hPq, fun b' hb' => ?_, ?_⟩
      · by_cases hb0 : b' = b0
        · subst hb0; rw [hfilt_b0, hsub0_step, hsub_step_eq]
          cases (Sub b').result sub' <;> simp [Function.update_of_ne hqp, hothq b' hb']
        · rw [hfilt_ne b' hb0]; exact hothq b' hb'
      · by_cases hb0 : b = b0
        · subst hb0; rw [hfilt_b0, hsub0_step, hsub_step_eq]
          cases (Sub b).result sub' <;> simp only [Function.update_of_ne hqp] <;>
            exact ⟨invBq, hpBq, hlocBq, hnaq⟩
        · rw [hfilt_ne b hb0]; exact ⟨invBq, hpBq, hlocBq, hnaq⟩
  · rw [hstep_eq] at he
    rcases List.mem_append.1 he with he | he
    · exact hinv.log_shape e he
    · rcases List.mem_singleton.1 he with heq
      rw [heq]
      exact hlog_shape_new
  · by_cases hb : b = b0
    · subst hb; rw [hfilt_t_b0, hstep_eq]; dsimp only
      exact subTimes_lt_append_singleton _ st.stepIdx (hinv.subTimes_lt b)
    · rw [hfilt_t_ne b hb, hstep_eq]; dsimp only
      exact ⟨(hinv.subTimes_lt b).1, fun t ht =>
        Nat.lt_succ_of_lt ((hinv.subTimes_lt b).2 t ht)⟩
  · by_cases hb : b = b0
    · subst hb
      rw [hfilt_b0, hsub0_step, hsub_step_eq] at hrecB
      rw [hfilt_t_b0, hstep_eq]
      dsimp only at hrecB ⊢
      have hsync_old := fun rec_orig (hmem : rec_orig ∈ subSt.records) =>
        hinv.sub_recs_sync b rec_orig hmem
      have hlen_sub : subSt.stepIdx = (st.log.filterMap (subTimeOf b)).length := by
        rw [subTimes_length_eq]; dsimp [subSt]
        simpa [execTrace, initTraceState] using
          execTraceFrom_stepIdx (Sub b) (initTraceState (Sub b)) (st.log.filterMap (subActionOf b))
      obtain ⟨_, rec0B, hrec0B, hrec0B_id, hrec0B_p, _, hrec0B_ret⟩ :=
        hsub_tr0.proc_active p invB hpinvB
      cases hretB : (Sub b).result sub' with
      | none =>
        simp only [hretB] at hrecB
        obtain ⟨⟨t0, s0, sub0', c0, ht0, hlog0, hna0⟩, hret0⟩ := hsync_old recB hrecB
        have hlt0 : t0 < st.log.length := by
          by_contra hge
          simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlog0
        have hrt_lt : recB.startTime < (st.log.filterMap (subTimeOf b)).length := by
          rw [← hlen_sub]; exact (hsub_tr0.records_bounds recB hrecB).2.1
        refine ⟨⟨t0, s0, sub0', c0, ?_, ?_, hna0⟩, fun kr r hkr => ?_⟩
        · rw [getElem?_append_left_of_lt _ _ hrt_lt]; exact ht0
        · rw [getElem?_append_left_of_lt _ _ hlt0]; exact hlog0
        · obtain ⟨tr, cr, sr, subr, htr_t, htr_log⟩ := hret0 kr r hkr
          have hkr_lt : kr < (st.log.filterMap (subTimeOf b)).length := by
            rw [← hlen_sub]; exact ((hsub_tr0.records_bounds recB hrecB).2.2.2 kr r hkr).2
          have hltr : tr < st.log.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htr_log
          exact ⟨tr, cr, sr, subr,
            by rw [getElem?_append_left_of_lt _ _ hkr_lt]; exact htr_t,
            by rw [getElem?_append_left_of_lt _ _ hltr]; exact htr_log⟩
      | some r =>
        simp only [hretB, List.mem_map] at hrecB
        rcases hrecB with ⟨recOrig, hrecOrig, rfl⟩
        obtain ⟨⟨t0, s0, sub0', c0, ht0, hlog0, hna0⟩, hret0⟩ := hsync_old recOrig hrecOrig
        have hlt0 : t0 < st.log.length := by
          by_contra hge
          simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlog0
        have hrt_lt : recOrig.startTime < (st.log.filterMap (subTimeOf b)).length := by
          rw [← hlen_sub]; exact (hsub_tr0.records_bounds recOrig hrecOrig).2.1
        by_cases hid : recOrig.opId = invB.opId
        · have hif : (if recOrig.opId = invB.opId then
              { recOrig with retInfo := some (subSt.stepIdx, r) } else recOrig) =
              { recOrig with retInfo := some (subSt.stepIdx, r) } := by simp [hid]
          have hpeq : recOrig.proc = p := by
            have := hsub_tr0.records_nodup
            have hrec_eq : recOrig = rec0B :=
              opRecord_eq_of_opId_eq this hrecOrig hrec0B (hid.trans hrec0B_id.symm)
            rw [hrec_eq, hrec0B_p]
          rw [hif]
          refine ⟨⟨t0, s0, sub0', c0, ?_, ?_, hna0⟩, fun kr r' hkr => ?_⟩
          · rw [getElem?_append_left_of_lt _ _ hrt_lt]; exact ht0
          · rw [getElem?_append_left_of_lt _ _ hlt0]; exact hlog0
          · simp only [Option.some.injEq, Prod.mk.injEq] at hkr
            rcases hkr with ⟨rfl, rfl⟩
            refine ⟨st.stepIdx, inv.opId, s, sub, ?_, ?_⟩
            · simp [hlen_sub]
            · simp only [hpeq, hinv.comp_trace.stepIdx_eq_log_len]
              simpa [hinv.comp_trace.stepIdx_eq_log_len] using hlog_ret_new r hretB
        · have hif : (if recOrig.opId = invB.opId then
              { recOrig with retInfo := some (subSt.stepIdx, r) } else recOrig) =
              recOrig := by simp [hid]
          rw [hif]
          refine ⟨⟨t0, s0, sub0', c0, ?_, ?_, hna0⟩, fun kr r' hkr => ?_⟩
          · rw [getElem?_append_left_of_lt _ _ hrt_lt]; exact ht0
          · rw [getElem?_append_left_of_lt _ _ hlt0]; exact hlog0
          · obtain ⟨tr, cr, sr, subr, htr_t, htr_log⟩ := hret0 kr r' hkr
            have hkr_lt : kr < (st.log.filterMap (subTimeOf b)).length := by
              rw [← hlen_sub]; exact ((hsub_tr0.records_bounds recOrig hrecOrig).2.2.2 kr r' hkr).2
            have hltr : tr < st.log.length := by
              by_contra hge
              simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htr_log
            exact ⟨tr, cr, sr, subr,
              by rw [getElem?_append_left_of_lt _ _ hkr_lt]; exact htr_t,
              by rw [getElem?_append_left_of_lt _ _ hltr]; exact htr_log⟩
    · rw [hfilt_ne b hb] at hrecB
      rw [hfilt_t_ne b hb, hstep_eq]
      dsimp only at hrecB ⊢
      obtain ⟨⟨t0, s0, sub0', c0, ht0, hlog0, hna0⟩, hret0⟩ := hinv.sub_recs_sync b recB hrecB
      have hlt0 : t0 < st.log.length := by
        by_contra hge
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlog0
      refine ⟨⟨t0, s0, sub0', c0, ht0, by rw [getElem?_append_left_of_lt _ _ hlt0]; exact hlog0, hna0⟩,
        fun kr r hkr => ?_⟩
      obtain ⟨tr, cr, sr, subr, htr_t, htr_log⟩ := hret0 kr r hkr
      have hlt_r : tr < st.log.length := by
        by_contra hge
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htr_log
      exact ⟨tr, cr, sr, subr, htr_t, by rw [getElem?_append_left_of_lt _ _ hlt_r]; exact htr_log⟩

-- Helper: single-step preservation of `ExtractInv`.
private theorem extractInv_step {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop)
    (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → I.State → Prop)
    (hinv_start : ∀ p op, validTargetOp p op → ProcInv p (I.startOp p op))
    (hinv_loc : ∀ p s, ProcInv p s → I.nextAct p s = none → ProcInv p (I.stepLocal p s))
    (hinv_obj : ∀ p s b r, ProcInv p s → ProcInv p (I.stepObj p s b r))
    (hinv_valid : ∀ p s b mop, ProcInv p s → I.nextAct p s = some ⟨b, mop⟩ → validSubOp b p mop)
    {st : ImplTraceState (composeImpl I subNum subBase Sub)}
    (hinv : ExtractInv I subNum subBase Sub validTargetOp validSubOp ProcInv st)
    {a : ImplAction n Target} (ha : ValidAction validTargetOp st a) :
    ExtractInv I subNum subBase Sub validTargetOp validSubOp ProcInv
      (stepTrace (composeImpl I subNum subBase Sub) st a) := by
  have htr' := traceInv_step hinv.comp_trace ha
  cases a with
  | invoke p op =>
    rcases ha with ⟨hp_none, hop_valid⟩
    let logNew : StepLog (composeImpl I subNum subBase Sub) := .invoke st.stepIdx p op
    have hstep : stepTrace (composeImpl I subNum subBase Sub) st (.invoke p op) =
        { stepIdx := st.stepIdx + 1
          baseVal := st.baseVal
          proc := Function.update st.proc p (some ⟨st.stepIdx, op, .outer (I.startOp p op)⟩)
          activeSteps := Function.update st.activeSteps p 0
          records := st.records ++
            [{ opId := st.stepIdx, proc := p, op := op, startTime := st.stepIdx, retInfo := none }]
          log := st.log ++ [logNew] } := by
      simp [stepTrace, hp_none, composeImpl, logNew]
    have hfilt : ∀ b, (stepTrace (composeImpl I subNum subBase Sub) st (.invoke p op)).log.filterMap
        (subActionOf b) = st.log.filterMap (subActionOf b) := fun b => by
      rw [hstep]; simp [List.filterMap_append, logNew, subActionOf]
    have hfilt_t : ∀ b, (stepTrace (composeImpl I subNum subBase Sub) st (.invoke p op)).log.filterMap
        (subTimeOf b) = st.log.filterMap (subTimeOf b) := fun b => by
      rw [hstep]; simp [List.filterMap_append, subTimeOf, logNew, subActionOf]
    refine ⟨htr', fun b => by rw [hfilt b]; exact hinv.sub_val b,
      fun b j => by rw [hfilt b, hstep]; exact hinv.base_match b j,
      fun q invq sq hq hsq => ?_, fun q hq b => ?_, fun q invq sq b subq hq hsq => ?_,
      fun e he => ?_, fun b => ?_, fun b recB hrecB => ?_⟩
    · rw [hstep] at hq
      simp only [hfilt]
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Option.some.injEq] at hq
        subst hq; simp only at hsq
        have hseq := CompImplState.outer.inj hsq; subst hseq
        exact ⟨hinv_start q op hop_valid, hinv.proc_none q hp_none⟩
      · simp only [Function.update_of_ne hqp] at hq
        exact hinv.proc_outer q invq sq hq hsq
    · rw [hfilt b]; rw [hstep] at hq
      by_cases hqp : q = p
      · subst hqp; simp [Function.update] at hq
      · simp only [Function.update_of_ne hqp] at hq
        exact hinv.proc_none q hq b
    · rw [hstep] at hq
      simp only [hfilt]
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Option.some.injEq] at hq
        subst hq; simp only at hsq; cases hsq
      · simp only [Function.update_of_ne hqp] at hq
        exact hinv.proc_inner q invq sq b subq hq hsq
    · rw [hstep] at he
      rcases List.mem_append.1 he with he | he
      · exact hinv.log_shape e he
      · rcases List.mem_singleton.1 he with rfl
        trivial
    · rw [hfilt_t b, hstep]
      exact ⟨(hinv.subTimes_lt b).1, fun t ht => Nat.lt_succ_of_lt ((hinv.subTimes_lt b).2 t ht)⟩
    · rw [hfilt b] at hrecB
      rw [hfilt_t b, hstep]
      obtain ⟨⟨t0, s0, sub0, c0, ht0, hlog0, hna0⟩, hret0⟩ := hinv.sub_recs_sync b recB hrecB
      have hlt0 : t0 < st.log.length := by
        by_contra hge
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlog0
      refine ⟨⟨t0, s0, sub0, c0, ht0, by rw [getElem?_append_left_of_lt _ _ hlt0]; exact hlog0, hna0⟩,
        fun kr r hkr => ?_⟩
      obtain ⟨tr, cr, sr, subr, htr_t, htr_log⟩ := hret0 kr r hkr
      have hltr : tr < st.log.length := by
        by_contra hge
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htr_log
      exact ⟨tr, cr, sr, subr, htr_t, by rw [getElem?_append_left_of_lt _ _ hltr]; exact htr_log⟩
  | step p =>
    have hpsome : (st.proc p).isSome = true := ha
    obtain ⟨inv, hpinv⟩ := Option.isSome_iff_exists.1 hpsome
    cases hst : inv.localSt with
    | outer s =>
      obtain ⟨hPs, hsub_none⟩ := hinv.proc_outer p inv s hpinv hst
      cases hna : I.nextAct p s with
      | none =>
        let s' := I.stepLocal p s
        let logNew : StepLog (composeImpl I subNum subBase Sub) :=
          .localStep st.stepIdx inv.opId p (.outer s) (.outer s') (I.result s')
        have hstep : stepTrace (composeImpl I subNum subBase Sub) st (.step p) =
            { stepIdx := st.stepIdx + 1
              baseVal := st.baseVal
              proc := match I.result s' with
                | none => Function.update st.proc p (some ⟨inv.opId, inv.op, .outer s'⟩)
                | some _ => Function.update st.proc p none
              activeSteps := match I.result s' with
                | none => Function.update st.activeSteps p (st.activeSteps p + 1)
                | some _ => Function.update st.activeSteps p 0
              records := match I.result s' with
                | none => st.records
                | some r => st.records.map (fun rec =>
                    if rec.opId = inv.opId then { rec with retInfo := some (st.stepIdx, r) } else rec)
              log := st.log ++ [logNew] } := by
          cases hres : I.result s' <;>
            simp [stepTrace, hpinv, composeImpl, hst, hna, s', logNew, hres]
        have hfilt : ∀ b, (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap
            (subActionOf b) = st.log.filterMap (subActionOf b) := fun b => by
          rw [hstep]; simp [List.filterMap_append, logNew, subActionOf]
        have hfilt_t : ∀ b, (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap
            (subTimeOf b) = st.log.filterMap (subTimeOf b) := fun b => by
          rw [hstep]; simp [List.filterMap_append, subTimeOf, logNew, subActionOf]
        refine ⟨htr', fun b => by rw [hfilt b]; exact hinv.sub_val b,
          fun b j => by rw [hfilt b, hstep]; exact hinv.base_match b j,
          fun q invq sq hq hsq => ?_, fun q hq b => ?_, fun q invq sq b subq hq hsq => ?_,
          fun e he => ?_, fun b => ?_, fun b recB hrecB => ?_⟩
        · rw [hstep] at hq
          simp only [hfilt]
          by_cases hqp : q = p
          · subst hqp
            cases hres : I.result s' with
            | none =>
              simp only [hres, Function.update_self, Option.some.injEq] at hq
              subst hq; simp only at hsq
              have heqs := CompImplState.outer.inj hsq; subst heqs
              exact ⟨hinv_loc q s hPs hna, hsub_none⟩
            | some r => simp [hres, Function.update] at hq
          · cases hres : I.result s' <;> simp only [hres, Function.update_of_ne hqp] at hq <;>
              exact hinv.proc_outer q invq sq hq hsq
        · rw [hfilt b]; rw [hstep] at hq
          by_cases hqp : q = p
          · subst hqp; exact hsub_none b
          · cases hres : I.result s' <;> simp only [hres, Function.update_of_ne hqp] at hq <;>
              exact hinv.proc_none q hq b
        · rw [hstep] at hq
          simp only [hfilt]
          by_cases hqp : q = p
          · subst hqp
            cases hres : I.result s' with
            | none =>
              simp only [hres, Function.update_self, Option.some.injEq] at hq
              subst hq; simp only at hsq; cases hsq
            | some _ => simp [hres, Function.update] at hq
          · cases hres : I.result s' <;> simp only [hres, Function.update_of_ne hqp] at hq <;>
              exact hinv.proc_inner q invq sq b subq hq hsq
        · rw [hstep] at he
          rcases List.mem_append.1 he with he | he
          · exact hinv.log_shape e he
          · rcases List.mem_singleton.1 he with rfl
            exact ⟨hna, rfl, rfl⟩
        · rw [hfilt_t b, hstep]
          exact ⟨(hinv.subTimes_lt b).1, fun t ht => Nat.lt_succ_of_lt ((hinv.subTimes_lt b).2 t ht)⟩
        · rw [hfilt b] at hrecB
          rw [hfilt_t b, hstep]
          obtain ⟨⟨t0, s0, sub0, c0, ht0, hlog0, hna0⟩, hret0⟩ := hinv.sub_recs_sync b recB hrecB
          have hlt0 : t0 < st.log.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlog0
          refine ⟨⟨t0, s0, sub0, c0, ht0, by rw [getElem?_append_left_of_lt _ _ hlt0]; exact hlog0, hna0⟩,
            fun kr r hkr => ?_⟩
          obtain ⟨tr, cr, sr, subr, htr_t, htr_log⟩ := hret0 kr r hkr
          have hltr : tr < st.log.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htr_log
          exact ⟨tr, cr, sr, subr, htr_t, by rw [getElem?_append_left_of_lt _ _ hltr]; exact htr_log⟩
      | some act =>
        rcases act with ⟨b0, mop⟩
        let sub0 := (Sub b0).startOp p mop
        let logNew : StepLog (composeImpl I subNum subBase Sub) :=
          .localStep st.stepIdx inv.opId p (.outer s) (.inner s b0 sub0) none
        have hstep : stepTrace (composeImpl I subNum subBase Sub) st (.step p) =
            { stepIdx := st.stepIdx + 1
              baseVal := st.baseVal
              proc := Function.update st.proc p (some ⟨inv.opId, inv.op, .inner s b0 sub0⟩)
              activeSteps := Function.update st.activeSteps p (st.activeSteps p + 1)
              records := st.records
              log := st.log ++ [logNew] } := by
          simp [stepTrace, hpinv, composeImpl, hst, hna, sub0, logNew]
        have hact_b0 : subActionOf b0 logNew = some (.invoke p mop) := by
          simp [logNew, subActionOf, hna]
        have hact_ne : ∀ b, b ≠ b0 → subActionOf b logNew = none := fun b hb => by
          simp [logNew, subActionOf, hna, hb.symm]
        have hfilt_b0 : (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap
            (subActionOf b0) = st.log.filterMap (subActionOf b0) ++ [.invoke p mop] := by
          rw [hstep]; simp [List.filterMap_append, hact_b0]
        have hfilt_t_b0 : (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap
            (subTimeOf b0) = st.log.filterMap (subTimeOf b0) ++ [st.stepIdx] := by
          rw [hstep]; simp [List.filterMap_append, subTimeOf, hact_b0, logNew, StepLog.stepIdx]
        have hfilt_ne : ∀ b, b ≠ b0 →
            (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap (subActionOf b) =
              st.log.filterMap (subActionOf b) := fun b hb => by
          rw [hstep]; simp [List.filterMap_append, hact_ne b hb]
        have hfilt_t_ne : ∀ b, b ≠ b0 →
            (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log.filterMap (subTimeOf b) =
              st.log.filterMap (subTimeOf b) := fun b hb => by
          rw [hstep]; simp [List.filterMap_append, subTimeOf, hact_ne b hb]
        have hsub0_step : execTrace (Sub b0) (st.log.filterMap (subActionOf b0) ++ [.invoke p mop]) =
            stepTrace (Sub b0) (execTrace (Sub b0) (st.log.filterMap (subActionOf b0)))
              (.invoke p mop) := by
          simp [execTrace, execTraceFrom_append, execTraceFrom]
        have hval_mop : validSubOp b0 p mop := hinv_valid p s b0 mop hPs hna
        have hsub_tr0 := traceInv_exec (Sub b0) (validSubOp b0) (hinv.sub_val b0)
        refine ⟨htr', fun b => ?_, fun b j => ?_, fun q invq sq hq hsq => ?_,
          fun q hq b => ?_, fun q invq sq b subq hq hsq => ?_, fun e he => ?_,
          fun b => ?_, fun b recB hrecB => ?_⟩
        · by_cases hb : b = b0
          · subst hb; rw [hfilt_b0]
            exact validSched_append_singleton (Sub b) (validSubOp b) _ (hinv.sub_val b)
              (.invoke p mop) ⟨hsub_none b, hval_mop⟩
          · rw [hfilt_ne b hb]; exact hinv.sub_val b
        · by_cases hb : b = b0
          · subst hb; rw [hfilt_b0, hsub0_step, hstep]
            simp only [stepTrace, hsub_none b]
            exact hinv.base_match b j
          · rw [hfilt_ne b hb, hstep]; exact hinv.base_match b j
        · rw [hstep] at hq
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
            subst hq; cases hsq
          · simp only [Function.update_of_ne hqp] at hq
            obtain ⟨hPq, hnoneq⟩ := hinv.proc_outer q invq sq hq hsq
            refine ⟨hPq, fun b => ?_⟩
            by_cases hb : b = b0
            · subst hb; rw [hfilt_b0, hsub0_step]
              simp [stepTrace, hsub_none b, Function.update_of_ne hqp, hnoneq b]
            · rw [hfilt_ne b hb]; exact hnoneq b
        · rw [hstep] at hq
          by_cases hqp : q = p
          · subst hqp; simp [Function.update] at hq
          · simp only [Function.update_of_ne hqp] at hq
            by_cases hb : b = b0
            · subst hb; rw [hfilt_b0, hsub0_step]
              simp [stepTrace, hsub_none b, Function.update_of_ne hqp, hinv.proc_none q hq b]
            · rw [hfilt_ne b hb]; exact hinv.proc_none q hq b
        · rw [hstep] at hq
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
            subst hq; cases hsq
            refine ⟨hPs, fun b' hb' => ?_, ?_⟩
            · rw [hfilt_ne b' hb']; exact hsub_none b'
            · rw [hfilt_b0, hsub0_step]
              simp only [stepTrace, hsub_none b0, Function.update_self]
              exact ⟨{ opId := (execTrace (Sub b0) (st.log.filterMap (subActionOf b0))).stepIdx,
                       op := mop, localSt := sub0 }, rfl, rfl, hna⟩
          · simp only [Function.update_of_ne hqp] at hq
            obtain ⟨hPq, hothq, invB, hpB, hlocB, hnaq⟩ := hinv.proc_inner q invq sq b subq hq hsq
            refine ⟨hPq, fun b' hb' => ?_, ?_⟩
            · by_cases hb0 : b' = b0
              · subst hb0; rw [hfilt_b0, hsub0_step]
                simp [stepTrace, hsub_none b', Function.update_of_ne hqp, hothq b' hb']
              · rw [hfilt_ne b' hb0]; exact hothq b' hb'
            · by_cases hb0 : b = b0
              · subst hb0; rw [hfilt_b0, hsub0_step]
                simp only [stepTrace, hsub_none b, Function.update_of_ne hqp]
                exact ⟨invB, hpB, hlocB, hnaq⟩
              · rw [hfilt_ne b hb0]; exact ⟨invB, hpB, hlocB, hnaq⟩
        · rw [hstep] at he
          rcases List.mem_append.1 he with he | he
          · exact hinv.log_shape e he
          · rcases List.mem_singleton.1 he with rfl
            exact ⟨rfl, rfl, mop, hna, rfl⟩
        · by_cases hb : b = b0
          · subst hb; rw [hfilt_t_b0, hstep]
            exact subTimes_lt_append_singleton _ st.stepIdx (hinv.subTimes_lt b)
          · rw [hfilt_t_ne b hb, hstep]
            exact ⟨(hinv.subTimes_lt b).1, fun t ht =>
              Nat.lt_succ_of_lt ((hinv.subTimes_lt b).2 t ht)⟩
        · by_cases hb : b = b0
          · subst hb
            rw [hfilt_b0, hsub0_step] at hrecB
            rw [hfilt_t_b0, hstep]
            simp only [stepTrace, hsub_none b, List.mem_append, List.mem_singleton] at hrecB
            rcases hrecB with hrecB | rfl
            · obtain ⟨⟨t0, s0, sub0', c0, ht0, hlog0, hna0⟩, hret0⟩ :=
                hinv.sub_recs_sync b recB hrecB
              have ht0_lt : t0 < st.log.length := by
                by_contra hge
                simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlog0
              have hrt_lt : recB.startTime < (st.log.filterMap (subTimeOf b)).length := by
                rw [subTimes_length_eq]
                have hrb := (hsub_tr0.records_bounds recB hrecB).2.1
                simpa [execTrace, execTraceFrom_stepIdx, initTraceState] using hrb
              refine ⟨⟨t0, s0, sub0', c0, ?_, ?_, hna0⟩, fun kr r hkr => ?_⟩
              · rw [getElem?_append_left_of_lt _ _ hrt_lt]; exact ht0
              · rw [getElem?_append_left_of_lt _ _ ht0_lt]; exact hlog0
              · obtain ⟨tr, cr, sr, subr, htr_t, htr_log⟩ := hret0 kr r hkr
                have hkr_lt : kr < (st.log.filterMap (subTimeOf b)).length := by
                  rw [subTimes_length_eq]
                  have hrb := ((hsub_tr0.records_bounds recB hrecB).2.2.2 kr r hkr).2
                  simpa [execTrace, execTraceFrom_stepIdx, initTraceState] using hrb
                have hltr : tr < st.log.length := by
                  by_contra hge
                  simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htr_log
                exact ⟨tr, cr, sr, subr,
                  by rw [getElem?_append_left_of_lt _ _ hkr_lt]; exact htr_t,
                  by rw [getElem?_append_left_of_lt _ _ hltr]; exact htr_log⟩
            · have hlen_t : (execTrace (Sub b) (st.log.filterMap (subActionOf b))).stepIdx =
                  (st.log.filterMap (subTimeOf b)).length := by
                simp [subTimes_length_eq, execTrace, execTraceFrom_stepIdx, initTraceState]
              refine ⟨⟨st.stepIdx, s, sub0, inv.opId, ?_, ?_, hna⟩, fun kr r hkr => by cases hkr⟩
              · simp [hlen_t]
              · simp [hinv.comp_trace.stepIdx_eq_log_len, logNew]
          · rw [hfilt_ne b hb] at hrecB
            rw [hfilt_t_ne b hb, hstep]
            obtain ⟨⟨t0, s0, sub0', c0, ht0, hlog0, hna0⟩, hret0⟩ := hinv.sub_recs_sync b recB hrecB
            have hlt0 : t0 < st.log.length := by
              by_contra hge
              simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlog0
            refine ⟨⟨t0, s0, sub0', c0, ht0, by rw [getElem?_append_left_of_lt _ _ hlt0]; exact hlog0, hna0⟩,
              fun kr r hkr => ?_⟩
            obtain ⟨tr, cr, sr, subr, htr_t, htr_log⟩ := hret0 kr r hkr
            have hlt_r : tr < st.log.length := by
              by_contra hge
              simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htr_log
            exact ⟨tr, cr, sr, subr, htr_t, by rw [getElem?_append_left_of_lt _ _ hlt_r]; exact htr_log⟩
    | inner s b0 sub =>
      obtain ⟨hPs, hother_none, invB, hpinvB, hlocB, hna_s⟩ := hinv.proc_inner p inv s b0 sub hpinv hst
      let subSt := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
      cases hnaB : (Sub b0).nextAct p sub with
      | none =>
        let sub' := (Sub b0).stepLocal p sub
        let sAfter : (composeImpl I subNum subBase Sub).State :=
          match (Sub b0).result sub' with
          | none => .inner s b0 sub'
          | some r => .outer (I.stepObj p s b0 r)
        let logNew : StepLog (composeImpl I subNum subBase Sub) :=
          .localStep st.stepIdx inv.opId p (.inner s b0 sub) sAfter ((composeImpl I subNum subBase Sub).result sAfter)
        let logNewSub : StepLog (Sub b0) :=
          .localStep subSt.stepIdx invB.opId p sub sub' ((Sub b0).result sub')
        refine extractInv_step_inner_aux I subNum subBase Sub validTargetOp validSubOp ProcInv
          hinv_obj hinv p inv hpinv s b0 sub hst hPs hother_none invB hpinvB hlocB hna_s
          sub' st.baseVal subSt.baseVal (fun j => hinv.base_match b0 j) (fun _ _ _ => rfl)
          logNew logNewSub ?_ ?_ ?_ ?_ rfl ?_ ?_ htr'
        · simp [logNew, subActionOf]
        · intro b hb; simp [logNew, subActionOf, hb.symm]
        · cases hresB : (Sub b0).result sub' with
          | none => simp [stepTrace, hpinv, composeImpl, hst, hnaB, sub', sAfter, logNew, hresB]
          | some r =>
            cases hresC : I.result (I.stepObj p s b0 r) <;>
              simp [stepTrace, hpinv, composeImpl, hst, hnaB, sub', sAfter, logNew, hresB, hresC]
        · cases hresB' : (Sub b0).result sub' <;>
            simp [stepTrace, subSt, hpinvB, hlocB, hnaB, sub', logNewSub, hresB']
        · dsimp only [compLogShape, logNew]
          cases hresB : (Sub b0).result sub' with
          | none =>
            exact Or.inl ⟨s, b0, sub', by simp [sAfter, hresB, composeImpl]⟩
          | some r =>
            exact Or.inr ⟨r, I.stepObj p s b0 r, by simp [sAfter, hresB, composeImpl]⟩
        · intro r hr; exact Or.inl (by simp only [logNew, sAfter, hr, composeImpl])
      | some actB =>
        rcases actB with ⟨j0, sop⟩
        let subRes := (subBase b0 j0).spec (subSt.baseVal j0) sop
        let sub' := (Sub b0).stepObj p sub j0 subRes.2
        let dCast : (flatBaseObj subNum subBase (flatPack b0 j0)).Dom :=
          cast (congrArg ObjSpec.Dom (flatBaseObj_pack b0 j0).symm) subRes.1
        let baseVal' : (o' : Fin (flatSum subNum)) → (flatBaseObj subNum subBase o').Dom :=
          fun o' => if h : o' = flatPack b0 j0 then h ▸ dCast else st.baseVal o'
        let subBaseVal' : (j' : Fin (subNum b0)) → (subBase b0 j').Dom :=
          fun j' => if h : j' = j0 then h ▸ subRes.1 else subSt.baseVal j'
        have hspec_eq := objSpec_cast_eq (flatBaseObj_pack b0 j0).symm
          (st.baseVal (flatPack b0 j0)) (subSt.baseVal j0) (hinv.base_match b0 j0) sop
        have hcast_upd := cast_dom_flatPack_update st.baseVal b0 j0 subRes.1
        let sAfter : (composeImpl I subNum subBase Sub).State :=
          match (Sub b0).result sub' with
          | none => .inner s b0 sub'
          | some r => .outer (I.stepObj p s b0 r)
        let logNew : StepLog (composeImpl I subNum subBase Sub) :=
          .objStep st.stepIdx inv.opId p (flatPack b0 j0)
            (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j0).symm) sop)
            ((flatBaseObj subNum subBase (flatPack b0 j0)).spec (st.baseVal (flatPack b0 j0))
              (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j0).symm) sop)).2
            (.inner s b0 sub) sAfter ((composeImpl I subNum subBase Sub).result sAfter)
        let logNewSub : StepLog (Sub b0) :=
          .objStep subSt.stepIdx invB.opId p j0 sop subRes.2 sub sub' ((Sub b0).result sub')
        refine extractInv_step_inner_aux I subNum subBase Sub validTargetOp validSubOp ProcInv
          hinv_obj hinv p inv hpinv s b0 sub hst hPs hother_none invB hpinvB hlocB hna_s
          sub' baseVal' subBaseVal' ?_ ?_ logNew logNewSub ?_ ?_ ?_ ?_ rfl ?_ ?_ htr'
        · intro j
          by_cases hj : j = j0
          · subst hj
            have h1 : subBaseVal' j = subRes.1 := by simp [subBaseVal']
            rw [h1, hcast_upd.1]
          · have h1 : subBaseVal' j = subSt.baseVal j := by simp [subBaseVal', hj]
            have h2 := hcast_upd.2 b0 j (fun h => by cases h; exact hj rfl)
            rw [h1, h2, hinv.base_match b0 j]
        · intro b j hb
          exact hcast_upd.2 b j (fun h => hb (congrArg Sigma.fst h))
        · simp [logNew, subActionOf]
        · intro b hb; simp [logNew, subActionOf, hb.symm]
        · have hbv : (fun o' => if h : o' = flatPack b0 j0 then
              h ▸ ((flatBaseObj subNum subBase (flatPack b0 j0)).spec (st.baseVal (flatPack b0 j0))
                (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j0).symm) sop)).1
              else st.baseVal o') = baseVal' := by
            funext o'
            by_cases ho : o' = flatPack b0 j0
            · subst ho; simp [baseVal', dCast, hspec_eq.1, subRes]
            · simp [baseVal', ho]
          have hso_gen : ∀ (u : Σ c : Fin midNum, Fin (subNum c))
              (hu : u = ⟨b0, j0⟩) (resp : (subBase u.1 u.2).Resp),
              resp ≍ subRes.2 →
              compStepObjSigma I subNum subBase Sub p s b0 sub u resp = sAfter := by
            rintro _ rfl resp hreq
            cases eq_of_heq hreq
            dsimp only [compStepObjSigma, sAfter]
            simp only [dite_eq_left]
            rfl
          have hso : compStepObjSigma I subNum subBase Sub p s b0 sub
              (flatUnpack (flatPack b0 j0))
              ((flatBaseObj subNum subBase (flatPack b0 j0)).spec (st.baseVal (flatPack b0 j0))
                (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j0).symm) sop)).2 = sAfter := by
            rw [hspec_eq.2]
            exact hso_gen (flatUnpack (flatPack b0 j0)) (flatUnpack_flatPack b0 j0) _
              (cast_heq _ _)
          cases hresB : (Sub b0).result sub' with
          | none => simp [stepTrace, hpinv, composeImpl, hst, hnaB, hbv, hso, sAfter, hresB, logNew]
          | some r =>
            cases hresC : I.result (I.stepObj p s b0 r) <;>
              simp [stepTrace, hpinv, composeImpl, hst, hnaB, hbv, hso, sAfter, hresB, hresC, logNew]
        · cases hresB' : (Sub b0).result sub' <;>
            simp [stepTrace, subSt, hpinvB, hlocB, hnaB, subRes, sub', subBaseVal', logNewSub, hresB']
        · dsimp only [compLogShape, logNew]
          cases hresB : (Sub b0).result sub' with
          | none =>
            exact Or.inl ⟨s, b0, sub', by simp [sAfter, hresB, composeImpl]⟩
          | some r =>
            exact Or.inr ⟨r, I.stepObj p s b0 r, by simp [sAfter, hresB, composeImpl]⟩
        · intro r hr
          refine Or.inr ⟨flatPack b0 j0,
            cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j0).symm) sop,
            ((flatBaseObj subNum subBase (flatPack b0 j0)).spec (st.baseVal (flatPack b0 j0))
              (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j0).symm) sop)).2, ?_⟩
          simp only [logNew, sAfter, hr, composeImpl]

/-- `ExtractInv` holds after executing any valid finite `composeImpl` schedule. -/
theorem extractInv_exec {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop)
    (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → I.State → Prop)
    (hinv_start : ∀ p op, validTargetOp p op → ProcInv p (I.startOp p op))
    (hinv_loc : ∀ p s, ProcInv p s → I.nextAct p s = none → ProcInv p (I.stepLocal p s))
    (hinv_obj : ∀ p s b r, ProcInv p s → ProcInv p (I.stepObj p s b r))
    (hinv_valid : ∀ p s b mop, ProcInv p s → I.nextAct p s = some ⟨b, mop⟩ → validSubOp b p mop)
    (sched : List (ImplAction n Target))
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched) :
    ExtractInv I subNum subBase Sub validTargetOp validSubOp ProcInv
      (execTrace (composeImpl I subNum subBase Sub) sched) := by
  suffices h : ∀ (sched : List (ImplAction n Target))
      (st : ImplTraceState (composeImpl I subNum subBase Sub)),
      ExtractInv I subNum subBase Sub validTargetOp validSubOp ProcInv st →
      ValidScheduleFrom (composeImpl I subNum subBase Sub) validTargetOp st sched →
      ExtractInv I subNum subBase Sub validTargetOp validSubOp ProcInv
        (execTraceFrom (composeImpl I subNum subBase Sub) st sched) from
    h sched (initTraceState _)
      (extractInv_init I subNum subBase Sub validTargetOp validSubOp ProcInv) hs
  intro sched
  induction sched with
  | nil => intro st hinv _; exact hinv
  | cons a rest ih =>
    intro st hinv hv
    exact ih (stepTrace _ st a)
      (extractInv_step I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid hinv hv.1)
      hv.2

/-- Mark record `id` as completed at step `t` with response `r`. -/
def completeRec {n : ℕ} {Target : ObjSpec}
    (id t : ℕ) (r : Target.Resp) (rec : OpRecord n Target) : OpRecord n Target :=
  if rec.opId = id then { rec with retInfo := some (t, r) } else rec

/-- `completeRec` preserves `opId`. -/
@[simp] theorem completeRec_opId {n : ℕ} {Target : ObjSpec} (id t : ℕ) (r : Target.Resp)
    (rec : OpRecord n Target) : (completeRec id t r rec).opId = rec.opId := by
  by_cases h : rec.opId = id <;> simp [completeRec, h]

/-- `completeRec` preserves `proc`. -/
@[simp] theorem completeRec_proc {n : ℕ} {Target : ObjSpec} (id t : ℕ) (r : Target.Resp)
    (rec : OpRecord n Target) : (completeRec id t r rec).proc = rec.proc := by
  by_cases h : rec.opId = id <;> simp [completeRec, h]

/-- `completeRec` preserves `op`. -/
@[simp] theorem completeRec_op {n : ℕ} {Target : ObjSpec} (id t : ℕ) (r : Target.Resp)
    (rec : OpRecord n Target) : (completeRec id t r rec).op = rec.op := by
  by_cases h : rec.opId = id <;> simp [completeRec, h]

/-- `completeRec` preserves `startTime`. -/
@[simp] theorem completeRec_startTime {n : ℕ} {Target : ObjSpec} (id t : ℕ) (r : Target.Resp)
    (rec : OpRecord n Target) : (completeRec id t r rec).startTime = rec.startTime := by
  by_cases h : rec.opId = id <;> simp [completeRec, h]

/-- `completeRec` leaves records with `rec.opId ≠ id` unchanged. -/
theorem completeRec_eq_of_ne {n : ℕ} {Target : ObjSpec} {id t : ℕ} {r : Target.Resp}
    {rec : OpRecord n Target} (h : rec.opId ≠ id) : completeRec id t r rec = rec := by
  simp [completeRec, h]

/-- `completeRec` sets `retInfo := some (t, r)` when `rec.opId = id`. -/
theorem completeRec_eq_of_eq {n : ℕ} {Target : ObjSpec} {id t : ℕ} {r : Target.Resp}
    {rec : OpRecord n Target} (h : rec.opId = id) :
    completeRec id t r rec = { rec with retInfo := some (t, r) } := by
  simp [completeRec, h]

/-- Every prefix `sched.take k` of a valid schedule is valid. -/
theorem validScheduleFrom_take {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (validOp : Fin n → Target.Op → Prop) (sched : List (ImplAction n Target))
    (hs : ValidSched I validOp sched) (k : ℕ) : ValidSched I validOp (sched.take k) := by
  have hsplit : sched.take k ++ sched.drop k = sched := List.take_append_drop k sched
  rw [ValidSched, ← hsplit, validScheduleFrom_append] at hs
  exact hs.1

/-- Explicit state update of `stepTrace` on an idle `.invoke` action. -/
theorem stepTrace_invoke_none {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (st : ImplTraceState I) (p : Fin n) (op : Target.Op) (hp : st.proc p = none) :
    stepTrace I st (.invoke p op) =
      { stepIdx := st.stepIdx + 1
        baseVal := st.baseVal
        proc := Function.update st.proc p (some ⟨st.stepIdx, op, I.startOp p op⟩)
        activeSteps := Function.update st.activeSteps p 0
        records := st.records ++
          [{ opId := st.stepIdx, proc := p, op := op, startTime := st.stepIdx, retInfo := none }]
        log := st.log ++ [.invoke st.stepIdx p op] } := by
  simp [stepTrace, hp]

/-- Explicit state update of `stepTrace` on a `.step` with `nextAct = none`. -/
theorem stepTrace_step_none_act {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (st : ImplTraceState I) (p : Fin n) (inv : ActiveInv I)
    (hp : st.proc p = some inv) (hna : I.nextAct p inv.localSt = none) :
    let sAfter := I.stepLocal p inv.localSt
    let ret := I.result sAfter
    stepTrace I st (.step p) =
      { stepIdx := st.stepIdx + 1
        baseVal := st.baseVal
        proc := match ret with
          | none => Function.update st.proc p (some ⟨inv.opId, inv.op, sAfter⟩)
          | some _ => Function.update st.proc p none
        activeSteps := match ret with
          | none => Function.update st.activeSteps p (st.activeSteps p + 1)
          | some _ => Function.update st.activeSteps p 0
        records := match ret with
          | none => st.records
          | some r => st.records.map (completeRec inv.opId st.stepIdx r)
        log := st.log ++ [.localStep st.stepIdx inv.opId p inv.localSt sAfter ret] } := by
  intro sAfter ret
  cases hres : I.result (I.stepLocal p inv.localSt) <;>
    simp [stepTrace, hp, hna, sAfter, ret, hres, completeRec]

/-- Explicit state update of `stepTrace` on a `.step` with `nextAct = some`. -/
theorem stepTrace_step_some_act {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (st : ImplTraceState I) (p : Fin n) (inv : ActiveInv I)
    (hp : st.proc p = some inv) (o : Fin numBase) (bop : (baseObj o).Op)
    (hna : I.nextAct p inv.localSt = some ⟨o, bop⟩) :
    let res := (baseObj o).spec (st.baseVal o) bop
    let baseVal' : (o' : Fin numBase) → (baseObj o').Dom :=
      fun o' => if h : o' = o then h ▸ res.1 else st.baseVal o'
    let sAfter := I.stepObj p inv.localSt o res.2
    let ret := I.result sAfter
    stepTrace I st (.step p) =
      { stepIdx := st.stepIdx + 1
        baseVal := baseVal'
        proc := match ret with
          | none => Function.update st.proc p (some ⟨inv.opId, inv.op, sAfter⟩)
          | some _ => Function.update st.proc p none
        activeSteps := match ret with
          | none => Function.update st.activeSteps p (st.activeSteps p + 1)
          | some _ => Function.update st.activeSteps p 0
        records := match ret with
          | none => st.records
          | some r => st.records.map (completeRec inv.opId st.stepIdx r)
        log := st.log ++ [.objStep st.stepIdx inv.opId p o bop res.2 inv.localSt sAfter ret] } := by
  intro res baseVal' sAfter ret
  cases hres : I.result (I.stepObj p inv.localSt o res.2) <;>
    simp [stepTrace, hp, hna, res, baseVal', sAfter, ret, hres, completeRec]

private theorem stepTrace_log_ext {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (st : ImplTraceState I) (a : ImplAction n Target) :
    ∃ e, (stepTrace I st a).log = st.log ++ [e] := by
  cases a with
  | invoke p op =>
    cases hp : st.proc p with
    | none => exact ⟨.invoke st.stepIdx p op, by simp [stepTrace, hp]⟩
    | some _ => exact ⟨.noop st.stepIdx, by simp [stepTrace, hp]⟩
  | step p =>
    cases hp : st.proc p with
    | none => exact ⟨.noop st.stepIdx, by simp [stepTrace, hp]⟩
    | some inv =>
      cases hna : I.nextAct p inv.localSt with
      | none =>
        exact ⟨.localStep st.stepIdx inv.opId p inv.localSt (I.stepLocal p inv.localSt)
          (I.result (I.stepLocal p inv.localSt)), by simp [stepTrace, hp, hna]⟩
      | some act =>
        let res := (baseObj act.1).spec (st.baseVal act.1) act.2
        let sA := I.stepObj p inv.localSt act.1 res.2
        exact ⟨.objStep st.stepIdx inv.opId p act.1 act.2 res.2 inv.localSt sA (I.result sA),
          by simp [stepTrace, hp, hna, res, sA]⟩

/-- The log after `sched.take k` equals `(execTrace I sched).log.take k`. -/
theorem execTrace_log_take {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (validOp : Fin n → Target.Op → Prop) (sched : List (ImplAction n Target))
    (hs : ValidSched I validOp sched) (k : ℕ) :
    (execTrace I (sched.take k)).log = (execTrace I sched).log.take k := by
  have hsplit : sched.take k ++ sched.drop k = sched := List.take_append_drop k sched
  have htr_k := traceInv_exec I validOp (validScheduleFrom_take I validOp sched hs k)
  have heq : execTrace I sched = execTraceFrom I (execTrace I (sched.take k)) (sched.drop k) := by
    conv_lhs => rw [← hsplit]
    rw [execTrace, execTraceFrom_append]; rfl
  have hlog_ext : ∀ (sc : List (ImplAction n Target)) (st0 : ImplTraceState I),
      ∃ suffix, (execTraceFrom I st0 sc).log = st0.log ++ suffix := by
    intro sc
    induction sc with
    | nil => intro st0; exact ⟨[], by simp [execTraceFrom]⟩
    | cons a rest ih =>
      intro st0
      obtain ⟨suf, hsuf⟩ := ih (stepTrace I st0 a)
      obtain ⟨e, he⟩ := stepTrace_log_ext I st0 a
      exact ⟨e :: suf, by simp [execTraceFrom, hsuf, he, List.append_assoc]⟩
  obtain ⟨suf, hsuf⟩ := hlog_ext (sched.drop k) (execTrace I (sched.take k))
  have hfull : (execTrace I sched).log = (execTrace I (sched.take k)).log ++ suf := by
    rw [heq]; exact hsuf
  have hlen_k : (execTrace I (sched.take k)).log.length = min k sched.length := by
    rw [← htr_k.stepIdx_eq_log_len]
    simpa [execTrace, initTraceState, List.length_take] using
      execTraceFrom_stepIdx I (initTraceState I) (sched.take k)
  by_cases hk : k ≤ sched.length
  · rw [hfull]
    exact (List.take_left' (hlen_k.trans (Nat.min_eq_left hk))).symm
  · have htake : sched.take k = sched := List.take_of_length_le (Nat.le_of_not_le hk)
    have hlog_full := traceInv_exec I validOp hs |>.stepIdx_eq_log_len
    have hstep_full : (execTrace I sched).stepIdx = sched.length := by
      simpa [execTrace, initTraceState] using execTraceFrom_stepIdx I (initTraceState I) sched
    rw [htake, List.take_of_length_le]; rw [← hlog_full, hstep_full]; omega

/-- Two-way active-step outcome split (`result = none` vs `result = some r`). -/
theorem stepTrace_step_branch {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (st : ImplTraceState I) (p : Fin n) (inv0 : ActiveInv I) (hpinv0 : st.proc p = some inv0) :
    (∃ sAfter, I.result sAfter = none ∧
      (stepTrace I st (.step p)).proc = Function.update st.proc p (some ⟨inv0.opId, inv0.op, sAfter⟩) ∧
      (stepTrace I st (.step p)).records = st.records) ∨
    (∃ r,
      (stepTrace I st (.step p)).proc = Function.update st.proc p none ∧
      (stepTrace I st (.step p)).records = st.records.map (completeRec inv0.opId st.stepIdx r)) := by
  cases hna : I.nextAct p inv0.localSt with
  | none =>
    cases hres : I.result (I.stepLocal p inv0.localSt) with
    | none =>
      refine Or.inl ⟨I.stepLocal p inv0.localSt, hres, ?_, ?_⟩ <;>
        rw [stepTrace_step_none_act I st p inv0 hpinv0 hna] <;> simp [hres]
    | some r =>
      refine Or.inr ⟨r, ?_, ?_⟩ <;>
        rw [stepTrace_step_none_act I st p inv0 hpinv0 hna] <;> simp [hres]
  | some act =>
    rcases act with ⟨o, bop⟩
    cases hres : I.result (I.stepObj p inv0.localSt o ((baseObj o).spec (st.baseVal o) bop).2) with
    | none =>
      refine Or.inl ⟨_, hres, ?_, ?_⟩ <;>
        rw [stepTrace_step_some_act I st p inv0 hpinv0 o bop hna] <;> simp [hres]
    | some r =>
      refine Or.inr ⟨r, ?_, ?_⟩ <;>
        rw [stepTrace_step_some_act I st p inv0 hpinv0 o bop hna] <;> simp [hres]

/-- Pending-record, per-process disjointness, and invoke-log alignment invariants. -/
theorem trace_record_history {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (validOp : Fin n → Target.Op → Prop) (sched : List (ImplAction n Target))
    (hs : ValidSched I validOp sched) :
    let st := execTrace I sched
    (∀ rec ∈ st.records, rec.retInfo = none →
      ∃ inv, st.proc rec.proc = some inv ∧ inv.opId = rec.opId) ∧
    (∀ rec1 ∈ st.records, ∀ rec2 ∈ st.records, rec1.opId < rec2.opId → rec1.proc = rec2.proc →
      ∃ kr1 r1, rec1.retInfo = some (kr1, r1) ∧ kr1 < rec2.startTime) ∧
    (∀ rec ∈ st.records, st.log[rec.startTime]? = some (.invoke rec.startTime rec.proc rec.op)) := by
  suffices h : ∀ (sc : List (ImplAction n Target)) (st0 : ImplTraceState I),
      TraceInv validOp st0 → ValidScheduleFrom I validOp st0 sc →
      ((∀ rec ∈ st0.records, rec.retInfo = none →
          ∃ inv, st0.proc rec.proc = some inv ∧ inv.opId = rec.opId) ∧
       (∀ rec1 ∈ st0.records, ∀ rec2 ∈ st0.records, rec1.opId < rec2.opId → rec1.proc = rec2.proc →
          ∃ kr1 r1, rec1.retInfo = some (kr1, r1) ∧ kr1 < rec2.startTime) ∧
       (∀ rec ∈ st0.records, st0.log[rec.startTime]? = some (.invoke rec.startTime rec.proc rec.op))) →
      let st1 := execTraceFrom I st0 sc
      (∀ rec ∈ st1.records, rec.retInfo = none →
        ∃ inv, st1.proc rec.proc = some inv ∧ inv.opId = rec.opId) ∧
      (∀ rec1 ∈ st1.records, ∀ rec2 ∈ st1.records, rec1.opId < rec2.opId → rec1.proc = rec2.proc →
        ∃ kr1 r1, rec1.retInfo = some (kr1, r1) ∧ kr1 < rec2.startTime) ∧
      (∀ rec ∈ st1.records, st1.log[rec.startTime]? = some (.invoke rec.startTime rec.proc rec.op)) by
    exact h sched (initTraceState I) (traceInv_init I validOp) hs
      ⟨fun _ hm => by simp [initTraceState] at hm,
       fun _ hm => by simp [initTraceState] at hm,
       fun _ hm => by simp [initTraceState] at hm⟩
  intro sc
  induction sc with
  | nil => intro st0 _ _ h0; exact h0
  | cons a rest ih =>
    intro st0 htr0 hv0 ⟨hp, hd, hl⟩
    have htr1 := traceInv_step htr0 hv0.1
    apply ih (stepTrace I st0 a) htr1 hv0.2
    cases a with
    | invoke p op =>
      rcases hv0.1 with ⟨hp_none, _⟩
      rw [stepTrace_invoke_none I st0 p op hp_none]
      refine ⟨?_, ?_, ?_⟩
      · intro rec hrec hret
        dsimp only at hrec ⊢
        rcases List.mem_append.1 hrec with hmem | hmem
        · obtain ⟨inv, hinv, hid⟩ := hp rec hmem hret
          have hne : rec.proc ≠ p := fun heq => by rw [heq, hp_none] at hinv; cases hinv
          exact ⟨inv, by simp [Function.update_of_ne hne, hinv], hid⟩
        · rcases List.mem_singleton.1 hmem with rfl
          exact ⟨⟨st0.stepIdx, op, I.startOp p op⟩, by simp [Function.update_self], rfl⟩
      · intro rec1 h1 rec2 h2 hlt hpeq
        dsimp only at h1 h2 hlt hpeq
        rcases List.mem_append.1 h1 with h1' | h1' <;> rcases List.mem_append.1 h2 with h2' | h2'
        · exact hd rec1 h1' rec2 h2' hlt hpeq
        · rcases List.mem_singleton.1 h2' with rfl
          have hnot : rec1.retInfo ≠ none := fun hnone => by
            obtain ⟨inv, hinv, _⟩ := hp rec1 h1' hnone
            rw [hpeq, hp_none] at hinv; cases hinv
          cases hr1 : rec1.retInfo with
          | none => exact absurd hr1 hnot
          | some p1 => exact ⟨p1.1, p1.2, rfl, ((htr0.records_bounds rec1 h1').2.2.2 p1.1 p1.2 hr1).2⟩
        · rcases List.mem_singleton.1 h1' with rfl
          have := (htr0.records_bounds rec2 h2').1
          have := (htr0.records_bounds rec2 h2').2.1
          dsimp only at hlt; omega
        · rcases List.mem_singleton.1 h1' with rfl; rcases List.mem_singleton.1 h2' with rfl; omega
      · intro rec hrec
        dsimp only at hrec ⊢
        rcases List.mem_append.1 hrec with hmem | hmem
        · have hlt : rec.startTime < st0.log.length := by
            rw [← htr0.stepIdx_eq_log_len]; exact (htr0.records_bounds rec hmem).2.1
          rw [List.getElem?_append_left hlt]; exact hl rec hmem
        · rcases List.mem_singleton.1 hmem with rfl
          dsimp only; rw [htr0.stepIdx_eq_log_len]; simp
    | step p =>
      have hpsome : (st0.proc p).isSome = true := hv0.1
      rw [Option.isSome_iff_exists] at hpsome
      rcases hpsome with ⟨inv0, hpinv0⟩
      obtain ⟨e, he⟩ := stepTrace_log_ext I st0 (.step p)
      rcases stepTrace_step_branch I st0 p inv0 hpinv0 with
        ⟨sAfter, _, hproc_eq, hrecs_eq⟩ | ⟨r, hproc_eq, hrecs_eq⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro rec hrec hret
          rw [hrecs_eq] at hrec; rw [hproc_eq]
          obtain ⟨inv, hinv, hid⟩ := hp rec hrec hret
          by_cases hqp : rec.proc = p
          · rw [hqp, hpinv0] at hinv; cases hinv
            exact ⟨⟨inv0.opId, inv0.op, sAfter⟩, by simp [hqp, Function.update_self], hid⟩
          · exact ⟨inv, by simp [Function.update_of_ne hqp, hinv], hid⟩
        · intro rec1 h1 rec2 h2 hlt hpeq
          rw [hrecs_eq] at h1 h2; exact hd rec1 h1 rec2 h2 hlt hpeq
        · intro rec hrec
          rw [hrecs_eq] at hrec; rw [he]
          have hlt : rec.startTime < st0.log.length := by
            rw [← htr0.stepIdx_eq_log_len]; exact (htr0.records_bounds rec hrec).2.1
          rw [List.getElem?_append_left hlt]; exact hl rec hrec
      · refine ⟨?_, ?_, ?_⟩
        · intro rec hrec hret
          rw [hrecs_eq, List.mem_map] at hrec; rcases hrec with ⟨recOld, hrecOld, rfl⟩
          rw [hproc_eq]
          by_cases hid : recOld.opId = inv0.opId
          · simp [completeRec_eq_of_eq hid] at hret
          · rw [completeRec_eq_of_ne hid] at hret ⊢
            obtain ⟨inv, hinv, hid'⟩ := hp recOld hrecOld hret
            have hne : recOld.proc ≠ p := fun hqp => by
              rw [hqp, hpinv0] at hinv; cases hinv; exact hid hid'.symm
            exact ⟨inv, by simp [Function.update_of_ne hne, hinv], hid'⟩
        · intro rec1 h1 rec2 h2 hlt hpeq
          rw [hrecs_eq, List.mem_map] at h1 h2
          rcases h1 with ⟨r1o, hr1o, rfl⟩; rcases h2 with ⟨r2o, hr2o, rfl⟩
          simp only [completeRec_opId, completeRec_proc, completeRec_startTime] at hlt hpeq ⊢
          obtain ⟨kr1, v1, hret1, hlt1⟩ := hd r1o hr1o r2o hr2o hlt hpeq
          by_cases heq1 : r1o.opId = inv0.opId
          · obtain ⟨_, rec0, hrec0, hrec0_id, _, _, hrec0_ret⟩ := htr0.proc_active p inv0 hpinv0
            have := opRecord_eq_of_opId_eq htr0.records_nodup hr1o hrec0 (heq1.trans hrec0_id.symm)
            rw [this, hrec0_ret] at hret1; cases hret1
          · rw [completeRec_eq_of_ne heq1]; exact ⟨kr1, v1, hret1, hlt1⟩
        · intro rec hrec
          rw [hrecs_eq, List.mem_map] at hrec; rcases hrec with ⟨r0, hr0, rfl⟩
          simp only [completeRec_startTime, completeRec_proc, completeRec_op]
          rw [he]
          have hlt : r0.startTime < st0.log.length := by
            rw [← htr0.stepIdx_eq_log_len]; exact (htr0.records_bounds r0 hr0).2.1
          rw [List.getElem?_append_left hlt]; exact hl r0 hr0

/-- Single-step record preservation forward and backward. -/
theorem stepTrace_records_mono {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop)
    {st0 : ImplTraceState I} (htr0 : TraceInv validOp st0)
    {a : ImplAction n Target} (ha : ValidAction validOp st0 a) :
    (∀ rec0 ∈ st0.records, ∃ rec1 ∈ (stepTrace I st0 a).records,
      rec1.opId = rec0.opId ∧ rec1.proc = rec0.proc ∧ rec1.op = rec0.op ∧
      rec1.startTime = rec0.startTime ∧ (∀ t r, rec0.retInfo = some (t, r) → rec1.retInfo = some (t, r))) ∧
    (∀ rec1 ∈ (stepTrace I st0 a).records, rec1.startTime < st0.stepIdx →
      ∃ rec0 ∈ st0.records, rec0.opId = rec1.opId ∧ rec0.proc = rec1.proc ∧ rec0.op = rec1.op ∧
      rec0.startTime = rec1.startTime ∧ (∀ t r, rec0.retInfo = some (t, r) → rec1.retInfo = some (t, r))) := by
  cases a with
  | invoke p op =>
    rcases ha with ⟨hp_none, _⟩
    rw [stepTrace_invoke_none I st0 p op hp_none]
    refine ⟨fun rec0 h0 => ⟨rec0, List.mem_append_left _ h0, rfl, rfl, rfl, rfl, fun _ _ h => h⟩,
      fun rec1 h1 hlt => ?_⟩
    rcases List.mem_append.1 h1 with h0 | h0
    · exact ⟨rec1, h0, rfl, rfl, rfl, rfl, fun _ _ h => h⟩
    · rcases List.mem_singleton.1 h0 with rfl; dsimp only at hlt; omega
  | step p =>
    have hpsome : (st0.proc p).isSome = true := ha
    rw [Option.isSome_iff_exists] at hpsome
    rcases hpsome with ⟨inv0, hpinv0⟩
    obtain ⟨_, recA, hrecA, hrecA_id, _, _, hrecA_ret⟩ := htr0.proc_active p inv0 hpinv0
    rcases stepTrace_step_branch I st0 p inv0 hpinv0 with ⟨_, _, _, hreq⟩ | ⟨r, _, hreq⟩
    · rw [hreq]
      exact ⟨fun rec0 h0 => ⟨rec0, h0, rfl, rfl, rfl, rfl, fun _ _ h => h⟩,
        fun rec1 h1 _ => ⟨rec1, h1, rfl, rfl, rfl, rfl, fun _ _ h => h⟩⟩
    · refine ⟨fun rec0 h0 => ?_, fun rec1 h1 _ => ?_⟩
      · rw [hreq]
        refine ⟨completeRec inv0.opId st0.stepIdx r rec0, List.mem_map_of_mem h0,
          by simp, by simp, by simp, by simp, fun t r' htr' => ?_⟩
        by_cases hid : rec0.opId = inv0.opId
        · have heq := opRecord_eq_of_opId_eq htr0.records_nodup h0 hrecA (hid.trans hrecA_id.symm)
          rw [heq, hrecA_ret] at htr'; cases htr'
        · rw [completeRec_eq_of_ne hid]; exact htr'
      · rw [hreq, List.mem_map] at h1; rcases h1 with ⟨rec0, hrec0, rfl⟩
        refine ⟨rec0, hrec0, by simp, by simp, by simp, by simp, fun t r' htr' => ?_⟩
        by_cases hid : rec0.opId = inv0.opId
        · have heq := opRecord_eq_of_opId_eq htr0.records_nodup hrec0 hrecA (hid.trans hrecA_id.symm)
          rw [heq, hrecA_ret] at htr'; cases htr'
        · rw [completeRec_eq_of_ne hid]; exact htr'

/-- Forward record persistence across `execTraceFrom`. -/
theorem execTraceFrom_records_fwd {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop)
    (sc : List (ImplAction n Target)) (st0 : ImplTraceState I)
    (htr0 : TraceInv validOp st0) (hv0 : ValidScheduleFrom I validOp st0 sc) :
    ∀ rec0 ∈ st0.records, ∃ rec ∈ (execTraceFrom I st0 sc).records,
      rec.opId = rec0.opId ∧ rec.proc = rec0.proc ∧ rec.op = rec0.op ∧
      rec.startTime = rec0.startTime ∧ (∀ t r, rec0.retInfo = some (t, r) → rec.retInfo = some (t, r)) := by
  induction sc generalizing st0 with
  | nil => intro rec0 h0; exact ⟨rec0, h0, rfl, rfl, rfl, rfl, fun _ _ h => h⟩
  | cons a rest ih =>
    intro rec0 h0
    obtain ⟨rec1, h1, ha, hb, hc, hd, he⟩ := (stepTrace_records_mono I validOp htr0 hv0.1).1 rec0 h0
    obtain ⟨rec, h, a1, b1, c1, d1, e1⟩ :=
      ih (stepTrace I st0 a) (traceInv_step htr0 hv0.1) hv0.2 rec1 h1
    exact ⟨rec, h, a1.trans ha, b1.trans hb, c1.trans hc, d1.trans hd, fun t r hr => e1 t r (he t r hr)⟩

/-- Records present after `sched.take k` persist with matching metadata in `sched`. -/
theorem execTrace_take_records {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop)
    (sched : List (ImplAction n Target)) (hs : ValidSched I validOp sched) (k : ℕ) :
    ∀ recK ∈ (execTrace I (sched.take k)).records, ∃ rec ∈ (execTrace I sched).records,
      rec.opId = recK.opId ∧ rec.proc = recK.proc ∧ rec.op = recK.op ∧
      rec.startTime = recK.startTime ∧ (∀ t r, recK.retInfo = some (t, r) → rec.retInfo = some (t, r)) := by
  have hsplit : sched.take k ++ sched.drop k = sched := List.take_append_drop k sched
  have heq : execTrace I sched = execTraceFrom I (execTrace I (sched.take k)) (sched.drop k) := by
    conv_lhs => rw [← hsplit]
    rw [execTrace, execTraceFrom_append]; rfl
  have htr_k := traceInv_exec I validOp (validScheduleFrom_take I validOp sched hs k)
  have hv_drop : ValidScheduleFrom I validOp (execTrace I (sched.take k)) (sched.drop k) := by
    rw [ValidSched, ← hsplit, validScheduleFrom_append] at hs; exact hs.2
  rw [heq]
  exact execTraceFrom_records_fwd I validOp (sched.drop k) (execTrace I (sched.take k)) htr_k hv_drop

/-- Any record in `execTraceFrom` with `startTime < st0.stepIdx` originated in `st0`. -/
theorem execTraceFrom_records_mem_of_lt {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop)
    (sc : List (ImplAction n Target)) (st0 : ImplTraceState I)
    (htr0 : TraceInv validOp st0) (hv0 : ValidScheduleFrom I validOp st0 sc)
    (rec : OpRecord n Target) (hmem : rec ∈ (execTraceFrom I st0 sc).records)
    (hlt : rec.startTime < st0.stepIdx) :
    ∃ rec0 ∈ st0.records, rec0.opId = rec.opId ∧ rec0.proc = rec.proc ∧
      rec0.op = rec.op ∧ rec0.startTime = rec.startTime ∧
      (∀ t r, rec0.retInfo = some (t, r) → rec.retInfo = some (t, r)) := by
  induction sc generalizing st0 with
  | nil => exact ⟨rec, hmem, rfl, rfl, rfl, rfl, fun _ _ h => h⟩
  | cons a rest ih =>
    have htr1 := traceInv_step htr0 hv0.1
    have hle : st0.stepIdx ≤ (stepTrace I st0 a).stepIdx := by rw [stepTrace_stepIdx]; omega
    obtain ⟨rec1, h1, a1, b1, c1, d1, e1⟩ := ih (stepTrace I st0 a) htr1 hv0.2 hmem (by omega)
    obtain ⟨rec0, h0, a0, b0, c0, d0, e0⟩ :=
      (stepTrace_records_mono I validOp htr0 hv0.1).2 rec1 h1 (by rw [d1]; exact hlt)
    exact ⟨rec0, h0, a0.trans a1, b0.trans b1, c0.trans c1, d0.trans d1, fun t r hr => e1 t r (e0 t r hr)⟩

/-- Look up an `OpRecord` by its unique `opId`. -/
def findRecByOpId {n : ℕ} {Target : ObjSpec}
    (recs : List (OpRecord n Target)) (id : ℕ) : Option (OpRecord n Target) :=
  recs.find? (fun r => r.opId == id)

/-- `findRecByOpId` returns `some rec` for any `rec` in a `Nodup`-`opId` list. -/
theorem findRecByOpId_eq_some {n : ℕ} {Target : ObjSpec}
    {recs : List (OpRecord n Target)} (hnd : (recs.map OpRecord.opId).Nodup)
    {rec : OpRecord n Target} (hmem : rec ∈ recs) : findRecByOpId recs rec.opId = some rec := by
  induction recs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [findRecByOpId, List.find?_cons]
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · simp
    · have hne : (a.opId == rec.opId) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem')
      rw [hne]; exact ih hnd.2 hmem'

/-- Sequential consistency of `p ++ e :: q` extracts `S.spec` at element `e`. -/
theorem validSeqHistory_split_elem {S : ObjSpec} {d : S.Dom}
    {p q : List (LinEntry S)} {e : LinEntry S} (h : ValidSeqHistory S d (p ++ e :: q)) :
    (S.spec (runSeqHistory S d p) e.op).2 = e.resp ∧
    runSeqHistory S d (p ++ [e]) = (S.spec (runSeqHistory S d p) e.op).1 := by
  induction p generalizing d with
  | nil => rw [List.nil_append] at h; exact ⟨h.1.symm, by simp [runSeqHistory]⟩
  | cons _ _ ih => exact ih h.2

/-- Split key-sorted `< k + 1` filter into `< k` and `== k` buckets. -/
theorem pairwise_filter_lt_succ {α : Type*} (key : α → ℕ) (l : List α)
    (hp : List.Pairwise (fun a b => key a ≤ key b) l) (k : ℕ) :
    l.filter (fun x => key x < k + 1) =
    l.filter (fun x => key x < k) ++ l.filter (fun x => key x == k) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    simp only [List.filter_cons, Nat.lt_succ_iff]
    by_cases hlt : key x < k
    · have hle := Nat.le_of_lt hlt
      have hne : (key x == k) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
      have ih' := ih hp.2; simp only [Nat.lt_succ_iff] at ih'; simp [hlt, hle, hne, ih']
    · by_cases heq : key x = k
      · have hle := le_of_eq heq
        have h1 : xs.filter (fun y => key y < k) = [] :=
          List.filter_eq_nil_iff.2 fun y hy => by have := hp.1 y hy; simp; omega
        have h2 : xs.filter (fun y => key y ≤ k) = xs.filter (fun y => key y == k) :=
          List.filter_congr fun y hy => by
            have := hp.1 y hy
            by_cases hyk : key y = k
            · simp [hyk]
            · have hnot : ¬ key y ≤ k := by omega
              simp [hyk, hnot]
        simp [heq, h1, h2]
      · have hnle : ¬ key x ≤ k := by omega
        have h1 : xs.filter (fun y => key y ≤ k) = [] :=
          List.filter_eq_nil_iff.2 fun y hy => by have := hp.1 y hy; simp; omega
        have h2 : xs.filter (fun y => key y < k) = [] :=
          List.filter_eq_nil_iff.2 fun y hy => by have := hp.1 y hy; simp; omega
        have h3 : xs.filter (fun y => key y == k) = [] :=
          List.filter_eq_nil_iff.2 fun y hy => by have := hp.1 y hy; simp; omega
        simp [hlt, heq, hnle, h1, h2, h3]

/-- Key-sorted `< k` filter is a list prefix whose suffix has keys `≥ k`. -/
theorem pairwise_filter_lt_prefix {α : Type*} (key : α → ℕ) (l : List α)
    (hp : List.Pairwise (fun a b => key a ≤ key b) l) (k : ℕ) :
    ∃ suf : List α, l = l.filter (fun x => key x < k) ++ suf ∧ ∀ x ∈ suf, k ≤ key x := by
  induction l with
  | nil => exact ⟨[], by simp, fun _ h => by cases h⟩
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    by_cases hlt : key x < k
    · obtain ⟨suf, hsuf, hge⟩ := ih hp.2
      exact ⟨suf, by simpa [List.filter_cons, hlt] using congrArg (x :: ·) hsuf, hge⟩
    · have hnil : (x :: xs).filter (fun y => key y < k) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy'
          · simp [hlt]
          · have := hp.1 y hy'; simp; omega
      refine ⟨x :: xs, by simp [hnil], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy'
      · omega
      · have := hp.1 y hy'; omega

/-- Every scan-max key in `attachScanMax` satisfies any predicate closed over `m` and `f`. -/
theorem attachScanMax_fst_mem {α : Type*} (f : α → ℕ) (m : ℕ) (l : List α)
    (P : ℕ → Prop) (hPm : P m) (hPf : ∀ y ∈ l, P (f y)) :
    ∀ p ∈ attachScanMax f m l, P p.1 := by
  induction l generalizing m with
  | nil => intro _ h; cases h
  | cons y ys ih =>
    intro p hp
    simp only [attachScanMax, List.mem_cons] at hp
    have hPmax : P (max m (f y)) := by
      rcases le_total m (f y) with h | h
      · rw [max_eq_right h]; exact hPf y List.mem_cons_self
      · rw [max_eq_left h]; exact hPm
    rcases hp with rfl | hp'
    · exact hPmax
    · exact ih (max m (f y)) hPmax (fun z hz => hPf z (List.mem_cons_of_mem y hz)) p hp'

/-- `List.filterMap` distributes over list append. -/
theorem list_filterMap_append {α β : Type*} (f : α → Option β) (l₁ l₂ : List α) :
    (l₁ ++ l₂).filterMap f = l₁.filterMap f ++ l₂.filterMap f := by
  induction l₁ with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, List.filterMap_cons]; cases f a <;> simp [ih]

/-- Prefix-schedule step index and record persistence along `sc1 ++ sc2`. -/
theorem execTrace_prefix_records_sync {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (validOp : Fin n → Target.Op → Prop) (sc1 sc2 : List (ImplAction n Target))
    (hs : ValidSched I validOp (sc1 ++ sc2)) :
    (execTrace I sc1).stepIdx = sc1.length ∧
    ∀ rec1 ∈ (execTrace I sc1).records, ∃ rec ∈ (execTrace I (sc1 ++ sc2)).records,
      rec.opId = rec1.opId ∧ rec.proc = rec1.proc ∧ rec.op = rec1.op ∧
      rec.startTime = rec1.startTime ∧
      (∀ t r, rec1.retInfo = some (t, r) → rec.retInfo = some (t, r)) := by
  have hlen : (execTrace I sc1).stepIdx = sc1.length := by
    simpa [execTrace, initTraceState] using execTraceFrom_stepIdx I (initTraceState I) sc1
  refine ⟨hlen, ?_⟩
  have hrec := execTrace_take_records I validOp (sc1 ++ sc2) hs sc1.length
  simpa [List.take_left] using hrec


end TraceExtraction

end PNP.Qadri16TraceExtractionCore
