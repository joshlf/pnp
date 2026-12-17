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
import PNP.Qadri16TraceExtractionCore

/-!
# Compositional Linearizability and Simulation Invariant (Qadri 2016 Core)

Compositional simulation invariant and linearizability preservation for layered `ObjImpl`
compositions, formalizing the simulation core underlying Ammar Qadri's
*"m-Consensus Objects Are Pretty Powerful"*:
- OPODIS 2016, LIPIcs Vol. 70, Art. 27 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

1. **Simulation Invariant (`Section 1`):**
   - `SimInv`, `subEntry_bounds`, `subRec_active_at_k1`, `compose_inner_subStep_char`, and
     `composeImpl_simulation`.
2. **Linearizability Preservation (`Section 2`):**
   - `composeImpl_linearizable`.
-/

set_option autoImplicit false

namespace PNP.Qadri16CompositionalCore

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16TraceExtractionCore

/-! ## Section 1: Compositional Linearizability & Wait-Freedom -/

section CompositionalLinearizability

/-- Start log index of the composed execution step invoking sub-object operation `e`. -/
def subEntryStart {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (b : Fin midNum) (e : LinEntry (midObj b)) : ℕ :=
  let subSt := execTrace (Sub b) (st.log.filterMap (subActionOf b))
  let subTimes := st.log.filterMap (subTimeOf b)
  match findRecByOpId subSt.records e.opId with
  | some recB => (subTimes[recB.startTime]?).getD 0
  | none => 0

/-- End log index of the composed execution step completing sub-object operation `e`. -/
def subEntryEnd {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (b : Fin midNum) (e : LinEntry (midObj b)) : ℕ :=
  let subSt := execTrace (Sub b) (st.log.filterMap (subActionOf b))
  let subTimes := st.log.filterMap (subTimeOf b)
  match findRecByOpId subSt.records e.opId with
  | some recB =>
    match recB.retInfo with
    | some (kr, _) => (subTimes[kr]?).getD st.stepIdx
    | none => st.stepIdx
  | none => st.stepIdx

/-- Linearization entries of sub-object `b` annotated with monotonically scanned bucket times. -/
def taggedLBOf {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (b : Fin midNum) :
    List (ℕ × LinEntry (midObj b)) :=
  attachScanMax (subEntryStart I subNum subBase Sub st b) 0 (LB b)

/-- Linearization entries of sub-object `b` assigned to composed execution bucket `k`. -/
def subBucketEntries {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (b : Fin midNum) (k : ℕ) :
    List (ℕ × LinEntry (midObj b)) :=
  (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 == k)

/-- Simulated outer step actions emitted for sub-object `b` at composed step `k`. -/
def subBucketActions {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (b : Fin midNum) (k : ℕ) :
    List (ImplAction n Target) :=
  let subRecs := (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records
  (subBucketEntries I subNum subBase Sub st LB b k).filterMap (fun x =>
    (findRecByOpId subRecs x.2.opId).map (fun r => ImplAction.step r.proc))

/-- Simulated outer actions corresponding to composed execution step `k`. -/
def bucketActions {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (k : ℕ) : List (ImplAction n Target) :=
  match st.log[k]? with
  | some (.invoke _ p op) => [.invoke p op]
  | some (.localStep _ _ p (.outer _) (.outer _) _) => [.step p]
  | some (.localStep _ _ _ (.outer _) (.inner _ b _) _) =>
    subBucketActions I subNum subBase Sub st LB b k
  | _ => []

/-- Simulated schedule of `I` corresponding to the first `k` steps of a composed trace. -/
def simSchedPrefix {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (k : ℕ) : List (ImplAction n Target) :=
  (List.range k).flatMap (bucketActions I subNum subBase Sub st LB)

/-- Sub-object linearization prefix completed strictly before composed step `k`. -/
def doneLBOf {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (b : Fin midNum) (k : ℕ) :
    List (LinEntry (midObj b)) :=
  ((taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k)).map Prod.snd

/-- Length of the simulated outer schedule before composed step `t`. -/
def simBStart {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (t : ℕ) : ℕ :=
  (simSchedPrefix I subNum subBase Sub st LB t).length

/-- Length of the simulated outer schedule immediately after composed step `t`. -/
def simBEnd {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (t : ℕ) : ℕ :=
  (simSchedPrefix I subNum subBase Sub st LB (t + 1)).length

/-- Coupling invariant for a process executing inside a sub-object implementation. -/
def ProcInnerMatch {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) {b : Fin midNum}
    (subDone : List (ℕ × LinEntry (midObj b)))
    (subRecs : List (OpRecord n (midObj b))) (simSt : ImplTraceState I)
    (tBound : ℕ) (p : Fin n) (inv : ActiveInv (composeImpl I subNum subBase Sub))
    (s : I.State) : Prop :=
  ∃ recB ∈ subRecs, recB.proc = p ∧ recB.retInfo = none ∧
    (((∀ x ∈ subDone, x.2.opId ≠ recB.opId) ∧
      ∃ invI, simSt.proc p = some invI ∧
        invI.opId = simBStart I subNum subBase Sub st LB inv.opId ∧
        invI.op = inv.op ∧ invI.localSt = s) ∨
     (∃ x ∈ subDone, x.2.opId = recB.opId ∧
      match I.result (I.stepObj p s b x.2.resp) with
      | none => ∃ invI, simSt.proc p = some invI ∧
          invI.opId = simBStart I subNum subBase Sub st LB inv.opId ∧
          invI.op = inv.op ∧ invI.localSt = I.stepObj p s b x.2.resp
      | some r => simSt.proc p = none ∧
          ∃ recI ∈ simSt.records,
            recI.opId = simBStart I subNum subBase Sub st LB inv.opId ∧
            recI.op = inv.op ∧
            recI.startTime = simBStart I subNum subBase Sub st LB inv.opId ∧
            ∃ tI, recI.retInfo = some (tI, r) ∧ tI < tBound))

/-- Prefix simulation invariant relating composed execution `sched.take k` to `simSchedPrefix`. -/
structure SimInv {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop)
    (sched : List (ImplAction n Target))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (k : ℕ) : Prop where
  validI : ValidSched I validTargetOp
    (simSchedPrefix I subNum subBase Sub (execTrace (composeImpl I subNum subBase Sub) sched) LB k)
  base_eq : ∀ b : Fin midNum,
    (execTrace I (simSchedPrefix I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB k)).baseVal b =
    runSeqHistory (midObj b) (midObj b).init
      (doneLBOf I subNum subBase Sub (execTrace (composeImpl I subNum subBase Sub) sched) LB b k)
  proc_none : ∀ p : Fin n,
    (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc p = none →
    (execTrace I (simSchedPrefix I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB k)).proc p = none
  proc_outer : ∀ p inv s,
    (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc p = some inv →
    inv.localSt = .outer s →
    ∃ invI, (execTrace I (simSchedPrefix I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB k)).proc p = some invI ∧
      invI.opId = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB inv.opId ∧
      invI.op = inv.op ∧ invI.localSt = s
  proc_inner : ∀ p inv s b sub,
    (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc p = some inv →
    inv.localSt = .inner s b sub →
    ProcInnerMatch I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB
      ((taggedLBOf I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB b).filter (fun x => x.1 < k))
      (execTrace (Sub b) ((execTrace (composeImpl I subNum subBase Sub)
        (sched.take k)).log.filterMap (subActionOf b))).records
      (execTrace I (simSchedPrefix I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB k))
      (simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB k) p inv s
  records_fwd : ∀ recC ∈ (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).records,
    ∃ recI ∈ (execTrace I (simSchedPrefix I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB k)).records,
      recI.opId = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB recC.opId ∧
      recI.startTime = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB recC.startTime ∧
      recI.op = recC.op ∧ recI.proc = recC.proc ∧
      ∀ t r, recC.retInfo = some (t, r) → ∃ tI, recI.retInfo = some (tI, r) ∧
        tI < simBEnd I subNum subBase Sub
          (execTrace (composeImpl I subNum subBase Sub) sched) LB t
  records_bwd : ∀ recI ∈ (execTrace I (simSchedPrefix I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB k)).records,
    ∃ recC ∈ (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).records,
      recI.opId = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB recC.opId ∧
      recI.op = recC.op ∧ recI.proc = recC.proc

/-- Append decomposition for `simSchedPrefix` at `k + 1`. -/
theorem simSchedPrefix_succ {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (k : ℕ) :
    simSchedPrefix I subNum subBase Sub st LB (k + 1) =
    simSchedPrefix I subNum subBase Sub st LB k ++ bucketActions I subNum subBase Sub st LB k := by
  simp [simSchedPrefix, List.range_succ, List.flatMap_append]

private theorem simBStart_le_of_le {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) {a b : ℕ} (hab : a ≤ b) :
    simBStart I subNum subBase Sub st LB a ≤ simBStart I subNum subBase Sub st LB b := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have h1 := ih (Nat.le_of_lt_succ hlt)
      have h2 : simBStart I subNum subBase Sub st LB b ≤
          simBStart I subNum subBase Sub st LB (b + 1) := by
        simp [simBStart, simSchedPrefix_succ]
      exact Nat.le_trans h1 h2

private theorem simBEnd_le_simBStart_of_lt {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) {a b : ℕ} (hab : a < b) :
    simBEnd I subNum subBase Sub st LB a ≤ simBStart I subNum subBase Sub st LB b :=
  simBStart_le_of_le I subNum subBase Sub st LB hab

/-- Real-time interval and single-process ordering bounds for sub-object linearizations. -/
theorem subEntry_bounds {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    (hLB : ∀ b : Fin midNum, IsLinearization (midObj b)
      ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subActionOf b)).length
      (execTrace (Sub b) ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap
        (subActionOf b))).records (LB b))
    (b : Fin midNum) :
    let st := execTrace (composeImpl I subNum subBase Sub) sched
    let subSt := execTrace (Sub b) (st.log.filterMap (subActionOf b))
    (∀ e ∈ LB b, ∃ recB ∈ subSt.records,
      findRecByOpId subSt.records e.opId = some recB ∧
      recB.opId = e.opId ∧ recB.op = e.op ∧
      (∀ t r, recB.retInfo = some (t, r) → e.resp = r) ∧
      0 < subEntryStart I subNum subBase Sub st b e ∧
      subEntryStart I subNum subBase Sub st b e < subEntryEnd I subNum subBase Sub st b e ∧
      ∃ cId s0 sub0, st.log[subEntryStart I subNum subBase Sub st b e]? =
        some (StepLog.localStep (subEntryStart I subNum subBase Sub st b e) cId recB.proc
          (CompImplState.outer s0) (CompImplState.inner s0 b sub0) none)) ∧
    (∀ i j (hi : i < (LB b).length) (hj : j < (LB b).length), i ≤ j →
      subEntryStart I subNum subBase Sub st b (LB b)[i] <
        subEntryEnd I subNum subBase Sub st b (LB b)[j]) ∧
    (List.Pairwise (fun e1 e2 : LinEntry (midObj b) =>
      ∀ rec1 ∈ subSt.records, ∀ rec2 ∈ subSt.records,
        rec1.opId = e1.opId → rec2.opId = e2.opId → rec1.proc = rec2.proc →
        subEntryEnd I subNum subBase Sub st b e1 <
          subEntryStart I subNum subBase Sub st b e2) (LB b)) := by
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set subSched := st.log.filterMap (subActionOf b)
  set subSt := execTrace (Sub b) subSched
  set subTimes := st.log.filterMap (subTimeOf b)
  have hsub_tr := traceInv_exec (Sub b) (validSubOp b) (hex.sub_val b)
  have hsub_len : subSt.stepIdx = subSched.length := by
    simpa [subSt, execTrace, initTraceState] using execTraceFrom_stepIdx (Sub b) (initTraceState (Sub b)) subSched
  have hlen_t : subTimes.length = subSched.length := subTimes_length_eq b st.log
  have hpair_t := (hex.subTimes_lt b).1
  have hlt_t := (hex.subTimes_lt b).2
  have hentry_sync : ∀ e ∈ LB b, ∃ recB ∈ subSt.records,
      findRecByOpId subSt.records e.opId = some recB ∧ recB.opId = e.opId ∧ recB.op = e.op ∧
      (∀ t r, recB.retInfo = some (t, r) → e.resp = r) ∧
      ∃ tStart cId s0 sub0, subTimes[recB.startTime]? = some tStart ∧
        subEntryStart I subNum subBase Sub st b e = tStart ∧ 0 < tStart ∧ tStart < st.stepIdx ∧
        st.log[tStart]? = some (StepLog.localStep (I := composeImpl I subNum subBase Sub)
          tStart cId recB.proc (CompImplState.outer s0) (CompImplState.inner s0 b sub0) none) ∧
        (recB.retInfo = none → subEntryEnd I subNum subBase Sub st b e = st.stepIdx) ∧
        (∀ kr r, recB.retInfo = some (kr, r) → ∃ tRet cId1 s1 sub1, subTimes[kr]? = some tRet ∧
          subEntryEnd I subNum subBase Sub st b e = tRet ∧ tStart < tRet ∧ tRet < st.stepIdx ∧
          (st.log[tRet]? = some (StepLog.localStep (I := composeImpl I subNum subBase Sub)
            tRet cId1 recB.proc (CompImplState.inner s1 b sub1)
            (CompImplState.outer (I.stepObj recB.proc s1 b r)) (I.result (I.stepObj recB.proc s1 b r))) ∨
           ∃ o bop br, st.log[tRet]? = some (StepLog.objStep (I := composeImpl I subNum subBase Sub)
            tRet cId1 recB.proc o bop br (CompImplState.inner s1 b sub1)
            (CompImplState.outer (I.stepObj recB.proc s1 b r)) (I.result (I.stepObj recB.proc s1 b r))))) := by
    intro e he
    obtain ⟨recB, hrecB, hid, hop, hret⟩ := (hLB b).matches_records e he
    have hfind : findRecByOpId subSt.records e.opId = some recB := by
      rw [hid]; exact findRecByOpId_eq_some hsub_tr.records_nodup hrecB
    obtain ⟨⟨tStart, s0, sub0, cId, htStart, hlogStart, _⟩, hretSync⟩ := hex.sub_recs_sync b recB hrecB
    have htStart_lt : tStart < st.stepIdx := hlt_t tStart (List.mem_of_getElem? htStart)
    have htStart_log : tStart < st.log.length := hex.comp_trace.stepIdx_eq_log_len ▸ htStart_lt
    have hpos : 0 < tStart := by
      have hlog_rec := hex.comp_trace.log_records _ (List.getElem_mem htStart_log)
      rw [(List.getElem?_eq_some_iff.1 hlogStart).2] at hlog_rec
      rcases hlog_rec with ⟨_, recC, _, _, _, hlt_st, _⟩; omega
    have hstart_eq : subEntryStart I subNum subBase Sub st b e = tStart := by
      dsimp only [subEntryStart]
      change (match findRecByOpId subSt.records e.opId with
        | some recB => subTimes[recB.startTime]?.getD 0 | none => 0) = tStart
      rw [hfind]; dsimp only; rw [htStart]; rfl
    refine ⟨recB, hrecB, hfind, hid.symm, hop.symm, hret,
      tStart, cId, s0, sub0, htStart, hstart_eq, hpos, htStart_lt, hlogStart,
      fun hnone => by
        dsimp only [subEntryEnd]
        change (match findRecByOpId subSt.records e.opId with
          | some recB => match recB.retInfo with | some (kr, _) => subTimes[kr]?.getD st.stepIdx | none => st.stepIdx
          | none => st.stepIdx) = st.stepIdx
        rw [hfind]; dsimp only; rw [hnone],
      fun kr r hkr => ?_⟩
    obtain ⟨tRet, cId1, s1, sub1, htRet, hlogRet⟩ := hretSync kr r hkr
    have hlt_kr : recB.startTime < kr := ((hsub_tr.records_bounds recB hrecB).2.2.2 kr r hkr).1
    have hkr_len : kr < subTimes.length := by
      rw [hlen_t, ← hsub_len]; exact ((hsub_tr.records_bounds recB hrecB).2.2.2 kr r hkr).2
    have hst_lt_ret : tStart < tRet := by
      have hp := (List.pairwise_iff_getElem.1 hpair_t) recB.startTime kr (Nat.lt_trans hlt_kr hkr_len) hkr_len hlt_kr
      rw [← (List.getElem?_eq_some_iff.1 htStart).2, ← (List.getElem?_eq_some_iff.1 htRet).2]; exact hp
    have hend_eq : subEntryEnd I subNum subBase Sub st b e = tRet := by
      dsimp only [subEntryEnd]
      change (match findRecByOpId subSt.records e.opId with
        | some recB => match recB.retInfo with | some (kr, _) => subTimes[kr]?.getD st.stepIdx | none => st.stepIdx
        | none => st.stepIdx) = tRet
      rw [hfind]; dsimp only; rw [hkr]; dsimp only; rw [htRet]; rfl
    exact ⟨tRet, cId1, s1, sub1, htRet, hend_eq, hst_lt_ret, hlt_t tRet (List.mem_of_getElem? htRet), hlogRet⟩
  refine ⟨fun e he => ?_, fun i j hi hj hij => ?_, ?_⟩
  · obtain ⟨recB, hrecB, hfind, hid, hop, hret, tStart, cId, s0, sub0,
        _, hstart_eq, hpos, htStart_lt, hlogStart, hnone_fn, hsome_fn⟩ := hentry_sync e he
    refine ⟨recB, hrecB, hfind, hid, hop, hret, hstart_eq ▸ hpos, ?_, cId, s0, sub0, hstart_eq ▸ hlogStart⟩
    cases hri : recB.retInfo with
    | none => rw [hstart_eq, hnone_fn hri]; exact htStart_lt
    | some p => obtain ⟨_, _, _, _, _, hend_eq, hlt, _⟩ := hsome_fn p.1 p.2 hri; rw [hstart_eq, hend_eq]; exact hlt
  · obtain ⟨recI, hrecI, _, hidI, _, _, tStartI, _, _, _, htStartI, hstart_eqI, _, htStartI_lt, hlogStartI, _, _⟩ :=
      hentry_sync (LB b)[i] (List.getElem_mem hi)
    obtain ⟨recJ, hrecJ, _, hidJ, _, _, tStartJ, _, _, _, htStartJ, hstart_eqJ, _, _, _, hnoneJ, hsomeJ⟩ :=
      hentry_sync (LB b)[j] (List.getElem_mem hj)
    rcases Nat.eq_or_lt_of_le hij with rfl | hij_lt
    · have := opRecord_eq_of_opId_eq hsub_tr.records_nodup hrecI hrecJ (hidI.trans hidJ.symm); subst this
      rw [htStartI] at htStartJ; cases htStartJ
      cases hri : recI.retInfo with
      | none => rw [hstart_eqI, hnoneJ hri]; exact htStartI_lt
      | some p => obtain ⟨_, _, _, _, _, hend_eq, hlt, _⟩ := hsomeJ p.1 p.2 hri; rw [hstart_eqI, hend_eq]; exact hlt
    · have hrt := (hLB b).real_time_order i j hi hj hij_lt recI hrecI recJ hrecJ hidI hidJ
      cases hriJ : recJ.retInfo with
      | none => rw [hstart_eqI, hnoneJ hriJ]; exact htStartI_lt
      | some pJ =>
        obtain ⟨tRetJ, _, _, _, htRetJ, hend_eqJ, _, _, hlogRetJ⟩ := hsomeJ pJ.1 pJ.2 hriJ
        simp only [OpRecord.endTime, hriJ] at hrt
        have hle_t : tStartI ≤ tRetJ := by
          rcases Nat.eq_or_lt_of_le hrt with heq | hlt
          · rw [heq, htRetJ] at htStartI; cases htStartI; exact Nat.le_refl _
          · have hkrJ_len : pJ.1 < subTimes.length := by
              rw [hlen_t, ← hsub_len]; exact ((hsub_tr.records_bounds recJ hrecJ).2.2.2 pJ.1 pJ.2 hriJ).2
            have hstI_len : recI.startTime < subTimes.length := by
              rw [hlen_t, ← hsub_len]; exact (hsub_tr.records_bounds recI hrecI).2.1
            have hp := (List.pairwise_iff_getElem.1 hpair_t) recI.startTime pJ.1 hstI_len hkrJ_len hlt
            rw [(List.getElem?_eq_some_iff.1 htStartI).2, (List.getElem?_eq_some_iff.1 htRetJ).2] at hp
            exact Nat.le_of_lt hp
        have hne_t : tStartI ≠ tRetJ := by
          intro heq
          let getBefore : StepLog (composeImpl I subNum subBase Sub) →
              Option (CompImplState I subNum subBase Sub)
            | .localStep _ _ _ sb _ _ => some sb | .objStep _ _ _ _ _ _ sb _ _ => some sb | _ => none
          rw [← heq, hlogStartI] at hlogRetJ
          rcases hlogRetJ with h | ⟨_, _, _, h⟩ <;>
            · have hc := congrArg (Option.bind · getBefore) h; simp [getBefore] at hc
        rw [hstart_eqI, hend_eqJ]; omega
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij rec1 hrec1 rec2 hrec2 hid1 hid2 hproc
    obtain ⟨recI, hrecI, _, hidI, _, _, _, _, _, _, _, _, _, _, _, hnone1, hsome1⟩ :=
      hentry_sync (LB b)[i] (List.getElem_mem hi)
    obtain ⟨recJ, hrecJ, _, hidJ, _, _, tStart2, _, _, _, htStart2, hstart_eq2, _, _, _, _, _⟩ :=
      hentry_sync (LB b)[j] (List.getElem_mem hj)
    have := opRecord_eq_of_opId_eq hsub_tr.records_nodup hrec1 hrecI (hid1.trans hidI.symm); subst this
    have := opRecord_eq_of_opId_eq hsub_tr.records_nodup hrec2 hrecJ (hid2.trans hidJ.symm); subst this
    have hne_id : rec1.opId ≠ rec2.opId := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.1 (hLB b).nodup
      have hfin : (⟨i, by simpa using hi⟩ : Fin ((LB b).map LinEntry.opId).length) =
          ⟨j, by simpa using hj⟩ := hinj (by simpa [List.getElem_map] using hidI.symm.trans (heq.trans hidJ))
      have hij_eq : i = j := Fin.ext_iff.1 hfin
      omega
    have hdisj := (trace_record_history (Sub b) (validSubOp b) subSched (hex.sub_val b)).2.1
    have hnot_rev : ¬ rec2.opId < rec1.opId := fun hlt21 => by
      obtain ⟨kr2, r2, hret2, _⟩ := hdisj rec2 hrec2 rec1 hrec1 hlt21 hproc.symm
      have hrt := (hLB b).real_time_order i j hi hj hij rec1 hrec1 rec2 hrec2 hidI hidJ
      simp only [OpRecord.endTime, hret2] at hrt; omega
    obtain ⟨kr1, r1, hret1, hlt_kr1⟩ := hdisj rec1 hrec1 rec2 hrec2 (by omega) hproc
    obtain ⟨tRet1, _, _, _, htRet1, hend_eq1, _, _, _⟩ := hsome1 kr1 r1 hret1
    have hkr1_len : kr1 < subTimes.length := by
      rw [hlen_t, ← hsub_len]; exact ((hsub_tr.records_bounds rec1 hrec1).2.2.2 kr1 r1 hret1).2
    have hst2_len : rec2.startTime < subTimes.length := by
      rw [hlen_t, ← hsub_len]; exact (hsub_tr.records_bounds rec2 hrec2).2.1
    have hp := (List.pairwise_iff_getElem.1 hpair_t) kr1 rec2.startTime hkr1_len hst2_len hlt_kr1
    have h1 := (List.getElem?_eq_some_iff.1 htRet1).2
    have h2 := (List.getElem?_eq_some_iff.1 htStart2).2
    rw [h1, h2] at hp
    rw [hend_eq1, hstart_eq2]; exact hp

/-- Sub-bucket entries at `k` are empty unless step `k` enters sub-object `b`. -/
theorem subBucketEntries_empty_of_not_inner {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    (hLB : ∀ b : Fin midNum, IsLinearization (midObj b)
      ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subActionOf b)).length
      (execTrace (Sub b) ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap
        (subActionOf b))).records (LB b))
    (b : Fin midNum) (k : ℕ)
    (hnot : ∀ cId p s0 sub0,
      (execTrace (composeImpl I subNum subBase Sub) sched).log[k]? ≠
        some (StepLog.localStep k cId p (CompImplState.outer s0) (CompImplState.inner s0 b sub0) none)) :
    subBucketEntries I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB b k = [] := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b
  rw [subBucketEntries, List.filter_eq_nil_iff]
  intro x hx; simp only [beq_iff_eq]; intro heqk
  cases hlb : LB b with
  | nil => simp [taggedLBOf, hlb, attachScanMax] at hx
  | cons y0 ys =>
    have htag : taggedLBOf I subNum subBase Sub st LB b =
        (subEntryStart I subNum subBase Sub st b y0, y0) ::
          attachScanMax (subEntryStart I subNum subBase Sub st b)
            (subEntryStart I subNum subBase Sub st b y0) ys := by
      simp [taggedLBOf, hlb, attachScanMax]
    have hex_y : ∃ y ∈ LB b, x.1 = subEntryStart I subNum subBase Sub st b y := by
      rw [htag, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨y0, by simp [hlb], rfl⟩
      · exact attachScanMax_fst_mem (subEntryStart I subNum subBase Sub st b)
          (subEntryStart I subNum subBase Sub st b y0) ys
          (fun t => ∃ y ∈ LB b, t = subEntryStart I subNum subBase Sub st b y)
          ⟨y0, by simp [hlb], rfl⟩ (fun z hz => ⟨z, by simp [hlb, hz], rfl⟩) x hx'
    rcases hex_y with ⟨y, hy, hx_eq⟩
    obtain ⟨recB, _, _, _, _, _, _, _, cId, s0, sub0, hlog⟩ := hbnd.1 y hy
    rw [← hx_eq, heqk] at hlog; exact hnot cId recB.proc s0 sub0 hlog

/-- Active sub-object record invariants for entries placed in bucket `k`. -/
theorem subRec_active_at_k1 {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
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
    (sched : List (ImplAction n Target))
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    (hLB : ∀ b : Fin midNum, IsLinearization (midObj b)
      ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subActionOf b)).length
      (execTrace (Sub b) ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap
        (subActionOf b))).records (LB b))
    (b0 : Fin midNum) (k : ℕ) (hk : k + 1 ≤ sched.length)
    (x : ℕ × LinEntry (midObj b0))
    (hx : x ∈ subBucketEntries I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB b0 k) :
    let st := execTrace (composeImpl I subNum subBase Sub) sched
    let stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
    let subStK1 := execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))
    let subSt := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
    ∃ recB_full ∈ subSt.records, ∃ recB ∈ subStK1.records,
      findRecByOpId subSt.records x.2.opId = some recB_full ∧
      recB.opId = x.2.opId ∧ recB.proc = recB_full.proc ∧
      recB.op = x.2.op ∧ recB.retInfo = none := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  set subStK1 := execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))
  set subSt := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  have hsK1 := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  have hexK1 := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take (k + 1)) hsK1
  have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0
  have hmem_tag : x ∈ taggedLBOf I subNum subBase Sub st LB b0 := (List.mem_filter.1 hx).1
  have hxk : x.1 = k := by simpa using (List.mem_filter.1 hx).2
  have hmem_lb : x.2 ∈ LB b0 := by
    rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)]
    exact List.mem_map_of_mem hmem_tag
  obtain ⟨recB_full, hrec_full, hfind, hid_full, hop_full, _, hpos, _, _⟩ := hbnd.1 x.2 hmem_lb
  have hge_x := (attachScanMax_ge (subEntryStart I subNum subBase Sub st b0) 0 (LB b0) x hmem_tag).2
  have hlt_x : x.1 < subEntryEnd I subNum subBase Sub st b0 x.2 := by
    apply attachScanMax_lt_end (subEntryStart I subNum subBase Sub st b0)
      (subEntryEnd I subNum subBase Sub st b0) 0 (LB b0)
    · intro j hj; obtain ⟨_, _, _, _, _, _, h0, h1, _⟩ := hbnd.1 (LB b0)[j] (List.getElem_mem hj)
      exact Nat.lt_trans h0 h1
    · exact hbnd.2.1
    · exact hmem_tag
  have hlog_split : st.log = stK1.log ++ st.log.drop (k + 1) := by
    have h1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
    change stK1.log = st.log.take (k + 1) at h1
    rw [h1]; exact (List.take_append_drop (k + 1) st.log).symm
  have hlen_k1 : stK1.log.length = k + 1 := by
    rw [← hexK1.comp_trace.stepIdx_eq_log_len]
    simpa [stK1, execTrace, initTraceState, List.length_take, Nat.min_eq_left hk] using
      execTraceFrom_stepIdx (composeImpl I subNum subBase Sub)
        (initTraceState (composeImpl I subNum subBase Sub)) (sched.take (k + 1))
  have htimes_split : st.log.filterMap (subTimeOf b0) =
      stK1.log.filterMap (subTimeOf b0) ++ (st.log.drop (k + 1)).filterMap (subTimeOf b0) := by
    conv_lhs => rw [hlog_split]
    exact list_filterMap_append _ _ _
  have ht1_le : ∀ t ∈ stK1.log.filterMap (subTimeOf b0), t ≤ k := by
    intro t ht; rcases List.mem_filterMap.1 ht with ⟨e, he, hte⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have hle := (hexK1.comp_trace.log_indices i hi).1
    simp only [subTimeOf] at hte
    cases hact : subActionOf b0 stK1.log[i] <;> simp [hact] at hte; rw [← hte, hle]; omega
  have ht2_ge : ∀ t ∈ (st.log.drop (k + 1)).filterMap (subTimeOf b0), k + 1 ≤ t := by
    intro t ht; rcases List.mem_filterMap.1 ht with ⟨e, he, hte⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have hi' : k + 1 + i < st.log.length := by simp only [List.length_drop] at hi; omega
    have hidx := (hex.comp_trace.log_indices (k + 1 + i) hi').1
    rw [List.getElem_drop] at hte
    simp only [subTimeOf] at hte
    cases hact : subActionOf b0 st.log[k + 1 + i] <;> simp [hact] at hte; rw [← hte, hidx]; omega
  have hsub_tr := traceInv_exec (Sub b0) (validSubOp b0) (hex.sub_val b0)
  have hsub_trK1 := traceInv_exec (Sub b0) (validSubOp b0) (hexK1.sub_val b0)
  have hlen_subK1 : (stK1.log.filterMap (subTimeOf b0)).length = subStK1.stepIdx := by
    rw [subTimes_length_eq]; symm
    simpa [subStK1, execTrace, initTraceState] using
      execTraceFrom_stepIdx (Sub b0) (initTraceState (Sub b0)) (stK1.log.filterMap (subActionOf b0))
  have ht_lt_full : recB_full.startTime < (st.log.filterMap (subTimeOf b0)).length := by
    rw [subTimes_length_eq]
    have hlen_full : (st.log.filterMap (subActionOf b0)).length = subSt.stepIdx := by
      symm; simpa [subSt, execTrace, initTraceState] using
        execTraceFrom_stepIdx (Sub b0) (initTraceState (Sub b0)) (st.log.filterMap (subActionOf b0))
    rw [hlen_full]; exact (hsub_tr.records_bounds recB_full hrec_full).2.1
  have hst_lt_len : recB_full.startTime < subStK1.stepIdx := by
    by_contra hge
    have hge_len : (stK1.log.filterMap (subTimeOf b0)).length ≤ recB_full.startTime := by
      rw [hlen_subK1]; omega
    have hmem2 : (st.log.filterMap (subTimeOf b0))[recB_full.startTime] ∈
        (st.log.drop (k + 1)).filterMap (subTimeOf b0) := by
      have hlen_sum : recB_full.startTime - (stK1.log.filterMap (subTimeOf b0)).length <
          ((st.log.drop (k + 1)).filterMap (subTimeOf b0)).length := by
        have := congrArg List.length htimes_split; rw [List.length_append] at this; omega
      have hval : (stK1.log.filterMap (subTimeOf b0) ++
          (st.log.drop (k + 1)).filterMap (subTimeOf b0))[recB_full.startTime]'(by
            rw [List.length_append]; omega) =
          ((st.log.drop (k + 1)).filterMap (subTimeOf b0))[recB_full.startTime -
            (stK1.log.filterMap (subTimeOf b0)).length] :=
        List.getElem_append_right hge_len
      simp only [← htimes_split] at hval; rw [hval]; exact List.getElem_mem hlen_sum
    have hge_k1 := ht2_ge _ hmem2
    have hstart_val : subEntryStart I subNum subBase Sub st b0 x.2 =
        (st.log.filterMap (subTimeOf b0))[recB_full.startTime] := by
      dsimp only [subEntryStart]
      change (match findRecByOpId subSt.records x.2.opId with
        | some recB => (st.log.filterMap (subTimeOf b0))[recB.startTime]?.getD 0 | none => 0) = _
      rw [hfind]; dsimp only
      simp [List.getElem?_eq_getElem ht_lt_full]
    omega
  have hsched_split : st.log.filterMap (subActionOf b0) =
      stK1.log.filterMap (subActionOf b0) ++ (st.log.drop (k + 1)).filterMap (subActionOf b0) := by
    conv_lhs => rw [hlog_split]
    exact list_filterMap_append _ _ _
  have hval_drop : ValidScheduleFrom (Sub b0) (validSubOp b0) subStK1
      ((st.log.drop (k + 1)).filterMap (subActionOf b0)) := by
    have hv := hex.sub_val b0; rw [ValidSched, hsched_split, validScheduleFrom_append] at hv; exact hv.2
  have hrec_full_eq : recB_full ∈ (execTraceFrom (Sub b0) subStK1
      ((st.log.drop (k + 1)).filterMap (subActionOf b0))).records := by
    have heq : subSt = execTraceFrom (Sub b0) subStK1
        ((st.log.drop (k + 1)).filterMap (subActionOf b0)) := by
      dsimp only [subSt, subStK1, execTrace]; rw [hsched_split, execTraceFrom_append]
    rw [← heq]; exact hrec_full
  obtain ⟨recB, hrecB, h1, h2, h3, _, h5⟩ := execTraceFrom_records_mem_of_lt (Sub b0)
    (validSubOp b0) ((st.log.drop (k + 1)).filterMap (subActionOf b0)) subStK1
    hsub_trK1 hval_drop recB_full hrec_full_eq hst_lt_len
  refine ⟨recB_full, hrec_full, recB, hrecB, hfind, h1.trans hid_full, h2, h3.trans hop_full, ?_⟩
  cases hri : recB.retInfo with
  | none => rfl
  | some pr =>
    have hfull_ret := h5 pr.1 pr.2 hri
    have hkr_lt : pr.1 < (stK1.log.filterMap (subTimeOf b0)).length := by
      rw [hlen_subK1]; exact ((hsub_trK1.records_bounds recB hrecB).2.2.2 pr.1 pr.2 hri).2
    have hkr_lt_full : pr.1 < (st.log.filterMap (subTimeOf b0)).length := by
      simp only [htimes_split, List.length_append]; omega
    have hmem1 : (st.log.filterMap (subTimeOf b0))[pr.1] ∈ stK1.log.filterMap (subTimeOf b0) := by
      have hv : (st.log.filterMap (subTimeOf b0))[pr.1] = (stK1.log.filterMap (subTimeOf b0))[pr.1] := by
        simp only [htimes_split]; exact List.getElem_append_left hkr_lt
      rw [hv]; exact List.getElem_mem hkr_lt
    have hle_k := ht1_le _ hmem1
    have hend_val : subEntryEnd I subNum subBase Sub st b0 x.2 =
        (st.log.filterMap (subTimeOf b0))[pr.1] := by
      dsimp only [subEntryEnd]
      change (match findRecByOpId subSt.records x.2.opId with
        | some recB => match recB.retInfo with
          | some (kr, _) => (st.log.filterMap (subTimeOf b0))[kr]?.getD st.stepIdx
          | none => st.stepIdx
        | none => st.stepIdx) = _
      rw [hfind]; dsimp only; rw [hfull_ret]; dsimp only
      simp [List.getElem?_eq_getElem hkr_lt_full]
    omega

private theorem simBStart_strictMono_records {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop) (sched : List (ImplAction n Target))
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) :
    let st := execTrace (composeImpl I subNum subBase Sub) sched
    ∀ rec1 ∈ st.records, ∀ rec2 ∈ st.records, rec1.opId < rec2.opId →
      simBStart I subNum subBase Sub st LB rec1.opId <
        simBStart I subNum subBase Sub st LB rec2.opId := by
  intro st rec1 h1 rec2 h2 hlt
  have hex := traceInv_exec (composeImpl I subNum subBase Sub) validTargetOp hs
  have hlog1 := (trace_record_history (composeImpl I subNum subBase Sub) validTargetOp sched hs).2.2 rec1 h1
  have h1_id : rec1.opId = rec1.startTime := (hex.records_bounds rec1 h1).1
  have hbuck1 : bucketActions I subNum subBase Sub st LB rec1.opId = [.invoke rec1.proc rec1.op] := by
    simp only [bucketActions, h1_id]; rw [hlog1]
  have hlt1 : simBStart I subNum subBase Sub st LB rec1.opId <
      simBEnd I subNum subBase Sub st LB rec1.opId := by
    simp [simBStart, simBEnd, simSchedPrefix_succ, hbuck1]
  exact Nat.lt_of_lt_of_le hlt1 (simBEnd_le_simBStart_of_lt I subNum subBase Sub st LB hlt)

private theorem simBStart_ne_of_rec_ne {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop) (sched : List (ImplAction n Target))
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (k : ℕ) :
    let st := execTrace (composeImpl I subNum subBase Sub) sched
    let stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
    ∀ r1 ∈ stK.records, ∀ r2 ∈ stK.records, r1.opId ≠ r2.opId →
      simBStart I subNum subBase Sub st LB r1.opId ≠
        simBStart I subNum subBase Sub st LB r2.opId := by
  intro st stK r1 hr1 r2 hr2 hne heq
  obtain ⟨r1f, hr1f, h1, _⟩ := execTrace_take_records (composeImpl I subNum subBase Sub) validTargetOp sched hs k r1 hr1
  obtain ⟨r2f, hr2f, h2, _⟩ := execTrace_take_records (composeImpl I subNum subBase Sub) validTargetOp sched hs k r2 hr2
  rcases Nat.lt_trichotomy r1.opId r2.opId with hlt | heq' | hlt
  · have hlt_s := simBStart_strictMono_records I subNum subBase Sub validTargetOp sched hs LB
      r1f hr1f r2f hr2f (by omega)
    dsimp only [st] at heq; rw [h1, h2, heq] at hlt_s; exact Nat.lt_irrefl _ hlt_s
  · exact hne heq'
  · have hlt_s := simBStart_strictMono_records I subNum subBase Sub validTargetOp sched hs LB
      r2f hr2f r1f hr1f (by omega)
    dsimp only [st] at heq; rw [h1, h2, heq] at hlt_s; exact Nat.lt_irrefl _ hlt_s

private theorem sim_proc_inner_mono {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    {b : Fin midNum} {subDone0 subDone1 : List (ℕ × LinEntry (midObj b))}
    {subRecs0 subRecs1 : List (OpRecord n (midObj b))} {simSt0 simSt1 : ImplTraceState I}
    {tBound0 tBound1 : ℕ} {q : Fin n} {inv : ActiveInv (composeImpl I subNum subBase Sub)} {sq : I.State}
    (hsubRecs : ∀ r ∈ subRecs0, r.proc = q → r.retInfo = none → ∃ r' ∈ subRecs1,
      r'.opId = r.opId ∧ r'.proc = r.proc ∧ r'.retInfo = none)
    (hsubDone_fwd : ∀ x ∈ subDone0, x ∈ subDone1)
    (hsubDone_new : ∀ recB ∈ subRecs0, recB.proc = q → recB.retInfo = none →
      ∀ x ∈ subDone1, x.2.opId = recB.opId → x ∈ subDone0)
    (hproc : simSt1.proc q = simSt0.proc q)
    (hrecs : ∀ recI ∈ simSt0.records, ∀ tI r, recI.retInfo = some (tI, r) →
      ∃ recI' ∈ simSt1.records, recI'.opId = recI.opId ∧ recI'.op = recI.op ∧
        recI'.startTime = recI.startTime ∧ recI'.retInfo = some (tI, r))
    (htb : tBound0 ≤ tBound1)
    (hold : ProcInnerMatch I subNum subBase Sub st LB subDone0 subRecs0 simSt0 tBound0 q inv sq) :
    ProcInnerMatch I subNum subBase Sub st LB subDone1 subRecs1 simSt1 tBound1 q inv sq := by
  rcases hold with ⟨recB, hrecB, hpB, hretB, hbr⟩
  obtain ⟨recB1, hrecB1, h1, h2, h3⟩ := hsubRecs recB hrecB hpB hretB
  refine ⟨recB1, hrecB1, h2.trans hpB, h3, ?_⟩
  rcases hbr with ⟨hnot, invI, hqI, hid, hop, hloc⟩ | ⟨x, hx, hxp, hres⟩
  · refine Or.inl ⟨fun x hx heq => ?_, invI, hproc ▸ hqI, hid, hop, hloc⟩
    exact hnot x (hsubDone_new recB hrecB hpB hretB x hx (heq.trans h1)) (heq.trans h1)
  · refine Or.inr ⟨x, hsubDone_fwd x hx, hxp.trans h1.symm, ?_⟩
    cases hres_m : I.result (I.stepObj q sq b x.2.resp) with
    | none =>
      rw [hres_m] at hres; rcases hres with ⟨invI, hqI, hid, hop, hloc⟩
      exact ⟨invI, hproc ▸ hqI, hid, hop, hloc⟩
    | some r' =>
      rw [hres_m] at hres; rcases hres with ⟨hqI_none, recI, hrecI, h1', h2', h3', tI, h4', h5'⟩
      obtain ⟨recI', hrecI', ha, hb, hc, hd⟩ := hrecs recI hrecI tI r' h4'
      exact ⟨hproc ▸ hqI_none, recI', hrecI', ha.trans h1', hb.trans h2', hc.trans h3',
        tI, hd, Nat.lt_of_lt_of_le h5' htb⟩

private theorem sim_records_complete_at_k {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop) (sched : List (ImplAction n Target))
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (k : ℕ)
    {stK : ImplTraceState (composeImpl I subNum subBase Sub)}
    {simSt0 : ImplTraceState I} {simRecs1 : List (OpRecord n Target)}
    {opIdC : ℕ} {opC : Target.Op} {p : Fin n} {r : Target.Resp} {tEndK : ℕ}
    (htrC : TraceInv validTargetOp stK)
    (hstepIdxK : stK.stepIdx = k)
    (hrecs_eq : stK.records = (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).records)
    (hfwd : ∀ recC ∈ stK.records, ∃ recI ∈ simSt0.records,
      recI.opId = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB recC.opId ∧
      recI.startTime = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB recC.startTime ∧
      recI.op = recC.op ∧ recI.proc = recC.proc ∧
      ∀ t r', recC.retInfo = some (t, r') → ∃ tI, recI.retInfo = some (tI, r') ∧
        tI < simBEnd I subNum subBase Sub
          (execTrace (composeImpl I subNum subBase Sub) sched) LB t)
    (hbwd : ∀ recI ∈ simSt0.records, ∃ recC ∈ stK.records,
      recI.opId = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB recC.opId ∧
      recI.op = recC.op ∧ recI.proc = recC.proc)
    {recC0 : OpRecord n Target} (hrecC0 : recC0 ∈ stK.records) (hrecC0_id : recC0.opId = opIdC)
    (hrecC0_p : recC0.proc = p) (hrecC0_op : recC0.op = opC)
    (hsim_one : ∃ recI1 ∈ simRecs1,
      recI1.opId = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB opIdC ∧
      recI1.startTime = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB opIdC ∧
      recI1.op = opC ∧ recI1.proc = p ∧ ∃ tI, recI1.retInfo = some (tI, r) ∧ tI < tEndK)
    (hsim_pres : ∀ recI ∈ simSt0.records,
      recI.opId ≠ simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB opIdC →
      ∃ recI' ∈ simRecs1, recI'.opId = recI.opId ∧ recI'.startTime = recI.startTime ∧
        recI'.op = recI.op ∧ recI'.proc = recI.proc ∧
        ∀ t' r', recI.retInfo = some (t', r') → recI'.retInfo = some (t', r'))
    (hsim_back : ∀ recI' ∈ simRecs1, ∃ recI ∈ simSt0.records,
      recI'.opId = recI.opId ∧ recI'.op = recI.op ∧ recI'.proc = recI.proc)
    (htEnd_le : ∀ t < k, simBEnd I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB t ≤ simBEnd I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB t) :
    (∀ recC ∈ stK.records.map (completeRec opIdC k r), ∃ recI ∈ simRecs1,
      recI.opId = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB recC.opId ∧
      recI.startTime = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB recC.startTime ∧
      recI.op = recC.op ∧ recI.proc = recC.proc ∧
      ∀ t r', recC.retInfo = some (t, r') → ∃ tI, recI.retInfo = some (tI, r') ∧
        tI < (if t = k then tEndK else simBEnd I subNum subBase Sub
          (execTrace (composeImpl I subNum subBase Sub) sched) LB t)) ∧
    (∀ recI' ∈ simRecs1, ∃ recC ∈ stK.records.map (completeRec opIdC k r),
      recI'.opId = simBStart I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB recC.opId ∧
      recI'.op = recC.op ∧ recI'.proc = recC.proc) := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  refine ⟨fun recC hrecC => ?_, fun recI' hrecI' => ?_⟩
  · rw [List.mem_map] at hrecC; rcases hrecC with ⟨recC_old, hrecC_old, rfl⟩
    by_cases hid : recC_old.opId = opIdC
    · have heqC := opRecord_eq_of_opId_eq htrC.records_nodup hrecC_old hrecC0 (hid.trans hrecC0_id.symm)
      subst heqC
      have hstart_id : recC_old.opId = recC_old.startTime := (htrC.records_bounds recC_old hrecC_old).1
      rcases hsim_one with ⟨recI1, hrecI1, hi1, hi2, hi3, hi4, tI, hi5, hi6⟩
      refine ⟨recI1, hrecI1, by simpa [hrecC0_id] using hi1,
        by simpa [← hstart_id, hrecC0_id] using hi2,
        by simpa [hrecC0_op] using hi3, by simpa [hrecC0_p] using hi4, fun t r' htr' => ?_⟩
      rw [completeRec_eq_of_eq hrecC0_id] at htr'; simp only [Option.some.injEq, Prod.mk.injEq] at htr'
      rcases htr' with ⟨rfl, rfl⟩; simp; exact ⟨tI, hi5, hi6⟩
    · rw [completeRec_eq_of_ne hid]
      obtain ⟨recI, hrecI, h1, h2, h3, h4, h5⟩ := hfwd recC_old hrecC_old
      have hneI : recI.opId ≠ simBStart I subNum subBase Sub st LB opIdC := by
        rw [h1, ← hrecC0_id]
        exact simBStart_ne_of_rec_ne I subNum subBase Sub validTargetOp sched hs LB k
          recC_old (hrecs_eq ▸ hrecC_old) recC0 (hrecs_eq ▸ hrecC0) (fun heq => hid (heq.trans hrecC0_id))
      obtain ⟨recI', hrecI', ha, hb, hc, hd, he⟩ := hsim_pres recI hrecI hneI
      refine ⟨recI', hrecI', ha.trans h1, hb.trans h2, hc.trans h3, hd.trans h4, fun t r' htr' => ?_⟩
      obtain ⟨tI, htI, hlt⟩ := h5 t r' htr'
      have ht_lt : t < k := hstepIdxK ▸ ((htrC.records_bounds recC_old hrecC_old).2.2.2 t r' htr').2
      have hne_tk : t ≠ k := Nat.ne_of_lt ht_lt
      simp only [hne_tk, ↓reduceIte]
      exact ⟨tI, he tI r' htI, Nat.lt_of_lt_of_le hlt (htEnd_le t ht_lt)⟩
  · obtain ⟨recI, hrecI, ha, hb, hc⟩ := hsim_back recI' hrecI'
    obtain ⟨recC, hrecC, h1, h2, h3⟩ := hbwd recI hrecI
    exact ⟨completeRec opIdC k r recC, List.mem_map_of_mem hrecC,
      by simp [ha, h1], by simp [hb, h2], by simp [hc, h3]⟩

private theorem sim_exec_subBucket {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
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
    (sched : List (ImplAction n Target))
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    (hLB : ∀ b : Fin midNum, IsLinearization (midObj b)
      ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subActionOf b)).length
      (execTrace (Sub b) ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap
        (subActionOf b))).records (LB b))
    {k : ℕ} (hk : k < sched.length) (ihk : SimInv I subNum subBase Sub validTargetOp sched LB k)
    {p : Fin n} {inv : ActiveInv (composeImpl I subNum subBase Sub)} {s : I.State}
    {b0 : Fin midNum} {mop : (midObj b0).Op}
    (ha : sched[k] = .step p)
    (hpinv : (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc p = some inv)
    (hloc : inv.localSt = .outer s) (hna : I.nextAct p s = some ⟨b0, mop⟩) :
    SimInv I subNum subBase Sub validTargetOp sched LB (k + 1) := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  have htake_succ : sched.take (k + 1) = sched.take k ++ [sched[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  have hstK1_eq : stK1 = stepTrace (composeImpl I subNum subBase Sub) stK (.step p) := by
    dsimp only [stK1, stK, execTrace]; rw [htake_succ, execTraceFrom_append, ha]; rfl
  have hsK := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hsK1 := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  have hexK := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take k) hsK
  have hexK1 := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take (k + 1)) hsK1
  have hlogK := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hlogK1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  have hlog_len : st.log.length = sched.length := by
    rw [← hex.comp_trace.stepIdx_eq_log_len]
    simpa [st, execTrace, initTraceState] using
      execTraceFrom_stepIdx (composeImpl I subNum subBase Sub) (initTraceState _) sched
  have hk_log : k < st.log.length := hlog_len ▸ hk
  have hlog_take_succ : st.log.take (k + 1) = st.log.take k ++ [st.log[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk_log]; rfl
  have hstepIdxK : stK.stepIdx = k := by
    rw [hexK.comp_trace.stepIdx_eq_log_len, hlogK, List.length_take, Nat.min_eq_left hk_log.le]
  have hnaC : (composeImpl I subNum subBase Sub).nextAct p inv.localSt = none := by
    simp [composeImpl, hloc]
  let sub0 := (Sub b0).startOp p mop
  have hlog_k_eq : st.log[k] = StepLog.localStep (I := composeImpl I subNum subBase Sub)
      k inv.opId p (.outer s) (.inner s b0 sub0) none := by
    have h1 : stK1.log = stK.log ++ [StepLog.localStep (I := composeImpl I subNum subBase Sub)
        k inv.opId p (.outer s) (.inner s b0 sub0) none] := by
      rw [hstK1_eq, stepTrace_step_none_act _ _ _ _ hpinv hnaC]
      simp [composeImpl, hloc, hna, hstepIdxK, sub0]
    rw [hlogK1, hlogK, hlog_take_succ] at h1
    exact (List.cons.inj (List.append_cancel_left h1)).1
  have hstK1_proc : stK1.proc = Function.update stK.proc p (some ⟨inv.opId, inv.op, .inner s b0 sub0⟩) := by
    rw [hstK1_eq, stepTrace_step_none_act _ _ _ _ hpinv hnaC]
    simp [composeImpl, hloc, hna, sub0]
  have hstK1_recs : stK1.records = stK.records := by
    rw [hstK1_eq, stepTrace_step_none_act _ _ _ _ hpinv hnaC]
    simp [composeImpl, hloc, hna]
  have hsub_log_eq : ∀ b, b ≠ b0 → stK1.log.filterMap (subActionOf b) = stK.log.filterMap (subActionOf b) := by
    intro b hne
    dsimp only [stK1, stK]
    rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
    dsimp only [st]
    simp [subActionOf, hna, hne.symm]
  have hsub_log_b0 : stK1.log.filterMap (subActionOf b0) =
      stK.log.filterMap (subActionOf b0) ++ [.invoke p mop] := by
    dsimp only [stK1, stK]
    rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
    dsimp only [st]
    simp [subActionOf, hna]
  have htimes_b0 : stK1.log.filterMap (subTimeOf b0) = stK.log.filterMap (subTimeOf b0) ++ [k] := by
    dsimp only [stK1, stK]
    rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
    dsimp only [st]
    simp [subTimeOf, subActionOf, hna]; rfl
  set subStK := execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))
  set subStK1 := execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))
  set subStFull := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
  have hsub_p_none : subStK.proc p = none := (hexK.proc_outer p inv s hpinv hloc).2 b0
  have hsubK1_step : subStK1 = stepTrace (Sub b0) subStK (.invoke p mop) := by
    dsimp only [subStK1, subStK, execTrace]; rw [hsub_log_b0, execTraceFrom_append]; rfl
  let recB_new : OpRecord n (midObj b0) :=
    { opId := subStK.stepIdx, proc := p, op := mop, startTime := subStK.stepIdx, retInfo := none }
  have hsubK1_recs : subStK1.records = subStK.records ++ [recB_new] := by
    rw [hsubK1_step, stepTrace_invoke_none (Sub b0) subStK p mop hsub_p_none]
  have hnot_new_in_lt : ∀ x ∈ (taggedLBOf I subNum subBase Sub st LB b0).filter (fun x => x.1 < k),
      x.2.opId ≠ recB_new.opId := by
    intro x hx heq
    have hmem_tag := (List.mem_filter.1 hx).1
    have hlt_k : x.1 < k := by simpa using (List.mem_filter.1 hx).2
    have hmem_lb : x.2 ∈ LB b0 := by
      rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)]
      exact List.mem_map_of_mem hmem_tag
    have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
      hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0
    obtain ⟨recB_full, hrec_full, hfind, _⟩ := hbnd.1 x.2 hmem_lb
    have hlog_split : st.log = stK1.log ++ st.log.drop (k + 1) := by
      have : stK1.log = st.log.take (k + 1) := hlogK1
      rw [this]; exact (List.take_append_drop (k + 1) st.log).symm
    have hsched_split : st.log.filterMap (subActionOf b0) =
        stK1.log.filterMap (subActionOf b0) ++ (st.log.drop (k + 1)).filterMap (subActionOf b0) := by
      conv_lhs => rw [hlog_split]
      exact list_filterMap_append _ _ _
    have hrec_f_sync := (execTrace_prefix_records_sync (Sub b0) (validSubOp b0)
      (stK1.log.filterMap (subActionOf b0)) ((st.log.drop (k + 1)).filterMap (subActionOf b0))
      (by rw [← hsched_split]; exact hex.sub_val b0)).2 recB_new
      (by rw [hsubK1_recs]; exact List.mem_append_right _ List.mem_cons_self)
    rcases hrec_f_sync with ⟨recB_f, hrecB_f, hf_id, _, _, hf_st, _⟩
    have hsub_tr := traceInv_exec (Sub b0) (validSubOp b0) (hex.sub_val b0)
    have hrecB_f_full : recB_f ∈ subStFull.records := by
      dsimp only [subStFull]; rw [hsched_split]; exact hrecB_f
    have hfind2 : findRecByOpId subStFull.records recB_f.opId = some recB_f :=
      findRecByOpId_eq_some hsub_tr.records_nodup hrecB_f_full
    have hrec_eq : recB_full = recB_f := Option.some.inj (by rw [← hfind, ← hfind2, hf_id, heq])
    have hlen_t0 : (stK.log.filterMap (subTimeOf b0)).length = subStK.stepIdx := by
      rw [subTimes_length_eq]; symm
      simpa [subStK, execTrace, initTraceState] using
        execTraceFrom_stepIdx (Sub b0) (initTraceState (Sub b0)) (stK.log.filterMap (subActionOf b0))
    have htimes_full_split : st.log.filterMap (subTimeOf b0) =
        stK1.log.filterMap (subTimeOf b0) ++ (st.log.drop (k + 1)).filterMap (subTimeOf b0) := by
      conv_lhs => rw [hlog_split]
      exact list_filterMap_append _ _ _
    have htm : (st.log.filterMap (subTimeOf b0))[subStK.stepIdx]? = some k := by
      rw [htimes_full_split, htimes_b0, List.append_assoc,
        List.getElem?_append_right (by rw [hlen_t0]), hlen_t0, Nat.sub_self]; simp
    have hstart_k : subEntryStart I subNum subBase Sub st b0 x.2 = k := by
      dsimp only [subEntryStart]
      change (match findRecByOpId subStFull.records x.2.opId with
        | some recB => (st.log.filterMap (subTimeOf b0))[recB.startTime]?.getD 0 | none => 0) = k
      rw [hfind, hrec_eq]; dsimp only; rw [hf_st]; dsimp only [recB_new]; rw [htm]; rfl
    have hge := (attachScanMax_ge (subEntryStart I subNum subBase Sub st b0) 0 (LB b0) x hmem_tag).2
    omega
  set entries := subBucketEntries I subNum subBase Sub st LB b0 k
  have hnot_inner_b : ∀ b, b ≠ b0 → subBucketEntries I subNum subBase Sub st LB b k = [] := fun b hne =>
    subBucketEntries_empty_of_not_inner I subNum subBase Sub validTargetOp validSubOp ProcInv
      hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b k fun cId p' s0' sub0' h => by
      rw [List.getElem?_eq_getElem hk_log, hlog_k_eq] at h
      cases h; exact hne rfl
  let actOf (x : ℕ × LinEntry (midObj b0)) : Option (ImplAction n Target) :=
    (findRecByOpId subStFull.records x.2.opId).map (fun r => ImplAction.step r.proc)
  have hbuck_k : bucketActions I subNum subBase Sub st LB k = entries.filterMap actOf := by
    dsimp only [bucketActions]; rw [List.getElem?_eq_getElem hk_log, hlog_k_eq]; rfl
  obtain ⟨suf, hsuf, _⟩ := pairwise_filter_lt_prefix Prod.fst (taggedLBOf I subNum subBase Sub st LB b0)
    (attachScanMax_pairwise _ _ _) (k + 1)
  have hfilt_succ := pairwise_filter_lt_succ Prod.fst (taggedLBOf I subNum subBase Sub st LB b0)
    (attachScanMax_pairwise _ _ _) k
  have htag_split : taggedLBOf I subNum subBase Sub st LB b0 =
      ((taggedLBOf I subNum subBase Sub st LB b0).filter (fun x => x.1 < k) ++ entries) ++ suf := by
    dsimp only [entries, subBucketEntries]; rw [← hfilt_succ]; exact hsuf
  have hnd_pref : (((taggedLBOf I subNum subBase Sub st LB b0).filter (fun x => x.1 < k) ++
      entries).map (fun x => x.2.opId)).Nodup := by
    have h1 : (taggedLBOf I subNum subBase Sub st LB b0).map (fun x => x.2.opId) =
        (LB b0).map LinEntry.opId := by
      have hm := attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)
      have hm2 := congrArg (List.map LinEntry.opId) hm
      rw [List.map_map] at hm2
      exact hm2
    have hnd_all : ((taggedLBOf I subNum subBase Sub st LB b0).map (fun x => x.2.opId)).Nodup :=
      h1 ▸ (hLB b0).nodup
    rw [htag_split, List.map_append] at hnd_all
    exact List.Nodup.of_append_left hnd_all
  have hLB_split : LB b0 =
      doneLBOf I subNum subBase Sub st LB b0 k ++ entries.map Prod.snd ++ suf.map Prod.snd := by
    have hm := attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)
    change LB b0 = (((taggedLBOf I subNum subBase Sub st LB b0).filter (fun x => x.1 < k)).map Prod.snd ++
      entries.map Prod.snd) ++ suf.map Prod.snd
    rw [← List.map_append, ← List.map_append, ← htag_split]
    exact hm.symm
  let subDoneOf (done : List (ℕ × LinEntry (midObj b0))) (b : Fin midNum) : List (ℕ × LinEntry (midObj b)) :=
    if h : b = b0 then h ▸ ((taggedLBOf I subNum subBase Sub st LB b0).filter (fun x => x.1 < k) ++ done)
    else (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k)
  let LoopInv (done : List (ℕ × LinEntry (midObj b0))) : Prop :=
    let curSched := simSchedPrefix I subNum subBase Sub st LB k ++ done.filterMap actOf
    let simSt := execTrace I curSched
    ValidSched I validTargetOp curSched ∧
    (∀ b, simSt.baseVal b = runSeqHistory (midObj b) (midObj b).init ((subDoneOf done b).map Prod.snd)) ∧
    (∀ q, stK1.proc q = none → simSt.proc q = none) ∧
    (∀ q invq sq, stK1.proc q = some invq → invq.localSt = .outer sq →
      ∃ invI, simSt.proc q = some invI ∧ invI.opId = simBStart I subNum subBase Sub st LB invq.opId ∧
        invI.op = invq.op ∧ invI.localSt = sq) ∧
    (∀ q invq sq b subq, stK1.proc q = some invq → invq.localSt = .inner sq b subq →
      ProcInnerMatch I subNum subBase Sub st LB (subDoneOf done b)
        (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).records
        simSt simSt.stepIdx q invq sq) ∧
    (∀ recC ∈ stK1.records, ∃ recI ∈ simSt.records,
      recI.opId = simBStart I subNum subBase Sub st LB recC.opId ∧
      recI.startTime = simBStart I subNum subBase Sub st LB recC.startTime ∧
      recI.op = recC.op ∧ recI.proc = recC.proc ∧
      ∀ t r, recC.retInfo = some (t, r) → ∃ tI, recI.retInfo = some (tI, r) ∧
        tI < simBEnd I subNum subBase Sub st LB t) ∧
    (∀ recI ∈ simSt.records, ∃ recC ∈ stK1.records,
      recI.opId = simBStart I subNum subBase Sub st LB recC.opId ∧
      recI.op = recC.op ∧ recI.proc = recC.proc)
  have hbase : LoopInv [] := by
    have hsim_lenK : (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)).stepIdx =
        simBStart I subNum subBase Sub st LB k := by
      simpa [simBStart, execTrace, initTraceState] using
        execTraceFrom_stepIdx I (initTraceState I) (simSchedPrefix I subNum subBase Sub st LB k)
    refine ⟨by simpa using ihk.validI, fun b => ?_, fun q hq => ?_, fun q invq sq hq hsq => ?_,
        fun q invq sq b subq hq hsq => ?_, fun recC hrecC => ?_, fun recI hrecI => ?_⟩
    · by_cases hb : b = b0
      · subst hb; simpa [subDoneOf, doneLBOf] using ihk.base_eq b
      · simp [subDoneOf, hb]; simpa [doneLBOf] using ihk.base_eq b
    · rw [hstK1_proc] at hq
      by_cases hqp : q = p
      · subst hqp; simp [Function.update_self] at hq
      · simp only [Function.update_of_ne hqp] at hq; simpa using ihk.proc_none q hq
    · rw [hstK1_proc] at hq
      by_cases hqp : q = p
      · subst hqp; simp [Function.update_self, Option.some.injEq] at hq
        rcases hq with rfl; cases hsq
      · simp only [Function.update_of_ne hqp] at hq; simpa using ihk.proc_outer q invq sq hq hsq
    · rw [hstK1_proc] at hq
      have hsim_eq : (simSchedPrefix I subNum subBase Sub st LB k ++ [].filterMap actOf) =
          simSchedPrefix I subNum subBase Sub st LB k := by simp
      simp only [hsim_eq, hsim_lenK]
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Option.some.injEq] at hq; rcases hq with rfl; simp only at hsq
        obtain ⟨rfl, rfl, rfl⟩ := CompImplState.inner.inj hsq
        obtain ⟨invI, hqI, hidI, hopI, hlocI⟩ := ihk.proc_outer q inv s hpinv hloc
        have hrec_mem : recB_new ∈ (execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))).records := by
          change recB_new ∈ subStK1.records; rw [hsubK1_recs]; exact List.mem_append_right _ List.mem_cons_self
        refine ⟨recB_new, hrec_mem, rfl, rfl, Or.inl ⟨fun x hx => ?_, invI, hqI, hidI, hopI, hlocI⟩⟩
        simp only [subDoneOf, ↓reduceDIte, List.append_nil] at hx
        exact hnot_new_in_lt x hx
      · simp only [Function.update_of_ne hqp] at hq
        have hold := ihk.proc_inner q invq sq b subq hq hsq
        by_cases hb : b = b0
        · subst hb
          refine sim_proc_inner_mono I subNum subBase Sub st LB ?_
            (fun x hx => by simp only [subDoneOf, ↓reduceDIte, List.append_nil]; exact hx)
            (fun _ _ _ _ x hx _ => by simp only [subDoneOf, ↓reduceDIte, List.append_nil] at hx; exact hx)
            rfl (fun recI hrecI tI r htr => ⟨recI, hrecI, rfl, rfl, rfl, htr⟩) (Nat.le_refl _) hold
          intro r hr _ hret; rw [hsubK1_recs]; exact ⟨r, List.mem_append_left _ hr, rfl, rfl, hret⟩
        · simp only [subDoneOf, hb, ↓reduceDIte]
          rw [hsub_log_eq b hb]; exact hold
    · change recC ∈ stK1.records at hrecC; rw [hstK1_recs] at hrecC
      simp only [List.filterMap_nil, List.append_nil]; exact ihk.records_fwd recC hrecC
    · simp only [List.filterMap_nil, List.append_nil] at hrecI
      rw [hstK1_recs]; exact ihk.records_bwd recI hrecI
  have hstep : ∀ todo done, done ++ todo = entries → LoopInv done → LoopInv entries := by
    intro todo
    induction todo with
    | nil => intro done hsplit hinv; rw [List.append_nil] at hsplit; rw [← hsplit]; exact hinv
    | cons x todo' ih_todo =>
      intro done hsplit ⟨hval_cur, hbase_cur, hnone_cur, houter_cur, hinner_cur, hfwd_cur, hbwd_cur⟩
      apply ih_todo (done ++ [x]) (by simpa [List.append_assoc] using hsplit)
      have hx_mem : x ∈ entries := by rw [← hsplit]; simp
      obtain ⟨recB_full, hrec_full, recB_x, hrecB_x, hfind_x, hid_x, hp_x, hop_x, hret_x⟩ :=
        subRec_active_at_k1 I subNum subBase Sub validTargetOp validSubOp ProcInv
          hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0 k hk x hx_mem
      set qx := recB_x.proc
      have hact_x : actOf x = some (.step qx) := by
        dsimp only [actOf, subStFull]; rw [hfind_x]; dsimp only [Option.map]
        exact congrArg (some ∘ ImplAction.step) hp_x.symm
      have hcur_succ : simSchedPrefix I subNum subBase Sub st LB k ++ (done ++ [x]).filterMap actOf =
          (simSchedPrefix I subNum subBase Sub st LB k ++ done.filterMap actOf) ++ [.step qx] := by
        rw [list_filterMap_append, List.filterMap_cons, hact_x, List.filterMap_nil, List.append_assoc]
      set curSched := simSchedPrefix I subNum subBase Sub st LB k ++ done.filterMap actOf
      set stSim := execTrace I curSched
      set stSim' := execTrace I (curSched ++ [.step qx])
      have hstSim'_eq : stSim' = stepTrace I stSim (.step qx) := by
        dsimp only [stSim', stSim, execTrace]; rw [execTraceFrom_append]; rfl
      have hsub_trK1 := traceInv_exec (Sub b0) (validSubOp b0) (hexK1.sub_val b0)
      obtain ⟨invB_x, hqx_sub, hqx_id⟩ := (trace_record_history (Sub b0) (validSubOp b0)
        (stK1.log.filterMap (subActionOf b0)) (hexK1.sub_val b0)).1 recB_x hrecB_x hret_x
      have hqx_state : ∃ inv_qx sqx subqx, stK1.proc qx = some inv_qx ∧
          inv_qx.localSt = .inner sqx b0 subqx ∧ I.nextAct qx sqx = some ⟨b0, x.2.op⟩ := by
        cases hq_st : stK1.proc qx with
        | none => have := hexK1.proc_none qx hq_st b0; rw [this] at hqx_sub; cases hqx_sub
        | some inv_qx =>
          cases hloc_qx : inv_qx.localSt with
          | outer sqx =>
            have := (hexK1.proc_outer qx inv_qx sqx hq_st hloc_qx).2 b0; rw [this] at hqx_sub; cases hqx_sub
          | inner sqx b' subqx =>
            by_cases hb' : b' = b0
            · subst hb'
              obtain ⟨_, _, invB', hB', _, hna'⟩ := hexK1.proc_inner qx inv_qx sqx b' subqx hq_st hloc_qx
              rw [hqx_sub] at hB'; cases hB'
              obtain ⟨_, recB', hrecB', hidB', _, hopB', _⟩ := hsub_trK1.proc_active qx invB_x hqx_sub
              have := opRecord_eq_of_opId_eq hsub_trK1.records_nodup hrecB' hrecB_x (hidB'.trans hqx_id)
              rw [← hopB', this, hop_x] at hna'
              exact ⟨inv_qx, sqx, subqx, rfl, hloc_qx, hna'⟩
            · have := (hexK1.proc_inner qx inv_qx sqx b' subqx hq_st hloc_qx).2.1 b0 (Ne.symm hb')
              rw [this] at hqx_sub; cases hqx_sub
      rcases hqx_state with ⟨inv_qx, sqx, subqx, hqx_stK1, hqx_loc, hqx_na⟩
      have hqx_not_done : ∀ y ∈ subDoneOf done b0, y.2.opId ≠ recB_x.opId := by
        intro y hy heq
        simp only [subDoneOf, ↓reduceDIte] at hy
        rw [hid_x] at heq
        have h1 : (((taggedLBOf I subNum subBase Sub st LB b0).filter (fun z => z.1 < k) ++ done) ++
            x :: todo').map (fun z => z.2.opId) =
            ((taggedLBOf I subNum subBase Sub st LB b0).filter (fun z => z.1 < k) ++ entries).map
              (fun z => z.2.opId) := by
          rw [← hsplit, List.append_assoc]
        have hnd := h1 ▸ hnd_pref
        rw [List.map_append, List.map_cons] at hnd
        exact (List.disjoint_of_nodup_append hnd) (List.mem_map_of_mem hy) (by simp [heq])
      have hqx_inner := hinner_cur qx inv_qx sqx b0 subqx hqx_stK1 hqx_loc
      have hqx_left : ∃ invI_qx, stSim.proc qx = some invI_qx ∧
          invI_qx.opId = simBStart I subNum subBase Sub st LB inv_qx.opId ∧
          invI_qx.op = inv_qx.op ∧ invI_qx.localSt = sqx := by
        rcases hqx_inner with ⟨recB', hrecB', hpB', hretB', hbr⟩
        rcases hbr with ⟨_, invI_qx, h1, h2, h3, h4⟩ | ⟨y, hy, hyp, _⟩
        · exact ⟨invI_qx, h1, h2, h3, h4⟩
        · obtain ⟨invB', hB', hidB'⟩ := (trace_record_history (Sub b0) (validSubOp b0)
            (stK1.log.filterMap (subActionOf b0)) (hexK1.sub_val b0)).1 recB' hrecB' hretB'
          rw [hpB', hqx_sub] at hB'; cases hB'
          exact absurd (hyp.trans (hidB'.symm.trans hqx_id)) (hqx_not_done y hy)
      rcases hqx_left with ⟨invI_qx, hqx_sim, hqx_idI, hqx_opI, hqx_locI⟩
      have hval_step : ValidAction validTargetOp stSim (.step qx) := by
        change (stSim.proc qx).isSome = true; rw [hqx_sim]; rfl
      have hLB_eq : LB b0 =
          ((subDoneOf done b0).map Prod.snd) ++ x.2 :: (todo'.map Prod.snd ++ suf.map Prod.snd) := by
        have hdone_cat : entries.map Prod.snd = done.map Prod.snd ++ x.2 :: todo'.map Prod.snd := by
          rw [← hsplit, List.map_append, List.map_cons]
        rw [hLB_split, hdone_cat]; simp [subDoneOf, doneLBOf, List.append_assoc]
      have hseq_split := validSeqHistory_split_elem (hLB_eq ▸ (hLB b0).seq_valid)
      have hspec_x : (midObj b0).spec (stSim.baseVal b0) x.2.op =
          (runSeqHistory (midObj b0) (midObj b0).init ((subDoneOf done b0).map Prod.snd ++ [x.2]),
            x.2.resp) := by
        rw [hbase_cur b0]; ext <;> [exact hseq_split.2.symm; exact hseq_split.1]
      have hnaI : I.nextAct qx invI_qx.localSt = some ⟨b0, x.2.op⟩ := hqx_locI ▸ hqx_na
      have hstep_eq := stepTrace_step_some_act I stSim qx invI_qx hqx_sim b0 x.2.op hnaI
      rw [hstep_eq] at hstSim'_eq
      have hstI_tr := traceInv_exec I validTargetOp hval_cur
      obtain ⟨_, recI0, hrecI0, hrecI0_id, _, _, hrecI0_ret⟩ := hstI_tr.proc_active qx invI_qx hqx_sim
      have hs'_eq : I.stepObj qx invI_qx.localSt b0
          ((midObj b0).spec (stSim.baseVal b0) x.2.op).2 = I.stepObj qx sqx b0 x.2.resp := by
        rw [hqx_locI, hspec_x]
      have hbase'_eq : ∀ b, stSim'.baseVal b =
          runSeqHistory (midObj b) (midObj b).init ((subDoneOf (done ++ [x]) b).map Prod.snd) := by
        intro b; rw [hstSim'_eq]; dsimp only
        by_cases hb : b = b0
        · subst hb
          simp only [↓reduceDIte, hspec_x, subDoneOf, List.append_assoc, List.map_append]
          exact congrArg (runSeqHistory (midObj b) (midObj b).init ·) (by simp)
        · have hbc := hbase_cur b; simp only [hb, ↓reduceDIte, subDoneOf] at hbc ⊢; exact hbc
      have hrecs_done_mono : ∀ recI ∈ stSim.records, ∀ tI r, recI.retInfo = some (tI, r) →
          ∃ recI' ∈ stSim'.records, recI'.opId = recI.opId ∧ recI'.op = recI.op ∧
            recI'.startTime = recI.startTime ∧ recI'.retInfo = some (tI, r) := by
        intro recI hrecI tI r htr; rw [hstSim'_eq]; dsimp only
        cases hres : I.result (I.stepObj qx invI_qx.localSt b0
            ((midObj b0).spec (stSim.baseVal b0) x.2.op).2) with
        | none => exact ⟨recI, hrecI, rfl, rfl, rfl, htr⟩
        | some rw_ =>
          have hne_id : recI.opId ≠ invI_qx.opId := fun heq => by
            have := opRecord_eq_of_opId_eq hstI_tr.records_nodup hrecI hrecI0 (heq.trans hrecI0_id.symm)
            rw [this, hrecI0_ret] at htr; cases htr
          exact ⟨recI, List.mem_map.2 ⟨recI, hrecI, completeRec_eq_of_ne hne_id⟩, rfl, rfl, rfl, htr⟩
      have hproc_ne : ∀ q, q ≠ qx → stSim'.proc q = stSim.proc q := fun q hqp => by
        rw [hstSim'_eq]; dsimp only
        cases I.result (I.stepObj qx invI_qx.localSt b0
            ((midObj b0).spec (stSim.baseVal b0) x.2.op).2) <;> simp [Function.update_of_ne hqp]
      have hstepIdx_lt : stSim.stepIdx < stSim'.stepIdx := by rw [hstSim'_eq]; dsimp only; omega
      refine ⟨by rw [hcur_succ, ValidSched, validScheduleFrom_append]; exact ⟨hval_cur, hval_step, trivial⟩,
        fun b => by rw [hcur_succ]; exact hbase'_eq b,
        fun q hq => by
          have hne : q ≠ qx := fun heq => by subst heq; rw [hqx_stK1] at hq; cases hq
          rw [hcur_succ, hproc_ne q hne]; exact hnone_cur q hq,
        fun q invq sq hq hsq => by
          have hne : q ≠ qx := fun heq => by
            subst heq; rw [hqx_stK1] at hq; cases hq; rw [hqx_loc] at hsq; cases hsq
          rw [hcur_succ, hproc_ne q hne]; exact houter_cur q invq sq hq hsq,
        fun q invq sq b subq hq hsq => ?_,
        fun recC hrecC => ?_,
        fun recI hrecI => ?_⟩
      · simp only [hcur_succ]
        by_cases hqp : q = qx
        · subst hqp
          rw [hqx_stK1] at hq; cases hq; rw [hqx_loc] at hsq
          obtain ⟨rfl, rfl, rfl⟩ := CompImplState.inner.inj hsq
          refine ⟨recB_x, hrecB_x, rfl, hret_x, Or.inr ⟨x, ?_, hid_x.symm, ?_⟩⟩
          · simp [subDoneOf]
          · cases hres_q : I.result (I.stepObj qx sqx b0 x.2.resp) with
            | none =>
              have hproc_qx : stSim'.proc qx = some ⟨invI_qx.opId, invI_qx.op, I.stepObj qx sqx b0 x.2.resp⟩ := by
                rw [hstSim'_eq]; simp [hs'_eq, hres_q, Function.update_self]
              exact ⟨⟨invI_qx.opId, invI_qx.op, I.stepObj qx sqx b0 x.2.resp⟩, hproc_qx, hqx_idI, hqx_opI, rfl⟩
            | some r_q =>
              have hproc_qx : stSim'.proc qx = none := by
                rw [hstSim'_eq]; simp [hs'_eq, hres_q, Function.update_self]
              have hrecI_mem : { recI0 with retInfo := some (stSim.stepIdx, r_q) } ∈ stSim'.records := by
                rw [hstSim'_eq]; simp only [hs'_eq, hres_q, List.mem_map]
                exact ⟨recI0, hrecI0, completeRec_eq_of_eq hrecI0_id⟩
              have hst_id : recI0.startTime = recI0.opId := (hstI_tr.records_bounds recI0 hrecI0).1.symm
              obtain ⟨_, rc, hrc, hrc_id, _, hrc_op, _⟩ := hstI_tr.proc_active qx invI_qx hqx_sim
              have hrec0_eq := opRecord_eq_of_opId_eq hstI_tr.records_nodup hrecI0 hrc (hrecI0_id.trans hrc_id.symm)
              exact ⟨hproc_qx, _, hrecI_mem, hrecI0_id.trans hqx_idI, by rw [hrec0_eq, hrc_op, hqx_opI],
                by rw [hst_id, hrecI0_id, hqx_idI], stSim.stepIdx, rfl, hstepIdx_lt⟩
        · have hold := hinner_cur q invq sq b subq hq hsq
          by_cases hb : b = b0
          · subst hb
            refine sim_proc_inner_mono I subNum subBase Sub st LB
              (fun r hr _ hret => ⟨r, hr, rfl, rfl, hret⟩)
              (fun y hy => by
                simp only [subDoneOf, ↓reduceDIte, List.mem_append] at hy ⊢
                rcases hy with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h))
              (fun recB hrecB hpB hretB y hy heq => by
                simp only [subDoneOf, ↓reduceDIte, List.mem_append, List.mem_singleton] at hy ⊢
                rcases hy with hy | hy | rfl
                · exact Or.inl hy
                · exact Or.inr hy
                · exfalso; apply hqp
                  have := opRecord_eq_of_opId_eq hsub_trK1.records_nodup hrecB hrecB_x (heq.symm.trans hid_x.symm)
                  rw [← hpB, this])
              (hproc_ne q hqp) hrecs_done_mono (Nat.le_of_lt hstepIdx_lt) hold
          · simp only [subDoneOf, hb, ↓reduceDIte] at hold ⊢
            exact sim_proc_inner_mono I subNum subBase Sub st LB
              (fun r hr _ hret => ⟨r, hr, rfl, rfl, hret⟩) (fun _ h => h) (fun _ _ _ _ _ h _ => h)
              (hproc_ne q hqp) hrecs_done_mono (Nat.le_of_lt hstepIdx_lt) hold
      · simp only [hcur_succ]
        obtain ⟨recI, hrecI, h1, h2, h3, h4, h5⟩ := hfwd_cur recC hrecC
        change ∃ recI ∈ stSim'.records, _
        rw [hstSim'_eq]; dsimp only
        cases hres : I.result (I.stepObj qx invI_qx.localSt b0
            ((midObj b0).spec (stSim.baseVal b0) x.2.op).2) with
        | none => exact ⟨recI, hrecI, h1, h2, h3, h4, h5⟩
        | some r_s =>
          refine ⟨completeRec invI_qx.opId stSim.stepIdx r_s recI, List.mem_map_of_mem hrecI,
            by simp [h1], by simp [h2], by simp [h3], by simp [h4], fun t r' htr' => ?_⟩
          have hne_id : recI.opId ≠ invI_qx.opId := fun heq => by
            obtain ⟨_, recC0, hrecC0, hrecC0_id, _, _, hrecC0_ret⟩ :=
              hexK1.comp_trace.proc_active qx inv_qx hqx_stK1
            have hrecC0_mem : recC0 ∈ stK1.records := hrecC0
            have hid_eq : recC.opId = recC0.opId := by
              by_contra hneC
              have := simBStart_ne_of_rec_ne I subNum subBase Sub validTargetOp sched hs LB (k + 1)
                recC hrecC recC0 hrecC0_mem hneC
              rw [← h1, heq, hqx_idI, hrecC0_id] at this; exact this rfl
            have := opRecord_eq_of_opId_eq hexK1.comp_trace.records_nodup hrecC hrecC0_mem hid_eq
            rw [this, hrecC0_ret] at htr'; cases htr'
          rw [completeRec_eq_of_ne hne_id]; exact h5 t r' htr'
      · simp only [hcur_succ] at hrecI
        change recI ∈ stSim'.records at hrecI
        rw [hstSim'_eq] at hrecI; dsimp only at hrecI
        cases hres : I.result (I.stepObj qx invI_qx.localSt b0
            ((midObj b0).spec (stSim.baseVal b0) x.2.op).2) with
        | none => rw [hres] at hrecI; exact hbwd_cur recI hrecI
        | some r_s =>
          rw [hres, List.mem_map] at hrecI; rcases hrecI with ⟨recI0', hrecI0', rfl⟩
          simpa using hbwd_cur recI0' hrecI0'
  have hdone := hstep entries [] rfl hbase
  have hsim_eq : simSchedPrefix I subNum subBase Sub st LB k ++ entries.filterMap actOf =
      simSchedPrefix I subNum subBase Sub st LB (k + 1) := by
    rw [simSchedPrefix_succ, hbuck_k]
  have hsim_len1 : (execTrace I (simSchedPrefix I subNum subBase Sub st LB (k + 1))).stepIdx =
      simBStart I subNum subBase Sub st LB (k + 1) := by
    simpa [simBStart, execTrace, initTraceState] using
      execTraceFrom_stepIdx I (initTraceState I) (simSchedPrefix I subNum subBase Sub st LB (k + 1))
  have hpf : ∀ b, (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k + 1) =
      (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k) ++
        subBucketEntries I subNum subBase Sub st LB b k := fun b =>
    pairwise_filter_lt_succ _ _ (attachScanMax_pairwise _ _ _) k
  have hdone_lb_eq : ∀ b, (subDoneOf entries b).map Prod.snd = doneLBOf I subNum subBase Sub st LB b (k + 1) := by
    intro b
    by_cases hb : b = b0
    · subst hb
      dsimp only [subDoneOf, doneLBOf, entries]
      rw [dite_eq_left rfl, hpf b, List.map_append]
    · dsimp only [subDoneOf, doneLBOf]
      rw [dite_eq_right hb, hpf b, hnot_inner_b b hb, List.append_nil]
  dsimp only [st] at hsim_eq hsim_len1 hpf hdone_lb_eq
  rcases hdone with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨by rw [← hsim_eq]; exact h1, fun b => by rw [← hsim_eq, ← hdone_lb_eq b]; exact h2 b,
    fun q hq => by rw [← hsim_eq]; exact h3 q hq,
    fun q invq sq hq hsq => by rw [← hsim_eq]; exact h4 q invq sq hq hsq,
    fun q invq sq b subq hq hsq => ?_,
    fun recC hrecC => by rw [← hsim_eq]; exact h6 recC hrecC,
    fun recI hrecI => by rw [← hsim_eq] at hrecI; exact h7 recI hrecI⟩
  have h5q := h5 q invq sq b subq hq hsq
  rw [hsim_eq, hsim_len1] at h5q
  by_cases hb : b = b0
  · subst hb
    dsimp only [subDoneOf, entries] at h5q
    rw [dite_eq_left rfl, ← hpf b] at h5q
    exact h5q
  · dsimp only [subDoneOf] at h5q
    rw [dite_eq_right hb,
      ← List.append_nil ((taggedLBOf I subNum subBase Sub (execTrace (composeImpl I subNum subBase Sub) sched)
        LB b).filter (fun x => x.1 < k)),
      ← hnot_inner_b b hb, ← hpf b] at h5q
    exact h5q

/-- Step characterization when a process executes an inner sub-object step. -/
theorem compose_inner_subStep_char {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    (hLB : ∀ b : Fin midNum, IsLinearization (midObj b)
      ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subActionOf b)).length
      (execTrace (Sub b) ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap
        (subActionOf b))).records (LB b))
    {k : ℕ} (hk : k < sched.length)
    {p : Fin n} {inv : ActiveInv (composeImpl I subNum subBase Sub)} {s : I.State}
    {b0 : Fin midNum} {sub : (Sub b0).State}
    (ha : sched[k] = .step p)
    (hpinv : (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc p = some inv)
    (hloc : inv.localSt = .inner s b0 sub) :
    let st := execTrace (composeImpl I subNum subBase Sub) sched
    let stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
    let stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
    let subStK := execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))
    let subStK1 := execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))
    ∃ (sub' : (Sub b0).State) (eC : StepLog (composeImpl I subNum subBase Sub)),
      st.log[k]? = some eC ∧ subActionOf b0 eC = some (.step p) ∧
      (∀ b, b ≠ b0 → subActionOf b eC = none) ∧
      bucketActions I subNum subBase Sub st LB k = [] ∧
      (∀ b, subBucketEntries I subNum subBase Sub st LB b k = []) ∧
      subStK1 = stepTrace (Sub b0) subStK (.step p) ∧
      (∀ b, b ≠ b0 → stK1.log.filterMap (subActionOf b) = stK.log.filterMap (subActionOf b)) ∧
      (stK1.log.filterMap (subTimeOf b0) = stK.log.filterMap (subTimeOf b0) ++ [k]) ∧
      stK1.proc = (match (Sub b0).result sub' with
        | none => Function.update stK.proc p (some ⟨inv.opId, inv.op, .inner s b0 sub'⟩)
        | some res => match I.result (I.stepObj p s b0 res) with
          | none => Function.update stK.proc p (some ⟨inv.opId, inv.op, .outer (I.stepObj p s b0 res)⟩)
          | some _ => Function.update stK.proc p none) ∧
      stK1.records = (match (Sub b0).result sub' with
        | none => stK.records
        | some res => match I.result (I.stepObj p s b0 res) with
          | none => stK.records
          | some r => stK.records.map (completeRec inv.opId k r)) ∧
      (∀ r, (Sub b0).result sub' = some r →
        ∃ recB ∈ subStK.records, recB.proc = p ∧ recB.retInfo = none ∧
          (stepTrace (Sub b0) subStK (.step p)).records =
            subStK.records.map (completeRec recB.opId subStK.stepIdx r)) ∧
      ((Sub b0).result sub' = none →
        ∀ recB ∈ subStK.records, recB.retInfo = none →
          ∃ recB1 ∈ subStK1.records, recB1.opId = recB.opId ∧ recB1.proc = recB.proc ∧ recB1.retInfo = none) := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  set subStK := execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))
  set subStK1 := execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))
  have htake_succ : sched.take (k + 1) = sched.take k ++ [sched[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  have hstK1_eq : stK1 = stepTrace (composeImpl I subNum subBase Sub) stK (.step p) := by
    dsimp only [stK1, stK, execTrace]; rw [htake_succ, execTraceFrom_append, ha]; rfl
  have hsK := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hsK1 := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  have hexK := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take k) hsK
  have hlogK := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hlogK1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  have hlog_len : st.log.length = sched.length := by
    rw [← hex.comp_trace.stepIdx_eq_log_len]
    simpa [st, execTrace, initTraceState] using
      execTraceFrom_stepIdx (composeImpl I subNum subBase Sub) (initTraceState _) sched
  have hk_log : k < st.log.length := hlog_len ▸ hk
  have hlog_take_succ : st.log.take (k + 1) = st.log.take k ++ [st.log[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk_log]; rfl
  have hstepIdxK : stK.stepIdx = k := by
    rw [hexK.comp_trace.stepIdx_eq_log_len, hlogK, List.length_take, Nat.min_eq_left hk_log.le]
  have hsub_trK := traceInv_exec (Sub b0) (validSubOp b0) (hexK.sub_val b0)
  obtain ⟨_, _, invB, hp_sub, hinvB_loc, _⟩ := hexK.proc_inner p inv s b0 sub hpinv hloc
  have hcore : ∃ (sub' : (Sub b0).State) (eC : StepLog (composeImpl I subNum subBase Sub)),
      st.log[k]? = some eC ∧ subActionOf b0 eC = some (.step p) ∧
      (∀ b, b ≠ b0 → subActionOf b eC = none) ∧
      (∀ cId q s0 {b : Fin midNum} (sub0 : (Sub b).State),
        eC ≠ StepLog.localStep k cId q (CompImplState.outer s0) (CompImplState.inner s0 b sub0) none) ∧
      stK1.proc = (match (Sub b0).result sub' with
        | none => Function.update stK.proc p (some ⟨inv.opId, inv.op, .inner s b0 sub'⟩)
        | some res => match I.result (I.stepObj p s b0 res) with
          | none => Function.update stK.proc p (some ⟨inv.opId, inv.op, .outer (I.stepObj p s b0 res)⟩)
          | some _ => Function.update stK.proc p none) ∧
      stK1.records = (match (Sub b0).result sub' with
        | none => stK.records
        | some res => match I.result (I.stepObj p s b0 res) with
          | none => stK.records
          | some r => stK.records.map (completeRec inv.opId k r)) ∧
      stepTrace (Sub b0) subStK (.step p) =
        { stepIdx := subStK.stepIdx + 1
          baseVal := (stepTrace (Sub b0) subStK (.step p)).baseVal
          proc := (stepTrace (Sub b0) subStK (.step p)).proc
          activeSteps := (stepTrace (Sub b0) subStK (.step p)).activeSteps
          records := match (Sub b0).result sub' with
            | none => subStK.records
            | some r => subStK.records.map (completeRec invB.opId subStK.stepIdx r)
          log := (stepTrace (Sub b0) subStK (.step p)).log } := by
    cases hna_sub : (Sub b0).nextAct p sub with
    | none =>
      have hnaC : (composeImpl I subNum subBase Sub).nextAct p inv.localSt = none := by
        simp [composeImpl, hloc, hna_sub]
      let sub' := (Sub b0).stepLocal p sub
      have hstepC := stepTrace_step_none_act (composeImpl I subNum subBase Sub) stK p inv hpinv hnaC
      rw [hstepIdxK] at hstepC
      have hsc : (composeImpl I subNum subBase Sub).stepLocal p inv.localSt =
          match (Sub b0).result sub' with
          | none => .inner s b0 sub' | some res => .outer (I.stepObj p s b0 res) := by
        rw [hloc]; dsimp only [composeImpl, sub']
        cases (Sub b0).result ((Sub b0).stepLocal p sub) <;> rfl
      rw [hsc] at hstepC
      have hstK1_step : stK1 = _ := hstK1_eq.trans hstepC
      let sA := match (Sub b0).result sub' with
        | none => CompImplState.inner s b0 sub' | some res => CompImplState.outer (I.stepObj p s b0 res)
      have hlog_k_eq : st.log[k] = StepLog.localStep (I := composeImpl I subNum subBase Sub)
          k inv.opId p (.inner s b0 sub) sA ((composeImpl I subNum subBase Sub).result sA) := by
        have h1 : stK1.log = stK.log ++ [StepLog.localStep (I := composeImpl I subNum subBase Sub)
            k inv.opId p (.inner s b0 sub) sA ((composeImpl I subNum subBase Sub).result sA)] := by
          rw [hstK1_step, hloc]; dsimp only [sA, sub']
          cases (Sub b0).result ((Sub b0).stepLocal p sub) <;> rfl
        rw [hlogK1, hlogK, hlog_take_succ] at h1; exact (List.cons.inj (List.append_cancel_left h1)).1
      have hstepSub := stepTrace_step_none_act (Sub b0) subStK p invB hp_sub (hinvB_loc ▸ hna_sub)
      rw [show (Sub b0).stepLocal p invB.localSt = sub' from hinvB_loc ▸ rfl] at hstepSub
      refine ⟨sub', st.log[k], List.getElem?_eq_getElem hk_log, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlog_k_eq]; simp [subActionOf]
      · intro b hne; rw [hlog_k_eq]; simp [subActionOf, hne.symm]
      · intro _ _ _ _ _ h; rw [hlog_k_eq] at h; cases h
      · rw [hstK1_step]; dsimp only [composeImpl]
        cases (Sub b0).result sub' with
        | none => rfl
        | some res => cases I.result (I.stepObj p s b0 res) <;> rfl
      · rw [hstK1_step]; dsimp only [composeImpl]
        cases (Sub b0).result sub' with
        | none => rfl
        | some res => cases I.result (I.stepObj p s b0 res) <;> rfl
      · rw [hstepSub]; dsimp only; cases (Sub b0).result sub' <;> rfl
    | some act_sub =>
      rcases act_sub with ⟨j, sop⟩
      have hnaC : (composeImpl I subNum subBase Sub).nextAct p inv.localSt =
          some ⟨flatPack b0 j, cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j).symm) sop⟩ := by
        simp [composeImpl, hloc, hna_sub]
      let bresp : (subBase b0 j).Resp := ((subBase b0 j).spec (subStK.baseVal j) sop).2
      have hres_cast : ((flatBaseObj subNum subBase (flatPack b0 j)).spec
          (stK.baseVal (flatPack b0 j))
          (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j).symm) sop)).2 =
          cast (congrArg ObjSpec.Resp (flatBaseObj_pack b0 j).symm) bresp :=
        (objSpec_cast_eq (flatBaseObj_pack b0 j).symm
          (stK.baseVal (flatPack b0 j)) (subStK.baseVal j) (hexK.base_match b0 j) sop).2
      let sub' := (Sub b0).stepObj p sub j bresp
      have hstepC := stepTrace_step_some_act (composeImpl I subNum subBase Sub) stK p inv hpinv
        (flatPack b0 j) (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j).symm) sop) hnaC
      rw [hstepIdxK] at hstepC
      dsimp only at hstepC
      have hsc : (composeImpl I subNum subBase Sub).stepObj p inv.localSt (flatPack b0 j)
          ((flatBaseObj subNum subBase (flatPack b0 j)).spec (stK.baseVal (flatPack b0 j))
            (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j).symm) sop)).2 =
          match (Sub b0).result sub' with
          | none => .inner s b0 sub' | some res => .outer (I.stepObj p s b0 res) := by
        rw [hloc, hres_cast]; dsimp only [composeImpl]
        exact compStepObjSigma_pack I subNum subBase Sub p s b0 sub j bresp
      rw [hsc] at hstepC
      have hstK1_step : stK1 = _ := hstK1_eq.trans hstepC
      let sA := match (Sub b0).result sub' with
        | none => CompImplState.inner s b0 sub' | some res => CompImplState.outer (I.stepObj p s b0 res)
      let bop := cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j).symm) sop
      let brespC := ((flatBaseObj subNum subBase (flatPack b0 j)).spec (stK.baseVal (flatPack b0 j)) bop).2
      have hlog_k_eq : st.log[k] = StepLog.objStep (I := composeImpl I subNum subBase Sub)
          k inv.opId p (flatPack b0 j) bop brespC (.inner s b0 sub) sA
          ((composeImpl I subNum subBase Sub).result sA) := by
        have h1 : stK1.log = stK.log ++ [StepLog.objStep (I := composeImpl I subNum subBase Sub)
            k inv.opId p (flatPack b0 j) bop brespC (.inner s b0 sub) sA
            ((composeImpl I subNum subBase Sub).result sA)] := by
          rw [hstK1_step, hloc]; dsimp only [sA, sub', bop, brespC]
          cases (Sub b0).result ((Sub b0).stepObj p sub j bresp) <;> rfl
        rw [hlogK1, hlogK, hlog_take_succ] at h1; exact (List.cons.inj (List.append_cancel_left h1)).1
      have hstepSub := stepTrace_step_some_act (Sub b0) subStK p invB hp_sub j sop (hinvB_loc ▸ hna_sub)
      dsimp only at hstepSub
      rw [show (Sub b0).stepObj p invB.localSt j ((subBase b0 j).spec (subStK.baseVal j) sop).2 =
          sub' from hinvB_loc ▸ rfl] at hstepSub
      refine ⟨sub', st.log[k], List.getElem?_eq_getElem hk_log, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlog_k_eq]; simp [subActionOf]
      · intro b hne; rw [hlog_k_eq]; simp [subActionOf, hne.symm]
      · intro _ _ _ _ _ h; rw [hlog_k_eq] at h; cases h
      · rw [hstK1_step]; dsimp only [composeImpl]
        cases (Sub b0).result sub' with
        | none => rfl
        | some res => cases I.result (I.stepObj p s b0 res) <;> rfl
      · rw [hstK1_step]; dsimp only [composeImpl]
        cases (Sub b0).result sub' with
        | none => rfl
        | some res => cases I.result (I.stepObj p s b0 res) <;> rfl
      · rw [hstepSub]; dsimp only; cases (Sub b0).result sub' <;> rfl
  rcases hcore with ⟨sub', eC, hlog_k_eq, hsubA, hsubA_ne, hno_loc_in, hstK1_p, hstK1_r, hsub_step⟩
  have hlog_k_val : st.log[k] = eC :=
    Option.some.inj ((List.getElem?_eq_getElem hk_log).symm.trans hlog_k_eq)
  have hnot_e : ∀ b, subBucketEntries I subNum subBase Sub st LB b k = [] := fun b =>
    subBucketEntries_empty_of_not_inner I subNum subBase Sub validTargetOp validSubOp ProcInv
      hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b k fun cId q s0 sub0 h => by
      rw [hlog_k_eq] at h
      exact hno_loc_in cId q s0 sub0 (Option.some.inj h)
  have hbuck0 : bucketActions I subNum subBase Sub st LB k = [] := by
    rw [bucketActions, hlog_k_eq]
    cases eC with
    | localStep _ _ _ sb sb2 ret =>
      cases sb with
      | outer _ =>
        cases sb2 <;> cases ret <;>
          dsimp only [subActionOf] at hsubA <;>
          (try split at hsubA) <;> (try split at hsubA) <;> cases hsubA
      | inner _ _ _ => rfl
    | objStep _ _ _ _ _ _ _ _ _ => rfl
    | invoke _ _ _ => exact absurd hsubA (by simp [subActionOf])
    | noop _ => exact absurd hsubA (by simp [subActionOf])
  have hsubK1_eq : subStK1 = stepTrace (Sub b0) subStK (.step p) := by
    dsimp only [subStK1, subStK, execTrace]
    rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_val, hsubA,
      execTraceFrom_append]; dsimp only [st]; rfl
  have hsub_ne_log : ∀ b, b ≠ b0 →
      stK1.log.filterMap (subActionOf b) = stK.log.filterMap (subActionOf b) := fun b hne => by
    rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_val, hsubA_ne b hne]
    dsimp only [st]; simp
  have htimes_eq : stK1.log.filterMap (subTimeOf b0) = stK.log.filterMap (subTimeOf b0) ++ [k] := by
    have hidx : eC.stepIdx = k := by
      have hi := (hex.comp_trace.log_indices k hk_log).1
      rw [← hlog_k_val]; exact hi
    rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_val]
    dsimp only [st]; simp [subTimeOf, hsubA, hidx]
  refine ⟨sub', eC, hlog_k_eq, hsubA, hsubA_ne, hbuck0, hnot_e, hsubK1_eq, hsub_ne_log,
    htimes_eq, hstK1_p, hstK1_r, fun r hr => ?_, fun hnone recB hrecB hretB => ?_⟩
  · obtain ⟨_, recB, hrecB, hidB, hpB, _, hretB⟩ := hsub_trK.proc_active p invB hp_sub
    refine ⟨recB, hrecB, hpB, hretB, ?_⟩
    rw [hsub_step, hr, hidB]
  · have hrecs_eq : (stepTrace (Sub b0) subStK (.step p)).records = subStK.records := by
      rw [hsub_step, hnone]
    dsimp only [subStK1, subStK] at hsubK1_eq hrecs_eq
    rw [hsubK1_eq, hrecs_eq]
    exact ⟨recB, hrecB, rfl, rfl, hretB⟩

private theorem simInv_inner_noRet {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop)
    (sched : List (ImplAction n Target)) (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    {k : ℕ} (ihk : SimInv I subNum subBase Sub validTargetOp sched LB k)
    (p : Fin n) (b0 : Fin midNum)
    (hsim_eq : simSchedPrefix I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB (k + 1) =
      simSchedPrefix I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB k)
    (hdone_eq : ∀ b, doneLBOf I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB b (k + 1) =
      doneLBOf I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB b k)
    (hdone_filt : ∀ b, (taggedLBOf I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB b).filter (fun x => x.1 < k + 1) =
      (taggedLBOf I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB b).filter (fun x => x.1 < k))
    (hsub_ne_log : ∀ b, b ≠ b0 →
      (execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))).log.filterMap (subActionOf b) =
      (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).log.filterMap (subActionOf b))
    (hstK1_r : (execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))).records =
      (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).records)
    (hnone_p : (execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))).proc p = none →
      (execTrace I (simSchedPrefix I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB k)).proc p = none)
    (hnone_ne : ∀ q, q ≠ p →
      (execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))).proc q =
      (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc q)
    (houter_p : ∀ invq sq,
      (execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))).proc p = some invq →
      invq.localSt = .outer sq →
      ∃ invI, (execTrace I (simSchedPrefix I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB k)).proc p = some invI ∧
        invI.opId = simBStart I subNum subBase Sub
          (execTrace (composeImpl I subNum subBase Sub) sched) LB invq.opId ∧
        invI.op = invq.op ∧ invI.localSt = sq)
    (hinner_p : ∀ invq sq b subq,
      (execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))).proc p = some invq →
      invq.localSt = .inner sq b subq →
      ProcInnerMatch I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB
        ((taggedLBOf I subNum subBase Sub
          (execTrace (composeImpl I subNum subBase Sub) sched) LB b).filter (fun x => x.1 < k))
        (execTrace (Sub b) ((execTrace (composeImpl I subNum subBase Sub)
          (sched.take (k + 1))).log.filterMap (subActionOf b))).records
        (execTrace I (simSchedPrefix I subNum subBase Sub
          (execTrace (composeImpl I subNum subBase Sub) sched) LB k))
        (simBStart I subNum subBase Sub
          (execTrace (composeImpl I subNum subBase Sub) sched) LB k) p invq sq)
    (hsub_stay_ne : ∀ q, q ≠ p → ∀ r ∈ (execTrace (Sub b0)
        ((execTrace (composeImpl I subNum subBase Sub) (sched.take k)).log.filterMap (subActionOf b0))).records,
      r.proc = q → r.retInfo = none →
      ∃ r' ∈ (execTrace (Sub b0) ((execTrace (composeImpl I subNum subBase Sub)
        (sched.take (k + 1))).log.filterMap (subActionOf b0))).records,
        r'.opId = r.opId ∧ r'.proc = r.proc ∧ r'.retInfo = none)
    (hle_bstart : simBStart I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB k ≤
      simBStart I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB (k + 1)) :
    SimInv I subNum subBase Sub validTargetOp sched LB (k + 1) := by
  refine ⟨by rw [hsim_eq]; exact ihk.validI,
    fun b => by rw [hsim_eq, hdone_eq b]; exact ihk.base_eq b,
    fun q hq => by
      rw [hsim_eq]
      by_cases hqp : q = p
      · subst hqp; exact hnone_p hq
      · rw [hnone_ne q hqp] at hq; exact ihk.proc_none q hq,
    fun q invq sq hq hsq => by
      rw [hsim_eq]
      by_cases hqp : q = p
      · subst hqp; exact houter_p invq sq hq hsq
      · rw [hnone_ne q hqp] at hq; exact ihk.proc_outer q invq sq hq hsq,
    fun q invq sq b subq hq hsq => by
      rw [hdone_filt b, hsim_eq]
      by_cases hqp : q = p
      · subst hqp
        exact sim_proc_inner_mono I subNum subBase Sub _ LB
          (fun r hr _ hret => ⟨r, hr, rfl, rfl, hret⟩) (fun _ h => h) (fun _ _ _ _ _ h _ => h)
          rfl (fun recI hrecI tI r htr => ⟨recI, hrecI, rfl, rfl, rfl, htr⟩) hle_bstart
          (hinner_p invq sq b subq hq hsq)
      · rw [hnone_ne q hqp] at hq
        by_cases hb : b = b0
        · subst hb
          exact sim_proc_inner_mono I subNum subBase Sub _ LB
            (hsub_stay_ne q hqp) (fun _ h => h) (fun _ _ _ _ _ h _ => h) rfl
            (fun recI hrecI tI r htr => ⟨recI, hrecI, rfl, rfl, rfl, htr⟩) hle_bstart
            (ihk.proc_inner q invq sq b subq hq hsq)
        · rw [hsub_ne_log b hb]
          exact sim_proc_inner_mono I subNum subBase Sub _ LB
            (fun r hr _ hret => ⟨r, hr, rfl, rfl, hret⟩) (fun _ h => h) (fun _ _ _ _ _ h _ => h)
            rfl (fun recI hrecI tI r htr => ⟨recI, hrecI, rfl, rfl, rfl, htr⟩) hle_bstart
            (ihk.proc_inner q invq sq b subq hq hsq),
    fun recC hrecC => by rw [hstK1_r] at hrecC; rw [hsim_eq]; exact ihk.records_fwd recC hrecC,
    fun recI hrecI => by rw [hsim_eq] at hrecI; rw [hstK1_r]; exact ihk.records_bwd recI hrecI⟩

/-- Forward prefix simulation theorem for hierarchical object composition. -/
theorem composeImpl_simulation {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    (hLB : ∀ b : Fin midNum, IsLinearization (midObj b)
      ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subActionOf b)).length
      (execTrace (Sub b) ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap
        (subActionOf b))).records (LB b)) :
    ∀ k ≤ sched.length, SimInv I subNum subBase Sub validTargetOp sched LB k := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  intro k hk
  induction k with
  | zero =>
    have htake0 : sched.take 0 = [] := rfl
    have hsim0 : simSchedPrefix I subNum subBase Sub st LB 0 = [] := rfl
    refine ⟨by rw [hsim0]; simp [ValidSched, ValidScheduleFrom],
      fun b => by rw [hsim0]; simp [doneLBOf]; rfl,
      fun p _ => by rw [hsim0]; rfl,
      fun _ _ _ h => by rw [htake0] at h; simp [execTrace, execTraceFrom, initTraceState] at h,
      fun _ _ _ _ _ h => by rw [htake0] at h; simp [execTrace, execTraceFrom, initTraceState] at h,
      fun _ h => by rw [htake0] at h; simp [execTrace, execTraceFrom, initTraceState] at h,
      fun _ h => by rw [hsim0] at h; simp [execTrace, execTraceFrom, initTraceState] at h⟩
  | succ k ih =>
    have ihk := ih (Nat.le_of_lt hk)
    set stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
    set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
    have htake_succ : sched.take (k + 1) = sched.take k ++ [sched[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
    have hstK1_eq : stK1 = stepTrace (composeImpl I subNum subBase Sub) stK sched[k] := by
      dsimp only [stK1, stK, execTrace]; rw [htake_succ, execTraceFrom_append]; rfl
    have hlogK := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
    have hlogK1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
    have hlog_len : st.log.length = sched.length := by
      rw [← hex.comp_trace.stepIdx_eq_log_len]
      simpa [st, execTrace, initTraceState] using
        execTraceFrom_stepIdx (composeImpl I subNum subBase Sub) (initTraceState _) sched
    have hk_log : k < st.log.length := hlog_len ▸ hk
    have hlog_take_succ : st.log.take (k + 1) = st.log.take k ++ [st.log[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_log]; rfl
    have hsK := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
    have hsK1 := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
    have hact : ValidAction validTargetOp stK sched[k] := by
      rw [ValidSched, htake_succ, validScheduleFrom_append] at hsK1; exact hsK1.2.1
    have hexK := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
      hinv_start hinv_loc hinv_obj hinv_valid (sched.take k) hsK
    have hstepIdxK : stK.stepIdx = k := by
      rw [hexK.comp_trace.stepIdx_eq_log_len, hlogK, List.length_take, Nat.min_eq_left hk_log.le]
    have hsim_lenK : (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)).stepIdx =
        simBStart I subNum subBase Sub st LB k := by
      simpa [simBStart, execTrace, initTraceState] using
        execTraceFrom_stepIdx I (initTraceState I) (simSchedPrefix I subNum subBase Sub st LB k)
    have hsim_succ := simSchedPrefix_succ I subNum subBase Sub st LB k
    have hdone_succ : ∀ b, doneLBOf I subNum subBase Sub st LB b (k + 1) =
        doneLBOf I subNum subBase Sub st LB b k ++
          (subBucketEntries I subNum subBase Sub st LB b k).map Prod.snd := fun b => by
      simp only [doneLBOf, subBucketEntries, taggedLBOf]
      rw [pairwise_filter_lt_succ _ _ (attachScanMax_pairwise _ _ _) k, List.map_append]
    have hnot_inner_empty : ∀ b,
        (∀ cId p s0 sub0, st.log[k]? ≠ some (StepLog.localStep (I := composeImpl I subNum subBase Sub)
          k cId p (CompImplState.outer s0) (CompImplState.inner s0 b sub0) none)) →
        subBucketEntries I subNum subBase Sub st LB b k = [] := fun b hnot =>
      subBucketEntries_empty_of_not_inner I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b k hnot
    have hle_bstart : simBStart I subNum subBase Sub st LB k ≤
        simBStart I subNum subBase Sub st LB (k + 1) :=
      simBStart_le_of_le I subNum subBase Sub st LB (Nat.le_succ k)
    cases ha : sched[k] with
    | invoke p op =>
      rw [ha] at hact hstK1_eq; rcases hact with ⟨hp_none, hop_val⟩
      have hlog_k_eq : st.log[k] = .invoke k p op := by
        have h1 : stK1.log = stK.log ++ [.invoke k p op] := by
          rw [hstK1_eq, stepTrace_invoke_none _ _ _ _ hp_none, hstepIdxK]
        rw [hlogK1, hlogK, hlog_take_succ] at h1
        exact (List.cons.inj (List.append_cancel_left h1)).1
      have hbuck : bucketActions I subNum subBase Sub st LB k = [.invoke p op] := by
        simp [bucketActions, List.getElem?_eq_getElem hk_log, hlog_k_eq]
      have hdone_eq : ∀ b, doneLBOf I subNum subBase Sub st LB b (k + 1) =
          doneLBOf I subNum subBase Sub st LB b k := fun b => by
        rw [hdone_succ b, hnot_inner_empty b (fun _ _ _ _ h => by
          rw [List.getElem?_eq_getElem hk_log, hlog_k_eq] at h; cases h), List.map_nil, List.append_nil]
      have hstK1_proc : stK1.proc = Function.update stK.proc p (some ⟨k, op, .outer (I.startOp p op)⟩) := by
        rw [hstK1_eq, stepTrace_invoke_none _ _ _ _ hp_none, hstepIdxK]; rfl
      have hstK1_recs : stK1.records = stK.records ++
          [{ opId := k, proc := p, op := op, startTime := k, retInfo := none }] := by
        rw [hstK1_eq, stepTrace_invoke_none _ _ _ _ hp_none, hstepIdxK]
      have hp_none_I := ihk.proc_none p hp_none
      have hval_inv : ValidAction validTargetOp
          (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)) (.invoke p op) := ⟨hp_none_I, hop_val⟩
      have hstI1_step := by
        have h : execTrace I (simSchedPrefix I subNum subBase Sub st LB (k + 1)) =
            stepTrace I (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)) (.invoke p op) := by
          rw [hsim_succ, hbuck, execTrace, execTraceFrom_append]; rfl
        rw [stepTrace_invoke_none _ _ _ _ hp_none_I, hsim_lenK] at h; exact h
      have hsub_log_k1 : ∀ b, stK1.log.filterMap (subActionOf b) = stK.log.filterMap (subActionOf b) := fun b => by
        dsimp only [stK1, stK]
        rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
        dsimp only [st]
        simp [subActionOf]
      have hsub_empty : ∀ b, subBucketEntries I subNum subBase Sub st LB b k = [] := fun b =>
        hnot_inner_empty b (fun _ _ _ _ h => by rw [List.getElem?_eq_getElem hk_log, hlog_k_eq] at h; cases h)
      refine ⟨by rw [hsim_succ, hbuck, ValidSched, validScheduleFrom_append]; exact ⟨ihk.validI, hval_inv, trivial⟩,
        fun b => by rw [hstI1_step, hdone_eq b]; exact ihk.base_eq b,
        fun q hq => by
          change stK1.proc q = none at hq; rw [hstK1_proc] at hq; rw [hstI1_step]
          by_cases hqp : q = p
          · subst hqp; simp [Function.update_self] at hq
          · simp only [Function.update_of_ne hqp] at hq ⊢; exact ihk.proc_none q hq,
        fun q inv s hq hloc => by
          change stK1.proc q = some inv at hq; rw [hstK1_proc] at hq; rw [hstI1_step]
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
            rcases hq with rfl; simp only at hloc
            rw [CompImplState.outer.inj hloc]; simp only [Function.update_self]; exact ⟨_, rfl, rfl, rfl, rfl⟩
          · simp only [Function.update_of_ne hqp] at hq ⊢; exact ihk.proc_outer q inv s hq hloc,
        fun q inv s b sub hq hloc => by
          change stK1.proc q = some inv at hq; rw [hstK1_proc] at hq
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
            rcases hq with rfl; cases hloc
          · simp only [Function.update_of_ne hqp] at hq
            have hdone_filt : (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k + 1) =
                (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k) := by
              dsimp only [taggedLBOf]
              rw [pairwise_filter_lt_succ _ _ (attachScanMax_pairwise _ _ _) k]
              have h0 := hsub_empty b; dsimp only [subBucketEntries, taggedLBOf] at h0; rw [h0, List.append_nil]
            change ProcInnerMatch I subNum subBase Sub st LB _
              (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).records _ _ q inv s
            rw [hdone_filt, hsub_log_k1 b]
            exact sim_proc_inner_mono I subNum subBase Sub st LB
              (fun r hr _ hret => ⟨r, hr, rfl, rfl, hret⟩) (fun _ h => h) (fun _ _ _ _ _ h _ => h)
              (by rw [hstI1_step]; simp [Function.update_of_ne hqp])
              (fun recI hrecI tI r htr => by
                rw [hstI1_step]; exact ⟨recI, List.mem_append_left _ hrecI, rfl, rfl, rfl, htr⟩)
              hle_bstart (ihk.proc_inner q inv s b sub hq hloc),
        fun recC hrecC => by
          change recC ∈ stK1.records at hrecC; rw [hstK1_recs, List.mem_append, List.mem_singleton] at hrecC
          rw [hstI1_step]; dsimp only
          rcases hrecC with hrecC | rfl
          · obtain ⟨recI, hrecI, h1, h2, h3, h4, h5⟩ := ihk.records_fwd recC hrecC
            exact ⟨recI, List.mem_append_left _ hrecI, h1, h2, h3, h4, h5⟩
          · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl, rfl, fun _ _ h => by cases h⟩,
        fun recI hrecI => by
          rw [hstI1_step] at hrecI; dsimp only at hrecI; rw [List.mem_append, List.mem_singleton] at hrecI
          change ∃ recC ∈ stK1.records, _; rw [hstK1_recs]
          rcases hrecI with hrecI | rfl
          · obtain ⟨recC, hrecC, h1, h2, h3⟩ := ihk.records_bwd recI hrecI
            exact ⟨recC, List.mem_append_left _ hrecC, h1, h2, h3⟩
          · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl⟩⟩
    | step p =>
      rw [ha] at hact hstK1_eq
      have hpsome : (stK.proc p).isSome = true := hact
      rw [Option.isSome_iff_exists] at hpsome; rcases hpsome with ⟨inv, hpinv⟩
      cases hloc : inv.localSt with
      | outer s =>
        cases hna : I.nextAct p s with
        | some act =>
          rcases act with ⟨b0, mop⟩
          exact sim_exec_subBucket I subNum subBase Sub validTargetOp validSubOp ProcInv
            hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB hk ihk ha hpinv hloc hna
        | none =>
          obtain ⟨invI, hpI, hinvI_id, hinvI_op, hinvI_loc⟩ := ihk.proc_outer p inv s hpinv hloc
          let s' := I.stepLocal p s
          have hnaC : (composeImpl I subNum subBase Sub).nextAct p inv.localSt = none := by
            simp [composeImpl, hloc]
          have hlog_k_eq : st.log[k] = StepLog.localStep (I := composeImpl I subNum subBase Sub)
              k inv.opId p (.outer s) (.outer s') (I.result s') := by
            have h1 : stK1.log = stK.log ++ [StepLog.localStep (I := composeImpl I subNum subBase Sub)
                k inv.opId p (.outer s) (.outer s') (I.result s')] := by
              rw [hstK1_eq, stepTrace_step_none_act _ _ _ _ hpinv hnaC]; simp [hloc, hna, composeImpl, hstepIdxK, s']
            rw [hlogK1, hlogK, hlog_take_succ] at h1; exact (List.cons.inj (List.append_cancel_left h1)).1
          have hbuck : bucketActions I subNum subBase Sub st LB k = [.step p] := by
            simp [bucketActions, List.getElem?_eq_getElem hk_log, hlog_k_eq]
          have hsub_empty : ∀ b, subBucketEntries I subNum subBase Sub st LB b k = [] := fun b =>
            hnot_inner_empty b (fun _ _ _ _ h => by rw [List.getElem?_eq_getElem hk_log, hlog_k_eq] at h; cases h)
          have hdone_eq : ∀ b, doneLBOf I subNum subBase Sub st LB b (k + 1) =
              doneLBOf I subNum subBase Sub st LB b k := fun b => by
            rw [hdone_succ b, hsub_empty b, List.map_nil, List.append_nil]
          have hval_inv : ValidAction validTargetOp
              (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)) (.step p) := by
            change ((execTrace I (simSchedPrefix I subNum subBase Sub st LB k)).proc p).isSome = true
            rw [hpI]; rfl
          have hstI1_eq : execTrace I (simSchedPrefix I subNum subBase Sub st LB (k + 1)) =
              stepTrace I (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)) (.step p) := by
            rw [hsim_succ, hbuck, execTrace, execTraceFrom_append]; rfl
          have hsub_log_k1 : ∀ b, stK1.log.filterMap (subActionOf b) = stK.log.filterMap (subActionOf b) := fun b => by
            dsimp only [stK1, stK]
            rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
            dsimp only [st]
            simp [subActionOf]
          have hstI_tr := traceInv_exec I validTargetOp ihk.validI
          obtain ⟨_, recC0, hrecC0, hrecC0_id, hrecC0_p, hrecC0_op, _⟩ :=
            hexK.comp_trace.proc_active p inv hpinv
          obtain ⟨_, recI0, hrecI0, hrecI0_id, _, _, hrecI0_ret⟩ := hstI_tr.proc_active p invI hpI
          have hb_end_k : simBStart I subNum subBase Sub st LB k < simBEnd I subNum subBase Sub st LB k := by
            simp [simBStart, simBEnd, simSchedPrefix_succ, hbuck]
          have hnaI : I.nextAct p invI.localSt = none := hinvI_loc ▸ hna
          rw [stepTrace_step_none_act I _ p invI hpI hnaI, hsim_lenK] at hstI1_eq
          have hstI_s' : I.stepLocal p invI.localSt = s' := hinvI_loc ▸ rfl
          rw [hstI_s'] at hstI1_eq
          have hstepC := stepTrace_step_none_act (composeImpl I subNum subBase Sub) stK p inv hpinv hnaC
          rw [hstepIdxK] at hstepC
          have hsC' : (composeImpl I subNum subBase Sub).stepLocal p inv.localSt = .outer s' := by
            simp [composeImpl, hloc, hna, s']
          rw [hsC'] at hstepC
          have hstK1_step : stK1 = _ := hstK1_eq.trans hstepC
          have hresC_outer : (composeImpl I subNum subBase Sub).result (.outer s') = I.result s' := rfl
          have hrec_pair :
              (∀ recC ∈ stK1.records,
                ∃ recI ∈ (execTrace I (simSchedPrefix I subNum subBase Sub st LB (k + 1))).records,
                recI.opId = simBStart I subNum subBase Sub st LB recC.opId ∧
                recI.startTime = simBStart I subNum subBase Sub st LB recC.startTime ∧
                recI.op = recC.op ∧ recI.proc = recC.proc ∧
                ∀ t r, recC.retInfo = some (t, r) → ∃ tI, recI.retInfo = some (tI, r) ∧
                  tI < simBEnd I subNum subBase Sub st LB t) ∧
              (∀ recI ∈ (execTrace I (simSchedPrefix I subNum subBase Sub st LB (k + 1))).records,
                ∃ recC ∈ stK1.records, recI.opId = simBStart I subNum subBase Sub st LB recC.opId ∧
                  recI.op = recC.op ∧ recI.proc = recC.proc) := by
            cases hres : I.result s' with
            | none =>
              have hrc : stK1.records = stK.records := by rw [hstK1_step]; simp [hresC_outer, hres]
              have hri : (execTrace I (simSchedPrefix I subNum subBase Sub st LB (k + 1))).records =
                  (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)).records := by
                rw [hstI1_eq]; simp [hres]; dsimp only [st]
              exact ⟨fun recC h => by rw [hrc] at h; rw [hri]; exact ihk.records_fwd recC h,
                fun recI h => by rw [hri] at h; rw [hrc]; exact ihk.records_bwd recI h⟩
            | some r =>
              have hrc : stK1.records = stK.records.map (completeRec inv.opId k r) := by
                rw [hstK1_step]; simp [hresC_outer, hres]
              have hri : (execTrace I (simSchedPrefix I subNum subBase Sub st LB (k + 1))).records =
                  (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)).records.map
                    (completeRec invI.opId (simBStart I subNum subBase Sub st LB k) r) := by
                rw [hstI1_eq]; simp [hres]; dsimp only [st]
              rw [hrc, hri]
              have hstart_idI : recI0.startTime = recI0.opId := (hstI_tr.records_bounds recI0 hrecI0).1.symm
              obtain ⟨_, rcI, hrcI, hrcI_id, hrcI_p, hrcI_op, _⟩ := hstI_tr.proc_active p invI hpI
              have heq_I := opRecord_eq_of_opId_eq hstI_tr.records_nodup hrecI0 hrcI (hrecI0_id.trans hrcI_id.symm)
              have hres_comp := sim_records_complete_at_k I subNum subBase Sub validTargetOp sched hs LB k
                hexK.comp_trace hstepIdxK rfl ihk.records_fwd ihk.records_bwd
                hrecC0 hrecC0_id hrecC0_p hrecC0_op
                ⟨completeRec invI.opId (simBStart I subNum subBase Sub st LB k) r recI0,
                  List.mem_map_of_mem hrecI0,
                  by simp [hrecI0_id, hinvI_id],
                  by simp [hstart_idI, hrecI0_id, hinvI_id],
                  by rw [completeRec_op, heq_I, hrcI_op, hinvI_op],
                  by rw [completeRec_proc, heq_I, hrcI_p],
                  simBStart I subNum subBase Sub st LB k,
                  by rw [completeRec_eq_of_eq hrecI0_id], hb_end_k⟩
                (fun recI hmem hne => ⟨recI, List.mem_map.2
                  ⟨recI, hmem, completeRec_eq_of_ne (by simpa [hinvI_id] using hne)⟩,
                  rfl, rfl, rfl, rfl, fun _ _ h => h⟩)
                (fun recI' hmem' => by
                  rw [List.mem_map] at hmem'; rcases hmem' with ⟨recI, hmem, rfl⟩
                  exact ⟨recI, hmem, by simp, by simp, by simp⟩)
                (fun t _ => Nat.le_refl _)
              refine ⟨fun recC hm => ?_, hres_comp.2⟩
              obtain ⟨recI, hmemI, ha1, ha2, ha3, ha4, ha5⟩ := hres_comp.1 recC hm
              refine ⟨recI, hmemI, ha1, ha2, ha3, ha4, fun t r' htr' => ?_⟩
              obtain ⟨tI, h1, h2⟩ := ha5 t r' htr'
              by_cases htk : t = k
              · subst htk; simp at h2; exact ⟨tI, h1, h2⟩
              · simp [htk] at h2; exact ⟨tI, h1, h2⟩
          refine ⟨by rw [hsim_succ, hbuck, ValidSched, validScheduleFrom_append]; exact ⟨ihk.validI, hval_inv, trivial⟩,
            fun b => by rw [hstI1_eq, hdone_eq b]; exact ihk.base_eq b,
            fun q hq => by
              change stK1.proc q = none at hq; rw [hstK1_step] at hq; rw [hstI1_eq]
              cases hres : I.result s' <;> simp [hresC_outer, hres] at hq ⊢
              · by_cases hqp : q = p
                · subst hqp; simp [Function.update_self] at hq
                · simp only [Function.update_of_ne hqp] at hq ⊢; exact ihk.proc_none q hq
              · by_cases hqp : q = p
                · subst hqp; simp [Function.update_self]
                · simp only [Function.update_of_ne hqp] at hq ⊢; exact ihk.proc_none q hq,
            fun q invq sq hq hsq => by
              change stK1.proc q = some invq at hq; rw [hstK1_step] at hq; rw [hstI1_eq]
              cases hres : I.result s' <;> simp [hresC_outer, hres] at hq ⊢
              · by_cases hqp : q = p
                · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
                  rcases hq with rfl; simp only at hsq; rw [CompImplState.outer.inj hsq]
                  exact ⟨{ opId := invI.opId, op := invI.op, localSt := sq },
                    by simp [Function.update_self], hinvI_id, hinvI_op, rfl⟩
                · simp only [Function.update_of_ne hqp] at hq ⊢; exact ihk.proc_outer q invq sq hq hsq
              · by_cases hqp : q = p
                · subst hqp; simp [Function.update_self] at hq
                · simp only [Function.update_of_ne hqp] at hq ⊢; exact ihk.proc_outer q invq sq hq hsq,
            fun q invq sq b subq hq hsq => by
              change stK1.proc q = some invq at hq; rw [hstK1_step] at hq
              have hq0 : stK.proc q = some invq := by
                by_cases hqp : q = p
                · subst hqp
                  cases hres : I.result s' with
                  | none =>
                    simp only [hresC_outer, hres, Function.update_self, Option.some.injEq] at hq
                    rcases hq with rfl; cases hsq
                  | some _ => simp [hresC_outer, hres, Function.update_self] at hq
                · cases hres : I.result s' <;> simpa [hresC_outer, hres, Function.update_of_ne hqp] using hq
              have hqp : q ≠ p := fun heq => by subst heq; rw [hpinv] at hq0; cases hq0; rw [hloc] at hsq; cases hsq
              have hdone_filt : (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k + 1) =
                  (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k) := by
                dsimp only [taggedLBOf]
                rw [pairwise_filter_lt_succ _ _ (attachScanMax_pairwise _ _ _) k]
                have h0 := hsub_empty b; dsimp only [subBucketEntries, taggedLBOf] at h0; rw [h0, List.append_nil]
              change ProcInnerMatch I subNum subBase Sub st LB _
                (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).records _ _ q invq sq
              rw [hdone_filt, hsub_log_k1 b]
              exact sim_proc_inner_mono I subNum subBase Sub st LB
                (fun r hr _ hret => ⟨r, hr, rfl, rfl, hret⟩) (fun _ h => h) (fun _ _ _ _ _ h _ => h)
                (by rw [hstI1_eq]; cases I.result s' <;> simp [Function.update_of_ne hqp])
                (fun recI hrecI tI r htr => by
                  rw [hstI1_eq]; dsimp only
                  cases hres : I.result s' with
                  | none => exact ⟨recI, hrecI, rfl, rfl, rfl, htr⟩
                  | some rw_ =>
                    have hne : recI.opId ≠ invI.opId := fun heq => by
                      have := opRecord_eq_of_opId_eq hstI_tr.records_nodup hrecI hrecI0 (heq.trans hrecI0_id.symm)
                      rw [this, hrecI0_ret] at htr; cases htr
                    exact ⟨recI, List.mem_map.2 ⟨recI, hrecI, completeRec_eq_of_ne hne⟩, rfl, rfl, rfl, htr⟩)
                hle_bstart (ihk.proc_inner q invq sq b subq hq0 hsq),
            hrec_pair.1, hrec_pair.2⟩
      | inner s b0 sub =>
        set subStK := execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))
        set subStK1 := execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))
        have hsub_trK := traceInv_exec (Sub b0) (validSubOp b0) (hexK.sub_val b0)
        obtain ⟨_, _, invB, hp_sub, hinvB_loc, _⟩ := hexK.proc_inner p inv s b0 sub hpinv hloc
        obtain ⟨sub', eC, hlog_k_eq, hsubA, hsubA_ne, hbuck, hnot_e, hsubK1_eq,
          hsub_ne_log, htimes_eq, hstK1_p, hstK1_r, hsub_ret, hsub_stay⟩ :=
          compose_inner_subStep_char I subNum subBase Sub validTargetOp validSubOp ProcInv
            hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB hk ha hpinv hloc
        have hsim_eq : simSchedPrefix I subNum subBase Sub st LB (k + 1) =
            simSchedPrefix I subNum subBase Sub st LB k := by
          rw [hsim_succ, hbuck, List.append_nil]
        have hdone_eq : ∀ b, doneLBOf I subNum subBase Sub st LB b (k + 1) =
            doneLBOf I subNum subBase Sub st LB b k := fun b => by
          rw [hdone_succ b, hnot_e b, List.map_nil, List.append_nil]
        have hdone_filt : ∀ b, (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k + 1) =
            (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k) := fun b => by
          dsimp only [taggedLBOf]
          rw [pairwise_filter_lt_succ _ _ (attachScanMax_pairwise _ _ _) k]
          have h0 := hnot_e b; dsimp only [subBucketEntries, taggedLBOf] at h0; rw [h0, List.append_nil]
        have hbend_eq : simBEnd I subNum subBase Sub st LB k = simBStart I subNum subBase Sub st LB k := by
          simp [simBEnd, simBStart, hsim_eq]
        cases hres_sub : (Sub b0).result sub' with
        | none =>
          rw [hres_sub] at hstK1_p hstK1_r
          dsimp only at hstK1_p hstK1_r
          refine simInv_inner_noRet I subNum subBase Sub validTargetOp sched LB ihk p b0
            hsim_eq hdone_eq hdone_filt hsub_ne_log hstK1_r
            (fun hq => by change stK1.proc p = none at hq; rw [hstK1_p] at hq; simp [Function.update_self] at hq)
            (fun q hqp => by rw [hstK1_p]; simp [Function.update_of_ne hqp])
            (fun invq sq hq hsq => by
              change stK1.proc p = some invq at hq; rw [hstK1_p] at hq
              simp only [Function.update_self, Option.some.injEq] at hq; rcases hq with rfl; cases hsq)
            (fun invq sq b subq hq hsq => by
              change stK1.proc p = some invq at hq; rw [hstK1_p] at hq
              simp only [Function.update_self, Option.some.injEq] at hq; rcases hq with rfl
              simp only at hsq; obtain ⟨rfl, rfl, _⟩ := CompImplState.inner.inj hsq
              exact sim_proc_inner_mono I subNum subBase Sub st LB
                (fun r hr _ hret => hsub_stay hres_sub r hr hret) (fun _ h => h) (fun _ _ _ _ _ h _ => h)
                rfl (fun recI hrecI tI r htr => ⟨recI, hrecI, rfl, rfl, rfl, htr⟩) (Nat.le_refl _)
                (ihk.proc_inner p inv s b0 sub hpinv hloc))
            (fun q _ r hr _ hret => hsub_stay hres_sub r hr hret)
            hle_bstart
        | some res =>
          obtain ⟨recB, hrecB, hpB, hretB, hsub_recs⟩ := hsub_ret res hres_sub
          have hlog_split : st.log = stK1.log ++ st.log.drop (k + 1) := by
            have : stK1.log = st.log.take (k + 1) := hlogK1
            rw [this]; exact (List.take_append_drop (k + 1) st.log).symm
          have hsched_split : st.log.filterMap (subActionOf b0) =
              stK1.log.filterMap (subActionOf b0) ++ (st.log.drop (k + 1)).filterMap (subActionOf b0) := by
            conv_lhs => rw [hlog_split]
            exact list_filterMap_append _ _ _
          have hrecB1_mem : { recB with retInfo := some (subStK.stepIdx, res) } ∈ subStK1.records := by
            dsimp only [subStK1]; rw [hsubK1_eq, hsub_recs, List.mem_map]
            exact ⟨recB, hrecB, completeRec_eq_of_eq rfl⟩
          have hrec_sync := (execTrace_prefix_records_sync (Sub b0) (validSubOp b0)
            (stK1.log.filterMap (subActionOf b0)) ((st.log.drop (k + 1)).filterMap (subActionOf b0))
            (by rw [← hsched_split]; exact hex.sub_val b0)).2 _ hrecB1_mem
          rcases hrec_sync with ⟨recB_full, hrecB_full, hf_id, _, _, _, hf_ret⟩
          rw [← hsched_split] at hrecB_full
          have hfull_ret := hf_ret subStK.stepIdx res rfl
          have he_tag : ∃ x ∈ taggedLBOf I subNum subBase Sub st LB b0, x.2.opId = recB_full.opId := by
            have hin_lb' := (hLB b0).completed_included recB_full hrecB_full (by simp [hfull_ret])
            rcases List.mem_map.1 hin_lb' with ⟨e, he, hid⟩
            have hm := attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)
            rw [← hm] at he; rcases List.mem_map.1 he with ⟨x, hx, rfl⟩
            exact ⟨x, hx, hid⟩
          rcases he_tag with ⟨x0, hx0, hx0_id⟩
          have hx0_mem_lb : x0.2 ∈ LB b0 := by
            rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)]
            exact List.mem_map_of_mem hx0
          have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
            hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0
          obtain ⟨recB_f2, hrecB_f2, hfind2, hid_f2, _, hresp2, _, _, _⟩ := hbnd.1 x0.2 hx0_mem_lb
          have hsub_tr := traceInv_exec (Sub b0) (validSubOp b0) (hex.sub_val b0)
          have hreq_f : recB_f2 = recB_full :=
            opRecord_eq_of_opId_eq hsub_tr.records_nodup hrecB_f2 hrecB_full (hid_f2.trans hx0_id)
          have hx0_lt_end : x0.1 < subEntryEnd I subNum subBase Sub st b0 x0.2 := by
            apply attachScanMax_lt_end (subEntryStart I subNum subBase Sub st b0)
              (subEntryEnd I subNum subBase Sub st b0) 0 (LB b0)
            · intro j hj
              obtain ⟨_, _, _, _, _, _, h0, h1, _⟩ := hbnd.1 (LB b0)[j] (List.getElem_mem hj)
              exact Nat.lt_trans h0 h1
            · exact hbnd.2.1
            · exact hx0
          have hlen_t0 : (stK.log.filterMap (subTimeOf b0)).length = subStK.stepIdx := by
            rw [subTimes_length_eq]; symm; simpa [subStK, execTrace, initTraceState] using
              execTraceFrom_stepIdx (Sub b0) (initTraceState (Sub b0)) (stK.log.filterMap (subActionOf b0))
          have htimes_full : st.log.filterMap (subTimeOf b0) =
              stK1.log.filterMap (subTimeOf b0) ++ (st.log.drop (k + 1)).filterMap (subTimeOf b0) := by
            conv_lhs => rw [hlog_split]
            exact list_filterMap_append _ _ _
          have htm : (st.log.filterMap (subTimeOf b0))[subStK.stepIdx]? = some k := by
            rw [htimes_full, htimes_eq, List.append_assoc,
              List.getElem?_append_right (by rw [hlen_t0]), hlen_t0, Nat.sub_self]; simp
          have hend_k : subEntryEnd I subNum subBase Sub st b0 x0.2 = k := by
            dsimp only [subEntryEnd]
            change (match findRecByOpId (execTrace (Sub b0) (st.log.filterMap (subActionOf b0))).records
                x0.2.opId with
              | some recB => match recB.retInfo with
                | some (kr, _) => (st.log.filterMap (subTimeOf b0))[kr]?.getD st.stepIdx
                | none => st.stepIdx
              | none => st.stepIdx) = k
            rw [hfind2, hreq_f]; dsimp only; rw [hfull_ret]; dsimp only; rw [htm]; rfl
          have hx0_lt_k : x0.1 < k := hend_k ▸ hx0_lt_end
          have hpin_right := ihk.proc_inner p inv s b0 sub hpinv hloc
          rcases hpin_right with ⟨recBp, hrecBp, hpBp, hretBp, hbrp⟩
          have heqBp : recBp = recB := by
            obtain ⟨invBa, hBa, hidBa⟩ := (trace_record_history (Sub b0) (validSubOp b0)
              (stK.log.filterMap (subActionOf b0)) (hexK.sub_val b0)).1 recB hrecB hretB
            obtain ⟨invBp, hBp, hidBp⟩ := (trace_record_history (Sub b0) (validSubOp b0)
              (stK.log.filterMap (subActionOf b0)) (hexK.sub_val b0)).1 recBp hrecBp hretBp
            rw [hpBp, hp_sub] at hBp; cases hBp
            rw [hpB, hp_sub] at hBa; cases hBa
            exact opRecord_eq_of_opId_eq hsub_trK.records_nodup hrecBp hrecB (hidBp.symm.trans hidBa)
          have hright : ∃ x ∈ (taggedLBOf I subNum subBase Sub st LB b0).filter (fun x => x.1 < k),
              x.2.opId = recB.opId ∧
              match I.result (I.stepObj p s b0 x.2.resp) with
              | none => ∃ invI, (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)).proc p = some invI ∧
                  invI.opId = simBStart I subNum subBase Sub st LB inv.opId ∧
                  invI.op = inv.op ∧ invI.localSt = I.stepObj p s b0 x.2.resp
              | some r => (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)).proc p = none ∧
                  ∃ recI ∈ (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)).records,
                    recI.opId = simBStart I subNum subBase Sub st LB inv.opId ∧
                    recI.op = inv.op ∧ recI.startTime = simBStart I subNum subBase Sub st LB inv.opId ∧
                    ∃ tI, recI.retInfo = some (tI, r) ∧ tI < simBStart I subNum subBase Sub st LB k := by
            rcases hbrp with ⟨hnot, _⟩ | hright
            · rw [heqBp] at hnot
              exact absurd (hx0_id.trans hf_id) (hnot x0 (List.mem_filter.2 ⟨hx0, by simp [hx0_lt_k]⟩))
            · rw [heqBp] at hright; exact hright
          rcases hright with ⟨xp, hxp_mem, hxp_id, hxp_res⟩
          have hxp_resp : xp.2.resp = res := by
            have hmem_lb : xp.2 ∈ LB b0 := by
              rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)]
              exact List.mem_map_of_mem (List.mem_filter.1 hxp_mem).1
            obtain ⟨recBx, hrecBx, _, hidBx, _, hresp_x, _⟩ := hbnd.1 xp.2 hmem_lb
            have := opRecord_eq_of_opId_eq hsub_tr.records_nodup hrecBx hrecB_full
              (hidBx.trans (hxp_id.trans hf_id.symm))
            rw [← this] at hfull_ret; exact hresp_x subStK.stepIdx res hfull_ret
          rw [hxp_resp] at hxp_res
          rw [hres_sub] at hstK1_p hstK1_r
          dsimp only at hstK1_p hstK1_r
          have hstay_ne : ∀ q, q ≠ p → ∀ rB ∈ subStK.records, rB.proc = q → rB.retInfo = none →
              ∃ rB' ∈ subStK1.records, rB'.opId = rB.opId ∧ rB'.proc = rB.proc ∧ rB'.retInfo = none := by
            intro q hqp rB hrB hqpB hretB
            have hneB : rB.opId ≠ recB.opId := fun heq => by
              have := opRecord_eq_of_opId_eq hsub_trK.records_nodup hrB hrecB heq
              rw [this, hpB] at hqpB; exact hqp hqpB.symm
            refine ⟨rB, ?_, rfl, rfl, hretB⟩
            dsimp only [subStK1]; rw [hsubK1_eq, hsub_recs]
            exact List.mem_map.2 ⟨rB, hrB, completeRec_eq_of_ne hneB⟩
          cases hresI : I.result (I.stepObj p s b0 res) with
          | none =>
            rw [hresI] at hstK1_p hstK1_r hxp_res
            dsimp only at hstK1_p hstK1_r
            rcases hxp_res with ⟨invI, hpI, hinvI_id, hinvI_op, hinvI_loc⟩
            refine simInv_inner_noRet I subNum subBase Sub validTargetOp sched LB ihk p b0
              hsim_eq hdone_eq hdone_filt hsub_ne_log hstK1_r
              (fun hq => by change stK1.proc p = none at hq; rw [hstK1_p] at hq; simp [Function.update_self] at hq)
              (fun q hqp => by rw [hstK1_p]; simp [Function.update_of_ne hqp])
              (fun invq sq hq hsq => by
                change stK1.proc p = some invq at hq; rw [hstK1_p] at hq
                simp only [Function.update_self, Option.some.injEq] at hq; rcases hq with rfl
                simp only at hsq
                exact ⟨invI, hpI, hinvI_id, hinvI_op, hinvI_loc.trans (CompImplState.outer.inj hsq)⟩)
              (fun invq sq b subq hq hsq => by
                change stK1.proc p = some invq at hq; rw [hstK1_p] at hq
                simp only [Function.update_self, Option.some.injEq] at hq; rcases hq with rfl; cases hsq)
              hstay_ne hle_bstart
          | some r =>
            rw [hresI] at hstK1_p hstK1_r hxp_res
            dsimp only at hstK1_p hstK1_r
            rcases hxp_res with ⟨hpI_none, recI, hrecI, h1, h2, h3, tI, h4, h5⟩
            obtain ⟨_, recC0, hrecC0, hrecC0_id, hrecC0_p, hrecC0_op, _⟩ :=
              hexK.comp_trace.proc_active p inv hpinv
            have hrec_comp := sim_records_complete_at_k I subNum subBase Sub validTargetOp sched hs LB k
              hexK.comp_trace hstepIdxK rfl ihk.records_fwd ihk.records_bwd
              hrecC0 hrecC0_id hrecC0_p hrecC0_op
              ⟨recI, hrecI, h1, h3, h2,
                by obtain ⟨recC', _, hb1, _, hb3⟩ := ihk.records_bwd recI hrecI
                   have hneC : recC'.opId = recC0.opId := by
                     by_contra hne
                     have := simBStart_ne_of_rec_ne I subNum subBase Sub validTargetOp sched hs LB k
                       recC' ‹_› recC0 hrecC0 hne
                     rw [← hb1, h1, ← hrecC0_id] at this; exact this rfl
                   have heqC := opRecord_eq_of_opId_eq hexK.comp_trace.records_nodup ‹_› hrecC0 hneC
                   rw [hb3, heqC, hrecC0_p],
                tI, h4, h5⟩
              (fun rI hrI _ => ⟨rI, hrI, rfl, rfl, rfl, rfl, fun _ _ hr => hr⟩)
              (fun rI hrI => ⟨rI, hrI, rfl, rfl, rfl⟩)
              (fun t _ => Nat.le_refl _)
            refine ⟨by rw [hsim_eq]; exact ihk.validI,
              fun b => by rw [hsim_eq, hdone_eq b]; exact ihk.base_eq b,
              fun q hq => by
                change stK1.proc q = none at hq; rw [hstK1_p] at hq; rw [hsim_eq]
                by_cases hqp : q = p
                · subst hqp; exact hpI_none
                · simp only [Function.update_of_ne hqp] at hq; exact ihk.proc_none q hq,
              fun q invq sq hq hsq => by
                change stK1.proc q = some invq at hq; rw [hstK1_p] at hq; rw [hsim_eq]
                by_cases hqp : q = p
                · subst hqp; simp [Function.update_self] at hq
                · simp only [Function.update_of_ne hqp] at hq; exact ihk.proc_outer q invq sq hq hsq,
              fun q invq sq b subq hq hsq => by
                change stK1.proc q = some invq at hq; rw [hstK1_p] at hq
                have hqp : q ≠ p := fun heq => by subst heq; simp [Function.update_self] at hq
                simp only [Function.update_of_ne hqp] at hq
                change ProcInnerMatch I subNum subBase Sub st LB _
                  (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).records _ _ q invq sq
                rw [hdone_filt b, hsim_eq]
                by_cases hb : b = b0
                · subst hb
                  exact sim_proc_inner_mono I subNum subBase Sub st LB (hstay_ne q hqp) (fun _ h => h)
                    (fun _ _ _ _ _ h _ => h) rfl (fun recI hrecI tI r htr => ⟨recI, hrecI, rfl, rfl, rfl, htr⟩)
                    hle_bstart (ihk.proc_inner q invq sq b subq hq hsq)
                · rw [hsub_ne_log b hb]
                  exact sim_proc_inner_mono I subNum subBase Sub st LB
                    (fun r hr _ hret => ⟨r, hr, rfl, rfl, hret⟩) (fun _ h => h) (fun _ _ _ _ _ h _ => h) rfl
                    (fun recI hrecI tI r htr => ⟨recI, hrecI, rfl, rfl, rfl, htr⟩) hle_bstart
                    (ihk.proc_inner q invq sq b subq hq hsq),
              fun recC hm => by
                change recC ∈ stK1.records at hm; rw [hstK1_r] at hm; rw [hsim_eq]
                obtain ⟨recI, hmemI, ha1, ha2, ha3, ha4, ha5⟩ := hrec_comp.1 recC hm
                refine ⟨recI, hmemI, ha1, ha2, ha3, ha4, fun t r' htr' => ?_⟩
                obtain ⟨tI', htI', hlt⟩ := ha5 t r' htr'
                by_cases htk : t = k
                · subst htk; dsimp only [st] at hlt hbend_eq; simp only [↓reduceIte] at hlt
                  rw [hbend_eq]; exact ⟨tI', htI', hlt⟩
                · dsimp only [st] at hlt; simp only [htk, ↓reduceIte] at hlt; exact ⟨tI', htI', hlt⟩,
              fun recI hm => by
                rw [hsim_eq] at hm; change ∃ recC ∈ stK1.records, _; rw [hstK1_r]
                exact hrec_comp.2 recI hm⟩

private theorem validSeqHistory_map_opId (S : ObjSpec) (d : S.Dom) (f : ℕ → ℕ)
    (L : List (LinEntry S)) (h : ValidSeqHistory S d L) :
    ValidSeqHistory S d (L.map (fun e => { e with opId := f e.opId })) := by
  induction L generalizing d with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1, ih _ h.2⟩

private theorem list_find?_spec {α : Type*} (p : α → Bool) (l : List α) :
    (l.find? p = none → ∀ x ∈ l, p x = false) ∧
    (∀ r, l.find? p = some r → r ∈ l ∧ p r = true) := by
  induction l with
  | nil => exact ⟨(fun _ _ h => by cases h), (fun _ h => by simp at h)⟩
  | cons a rest ih =>
    constructor
    · intro hnone x hx
      simp only [List.find?_cons] at hnone
      cases hpa : p a with
      | true => rw [hpa] at hnone; cases hnone
      | false =>
        rw [hpa] at hnone
        rcases List.mem_cons.1 hx with rfl | hmem
        · exact hpa
        · exact ih.1 hnone x hmem
    · intro r hsome
      simp only [List.find?_cons] at hsome
      cases hpa : p a with
      | true =>
        rw [hpa] at hsome; rcases Option.some.inj hsome with rfl
        exact ⟨List.mem_cons_self, hpa⟩
      | false =>
        rw [hpa] at hsome
        obtain ⟨hr, hp⟩ := ih.2 r hsome
        exact ⟨List.mem_cons_of_mem a hr, hp⟩

/-- Linearizability composes hierarchically across layered object implementations. -/
theorem composeImpl_linearizable {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    (hlinI : LinearizableImpl I validTargetOp)
    (hlinSub : ∀ b : Fin midNum, LinearizableImpl (Sub b) (validSubOp b)) :
    LinearizableImpl (composeImpl I subNum subBase Sub) validTargetOp := by
  intro sched hs
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  let LB : ∀ b : Fin midNum, List (LinEntry (midObj b)) :=
    fun b => Classical.choose (hlinSub b _ (hex.sub_val b))
  have hLB : ∀ b : Fin midNum, IsLinearization (midObj b)
      (st.log.filterMap (subActionOf b)).length
      (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records (LB b) :=
    fun b => Classical.choose_spec (hlinSub b _ (hex.sub_val b))
  have hsim := composeImpl_simulation I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB sched.length (Nat.le_refl _)
  set simSched := simSchedPrefix I subNum subBase Sub st LB sched.length
  set simSt := execTrace I simSched
  have hvalI : ValidSched I validTargetOp simSched := hsim.validI
  have hfwd := hsim.records_fwd
  have hbwd := hsim.records_bwd
  rw [List.take_length] at hfwd hbwd
  have htrI := traceInv_exec I validTargetOp hvalI
  obtain ⟨LI, hLI⟩ := hlinI simSched hvalI
  let unmapId (idI : ℕ) : ℕ :=
    match st.records.find? (fun r => simBStart I subNum subBase Sub st LB r.opId == idI) with
    | some r => r.opId
    | none => idI
  have hunmap : ∀ recC ∈ st.records,
      unmapId (simBStart I subNum subBase Sub st LB recC.opId) = recC.opId := by
    intro recC hrecC
    dsimp only [unmapId]
    cases hf : st.records.find?
        (fun r => simBStart I subNum subBase Sub st LB r.opId ==
          simBStart I subNum subBase Sub st LB recC.opId) with
    | none =>
      have hff := (list_find?_spec _ st.records).1 hf recC hrecC
      simp at hff
    | some r0 =>
      obtain ⟨hr0, heq⟩ := (list_find?_spec _ st.records).2 r0 hf
      simp only [beq_iff_eq] at heq
      by_contra hne
      have hne_b := simBStart_ne_of_rec_ne I subNum subBase Sub validTargetOp sched hs LB
        sched.length r0 (by rw [List.take_length]; exact hr0)
        recC (by rw [List.take_length]; exact hrecC) hne
      exact hne_b heq
  let L : List (LinEntry Target) := LI.map (fun e => { e with opId := unmapId e.opId })
  refine ⟨L, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have hmap : L.map LinEntry.opId = (LI.map LinEntry.opId).map unmapId := by
      simp [L, List.map_map, Function.comp_def]
    rw [hmap]
    refine (List.nodup_map_iff_inj_on hLI.nodup).2 fun id1 hid1 id2 hid2 heq => ?_
    rcases List.mem_map.1 hid1 with ⟨e1, he1, rfl⟩
    rcases List.mem_map.1 hid2 with ⟨e2, he2, rfl⟩
    obtain ⟨recI1, hrecI1, hidI1, _, _⟩ := hLI.matches_records e1 he1
    obtain ⟨recI2, hrecI2, hidI2, _, _⟩ := hLI.matches_records e2 he2
    obtain ⟨recC1, hrecC1, h1, _, _⟩ := hbwd recI1 hrecI1
    obtain ⟨recC2, hrecC2, h2, _, _⟩ := hbwd recI2 hrecI2
    have hu1 : unmapId e1.opId = recC1.opId := by
      rw [hidI1, h1]; exact hunmap recC1 hrecC1
    have hu2 : unmapId e2.opId = recC2.opId := by
      rw [hidI2, h2]; exact hunmap recC2 hrecC2
    rw [hu1, hu2] at heq
    rw [hidI1, h1, heq, ← h2, ← hidI2]
  · intro e he
    rcases List.mem_map.1 he with ⟨eI, heI, rfl⟩
    obtain ⟨recI, hrecI, hidI, hopI, hrespI⟩ := hLI.matches_records eI heI
    obtain ⟨recC, hrecC, h1, h2, _⟩ := hbwd recI hrecI
    refine ⟨recC, hrecC, by rw [hidI, h1]; exact hunmap recC hrecC, hopI.trans h2, ?_⟩
    intro t r hret
    obtain ⟨recI', hrecI', h1', _, _, _, h5'⟩ := hfwd recC hrecC
    have heqI : recI' = recI := opRecord_eq_of_opId_eq htrI.records_nodup hrecI' hrecI (h1'.trans h1.symm)
    obtain ⟨tI, htI, _⟩ := h5' t r hret
    rw [heqI] at htI
    exact hrespI tI r htI
  · intro recC hrecC hsome
    rw [Option.isSome_iff_exists] at hsome
    rcases hsome with ⟨⟨t, r⟩, hret⟩
    obtain ⟨recI, hrecI, h1, _, _, _, h5⟩ := hfwd recC hrecC
    obtain ⟨tI, htI, _⟩ := h5 t r hret
    have hin := hLI.completed_included recI hrecI (by simp [htI])
    rcases List.mem_map.1 hin with ⟨eI, heI, heId⟩
    refine List.mem_map.2 ⟨{ eI with opId := unmapId eI.opId }, List.mem_map.2 ⟨eI, heI, rfl⟩, ?_⟩
    dsimp only; rw [heId, h1]; exact hunmap recC hrecC
  · intro i j hi hj hij recC1 hrecC1 recC2 hrecC2 hidC1 hidC2
    have hiI : i < LI.length := by simp [L] at hi; exact hi
    have hjI : j < LI.length := by simp [L] at hj; exact hj
    obtain ⟨recI1, hrecI1, hidI1, _, _⟩ := hLI.matches_records LI[i] (List.getElem_mem hiI)
    obtain ⟨recI2, hrecI2, hidI2, _, _⟩ := hLI.matches_records LI[j] (List.getElem_mem hjI)
    obtain ⟨recC1', hrecC1', h1', _, _⟩ := hbwd recI1 hrecI1
    obtain ⟨recC2', hrecC2', h2', _, _⟩ := hbwd recI2 hrecI2
    have heqC1 : recC1 = recC1' := opRecord_eq_of_opId_eq hex.comp_trace.records_nodup hrecC1 hrecC1'
      (by rw [hidC1]; simp only [L, List.getElem_map]; rw [hidI1, h1']; exact hunmap recC1' hrecC1')
    have heqC2 : recC2 = recC2' := opRecord_eq_of_opId_eq hex.comp_trace.records_nodup hrecC2 hrecC2'
      (by rw [hidC2]; simp only [L, List.getElem_map]; rw [hidI2, h2']; exact hunmap recC2' hrecC2')
    subst heqC1; subst heqC2
    have hrt := hLI.real_time_order i j hiI hjI hij recI1 hrecI1 recI2 hrecI2 hidI1.symm hidI2.symm
    cases hret2 : recC2.retInfo with
    | none =>
      simp only [OpRecord.endTime, hret2]
      have hst_len : (execTrace (composeImpl I subNum subBase Sub) sched).stepIdx = sched.length := by
        simpa [execTrace, initTraceState] using
          execTraceFrom_stepIdx (composeImpl I subNum subBase Sub) (initTraceState _) sched
      have hlt1 := (hex.comp_trace.records_bounds recC1 hrecC1).2.1
      omega
    | some val2 =>
      rcases val2 with ⟨t2, r2⟩
      simp only [OpRecord.endTime, hret2]
      obtain ⟨recI1', hrecI1', ha1, hb1, _, _, _⟩ := hfwd recC1 hrecC1
      have heqI1 : recI1' = recI1 := opRecord_eq_of_opId_eq htrI.records_nodup hrecI1' hrecI1 (ha1.trans h1'.symm)
      obtain ⟨recI2', hrecI2', ha2, _, _, _, he2⟩ := hfwd recC2 hrecC2
      have heqI2 : recI2' = recI2 := opRecord_eq_of_opId_eq htrI.records_nodup hrecI2' hrecI2 (ha2.trans h2'.symm)
      obtain ⟨tI2, htI2, hlt2⟩ := he2 t2 r2 hret2
      rw [heqI1] at hb1
      rw [heqI2] at htI2
      simp only [OpRecord.endTime, htI2] at hrt
      by_contra hnot
      have hlt_rev : t2 < recC1.startTime := Nat.lt_of_not_le hnot
      have hle_b := simBEnd_le_simBStart_of_lt I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB hlt_rev
      rw [hb1] at hrt
      omega
  · exact validSeqHistory_map_opId Target Target.init unmapId LI hLI.seq_valid

end CompositionalLinearizability

end PNP.Qadri16CompositionalCore
