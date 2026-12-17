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
import PNP.Qadri16CompositionalCore

/-!
# Wait-Free Composition and Consensus Reduction (Qadri 2016 Core)

Bounded wait-freedom preservation across layered `ObjImpl` compositions and consensus-impossibility
lifting from `DetAlgo` wait-free consensus algorithms to composed implementations:
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70,
  Art. 27 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version in *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

1. **Bounded Wait-Freedom Preservation (`Section 1`):**
   - `composeImpl_boundedWaitFree` and `composeImpl_boundedWaitFreeLinImpl`.
2. **Wait-Free Consensus Reduction (`Section 2`):**
   - `isComposeOuterStep`, `composeOuterStepCount`, `composeImpl_sim_prefix_witness`,
     `composeDetAlgoWithImpl_solvesWaitFreeConsensus`, and `not_waitFreeConsensus_via_impl`.
-/

set_option autoImplicit false

namespace PNP.Qadri16ConsensusReductionCore

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16TraceExtractionCore
open PNP.Qadri16CompositionalCore

/-! ## Section 1: Bounded Wait-Freedom Composition -/

section BoundedWaitFreeComposition

private theorem list_nodup_filterMap_of_inj {α β γ : Type*} (f : α → Option β) (idOf : α → γ)
    (l : List α) (hnd : (l.map idOf).Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, ∀ z, f x = some z → f y = some z → idOf x = idOf y) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2 fun x hx y hy z hfx hfy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) z hfx hfy
    cases hfa : f a with
    | none => simp [hfa, ih']
    | some z =>
      simp only [List.filterMap_cons, hfa, List.nodup_cons]; refine ⟨fun hz => ?_, ih'⟩
      rcases List.mem_filterMap.1 hz with ⟨y, hy, hfy⟩
      exact hnd.1 ((hinj a List.mem_cons_self y (List.mem_cons_of_mem a hy) z hfa hfy) ▸ List.mem_map_of_mem hy)

private theorem execTraceFrom_step_nodup_proc_steps {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target) (sc : List (ImplAction n Target))
    (st0 : ImplTraceState I) (p : Fin n) (hsteps : ∀ a ∈ sc, ∃ q, a = .step q) (hnd : sc.Nodup) :
    (ImplAction.step p ∉ sc →
      (execTraceFrom I st0 sc).proc p = st0.proc p ∧
      (execTraceFrom I st0 sc).activeSteps p = st0.activeSteps p) ∧
    (ImplAction.step p ∈ sc → ∀ inv', (execTraceFrom I st0 sc).proc p = some inv' →
      (st0.proc p).isSome = true ∧ (execTraceFrom I st0 sc).activeSteps p = st0.activeSteps p + 1) := by
  induction sc generalizing st0 with
  | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  | cons a rest ih =>
    obtain ⟨q, rfl⟩ := hsteps a List.mem_cons_self; simp only [List.nodup_cons] at hnd
    have hsteps_r : ∀ a ∈ rest, ∃ r, a = .step r := fun b hb => hsteps b (List.mem_cons_of_mem _ hb)
    have ihr := ih (stepTrace I st0 (.step q)) hsteps_r hnd.2
    have hne_step : ∀ (hqp : p ≠ q),
        (stepTrace I st0 (.step q)).proc p = st0.proc p ∧
        (stepTrace I st0 (.step q)).activeSteps p = st0.activeSteps p := fun hqp => by
      dsimp only [stepTrace]
      cases hq : st0.proc q with
      | none => exact ⟨rfl, rfl⟩
      | some invq =>
        dsimp only; cases I.nextAct q invq.localSt with
        | none => dsimp only; cases I.result (I.stepLocal q invq.localSt) <;> simp [Function.update_of_ne hqp]
        | some act =>
          dsimp only
          cases I.result (I.stepObj q invq.localSt act.1 ((baseObj act.1).spec (st0.baseVal act.1) act.2).2) <;>
            simp [Function.update_of_ne hqp]
    constructor
    · intro hnotin
      have hqp : p ≠ q := fun heq => hnotin (heq ▸ List.mem_cons_self)
      obtain ⟨h1, h2⟩ := ihr.1 fun hr => hnotin (List.mem_cons_of_mem _ hr); obtain ⟨h3, h4⟩ := hne_step hqp
      exact ⟨h1.trans h3, h2.trans h4⟩
    · intro hin inv' hsome
      by_cases hqp : q = p
      · subst hqp; obtain ⟨h1, h2⟩ := ihr.1 hnd.1
        dsimp only [execTraceFrom] at hsome ⊢; rw [h1] at hsome; rw [h2]
        dsimp only [stepTrace] at hsome ⊢; revert hsome
        cases hp0 : st0.proc q with
        | none => intro hsome; dsimp only at hsome; rw [hp0] at hsome; cases hsome
        | some inv0 =>
          dsimp only; cases I.nextAct q inv0.localSt with
          | none =>
            dsimp only; cases I.result (I.stepLocal q inv0.localSt) with
            | some _ => intro hsome; simp [Function.update_self] at hsome
            | none => intro _; dsimp only; simp [Function.update_self]
          | some act =>
            dsimp only; cases I.result
              (I.stepObj q inv0.localSt act.1 ((baseObj act.1).spec (st0.baseVal act.1) act.2).2) with
            | some _ => intro hsome; simp [Function.update_self] at hsome
            | none => intro _; dsimp only; simp [Function.update_self]
      · have hin_r : ImplAction.step p ∈ rest := by
          rcases List.mem_cons.1 hin with heq | hr; cases heq; exact absurd rfl hqp; exact hr
        obtain ⟨h1, h2⟩ := ihr.2 hin_r inv' hsome; obtain ⟨h3, h4⟩ := hne_step (Ne.symm hqp)
        rw [h3] at h1; rw [h4] at h2; exact ⟨h1, h2⟩

private theorem subBucketActions_step_nodup {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop) (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → I.State → Prop) (hinv_start : ∀ p op, validTargetOp p op → ProcInv p (I.startOp p op))
    (hinv_loc : ∀ p s, ProcInv p s → I.nextAct p s = none → ProcInv p (I.stepLocal p s))
    (hinv_obj : ∀ p s b r, ProcInv p s → ProcInv p (I.stepObj p s b r))
    (hinv_valid : ∀ p s b mop, ProcInv p s → I.nextAct p s = some ⟨b, mop⟩ → validSubOp b p mop)
    (sched : List (ImplAction n Target)) (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    (hLB : ∀ b : Fin midNum, IsLinearization (midObj b)
      ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subActionOf b)).length
      (execTrace (Sub b) ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap
        (subActionOf b))).records (LB b))
    (b0 : Fin midNum) {k : ℕ} (hk : k + 1 ≤ sched.length) :
    let sc := subBucketActions I subNum subBase Sub (execTrace (composeImpl I subNum subBase Sub) sched) LB b0 k
    (∀ a ∈ sc, ∃ r, a = .step r) ∧ sc.Nodup := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  set subSt := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
  set entries := subBucketEntries I subNum subBase Sub st LB b0 k
  set f := fun (x : ℕ × LinEntry (midObj b0)) =>
    (findRecByOpId subSt.records x.2.opId).map (fun r => ImplAction.step r.proc)
  have hexK1 := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take (k + 1))
    (validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1))
  have htr_sub := trace_record_history (Sub b0) (validSubOp b0) (stK1.log.filterMap (subActionOf b0)) (hexK1.sub_val b0)
  have hnd_e : (entries.map (fun x => x.2.opId)).Nodup := by
    have h1 : (taggedLBOf I subNum subBase Sub st LB b0).map (fun x => x.2.opId) = (LB b0).map LinEntry.opId := by
      have hm := congrArg (List.map LinEntry.opId)
        (attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0))
      rw [List.map_map] at hm; exact hm
    exact (h1 ▸ (hLB b0).nodup).sublist (List.Sublist.map _ List.filter_sublist)
  refine ⟨fun a ha => ?_, ?_⟩
  · change a ∈ entries.filterMap f at ha; rcases List.mem_filterMap.1 ha with ⟨x, _, hfx⟩; dsimp only [f] at hfx
    cases hfd : findRecByOpId subSt.records x.2.opId with
    | none => rw [hfd] at hfx; cases hfx
    | some recF => rw [hfd] at hfx; cases hfx; exact ⟨recF.proc, rfl⟩
  · change (entries.filterMap f).Nodup
    refine list_nodup_filterMap_of_inj f (fun x => x.2.opId) entries hnd_e fun x hx y hy z hfx hfy => ?_
    obtain ⟨recFx, _, recBx, hrecBx, hfindx, hidx, hpx, _, hretx⟩ :=
      subRec_active_at_k1 I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0 k hk x hx
    obtain ⟨recFy, _, recBy, hrecBy, hfindy, hidy, hpy, _, hrety⟩ :=
      subRec_active_at_k1 I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0 k hk y hy
    dsimp only [f] at hfx hfy; rw [hfindx] at hfx; rw [hfindy] at hfy
    have hpr : recFx.proc = recFy.proc := ImplAction.step.inj ((Option.some.inj hfx).trans (Option.some.inj hfy).symm)
    obtain ⟨_, hpx', hidx'⟩ := htr_sub.1 recBx hrecBx hretx; obtain ⟨_, hpy', hidy'⟩ := htr_sub.1 recBy hrecBy hrety
    rw [hpx.trans (hpr.trans hpy.symm), hpy'] at hpx'; cases Option.some.inj hpx'
    exact hidx.symm.trans (hidx'.symm.trans (hidy'.trans hidy))

private theorem stepTrace_activeSteps_char {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (st : ImplTraceState I) (p : Fin n) (a : ImplAction n Target) :
    (∀ q op, a = .invoke q op → st.proc q = none →
      (q = p → (stepTrace I st a).activeSteps p = 0) ∧ (q ≠ p → (stepTrace I st a).activeSteps p = st.activeSteps p)) ∧
    (∀ q, a = .step q → q ≠ p → (stepTrace I st a).activeSteps p = st.activeSteps p) ∧
    (a = .step p → ∀ inv, st.proc p = some inv → ((stepTrace I st a).proc p).isSome = true →
      (stepTrace I st a).activeSteps p = st.activeSteps p + 1) := by
  refine ⟨fun q op ha hnone => ?_, fun q ha hqp => ?_, fun ha inv hsome hstill => ?_⟩
  · subst ha; simp only [stepTrace, hnone]
    exact ⟨fun heq => by subst heq; simp [Function.update_self], fun hne => by simp [Function.update_of_ne hne.symm]⟩
  · subst ha; dsimp only [stepTrace]; cases hq : st.proc q with
    | none => rfl
    | some inv =>
      dsimp only; cases I.nextAct q inv.localSt with
      | none => dsimp only; cases I.result (I.stepLocal q inv.localSt) <;> simp [Function.update_of_ne hqp.symm]
      | some act =>
        dsimp only; cases I.result (I.stepObj q inv.localSt act.1 ((baseObj act.1).spec (st.baseVal act.1) act.2).2) <;>
          simp [Function.update_of_ne hqp.symm]
  · subst ha; simp only [stepTrace, hsome] at hstill ⊢; cases hna : I.nextAct p inv.localSt with
    | none => simp only [hna] at hstill ⊢; cases hres : I.result (I.stepLocal p inv.localSt) with
      | none => simp [Function.update_self]
      | some _ => simp [hres, Function.update_self] at hstill
    | some act =>
      simp only [hna] at hstill ⊢
      cases hres : I.result (I.stepObj p inv.localSt act.1 ((baseObj act.1).spec (st.baseVal act.1) act.2).2) with
      | none => simp [Function.update_self]
      | some _ => simp [hres, Function.update_self] at hstill

private theorem foldl_max_bounds {α : Type*} (g : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun a x => max a (g x)) init ∧ ∀ x ∈ l, g x ≤ l.foldl (fun a x => max a (g x)) init := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons y ys ih =>
    rcases ih (max init (g y)) with ⟨h1, h2⟩
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hmem; exact Nat.le_trans (Nat.le_max_right _ _) h1; exact h2 x hmem

private theorem subStep_noRet_records_eq {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (S : ObjImpl n numBase baseObj Target) (subStK : ImplTraceState S) (p : Fin n) (invB : ActiveInv S)
    (hpB : subStK.proc p = some invB) (hstill : ((stepTrace S subStK (.step p)).proc p).isSome = true) :
    (stepTrace S subStK (.step p)).records = subStK.records := by
  dsimp only [stepTrace] at hstill ⊢; rw [hpB] at hstill ⊢; dsimp only at hstill ⊢
  cases hna : S.nextAct p invB.localSt with
  | none =>
    simp only [hna] at hstill ⊢
    cases hres : S.result (S.stepLocal p invB.localSt) with
    | none => rfl
    | some _ => simp [hres, Function.update_self] at hstill
  | some act =>
    simp only [hna] at hstill ⊢
    cases hres : S.result (S.stepObj p invB.localSt act.1 ((baseObj act.1).spec (subStK.baseVal act.1) act.2).2) with
    | none => rfl
    | some _ => simp [hres, Function.update_self] at hstill

section StepBoundDefs

variable {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
  (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
  (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
  (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))

private def StepBoundItem (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (B_I B_max k : ℕ)
    (stK : ImplTraceState (composeImpl I subNum subBase Sub)) (simStK : ImplTraceState I)
    (q : Fin n) (inv : ActiveInv (composeImpl I subNum subBase Sub)) : Prop :=
  match inv.localSt with
  | .outer _ => stK.activeSteps q ≤ simStK.activeSteps q * (B_max + 1)
  | .inner _ b _ =>
    let subStK := execTrace (Sub b) (stK.log.filterMap (subActionOf b))
    let subDone := (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k)
    ∀ recB ∈ subStK.records, recB.proc = q → recB.retInfo = none →
      ((∀ x ∈ subDone, x.2.opId ≠ recB.opId) →
        stK.activeSteps q ≤ simStK.activeSteps q * (B_max + 1) + subStK.activeSteps q + 1) ∧
      ((∃ x ∈ subDone, x.2.opId = recB.opId) →
        stK.activeSteps q + (B_max - subStK.activeSteps q) ≤
          (match simStK.proc q with | some _ => simStK.activeSteps q | none => B_I) * (B_max + 1))

private theorem stepBoundItem_unchanged_outer (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    {B_I B_max k : ℕ} {stK stK1 : ImplTraceState (composeImpl I subNum subBase Sub)}
    {simStK simStK1 : ImplTraceState I} {q : Fin n} {inv : ActiveInv (composeImpl I subNum subBase Sub)}
    {s : I.State} (hloc : inv.localSt = .outer s)
    (hitem : StepBoundItem I subNum subBase Sub st LB B_I B_max k stK simStK q inv)
    (hst_as : stK1.activeSteps q = stK.activeSteps q) (hsim_as : simStK1.activeSteps q = simStK.activeSteps q) :
    StepBoundItem I subNum subBase Sub st LB B_I B_max (k + 1) stK1 simStK1 q inv := by
  rcases inv with ⟨opId, op, loc⟩; cases hloc; simpa [StepBoundItem, hst_as, hsim_as] using hitem

private theorem stepBoundItem_unchanged_inner (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b)))
    {B_I B_max k : ℕ} {stK stK1 : ImplTraceState (composeImpl I subNum subBase Sub)}
    {simStK simStK1 : ImplTraceState I} {q : Fin n} {inv : ActiveInv (composeImpl I subNum subBase Sub)}
    {s : I.State} {b : Fin midNum} {sub : (Sub b).State} (hloc : inv.localSt = .inner s b sub)
    (hitem : StepBoundItem I subNum subBase Sub st LB B_I B_max k stK simStK q inv)
    (hst_as : stK1.activeSteps q = stK.activeSteps q) (hsim_as : simStK1.activeSteps q = simStK.activeSteps q)
    (hsim_pq : simStK1.proc q = simStK.proc q)
    (hdone_eq : (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k + 1) =
      (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k))
    (hsub_as : (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).activeSteps q =
      (execTrace (Sub b) (stK.log.filterMap (subActionOf b))).activeSteps q)
    (hsub_recs : ∀ recB ∈ (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).records,
      recB.proc = q → recB.retInfo = none →
      ∃ recB0 ∈ (execTrace (Sub b) (stK.log.filterMap (subActionOf b))).records,
        recB0.opId = recB.opId ∧ recB0.proc = q ∧ recB0.retInfo = none) :
    StepBoundItem I subNum subBase Sub st LB B_I B_max (k + 1) stK1 simStK1 q inv := by
  rcases inv with ⟨opId, op, loc⟩; cases hloc; dsimp only [StepBoundItem] at hitem ⊢
  intro recB hrecB hrecB_p hrecB_ret; obtain ⟨recB0, hrecB0, hid0, hp0, hret0⟩ := hsub_recs recB hrecB hrecB_p hrecB_ret
  rw [hdone_eq, hsub_as, hst_as, hsim_as, hsim_pq, ← hid0]; exact hitem recB0 hrecB0 hp0 hret0

private theorem compose_step_outer_some
    (st : ImplTraceState (composeImpl I subNum subBase Sub)) (p : Fin n)
    (inv : ActiveInv (composeImpl I subNum subBase Sub)) (s : I.State)
    (b0 : Fin midNum) (mop : (midObj b0).Op)
    (hp : st.proc p = some inv) (hloc : inv.localSt = .outer s) (hna : I.nextAct p s = some ⟨b0, mop⟩) :
    (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).proc =
      Function.update st.proc p (some ⟨inv.opId, inv.op, .inner s b0 ((Sub b0).startOp p mop)⟩) ∧
    (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log = st.log ++
      [StepLog.localStep (I := composeImpl I subNum subBase Sub) st.stepIdx inv.opId p
        (.outer s) (.inner s b0 ((Sub b0).startOp p mop)) none] := by
  rcases inv with ⟨opId, op, loc⟩; cases hloc
  have hnaC : (composeImpl I subNum subBase Sub).nextAct p (.outer s) = none := by simp [composeImpl]
  rw [stepTrace_step_none_act (composeImpl I subNum subBase Sub) st p ⟨opId, op, .outer s⟩ hp hnaC]
  simp [composeImpl, hna]

private theorem compose_step_outer_none
    (st : ImplTraceState (composeImpl I subNum subBase Sub)) (p : Fin n)
    (inv : ActiveInv (composeImpl I subNum subBase Sub)) (s : I.State)
    (hp : st.proc p = some inv) (hloc : inv.localSt = .outer s) (hna : I.nextAct p s = none) :
    let s' := I.stepLocal p s; let ret := I.result s'
    (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).proc =
      (match ret with
       | none => Function.update st.proc p (some ⟨inv.opId, inv.op, .outer s'⟩)
       | some _ => Function.update st.proc p none) ∧
    (stepTrace (composeImpl I subNum subBase Sub) st (.step p)).log = st.log ++
      [StepLog.localStep (I := composeImpl I subNum subBase Sub) st.stepIdx inv.opId p
        (.outer s) (.outer s') ret] := by
  rcases inv with ⟨opId, op, loc⟩; cases hloc
  have hnaC : (composeImpl I subNum subBase Sub).nextAct p (.outer s) = none := by simp [composeImpl]
  rw [stepTrace_step_none_act (composeImpl I subNum subBase Sub) st p ⟨opId, op, .outer s⟩ hp hnaC]
  cases hres : I.result (I.stepLocal p s) <;> simp [composeImpl, hna, hres]

end StepBoundDefs

section StepBoundHelpers

variable {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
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

private theorem taggedLB_filter_lt_succ_empty (b : Fin midNum) {k : ℕ}
    (h0 : subBucketEntries I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB b k = []) :
    (taggedLBOf I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB b).filter (fun x => x.1 < k + 1) =
      (taggedLBOf I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB b).filter (fun x => x.1 < k) := by
  dsimp only [taggedLBOf]; rw [pairwise_filter_lt_succ _ _ (attachScanMax_pairwise _ _ _) k]
  dsimp only [subBucketEntries, taggedLBOf] at h0; rw [h0, List.append_nil]

section SubTimeHelper

include validTargetOp sched hs

private theorem subTime_full_getElem?_eq (b0 : Fin midNum) (k : ℕ)
    (htimes_eq :
      (execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))).log.filterMap (subTimeOf b0) =
        (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).log.filterMap (subTimeOf b0) ++ [k]) :
    ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subTimeOf b0))[
      (execTrace (Sub b0) ((execTrace (composeImpl I subNum subBase Sub)
        (sched.take k)).log.filterMap (subActionOf b0))).stepIdx]? = some k := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  set subStK := execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))
  have hlogK1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  have hlog_split : st.log = stK1.log ++ st.log.drop (k + 1) := by
    have h1 : stK1.log = st.log.take (k + 1) := hlogK1; rw [h1]; exact (List.take_append_drop (k + 1) st.log).symm
  have htimes_full : st.log.filterMap (subTimeOf b0) =
      stK1.log.filterMap (subTimeOf b0) ++ (st.log.drop (k + 1)).filterMap (subTimeOf b0) := by
    conv_lhs => rw [hlog_split]
    exact list_filterMap_append _ _ _
  have hlen_t0 : (stK.log.filterMap (subTimeOf b0)).length = subStK.stepIdx := by
    rw [subTimes_length_eq]; symm
    simpa [subStK, execTrace, initTraceState] using
      execTraceFrom_stepIdx (Sub b0) (initTraceState (Sub b0)) (stK.log.filterMap (subActionOf b0))
  rw [htimes_full, htimes_eq, List.append_assoc,
    List.getElem?_append_right (by rw [hlen_t0]), hlen_t0, Nat.sub_self]; simp

end SubTimeHelper

section PrefixLogHelper

include validTargetOp validSubOp ProcInv hinv_start hinv_loc hinv_obj hinv_valid sched hs

private theorem prefix_log_sync {k : ℕ} (hk : k < sched.length) :
    ∃ hlt : k < (execTrace (composeImpl I subNum subBase Sub) sched).log.length,
      (execTrace (composeImpl I subNum subBase Sub) sched).log.length = sched.length ∧
      sched.take (k + 1) = sched.take k ++ [sched[k]] ∧
      (execTrace (composeImpl I subNum subBase Sub) sched).log.take (k + 1) =
        (execTrace (composeImpl I subNum subBase Sub) sched).log.take k ++
          [(execTrace (composeImpl I subNum subBase Sub) sched).log[k]'hlt] ∧
      execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1)) =
        stepTrace (composeImpl I subNum subBase Sub)
          (execTrace (composeImpl I subNum subBase Sub) (sched.take k)) sched[k] ∧
      (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).stepIdx = k := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  have hsK := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  have hexK := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take k) hsK
  have hlogK := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hlen : st.log.length = sched.length := by
    rw [← hex.comp_trace.stepIdx_eq_log_len]
    simpa [st, execTrace, initTraceState] using
      execTraceFrom_stepIdx (composeImpl I subNum subBase Sub) (initTraceState _) sched
  have hk_log : k < st.log.length := hlen ▸ hk
  have ht : sched.take (k + 1) = sched.take k ++ [sched[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  refine ⟨hk_log, hlen, ht, by rw [List.take_add_one, List.getElem?_eq_getElem hk_log]; rfl, ?_, ?_⟩
  · dsimp only [stK1, stK, execTrace]; rw [ht, execTraceFrom_append]; rfl
  · rw [hexK.comp_trace.stepIdx_eq_log_len, hlogK, List.length_take, Nat.min_eq_left hk_log.le]

end PrefixLogHelper

include validTargetOp validSubOp ProcInv hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB

private theorem inner_ret_matches_subDone {k : ℕ} (hk : k < sched.length) {p : Fin n}
    {inv : ActiveInv (composeImpl I subNum subBase Sub)} {s : I.State} {b0 : Fin midNum} {sub : (Sub b0).State}
    (ha : sched[k] = .step p)
    (hpinv : (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc p = some inv)
    (hloc : inv.localSt = .inner s b0 sub) {res : (midObj b0).Resp}
    (hsub_ret : ∃ recB ∈ (execTrace (Sub b0) ((execTrace (composeImpl I subNum subBase Sub)
        (sched.take k)).log.filterMap (subActionOf b0))).records,
      recB.proc = p ∧ recB.retInfo = none ∧
      (execTrace (Sub b0) ((execTrace (composeImpl I subNum subBase Sub)
        (sched.take (k + 1))).log.filterMap (subActionOf b0))).records =
        (execTrace (Sub b0) ((execTrace (composeImpl I subNum subBase Sub)
          (sched.take k)).log.filterMap (subActionOf b0))).records.map
          (completeRec recB.opId
            (execTrace (Sub b0) ((execTrace (composeImpl I subNum subBase Sub)
              (sched.take k)).log.filterMap (subActionOf b0))).stepIdx res)) :
    ∀ recBp ∈ (execTrace (Sub b0) ((execTrace (composeImpl I subNum subBase Sub)
        (sched.take k)).log.filterMap (subActionOf b0))).records,
      recBp.proc = p → recBp.retInfo = none →
      ∃ x ∈ (taggedLBOf I subNum subBase Sub
          (execTrace (composeImpl I subNum subBase Sub) sched) LB b0).filter (fun x => x.1 < k),
        x.2.opId = recBp.opId := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  set subStK := execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))
  set subStK1 := execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))
  obtain ⟨_, _, _, _, _, _, _, _, _, htimes_eq, _, _, _, _⟩ := compose_inner_subStep_char I subNum subBase Sub
    validTargetOp validSubOp ProcInv hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB hk ha hpinv hloc
  have hsK := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  have hexK := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take k) hsK
  have hlogK1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  obtain ⟨recB, hrecB, hpB, hretB, hsub_recs⟩ := hsub_ret
  have hsched_split : st.log.filterMap (subActionOf b0) =
      stK1.log.filterMap (subActionOf b0) ++ (st.log.drop (k + 1)).filterMap (subActionOf b0) := by
    have h1 : stK1.log = st.log.take (k + 1) := hlogK1
    conv_lhs => rw [← List.take_append_drop (k + 1) st.log, ← h1]
    exact list_filterMap_append _ _ _
  have hrecB1_mem : { recB with retInfo := some (subStK.stepIdx, res) } ∈ subStK1.records := by
    dsimp only [subStK1]; rw [hsub_recs, List.mem_map]; exact ⟨recB, hrecB, completeRec_eq_of_eq rfl⟩
  rcases (execTrace_prefix_records_sync (Sub b0) (validSubOp b0) (stK1.log.filterMap (subActionOf b0))
      ((st.log.drop (k + 1)).filterMap (subActionOf b0))
      (by rw [← hsched_split]; exact hex.sub_val b0)).2 _ hrecB1_mem with
    ⟨recB_full, hrecB_full, hf_id, _, _, _, hf_ret⟩
  rw [← hsched_split] at hrecB_full; have hfull_ret := hf_ret subStK.stepIdx res rfl
  have he_tag : ∃ x ∈ taggedLBOf I subNum subBase Sub st LB b0, x.2.opId = recB_full.opId := by
    have hin := (hLB b0).completed_included recB_full hrecB_full (by simp [hfull_ret])
    rcases List.mem_map.1 hin with ⟨e, he, hid⟩
    rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)] at he
    rcases List.mem_map.1 he with ⟨x, hx, rfl⟩; exact ⟨x, hx, hid⟩
  rcases he_tag with ⟨x0, hx0, hx0_id⟩
  have hx0_mem_lb : x0.2 ∈ LB b0 := by
    rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)]
    exact List.mem_map_of_mem hx0
  have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0
  obtain ⟨recB_f2, hrecB_f2, hfind2, hid_f2, _, _, _, _, _⟩ := hbnd.1 x0.2 hx0_mem_lb
  have hreq_f : recB_f2 = recB_full := opRecord_eq_of_opId_eq
    (traceInv_exec (Sub b0) (validSubOp b0) (hex.sub_val b0)).records_nodup hrecB_f2 hrecB_full (hid_f2.trans hx0_id)
  have hx0_lt_end : x0.1 < subEntryEnd I subNum subBase Sub st b0 x0.2 := by
    apply attachScanMax_lt_end (subEntryStart I subNum subBase Sub st b0)
      (subEntryEnd I subNum subBase Sub st b0) 0 (LB b0)
    · intro j hj
      obtain ⟨_, _, _, _, _, _, h0, h1, _⟩ := hbnd.1 (LB b0)[j] (List.getElem_mem hj); dsimp only [st]; omega
    · exact hbnd.2.1
    · exact hx0
  have htm := subTime_full_getElem?_eq I subNum subBase Sub validTargetOp sched hs b0 k htimes_eq
  have hend_k : subEntryEnd I subNum subBase Sub st b0 x0.2 = k := by
    dsimp only [subEntryEnd]
    change (match findRecByOpId (execTrace (Sub b0) (st.log.filterMap (subActionOf b0))).records x0.2.opId with
      | some recB => match recB.retInfo with
        | some (kr, _) => (st.log.filterMap (subTimeOf b0))[kr]?.getD st.stepIdx
        | none => st.stepIdx
      | none => st.stepIdx) = k
    rw [hfind2, hreq_f]; dsimp only; rw [hfull_ret]; dsimp only; rw [htm]; rfl
  have hx0_lt_k : x0.1 < k := hend_k ▸ hx0_lt_end
  intro recBp hrecBp hpBp hretBp
  obtain ⟨_, _, invB, hp_sub, _, _⟩ := hexK.proc_inner p inv s b0 sub hpinv hloc
  obtain ⟨invBa, hBa, hidBa⟩ := (trace_record_history (Sub b0) (validSubOp b0)
    (stK.log.filterMap (subActionOf b0)) (hexK.sub_val b0)).1 recB hrecB hretB
  obtain ⟨invBp, hBp, hidBp⟩ := (trace_record_history (Sub b0) (validSubOp b0)
    (stK.log.filterMap (subActionOf b0)) (hexK.sub_val b0)).1 recBp hrecBp hretBp
  rw [hpBp, hp_sub] at hBp; cases hBp; rw [hpB, hp_sub] at hBa; cases hBa
  have heq : recBp = recB := opRecord_eq_of_opId_eq
    (traceInv_exec (Sub b0) (validSubOp b0) (hexK.sub_val b0)).records_nodup hrecBp hrecB (hidBp.symm.trans hidBa)
  rw [heq]; exact ⟨x0, List.mem_filter.2 ⟨hx0, by simp [hx0_lt_k]⟩, hx0_id.trans hf_id⟩

private theorem subBucketActions_mem_iff_proc (b0 : Fin midNum) {k : ℕ} (hk : k + 1 ≤ sched.length) (p : Fin n) :
    ImplAction.step p ∈ subBucketActions I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB b0 k ↔
      ∃ x ∈ subBucketEntries I subNum subBase Sub (execTrace (composeImpl I subNum subBase Sub) sched) LB b0 k,
        ∃ recB ∈ (execTrace (Sub b0) ((execTrace (composeImpl I subNum subBase Sub)
            (sched.take (k + 1))).log.filterMap (subActionOf b0))).records,
          recB.opId = x.2.opId ∧ recB.proc = p ∧ recB.retInfo = none := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  set subSt := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
  have hsK1 := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  have hexK1 := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take (k + 1)) hsK1
  have htr_sub := traceInv_exec (Sub b0) (validSubOp b0) (hexK1.sub_val b0)
  constructor
  · intro hmem
    change ImplAction.step p ∈ (subBucketEntries I subNum subBase Sub st LB b0 k).filterMap (fun x =>
      (findRecByOpId subSt.records x.2.opId).map (fun r => ImplAction.step r.proc)) at hmem
    rcases List.mem_filterMap.1 hmem with ⟨x, hx, hfx⟩
    obtain ⟨_, _, recBx, hrecBx, hfindx, hidx, hpx, _, hretx⟩ :=
      subRec_active_at_k1 I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0 k hk x hx
    rw [hfindx] at hfx; exact ⟨x, hx, recBx, hrecBx, hidx, hpx.trans (ImplAction.step.inj (Option.some.inj hfx)), hretx⟩
  · rintro ⟨x, hx, recB, hrecB, hid, hp, _⟩
    obtain ⟨_, _, recBx, hrecBx, hfindx, hidx, hpx, _, _⟩ :=
      subRec_active_at_k1 I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0 k hk x hx
    have heq := opRecord_eq_of_opId_eq htr_sub.records_nodup hrecBx hrecB (hidx.trans hid.symm)
    refine List.mem_filterMap.2 ⟨x, hx, ?_⟩; rw [hfindx]; simp only [Option.map, ← hpx, heq, hp]

private theorem not_mem_subDone_k_of_new {k : ℕ} (hk : k < sched.length) {p : Fin n}
    {inv : ActiveInv (composeImpl I subNum subBase Sub)} {s : I.State} {b0 : Fin midNum} {mop : (midObj b0).Op}
    (ha : sched[k] = .step p)
    (hpinv : (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc p = some inv)
    (hloc : inv.localSt = .outer s) (hna : I.nextAct p s = some ⟨b0, mop⟩)
    {x : ℕ × LinEntry (midObj b0)} (hx : x ∈ (taggedLBOf I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB b0).filter (fun x => x.1 < k)) :
    x.2.opId ≠ (execTrace (Sub b0) ((execTrace (composeImpl I subNum subBase Sub)
      (sched.take k)).log.filterMap (subActionOf b0))).stepIdx := by
  intro hxid
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  set subStK := execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))
  set subStK1 := execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))
  have hsK := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  have hexK := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take k) hsK
  have hlogK := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hlogK1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  obtain ⟨hk_log', _, _, hlog_take_succ', hstK1_eq', hstepIdxK'⟩ :=
    prefix_log_sync I subNum subBase Sub validTargetOp validSubOp ProcInv
      hinv_start hinv_loc hinv_obj hinv_valid sched hs hk
  have hk_log : k < st.log.length := hk_log'
  have hlog_take_succ : st.log.take (k + 1) = st.log.take k ++ [st.log[k]] := hlog_take_succ'
  have hstK1_eq : stK1 = stepTrace (composeImpl I subNum subBase Sub) stK (.step p) := ha ▸ hstK1_eq'
  have hstepIdxK : stK.stepIdx = k := hstepIdxK'
  obtain ⟨_, hlogC⟩ := compose_step_outer_some I subNum subBase Sub stK p inv s b0 mop hpinv hloc hna
  have hlog_k_eq : st.log[k] = StepLog.localStep (I := composeImpl I subNum subBase Sub)
      k inv.opId p (.outer s) (.inner s b0 ((Sub b0).startOp p mop)) none := by
    have h1 : stK1.log = stK.log ++ [StepLog.localStep (I := composeImpl I subNum subBase Sub)
        k inv.opId p (.outer s) (.inner s b0 ((Sub b0).startOp p mop)) none] := by
      rw [hstK1_eq, hlogC, hstepIdxK]
    rw [hlogK1, hlogK, hlog_take_succ] at h1; exact (List.cons.inj (List.append_cancel_left h1)).1
  have hsub_log_b0 : stK1.log.filterMap (subActionOf b0) = stK.log.filterMap (subActionOf b0) ++ [.invoke p mop] := by
    dsimp only [stK1, stK]; rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
    dsimp only [st]; simp [subActionOf, hna]
  have htimes_b : stK1.log.filterMap (subTimeOf b0) = stK.log.filterMap (subTimeOf b0) ++ [k] := by
    dsimp only [stK1, stK]; rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
    dsimp only [st]; simp [subTimeOf, subActionOf, hna]; rfl
  have hsub_recs : subStK1.records = subStK.records ++
      [{ opId := subStK.stepIdx, proc := p, op := mop, startTime := subStK.stepIdx, retInfo := none }] := by
    dsimp only [subStK1, subStK, execTrace]; rw [hsub_log_b0, execTraceFrom_append]
    exact congrArg ImplTraceState.records
      (stepTrace_invoke_none (Sub b0) subStK p mop ((hexK.proc_outer p inv s hpinv hloc).2 b0))
  have hxk_mem : x.2 ∈ LB b0 := by
    rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)]
    exact List.mem_map_of_mem (List.mem_filter.1 hx).1
  have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0
  obtain ⟨recBf, _, hfind, _⟩ := hbnd.1 x.2 hxk_mem
  have hsched_split : st.log.filterMap (subActionOf b0) =
      stK1.log.filterMap (subActionOf b0) ++ (st.log.drop (k + 1)).filterMap (subActionOf b0) := by
    have h1 : stK1.log = st.log.take (k + 1) := hlogK1
    conv_lhs => rw [← List.take_append_drop (k + 1) st.log, ← h1]
    exact list_filterMap_append _ _ _
  rcases (execTrace_prefix_records_sync (Sub b0) (validSubOp b0) (stK1.log.filterMap (subActionOf b0))
      ((st.log.drop (k + 1)).filterMap (subActionOf b0)) (by rw [← hsched_split]; exact hex.sub_val b0)).2 _
      (by rw [hsub_recs]; exact List.mem_append_right _ List.mem_cons_self) with
    ⟨recB_f, hrecB_f, hf_id, _, _, hf_st, _⟩
  have hfind2 := findRecByOpId_eq_some
    (traceInv_exec (Sub b0) (validSubOp b0) (hex.sub_val b0)).records_nodup (by rw [hsched_split]; exact hrecB_f)
  have hrec_eq : recBf = recB_f := Option.some.inj (by rw [← hfind, ← hfind2, hf_id, ← hxid])
  have htm := subTime_full_getElem?_eq I subNum subBase Sub validTargetOp sched hs b0 k htimes_b
  have hstart_k : subEntryStart I subNum subBase Sub st b0 x.2 = k := by
    dsimp only [subEntryStart]
    change (match findRecByOpId (execTrace (Sub b0) (st.log.filterMap (subActionOf b0))).records x.2.opId with
      | some recB => (st.log.filterMap (subTimeOf b0))[recB.startTime]?.getD 0 | none => 0) = k
    rw [hfind, hrec_eq]; dsimp only; rw [hf_st]; dsimp only; rw [htm]; rfl
  have hge := (attachScanMax_ge (subEntryStart I subNum subBase Sub st b0) 0 (LB b0) x (List.mem_filter.1 hx).1).2
  have hlt_k : x.1 < k := by simpa using (List.mem_filter.1 hx).2
  omega

private theorem stepBound_subBucket {B_I B_max : ℕ}
    (hBI : ∀ sc, ValidSched I validTargetOp sc → ∀ p,
      ((execTrace I sc).proc p).isSome → (execTrace I sc).activeSteps p < B_I)
    (hBSub : ∀ b sc, ValidSched (Sub b) (validSubOp b) sc → ∀ p,
      ((execTrace (Sub b) sc).proc p).isSome → (execTrace (Sub b) sc).activeSteps p < B_max)
    {k : ℕ} (hk_lt : k < sched.length)
    (ihk : ∀ q inv, (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc q = some inv →
      StepBoundItem I subNum subBase Sub (execTrace (composeImpl I subNum subBase Sub) sched) LB B_I B_max k
        (execTrace (composeImpl I subNum subBase Sub) (sched.take k))
        (execTrace I (simSchedPrefix I subNum subBase Sub
          (execTrace (composeImpl I subNum subBase Sub) sched) LB k)) q inv)
    {p_act : Fin n} {inv_act : ActiveInv (composeImpl I subNum subBase Sub)} {s_act : I.State}
    {b0 : Fin midNum} {mop : (midObj b0).Op} (ha : sched[k] = .step p_act)
    (hpinv_act : (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc p_act = some inv_act)
    (hloc_act : inv_act.localSt = .outer s_act) (hna : I.nextAct p_act s_act = some ⟨b0, mop⟩)
    (q : Fin n) (inv : ActiveInv (composeImpl I subNum subBase Sub))
    (hq1 : (execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))).proc q = some inv) :
    StepBoundItem I subNum subBase Sub (execTrace (composeImpl I subNum subBase Sub) sched) LB B_I B_max (k + 1)
      (execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1)))
      (execTrace I (simSchedPrefix I subNum subBase Sub
        (execTrace (composeImpl I subNum subBase Sub) sched) LB (k + 1))) q inv := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
  set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
  set simStK := execTrace I (simSchedPrefix I subNum subBase Sub st LB k)
  set simStK1 := execTrace I (simSchedPrefix I subNum subBase Sub st LB (k + 1))
  have hsK := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hsK1 := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  have hexK := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take k) hsK
  have hexK1 := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (sched.take (k + 1)) hsK1
  have hsim := composeImpl_simulation I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB
  have hsimK := hsim k hk_lt.le
  have hlogK := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  have hlogK1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
  obtain ⟨hk_log', _, _, hlog_take_succ', hstK1_eq', hstepIdxK'⟩ :=
    prefix_log_sync I subNum subBase Sub validTargetOp validSubOp ProcInv
      hinv_start hinv_loc hinv_obj hinv_valid sched hs hk_lt
  have hk_log : k < st.log.length := hk_log'
  have hlog_take_succ : st.log.take (k + 1) = st.log.take k ++ [st.log[k]] := hlog_take_succ'
  have hstK1_eq : stK1 = stepTrace (composeImpl I subNum subBase Sub) stK (.step p_act) := ha ▸ hstK1_eq'
  have hstepIdxK : stK.stepIdx = k := hstepIdxK'
  obtain ⟨hpC, hlogC⟩ :=
    compose_step_outer_some I subNum subBase Sub stK p_act inv_act s_act b0 mop hpinv_act hloc_act hna
  have hlog_k_eq : st.log[k] = StepLog.localStep (I := composeImpl I subNum subBase Sub)
      k inv_act.opId p_act (.outer s_act) (.inner s_act b0 ((Sub b0).startOp p_act mop)) none := by
    have h1 : stK1.log = stK.log ++ [StepLog.localStep (I := composeImpl I subNum subBase Sub)
        k inv_act.opId p_act (.outer s_act) (.inner s_act b0 ((Sub b0).startOp p_act mop)) none] := by
      rw [hstK1_eq, hlogC, hstepIdxK]
    rw [hlogK1, hlogK, hlog_take_succ] at h1; exact (List.cons.inj (List.append_cancel_left h1)).1
  have hbuck : bucketActions I subNum subBase Sub st LB k = subBucketActions I subNum subBase Sub st LB b0 k := by
    simp [bucketActions, List.getElem?_eq_getElem hk_log, hlog_k_eq]
  have hsim_split : simSchedPrefix I subNum subBase Sub st LB (k + 1) =
      simSchedPrefix I subNum subBase Sub st LB k ++ subBucketActions I subNum subBase Sub st LB b0 k := by
    rw [simSchedPrefix_succ, hbuck]
  have hsim_step : simStK1 = execTraceFrom I simStK (subBucketActions I subNum subBase Sub st LB b0 k) := by
    dsimp only [simStK1, simStK, execTrace]; rw [hsim_split, execTraceFrom_append]
  obtain ⟨hsub_acts, hsub_nd⟩ := subBucketActions_step_nodup I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0 hk_lt
  have hnodup_char := execTraceFrom_step_nodup_proc_steps I
    (subBucketActions I subNum subBase Sub st LB b0 k) simStK q hsub_acts hsub_nd
  have hsub_log_ne : ∀ b, b ≠ b0 →
      stK1.log.filterMap (subActionOf b) = stK.log.filterMap (subActionOf b) := fun b hne => by
    dsimp only [stK1, stK]; rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
    dsimp only [st]; simp [subActionOf, hna, hne.symm]
  have hsub_log_b0 : stK1.log.filterMap (subActionOf b0) =
      stK.log.filterMap (subActionOf b0) ++ [.invoke p_act mop] := by
    dsimp only [stK1, stK]; rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
    dsimp only [st]; simp [subActionOf, hna]
  have hdone_ne : ∀ b, b ≠ b0 → (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k + 1) =
      (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k) := fun b hne =>
    taggedLB_filter_lt_succ_empty I subNum subBase Sub sched LB b
      (subBucketEntries_empty_of_not_inner I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b k fun _ _ _ _ h => by
          rw [List.getElem?_eq_getElem hk_log, hlog_k_eq] at h; cases h; exact hne rfl)
  have hdone_b0 : (taggedLBOf I subNum subBase Sub st LB b0).filter (fun x => x.1 < k + 1) =
      (taggedLBOf I subNum subBase Sub st LB b0).filter (fun x => x.1 < k) ++
        subBucketEntries I subNum subBase Sub st LB b0 k :=
    pairwise_filter_lt_succ _ _ (attachScanMax_pairwise _ _ _) k
  have hsub_p_none : (execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))).proc p_act = none :=
    (hexK.proc_outer p_act inv_act s_act hpinv_act hloc_act).2 b0
  have hsub_step_b0 : execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0)) =
      stepTrace (Sub b0) (execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))) (.invoke p_act mop) := by
    dsimp only [execTrace]; rw [hsub_log_b0, execTraceFrom_append]; rfl
  have hcharC := stepTrace_activeSteps_char (composeImpl I subNum subBase Sub) stK q (.step p_act)
  have hcharSub := stepTrace_activeSteps_char (Sub b0)
    (execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))) q (.invoke p_act mop)
  have hsub_mem_iff := subBucketActions_mem_iff_proc I subNum subBase Sub validTargetOp validSubOp
    ProcInv hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0 hk_lt q
  have htr_subK1 := traceInv_exec (Sub b0) (validSubOp b0) (hexK1.sub_val b0)
  have hrh_subK1 := trace_record_history (Sub b0) (validSubOp b0)
    (stK1.log.filterMap (subActionOf b0)) (hexK1.sub_val b0)
  have hnotin_of_none : (execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))).proc q = none →
      ImplAction.step q ∉ subBucketActions I subNum subBase Sub st LB b0 k := by
    intro hq_sub_none hmem; rw [hsub_mem_iff] at hmem
    rcases hmem with ⟨_, _, recB, hrecB, _, hpB, hretB⟩
    obtain ⟨_, hp_some, _⟩ := hrh_subK1.1 recB hrecB hretB; rw [hpB, hq_sub_none] at hp_some; cases hp_some
  cases hloc : inv.localSt with
  | outer s =>
    have hne : q ≠ p_act := fun h => by
      subst h; change stK1.proc q = some inv at hq1; rw [hstK1_eq, hpC, Function.update_self] at hq1
      have hloc_eq := (congrArg ActiveInv.localSt (Option.some.inj hq1)).trans hloc; cases hloc_eq
    have hq0 : stK.proc q = some inv := by
      change stK1.proc q = some inv at hq1; rw [hstK1_eq, hpC, Function.update_of_ne hne] at hq1; exact hq1
    have hnotin := hnotin_of_none ((hexK1.proc_outer q inv s hq1 hloc).2 b0)
    exact stepBoundItem_unchanged_outer I subNum subBase Sub st LB hloc (ihk q inv hq0)
      (hstK1_eq ▸ hcharC.2.1 p_act rfl hne.symm) (hsim_step ▸ (hnodup_char.1 hnotin).2)
  | inner s b sub =>
    by_cases hb : b = b0
    · subst hb; rcases inv with ⟨opId, op, loc⟩; cases hloc; dsimp only [StepBoundItem]
      intro recB hrecB hrecB_p hrecB_ret
      have hsubK1_act : (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).activeSteps q < B_max := by
        obtain ⟨_, hp_some, _⟩ := hrh_subK1.1 recB hrecB hrecB_ret; dsimp only [stK1] at hp_some
        exact hBSub b _ (hexK1.sub_val b) q (by rw [← hrecB_p, hp_some]; rfl)
      have hnd_all : ((taggedLBOf I subNum subBase Sub st LB b).map (fun x => x.2.opId)).Nodup := by
        have hm := congrArg (List.map LinEntry.opId)
          (attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b) 0 (LB b))
        rw [List.map_map] at hm; exact hm ▸ (hLB b).nodup
      have hfilt_nd : (((taggedLBOf I subNum subBase Sub st LB b).filter (fun z => z.1 < k) ++
          subBucketEntries I subNum subBase Sub st LB b k).map (fun z => z.2.opId)).Nodup := by
        rw [← hdone_b0]; exact hnd_all.sublist (List.Sublist.map _ List.filter_sublist)
      rw [List.map_append] at hfilt_nd
      have hrec_eq : ∀ recBx ∈ (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).records,
          recBx.proc = q → recBx.retInfo = none → recBx = recB := fun recBx hrecBx hpx hretx => by
        obtain ⟨_, h1, hid1⟩ := hrh_subK1.1 recBx hrecBx hretx
        obtain ⟨_, h2, hid2⟩ := hrh_subK1.1 recB hrecB hrecB_ret
        rw [hpx] at h1; rw [hrecB_p] at h2; rw [h2] at h1; cases h1
        exact opRecord_eq_of_opId_eq htr_subK1.records_nodup hrecBx hrecB (hid1.symm.trans hid2)
      have hnotin_of_left :
          (∀ x ∈ (taggedLBOf I subNum subBase Sub st LB b).filter (fun z => z.1 < k + 1), x.2.opId ≠ recB.opId) →
          ImplAction.step q ∉ subBucketActions I subNum subBase Sub st LB b k := fun hleft hmem => by
        rw [hsub_mem_iff] at hmem; rcases hmem with ⟨x, hx, recBx, hrecBx, hidx, hpx, hretx⟩
        exact hleft x (by rw [hdone_b0]; exact List.mem_append_right _ hx)
          (hidx.symm.trans (congrArg OpRecord.opId (hrec_eq recBx hrecBx hpx hretx)))
      have hright_tail : ImplAction.step q ∈ subBucketActions I subNum subBase Sub st LB b k →
          simStK.activeSteps q < B_I →
          stK1.activeSteps q + (B_max - (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).activeSteps q) ≤
            (simStK.activeSteps q + 1) * (B_max + 1) →
          stK1.activeSteps q + (B_max - (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).activeSteps q) ≤
            (match simStK1.proc q with | some _ => simStK1.activeSteps q | none => B_I) * (B_max + 1) := by
        intro hin hBI_q hle; cases hsim1 : simStK1.proc q with
        | none =>
          dsimp only
          have hmul : (simStK.activeSteps q + 1) * (B_max + 1) ≤ B_I * (B_max + 1) :=
            Nat.mul_le_mul_right (B_max + 1) hBI_q
          omega
        | some invI1 =>
          dsimp only
          have hsim_as : simStK1.activeSteps q = simStK.activeSteps q + 1 :=
            hsim_step ▸ (hnodup_char.2 hin invI1 (hsim_step ▸ hsim1)).2
          rw [hsim_as]; exact hle
      have hsub_recs : (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).records =
          (execTrace (Sub b) (stK.log.filterMap (subActionOf b))).records ++
            [{ opId := (execTrace (Sub b) (stK.log.filterMap (subActionOf b))).stepIdx,
               proc := p_act, op := mop,
               startTime := (execTrace (Sub b) (stK.log.filterMap (subActionOf b))).stepIdx, retInfo := none }] := by
        rw [hsub_step_b0, stepTrace_invoke_none (Sub b) _ p_act mop hsub_p_none]
      by_cases hqp : p_act = q
      · subst hqp
        have hst_as : stK1.activeSteps p_act = stK.activeSteps p_act + 1 :=
          hstK1_eq ▸ hcharC.2.2 rfl inv_act hpinv_act (by rw [← hstK1_eq, hq1]; rfl)
        have hsub_as : (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).activeSteps p_act = 0 :=
          hsub_step_b0 ▸ (hcharSub.1 p_act mop rfl hsub_p_none).1 rfl
        have ihq := ihk p_act inv_act hpinv_act; rcases inv_act with ⟨_, _, loc_act⟩; cases hloc_act
        dsimp only [StepBoundItem] at ihq
        obtain ⟨invI_act, hpI_act, _⟩ := hsimK.proc_outer p_act ⟨_, _, .outer s_act⟩ s_act hpinv_act rfl
        have hBI_act := hBI _ hsimK.validI p_act (by rw [hpI_act]; rfl)
        constructor
        · intro hleft
          have hsim_as : simStK1.activeSteps p_act = simStK.activeSteps p_act :=
            hsim_step ▸ (hnodup_char.1 (hnotin_of_left hleft)).2
          rw [hst_as, hsub_as, hsim_as]; omega
        · rintro ⟨x, hx, hxid⟩
          have hx_in : x ∈ subBucketEntries I subNum subBase Sub st LB b k := by
            rw [hdone_b0, List.mem_append] at hx; rcases hx with hxk | hxe
            · exfalso; rw [hsub_recs, List.mem_append, List.mem_singleton] at hrecB
              rcases hrecB with hrecB_old | rfl
              · obtain ⟨_, hp_old, _⟩ := (trace_record_history (Sub b) (validSubOp b)
                  (stK.log.filterMap (subActionOf b)) (hexK.sub_val b)).1 recB hrecB_old hrecB_ret
                rw [hrecB_p, hsub_p_none] at hp_old; cases hp_old
              · exact not_mem_subDone_k_of_new I subNum subBase Sub validTargetOp validSubOp ProcInv
                  hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB hk_lt ha hpinv_act rfl hna hxk hxid
            · exact hxe
          refine hright_tail (hsub_mem_iff.2 ⟨x, hx_in, recB, hrecB, hxid.symm, hrecB_p, hrecB_ret⟩) hBI_act ?_
          rw [hst_as, hsub_as, Nat.add_mul, Nat.one_mul]; omega
      · have hne : q ≠ p_act := fun h => hqp h.symm
        have hq0 : stK.proc q = some ⟨opId, op, .inner s b sub⟩ := by
          change stK1.proc q = some ⟨opId, op, .inner s b sub⟩ at hq1
          rw [hstK1_eq, hpC, Function.update_of_ne hne] at hq1; exact hq1
        have hst_as : stK1.activeSteps q = stK.activeSteps q := hstK1_eq ▸ hcharC.2.1 p_act rfl hqp
        have hsub_as : (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).activeSteps q =
            (execTrace (Sub b) (stK.log.filterMap (subActionOf b))).activeSteps q :=
          hsub_step_b0 ▸ (hcharSub.1 p_act mop rfl hsub_p_none).2 hqp
        have hrecB0 : recB ∈ (execTrace (Sub b) (stK.log.filterMap (subActionOf b))).records := by
          rw [hsub_recs, List.mem_append, List.mem_singleton] at hrecB
          rcases hrecB with h0 | rfl; exact h0; exact absurd (by simpa using hrecB_p : p_act = q) hqp
        have ihq := ihk q ⟨opId, op, .inner s b sub⟩ hq0; dsimp only [StepBoundItem] at ihq
        have ihq_rec := ihq recB hrecB0 hrecB_p hrecB_ret
        constructor
        · intro hleft
          have hsim_as : simStK1.activeSteps q = simStK.activeSteps q :=
            hsim_step ▸ (hnodup_char.1 (hnotin_of_left hleft)).2
          rw [hst_as, hsub_as, hsim_as]
          exact ihq_rec.1 fun x hx => hleft x (by rw [hdone_b0]; exact List.mem_append_left _ hx)
        · rintro ⟨x, hx, hxid⟩; rw [hdone_b0, List.mem_append] at hx; rcases hx with hxk | hxe
          · have hnotin : ImplAction.step q ∉ subBucketActions I subNum subBase Sub st LB b k := fun hmem => by
              rw [hsub_mem_iff] at hmem; rcases hmem with ⟨y, hy, recBy, hrecBy, hidy, hpy, hrety⟩
              have hxy_id : x.2.opId = y.2.opId :=
                hxid.trans ((congrArg OpRecord.opId (hrec_eq recBy hrecBy hpy hrety)).symm.trans hidy)
              exact (List.disjoint_of_nodup_append hfilt_nd)
                (List.mem_map_of_mem hxk) (hxy_id ▸ List.mem_map_of_mem hy)
            have hsim_as : simStK1.activeSteps q = simStK.activeSteps q := hsim_step ▸ (hnodup_char.1 hnotin).2
            have hsim_pq : simStK1.proc q = simStK.proc q := hsim_step ▸ (hnodup_char.1 hnotin).1
            rw [hst_as, hsub_as, hsim_as, hsim_pq]; exact ihq_rec.2 ⟨x, hxk, hxid⟩
          · have hleft_k : ∀ y ∈ (taggedLBOf I subNum subBase Sub st LB b).filter (fun z => z.1 < k),
                y.2.opId ≠ recB.opId := fun y hy heq_y =>
              (List.disjoint_of_nodup_append hfilt_nd)
                (List.mem_map_of_mem hy) ((heq_y.trans hxid.symm) ▸ List.mem_map_of_mem hxe)
            obtain ⟨recY, hrecY, hrecY_p, hrecY_ret, hbr⟩ :=
              hsimK.proc_inner q ⟨opId, op, .inner s b sub⟩ s b sub hq0 rfl
            have hsim_q_some : ∃ invI0, simStK.proc q = some invI0 := by
              rcases hbr with ⟨_, invI0, h1, _⟩ | ⟨y, hy, hyp, _⟩
              · exact ⟨invI0, h1⟩
              · exfalso
                obtain ⟨_, hp_y, hid_y⟩ := (trace_record_history (Sub b) (validSubOp b)
                  (stK.log.filterMap (subActionOf b)) (hexK.sub_val b)).1 recY hrecY hrecY_ret
                obtain ⟨_, hp_0, hid_0⟩ := (trace_record_history (Sub b) (validSubOp b)
                  (stK.log.filterMap (subActionOf b)) (hexK.sub_val b)).1 recB hrecB0 hrecB_ret
                rw [hrecY_p] at hp_y; rw [hrecB_p] at hp_0; rw [hp_0] at hp_y; cases hp_y
                have heq_rec := opRecord_eq_of_opId_eq (traceInv_exec (Sub b) (validSubOp b)
                  (hexK.sub_val b)).records_nodup hrecY hrecB0 (hid_y.symm.trans hid_0)
                exact hleft_k y hy (hyp.trans (congrArg OpRecord.opId heq_rec))
            rcases hsim_q_some with ⟨_, hsim_q0⟩
            have hBI_q := hBI _ hsimK.validI q (by rw [hsim_q0]; rfl)
            have hleft_bnd := ihq_rec.1 hleft_k
            refine hright_tail (hsub_mem_iff.2 ⟨x, hxe, recB, hrecB, hxid.symm, hrecB_p, hrecB_ret⟩) hBI_q ?_
            rw [hst_as, hsub_as, Nat.add_mul, Nat.one_mul]; rw [hsub_as] at hsubK1_act; omega
    · have hne : q ≠ p_act := fun h => by
        subst h; change stK1.proc q = some inv at hq1; rw [hstK1_eq, hpC, Function.update_self] at hq1
        have hloc_eq := (congrArg ActiveInv.localSt (Option.some.inj hq1)).trans hloc; cases hloc_eq; exact hb rfl
      have hq0 : stK.proc q = some inv := by
        change stK1.proc q = some inv at hq1; rw [hstK1_eq, hpC, Function.update_of_ne hne] at hq1; exact hq1
      have hnotin := hnotin_of_none ((hexK1.proc_inner q inv s b sub hq1 hloc).2.1 b0 (Ne.symm hb))
      exact stepBoundItem_unchanged_inner I subNum subBase Sub st LB hloc (ihk q inv hq0)
        (hstK1_eq ▸ hcharC.2.1 p_act rfl hne.symm)
        (hsim_step ▸ (hnodup_char.1 hnotin).2) (hsim_step ▸ (hnodup_char.1 hnotin).1)
        (hdone_ne b hb) (by rw [hsub_log_ne b hb])
        (fun r hr hp hret => ⟨r, by rw [hsub_log_ne b hb] at hr; exact hr, rfl, hp, hret⟩)

end StepBoundHelpers

/-- Bounded wait-freedom composes hierarchically across layered object implementations. -/
theorem composeImpl_boundedWaitFree {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop) (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → I.State → Prop) (hinv_start : ∀ p op, validTargetOp p op → ProcInv p (I.startOp p op))
    (hinv_loc : ∀ p s, ProcInv p s → I.nextAct p s = none → ProcInv p (I.stepLocal p s))
    (hinv_obj : ∀ p s b r, ProcInv p s → ProcInv p (I.stepObj p s b r))
    (hinv_valid : ∀ p s b mop, ProcInv p s → I.nextAct p s = some ⟨b, mop⟩ → validSubOp b p mop)
    (hlinSub : ∀ b : Fin midNum, LinearizableImpl (Sub b) (validSubOp b))
    (hbwfI : BoundedWaitFreeImpl I validTargetOp)
    (hbwfSub : ∀ b : Fin midNum, BoundedWaitFreeImpl (Sub b) (validSubOp b)) :
    BoundedWaitFreeImpl (composeImpl I subNum subBase Sub) validTargetOp := by
  let B_I := Classical.choose hbwfI
  have hBI : ∀ sc, ValidSched I validTargetOp sc → ∀ p,
      ((execTrace I sc).proc p).isSome → (execTrace I sc).activeSteps p < B_I :=
    Classical.choose_spec hbwfI
  let B_Sub : Fin midNum → ℕ := fun b => Classical.choose (hbwfSub b)
  have hBSub : ∀ b sc, ValidSched (Sub b) (validSubOp b) sc → ∀ p,
      ((execTrace (Sub b) sc).proc p).isSome → (execTrace (Sub b) sc).activeSteps p < B_Sub b :=
    fun b => Classical.choose_spec (hbwfSub b)
  let B_max : ℕ := (List.finRange midNum).foldl (fun a b => max a (B_Sub b)) 1
  have hBSub_le : ∀ b : Fin midNum, B_Sub b ≤ B_max := fun b =>
    (foldl_max_bounds B_Sub (List.finRange midNum) 1).2 b (List.mem_finRange b)
  have hBSub_max : ∀ b sc, ValidSched (Sub b) (validSubOp b) sc → ∀ p,
      ((execTrace (Sub b) sc).proc p).isSome → (execTrace (Sub b) sc).activeSteps p < B_max :=
    fun b sc hsc p hp => Nat.lt_of_lt_of_le (hBSub b sc hsc p hp) (hBSub_le b)
  refine ⟨B_I * (B_max + 1), fun sched hs p hpsome => ?_⟩
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  let LB : ∀ b : Fin midNum, List (LinEntry (midObj b)) := fun b => Classical.choose (hlinSub b _ (hex.sub_val b))
  have hLB : ∀ b : Fin midNum, IsLinearization (midObj b) (st.log.filterMap (subActionOf b)).length
      (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records (LB b) :=
    fun b => Classical.choose_spec (hlinSub b _ (hex.sub_val b))
  have hsim := composeImpl_simulation I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB
  have hbound : ∀ k ≤ sched.length, ∀ q inv,
      (execTrace (composeImpl I subNum subBase Sub) (sched.take k)).proc q = some inv →
      StepBoundItem I subNum subBase Sub st LB B_I B_max k
        (execTrace (composeImpl I subNum subBase Sub) (sched.take k))
        (execTrace I (simSchedPrefix I subNum subBase Sub st LB k)) q inv := by
    intro k hk; induction k with
    | zero =>
      intro q inv hq
      have h0 : sched.take 0 = [] := rfl
      rw [h0] at hq; simp [execTrace, execTraceFrom, initTraceState] at hq
    | succ k ih =>
      have hk_lt : k < sched.length := hk; have ihk := ih (Nat.le_of_lt hk_lt)
      have hsimK := hsim k (Nat.le_of_lt hk_lt); have hsimK1 := hsim (k + 1) hk
      set stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
      set stK1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (k + 1))
      set simStK := execTrace I (simSchedPrefix I subNum subBase Sub st LB k)
      set simStK1 := execTrace I (simSchedPrefix I subNum subBase Sub st LB (k + 1))
      have hsK := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
      have hsK1 := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
      have hexK := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid (sched.take k) hsK
      have hexK1 := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid (sched.take (k + 1)) hsK1
      have hlogK := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
      have hlogK1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (k + 1)
      obtain ⟨hk_log', _, htake_succ, hlog_take_succ', hstK1_eq', hstepIdxK'⟩ :=
        prefix_log_sync I subNum subBase Sub validTargetOp validSubOp ProcInv
          hinv_start hinv_loc hinv_obj hinv_valid sched hs hk_lt
      have hk_log : k < st.log.length := hk_log'
      have hlog_take_succ : st.log.take (k + 1) = st.log.take k ++ [st.log[k]] := hlog_take_succ'
      have hstK1_eq : stK1 = stepTrace (composeImpl I subNum subBase Sub) stK sched[k] := hstK1_eq'
      have hstepIdxK : stK.stepIdx = k := hstepIdxK'
      have hact : ValidAction validTargetOp stK sched[k] := by
        rw [ValidSched, htake_succ, validScheduleFrom_append] at hsK1; exact hsK1.2.1
      have hsim_succ := simSchedPrefix_succ I subNum subBase Sub st LB k
      intro q inv hq1; cases ha : sched[k] with
      | invoke p_act op_act =>
        rw [ha] at hact hstK1_eq; rcases hact with ⟨hp_none, _⟩
        have hstepC := stepTrace_invoke_none (composeImpl I subNum subBase Sub) stK p_act op_act hp_none
        have hlog_k_eq : st.log[k] = .invoke k p_act op_act := by
          have h1 : stK1.log = stK.log ++ [.invoke k p_act op_act] := by rw [hstK1_eq, hstepC, hstepIdxK]
          rw [hlogK1, hlogK, hlog_take_succ] at h1; exact (List.cons.inj (List.append_cancel_left h1)).1
        have hbuck : bucketActions I subNum subBase Sub st LB k = [.invoke p_act op_act] := by
          simp [bucketActions, List.getElem?_eq_getElem hk_log, hlog_k_eq]
        have hsim_step : simStK1 = stepTrace I simStK (.invoke p_act op_act) := by
          dsimp only [simStK1, simStK, execTrace]; rw [hsim_succ, hbuck, execTraceFrom_append]; rfl
        have hcharC := stepTrace_activeSteps_char (composeImpl I subNum subBase Sub) stK q (.invoke p_act op_act)
        have hcharI := stepTrace_activeSteps_char I simStK q (.invoke p_act op_act)
        by_cases hqp : p_act = q
        · subst hqp; rcases inv with ⟨opId, op, loc⟩
          have hinv_loc : loc = .outer (I.startOp p_act op_act) := by
            change stK1.proc p_act = some ⟨opId, op, loc⟩ at hq1
            rw [hstK1_eq, hstepC] at hq1; simp [Function.update_self] at hq1; exact hq1.2.2.symm
          subst hinv_loc; dsimp only [StepBoundItem]
          have hz : stK1.activeSteps p_act = 0 := hstK1_eq ▸ (hcharC.1 p_act op_act rfl hp_none).1 rfl
          rw [hz]; exact Nat.zero_le _
        · have hne : q ≠ p_act := fun h => hqp h.symm
          have hq0 : stK.proc q = some inv := by
            change stK1.proc q = some inv at hq1; rw [hstK1_eq, hstepC] at hq1
            simpa [Function.update_of_ne hne] using hq1
          have hsim_p_none := hsimK.proc_none p_act hp_none
          have hsub_log : ∀ b, stK1.log.filterMap (subActionOf b) = stK.log.filterMap (subActionOf b) := fun b => by
            dsimp only [stK1, stK]
            rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
            dsimp only [st]; simp [subActionOf]
          have hdone_eq : ∀ b, (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k + 1) =
              (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k) := fun b =>
            taggedLB_filter_lt_succ_empty I subNum subBase Sub sched LB b
              (subBucketEntries_empty_of_not_inner I subNum subBase Sub validTargetOp validSubOp ProcInv
                hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b k fun _ _ _ _ h => by
                  rw [List.getElem?_eq_getElem hk_log, hlog_k_eq] at h; cases h)
          cases hloc : inv.localSt with
          | outer _ =>
            exact stepBoundItem_unchanged_outer I subNum subBase Sub st LB hloc (ihk q inv hq0)
              (hstK1_eq ▸ (hcharC.1 p_act op_act rfl hp_none).2 hqp)
              (hsim_step ▸ (hcharI.1 p_act op_act rfl hsim_p_none).2 hqp)
          | inner _ b _ =>
            exact stepBoundItem_unchanged_inner I subNum subBase Sub st LB hloc (ihk q inv hq0)
              (hstK1_eq ▸ (hcharC.1 p_act op_act rfl hp_none).2 hqp)
              (hsim_step ▸ (hcharI.1 p_act op_act rfl hsim_p_none).2 hqp)
              (by rw [hsim_step, stepTrace_invoke_none I simStK p_act op_act hsim_p_none]
                  simp [Function.update_of_ne hne])
              (hdone_eq b) (by rw [hsub_log b])
              (fun r hr hp hret => ⟨r, by rw [hsub_log b] at hr; exact hr, rfl, hp, hret⟩)
      | step p_act =>
        rw [ha] at hact hstK1_eq
        have hpsome_act : (stK.proc p_act).isSome = true := hact
        rw [Option.isSome_iff_exists] at hpsome_act; rcases hpsome_act with ⟨inv_act, hpinv_act⟩
        cases hloc_act : inv_act.localSt with
        | outer s_act =>
          cases hna : I.nextAct p_act s_act with
          | some act_m =>
            rcases act_m with ⟨b0, mop⟩
            exact stepBound_subBucket I subNum subBase Sub validTargetOp validSubOp ProcInv hinv_start
              hinv_loc hinv_obj hinv_valid sched hs LB hLB hBI hBSub_max hk_lt ihk ha hpinv_act hloc_act hna q inv hq1
          | none =>
            obtain ⟨hpC, hlogC⟩ :=
              compose_step_outer_none I subNum subBase Sub stK p_act inv_act s_act hpinv_act hloc_act hna
            have hlog_k_eq : st.log[k] = StepLog.localStep (I := composeImpl I subNum subBase Sub)
                k inv_act.opId p_act (.outer s_act) (.outer (I.stepLocal p_act s_act))
                (I.result (I.stepLocal p_act s_act)) := by
              have h1 : stK1.log = stK.log ++ [StepLog.localStep (I := composeImpl I subNum subBase Sub)
                  k inv_act.opId p_act (.outer s_act) (.outer (I.stepLocal p_act s_act))
                  (I.result (I.stepLocal p_act s_act))] := by
                rw [hstK1_eq, hlogC, hstepIdxK]
              rw [hlogK1, hlogK, hlog_take_succ] at h1; exact (List.cons.inj (List.append_cancel_left h1)).1
            have hbuck : bucketActions I subNum subBase Sub st LB k = [.step p_act] := by
              simp [bucketActions, List.getElem?_eq_getElem hk_log, hlog_k_eq]
            have hsim_step : simStK1 = stepTrace I simStK (.step p_act) := by
              dsimp only [simStK1, simStK, execTrace]; rw [hsim_succ, hbuck, execTraceFrom_append]; rfl
            have hsub_log : ∀ b, stK1.log.filterMap (subActionOf b) = stK.log.filterMap (subActionOf b) := fun b => by
              dsimp only [stK1, stK]
              rw [hlogK1, hlogK, hlog_take_succ, list_filterMap_append, List.filterMap_cons, hlog_k_eq]
              dsimp only [st]; simp [subActionOf]
            have hdone_eq : ∀ b, (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k + 1) =
                (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k) := fun b =>
              taggedLB_filter_lt_succ_empty I subNum subBase Sub sched LB b
                (subBucketEntries_empty_of_not_inner I subNum subBase Sub validTargetOp validSubOp ProcInv
                  hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b k fun _ _ _ _ h => by
                    rw [List.getElem?_eq_getElem hk_log, hlog_k_eq] at h; cases h)
            obtain ⟨invI_act, hpI_act, _, _, hlocI_act⟩ := hsimK.proc_outer p_act inv_act s_act hpinv_act hloc_act
            have hcharC := stepTrace_activeSteps_char (composeImpl I subNum subBase Sub) stK q (.step p_act)
            have hcharI := stepTrace_activeSteps_char I simStK q (.step p_act)
            by_cases hqp : p_act = q
            · subst hqp; cases hres : I.result (I.stepLocal p_act s_act) with
              | some _ =>
                change stK1.proc p_act = some inv at hq1; rw [hstK1_eq, hpC, hres] at hq1; dsimp only at hq1
                rw [Function.update_self] at hq1; cases hq1
              | none =>
                rcases inv with ⟨opId, op, loc⟩
                have hloc1 : loc = .outer (I.stepLocal p_act s_act) := by
                  change stK1.proc p_act = some ⟨opId, op, loc⟩ at hq1
                  rw [hstK1_eq, hpC, hres] at hq1; dsimp only at hq1
                  rw [Function.update_self] at hq1; cases Option.some.inj hq1; rfl
                subst hloc1
                have hst_as := hstK1_eq ▸ hcharC.2.2 rfl inv_act hpinv_act (by rw [← hstK1_eq, hq1]; rfl)
                have hsim_still : (simStK1.proc p_act).isSome = true := by
                  obtain ⟨invI', hpI', _⟩ := hsimK1.proc_outer p_act ⟨opId, op, _⟩ (I.stepLocal p_act s_act) hq1 rfl
                  rw [hpI']; rfl
                have hsim_as := hsim_step ▸ hcharI.2.2 rfl invI_act hpI_act (hsim_step ▸ hsim_still)
                have ihq := ihk p_act inv_act hpinv_act; rcases inv_act with ⟨_, _, loc_act⟩; cases hloc_act
                dsimp only [StepBoundItem] at ihq ⊢; rw [hst_as, hsim_as, Nat.add_mul, Nat.one_mul]; omega
            · have hne : q ≠ p_act := fun h => hqp h.symm
              have hq0 : stK.proc q = some inv := by
                change stK1.proc q = some inv at hq1; rw [hstK1_eq, hpC] at hq1
                cases hres : I.result (I.stepLocal p_act s_act) <;> simpa [hres, Function.update_of_ne hne] using hq1
              have hsim_pq : simStK1.proc q = simStK.proc q := by
                rw [hsim_step, stepTrace_step_none_act I simStK p_act invI_act hpI_act (hlocI_act ▸ hna)]
                cases I.result (I.stepLocal p_act invI_act.localSt) <;> simp [Function.update_of_ne hne]
              cases hloc : inv.localSt with
              | outer _ =>
                exact stepBoundItem_unchanged_outer I subNum subBase Sub st LB hloc (ihk q inv hq0)
                  (hstK1_eq ▸ hcharC.2.1 p_act rfl hqp) (hsim_step ▸ hcharI.2.1 p_act rfl hqp)
              | inner _ b _ =>
                exact stepBoundItem_unchanged_inner I subNum subBase Sub st LB hloc (ihk q inv hq0)
                  (hstK1_eq ▸ hcharC.2.1 p_act rfl hqp) (hsim_step ▸ hcharI.2.1 p_act rfl hqp) hsim_pq
                  (hdone_eq b) (by rw [hsub_log b])
                  (fun r hr hp hret => ⟨r, by rw [hsub_log b] at hr; exact hr, rfl, hp, hret⟩)
        | inner s_act b0 sub_act =>
          obtain ⟨sub', _, _, _, _, hbuck, _, hsubK1_eq, hsub_ne_log, _, hstK1_p, _, hsub_ret, hsub_stay⟩ :=
            compose_inner_subStep_char I subNum subBase Sub validTargetOp validSubOp ProcInv
              hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB hk_lt ha hpinv_act hloc_act
          have hsim_st_eq : simStK1 = simStK := by dsimp only [simStK1, simStK]; rw [hsim_succ, hbuck, List.append_nil]
          have hdone_eq : ∀ b, (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k + 1) =
              (taggedLBOf I subNum subBase Sub st LB b).filter (fun x => x.1 < k) := fun b =>
            taggedLB_filter_lt_succ_empty I subNum subBase Sub sched LB b
              (‹∀ b, subBucketEntries I subNum subBase Sub st LB b k = []› b)
          have hcharC := stepTrace_activeSteps_char (composeImpl I subNum subBase Sub) stK q (.step p_act)
          have hcharSub := stepTrace_activeSteps_char (Sub b0)
            (execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))) q (.step p_act)
          by_cases hqp : p_act = q
          · subst hqp
            have hst_as := hstK1_eq ▸ hcharC.2.2 rfl inv_act hpinv_act (by rw [← hstK1_eq, hq1]; rfl)
            have ihq := ihk p_act inv_act hpinv_act; rcases inv_act with ⟨_, _, loc_act⟩; cases hloc_act
            dsimp only [StepBoundItem] at ihq
            cases hres_sub : (Sub b0).result sub' with
            | none =>
              rcases inv with ⟨opId, op, loc⟩
              have hloc1 : loc = .inner s_act b0 sub' := by
                change stK1.proc p_act = some ⟨opId, op, loc⟩ at hq1; rw [hstK1_p, hres_sub] at hq1
                simp [Function.update_self] at hq1; cases hq1; rfl
              subst hloc1; dsimp only [StepBoundItem]
              have hsub_still :
                  ((execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))).proc p_act).isSome = true := by
                obtain ⟨_, _, invB1, hpB1, _⟩ := hexK1.proc_inner p_act ⟨opId, op, _⟩ s_act b0 sub' hq1 rfl
                rw [hpB1]; rfl
              obtain ⟨_, _, invB0, hpB0, _⟩ := hexK.proc_inner p_act
                ⟨_, _, .inner s_act b0 sub_act⟩ s_act b0 sub_act hpinv_act rfl
              have hsub_as := hsubK1_eq ▸ hcharSub.2.2 rfl invB0 hpB0 (hsubK1_eq ▸ hsub_still)
              have hsub_lt := hBSub_max b0 _ (hexK1.sub_val b0) p_act hsub_still
              have hsub_recs_eq : (execTrace (Sub b0) (stK1.log.filterMap (subActionOf b0))).records =
                  (execTrace (Sub b0) (stK.log.filterMap (subActionOf b0))).records :=
                hsubK1_eq ▸ subStep_noRet_records_eq (Sub b0) _ p_act invB0 hpB0 (hsubK1_eq ▸ hsub_still)
              intro recB hrecB hrecB_p hrecB_ret; rw [hsub_recs_eq] at hrecB
              have ihq_rec := ihq recB hrecB hrecB_p hrecB_ret
              rw [hdone_eq b0, hst_as, hsub_as, hsim_st_eq]
              exact ⟨fun hleft => by have := ihq_rec.1 hleft; omega,
                fun hright => by have := ihq_rec.2 hright; rw [hsub_as] at hsub_lt; omega⟩
            | some res =>
              cases hresI : I.result (I.stepObj p_act s_act b0 res) with
              | some _ =>
                change stK1.proc p_act = some inv at hq1; rw [hstK1_p, hres_sub] at hq1; dsimp only at hq1
                rw [hresI] at hq1; simp [Function.update_self] at hq1
              | none =>
                rcases inv with ⟨opId, op, loc⟩
                have hloc1 : loc = .outer (I.stepObj p_act s_act b0 res) := by
                  change stK1.proc p_act = some ⟨opId, op, loc⟩ at hq1; rw [hstK1_p, hres_sub] at hq1; dsimp only at hq1
                  rw [hresI] at hq1; simp [Function.update_self] at hq1; cases hq1; rfl
                subst hloc1; dsimp only [StepBoundItem]
                obtain ⟨recB, hrecB, hrecB_p, hrecB_ret, hsub_recs⟩ := hsub_ret res hres_sub
                obtain ⟨x, hx, hxid⟩ := inner_ret_matches_subDone I subNum subBase Sub
                  validTargetOp validSubOp ProcInv hinv_start hinv_loc hinv_obj hinv_valid
                  sched hs LB hLB hk_lt ha hpinv_act rfl ⟨recB, hrecB, hrecB_p, hrecB_ret, hsubK1_eq ▸ hsub_recs⟩
                  recB hrecB hrecB_p hrecB_ret
                have ihq_rec := (ihq recB hrecB hrecB_p hrecB_ret).2 ⟨x, hx, hxid⟩
                obtain ⟨invI1, hpI1, _⟩ := hsimK1.proc_outer p_act
                  ⟨opId, op, .outer (I.stepObj p_act s_act b0 res)⟩ (I.stepObj p_act s_act b0 res) hq1 rfl
                change simStK1.proc p_act = some invI1 at hpI1
                rw [hsim_st_eq] at hpI1; dsimp only [simStK] at hpI1; rw [hpI1] at ihq_rec; dsimp only at ihq_rec
                obtain ⟨_, _, _, hpB0, _⟩ := hexK.proc_inner p_act
                  ⟨_, _, .inner s_act b0 sub_act⟩ s_act b0 sub_act hpinv_act rfl
                have hsub_lt := hBSub_max b0 _ (hexK.sub_val b0) p_act (by rw [hpB0]; rfl)
                rw [hst_as, hsim_st_eq]; dsimp only [stK, simStK] at hsub_lt ihq_rec ⊢; omega
          · have hne : q ≠ p_act := fun h => hqp h.symm
            have hq0 : stK.proc q = some inv := by
              change stK1.proc q = some inv at hq1; rw [hstK1_p] at hq1
              cases hres_sub : (Sub b0).result sub' with
              | none => simp [hres_sub, Function.update_of_ne hne] at hq1; exact hq1
              | some res => simp only [hres_sub] at hq1; cases hresI : I.result (I.stepObj p_act s_act b0 res) <;>
                  simpa [hresI, Function.update_of_ne hne] using hq1
            have hst_as := hstK1_eq ▸ hcharC.2.1 p_act rfl hqp
            cases hloc : inv.localSt with
            | outer _ =>
              exact stepBoundItem_unchanged_outer I subNum subBase Sub st LB hloc (ihk q inv hq0)
                hst_as (by rw [hsim_st_eq])
            | inner _ b _ =>
              by_cases hb : b = b0
              · subst hb
                have hsub_recs : ∀ recB ∈ (execTrace (Sub b) (stK1.log.filterMap (subActionOf b))).records,
                    recB.proc = q → recB.retInfo = none →
                    ∃ recB0 ∈ (execTrace (Sub b) (stK.log.filterMap (subActionOf b))).records,
                      recB0.opId = recB.opId ∧ recB0.proc = q ∧ recB0.retInfo = none := by
                  intro recB hrecB hrecB_p hrecB_ret; cases hres_sub : (Sub b).result sub' with
                  | none =>
                    obtain ⟨_, _, invB0, hpB0, _⟩ := hexK.proc_inner p_act inv_act s_act b sub_act hpinv_act hloc_act
                    have hstillB : ((stepTrace (Sub b)
                        (execTrace (Sub b) (stK.log.filterMap (subActionOf b))) (.step p_act)).proc
                        p_act).isSome = true := by
                      obtain ⟨_, recBp, hrecBp, _, hpBp, _, hretBp⟩ :=
                        (traceInv_exec (Sub b) (validSubOp b) (hexK.sub_val b)).proc_active p_act invB0 hpB0
                      obtain ⟨recB1, hrecB1, _, hp1, hret1⟩ := hsub_stay hres_sub recBp hrecBp hretBp
                      obtain ⟨_, hsome1, _⟩ := (trace_record_history (Sub b) (validSubOp b)
                        (stK1.log.filterMap (subActionOf b)) (hexK1.sub_val b)).1 recB1 hrecB1 hret1
                      rw [hsubK1_eq] at hsome1; rw [hp1, hpBp] at hsome1; rw [hsome1]; rfl
                    rw [hsubK1_eq, subStep_noRet_records_eq (Sub b) _ p_act invB0 hpB0 hstillB] at hrecB
                    exact ⟨recB, hrecB, rfl, hrecB_p, hrecB_ret⟩
                  | some res =>
                    obtain ⟨recBp, _, _, _, hsub_recs⟩ := hsub_ret res hres_sub
                    rw [hsubK1_eq, hsub_recs, List.mem_map] at hrecB; rcases hrecB with ⟨recB0, hrecB0, heq⟩
                    by_cases hid0 : recB0.opId = recBp.opId
                    · rw [completeRec_eq_of_eq hid0] at heq; rw [← heq] at hrecB_ret; cases hrecB_ret
                    · rw [completeRec_eq_of_ne hid0] at heq; rw [← heq] at hrecB_p hrecB_ret
                      exact ⟨recB0, hrecB0, by rw [← heq], hrecB_p, hrecB_ret⟩
                exact stepBoundItem_unchanged_inner I subNum subBase Sub st LB hloc (ihk q inv hq0)
                  hst_as (by rw [hsim_st_eq]) (by rw [hsim_st_eq]) (hdone_eq b)
                  (hsubK1_eq ▸ hcharSub.2.1 p_act rfl hqp) hsub_recs
              · exact stepBoundItem_unchanged_inner I subNum subBase Sub st LB hloc (ihk q inv hq0)
                  hst_as (by rw [hsim_st_eq]) (by rw [hsim_st_eq]) (hdone_eq b) (by rw [hsub_ne_log b hb])
                  (fun r hr hp hret => ⟨r, by rw [hsub_ne_log b hb] at hr; exact hr, rfl, hp, hret⟩)
  have hfinal := hbound sched.length (Nat.le_refl _)
  rw [Option.isSome_iff_exists] at hpsome; rcases hpsome with ⟨inv, hpinv⟩
  have hpinv_take : (execTrace (composeImpl I subNum subBase Sub) (sched.take sched.length)).proc p = some inv := by
    simpa [st, List.take_length] using hpinv
  have hfin := hfinal p inv hpinv_take; have hsim_all := hsim sched.length (Nat.le_refl _)
  rcases inv with ⟨opId, op, loc⟩; cases loc with
  | outer s =>
    dsimp only [StepBoundItem] at hfin; rw [List.take_length] at hfin
    obtain ⟨invI, hpI, _⟩ := hsim_all.proc_outer p ⟨opId, op, .outer s⟩ s hpinv_take rfl
    have hlt_I := hBI _ hsim_all.validI p (by rw [hpI]; rfl)
    have hmul : ((execTrace I (simSchedPrefix I subNum subBase Sub st LB sched.length)).activeSteps p + 1) *
        (B_max + 1) ≤ B_I * (B_max + 1) := Nat.mul_le_mul_right (B_max + 1) hlt_I
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have : st.activeSteps p ≤ (execTrace I (simSchedPrefix I subNum subBase Sub st LB sched.length)).activeSteps p *
        (B_max + 1) := hfin; omega
  | inner s b sub =>
    dsimp only [StepBoundItem] at hfin; rw [List.take_length] at hfin; dsimp only [st] at hfin
    obtain ⟨recB, hrecB, hrecB_p, hrecB_ret, hbr⟩ :=
      hsim_all.proc_inner p ⟨opId, op, .inner s b sub⟩ s b sub hpinv_take rfl
    rw [List.take_length] at hrecB
    obtain ⟨_, _, _, hpB, _⟩ := hex.proc_inner p ⟨opId, op, .inner s b sub⟩ s b sub hpinv rfl
    have hsub_lt := hBSub_max b _ (hex.sub_val b) p (by rw [hpB]; rfl)
    have hfin_rec := hfin recB hrecB hrecB_p hrecB_ret
    rcases hbr with ⟨hleft, _, hpI, _⟩ | ⟨x, hx, hxid, hmatch⟩
    · have hmul : ((execTrace I (simSchedPrefix I subNum subBase Sub st LB sched.length)).activeSteps p + 1) *
          (B_max + 1) ≤ B_I * (B_max + 1) :=
        Nat.mul_le_mul_right (B_max + 1) (hBI _ hsim_all.validI p (by rw [hpI]; rfl))
      rw [Nat.add_mul, Nat.one_mul] at hmul; have h1 := hfin_rec.1 hleft; dsimp only [st] at hmul ⊢; omega
    · have h2 := hfin_rec.2 ⟨x, hx, hxid⟩; cases hresI : I.result (I.stepObj p s b x.2.resp) with
      | none =>
        rw [hresI] at hmatch; rcases hmatch with ⟨invI, hpI, _⟩; rw [hpI] at h2; dsimp only at h2
        have hmul : ((execTrace I (simSchedPrefix I subNum subBase Sub st LB sched.length)).activeSteps p + 1) *
            (B_max + 1) ≤ B_I * (B_max + 1) :=
          Nat.mul_le_mul_right (B_max + 1) (hBI _ hsim_all.validI p (by rw [hpI]; rfl))
        rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp only [st] at hmul ⊢; omega
      | some _ =>
        rw [hresI] at hmatch; rcases hmatch with ⟨hpI, _⟩; rw [hpI] at h2; dsimp only at h2; dsimp only [st] at ⊢; omega

/-- Bounded wait-free linearizable implementations compose hierarchically across layers. -/
theorem composeImpl_boundedWaitFreeLinImpl {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop) (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → I.State → Prop) (hinv_start : ∀ p op, validTargetOp p op → ProcInv p (I.startOp p op))
    (hinv_loc : ∀ p s, ProcInv p s → I.nextAct p s = none → ProcInv p (I.stepLocal p s))
    (hinv_obj : ∀ p s b r, ProcInv p s → ProcInv p (I.stepObj p s b r))
    (hinv_valid : ∀ p s b mop, ProcInv p s → I.nextAct p s = some ⟨b, mop⟩ → validSubOp b p mop)
    (hI : BoundedWaitFreeLinImpl I validTargetOp)
    (hSub : ∀ b : Fin midNum, BoundedWaitFreeLinImpl (Sub b) (validSubOp b)) :
    BoundedWaitFreeLinImpl (composeImpl I subNum subBase Sub) validTargetOp where
  linearizable := composeImpl_linearizable I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid hI.linearizable (fun b => (hSub b).linearizable)
  boundedWaitFree := composeImpl_boundedWaitFree I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid (fun b => (hSub b).linearizable)
    hI.boundedWaitFree (fun b => (hSub b).boundedWaitFree)


end BoundedWaitFreeComposition

/-! ## Section 2: Wait-Free Consensus Reduction -/

section WaitFreeConsensusReduction

/-- Returns `true` iff log entry `e` is an outer transition from `.outer _` by process `p`. -/
def isComposeOuterStep {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    {I : ObjImpl n midNum midObj Target} {subNum : Fin midNum → ℕ}
    {subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec}
    {Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b)}
    (p : Fin n) (e : StepLog (composeImpl I subNum subBase Sub)) : Bool :=
  match e with
  | .localStep _ _ q (.outer _) _ _ => decide (q = p)
  | _ => false

/-- Number of composed outer steps taken by process `p` in trace state `st`. -/
def composeOuterStepCount {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    {I : ObjImpl n midNum midObj Target} {subNum : Fin midNum → ℕ}
    {subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec}
    {Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b)}
    (st : ImplTraceState (composeImpl I subNum subBase Sub)) (p : Fin n) : ℕ :=
  st.log.countP (isComposeOuterStep p)

private theorem stepTrace_log_ext_aux {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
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

private def taggedBucketActions {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (k : ℕ) :
    List (ImplAction n Target × ℕ) :=
  let subRecs (b : Fin midNum) := (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records
  match st.log[k]? with
  | some (.invoke _ p op) => [(.invoke p op, k)]
  | some (.localStep _ _ p (.outer _) (.outer _) _) => [(.step p, k)]
  | some (.localStep _ _ _ (.outer _) (.inner _ b _) _) =>
    (subBucketEntries I subNum subBase Sub st LB b k).filterMap (fun x =>
      (findRecByOpId (subRecs b) x.2.opId).map (fun r =>
        (.step r.proc, subEntryStart I subNum subBase Sub st b x.2)))
  | _ => []

private theorem taggedBucketActions_map_fst {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (k : ℕ) :
    (taggedBucketActions I subNum subBase Sub st LB k).map Prod.fst =
      bucketActions I subNum subBase Sub st LB k := by
  dsimp only [taggedBucketActions, bucketActions]
  cases hlog : st.log[k]? with
  | none => rfl
  | some e =>
    cases e with
    | invoke _ _ _ => rfl
    | noop _ => rfl
    | objStep _ _ _ _ _ _ _ _ _ => rfl
    | localStep _ _ _ sb sa _ =>
      cases sb with
      | inner _ _ _ => rfl
      | outer _ =>
        cases sa with
        | outer _ => rfl
        | inner _ b _ =>
          dsimp only [subBucketActions]
          induction subBucketEntries I subNum subBase Sub st LB b k with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.filterMap_cons]
            cases findRecByOpId
                (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records x.2.opId with
            | none => exact ih
            | some r => simp [ih]

private theorem taggedBucketActions_tag_le {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (st : ImplTraceState (composeImpl I subNum subBase Sub))
    (LB : ∀ b : Fin midNum, List (LinEntry (midObj b))) (u : ℕ)
    {a : ImplAction n Target} {t : ℕ}
    (hm : (a, t) ∈ taggedBucketActions I subNum subBase Sub st LB u) : t ≤ u := by
  dsimp only [taggedBucketActions] at hm
  cases hlog : st.log[u]? with
  | none => rw [hlog] at hm; simp at hm
  | some e =>
    rw [hlog] at hm
    cases e with
    | invoke _ _ _ => simp at hm; exact hm.2.le
    | noop _ => simp at hm
    | objStep _ _ _ _ _ _ _ _ _ => simp at hm
    | localStep _ _ _ sb sa _ =>
      cases sb with
      | inner _ _ _ => simp at hm
      | outer _ =>
        cases sa with
        | outer _ => simp at hm; exact hm.2.le
        | inner _ b _ =>
          rcases List.mem_filterMap.1 hm with ⟨x, hx, hfx⟩
          cases hfd : findRecByOpId
              (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records x.2.opId with
          | none => rw [hfd] at hfx; cases hfx
          | some r =>
            rw [hfd] at hfx; cases hfx
            have hge := (attachScanMax_ge (subEntryStart I subNum subBase Sub st b) 0 (LB b)
              x (List.mem_filter.1 hx).1).2
            have hxu : x.1 = u := by simpa using (List.mem_filter.1 hx).2
            exact hxu ▸ hge

private theorem taggedBucketActions_mem_char {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    (u : ℕ) {a : ImplAction n Target} {t : ℕ}
    (hm : (a, t) ∈ taggedBucketActions I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB u) :
    let st := execTrace (composeImpl I subNum subBase Sub) sched
    (∃ p op, st.log[u]? = some (.invoke t p op) ∧ t = u) ∨
    (∃ t0 cId p s0 s1 ret, st.log[u]? =
      some (StepLog.localStep (I := composeImpl I subNum subBase Sub)
        t0 cId p (.outer s0) (.outer s1) ret) ∧ t = u) ∨
    (∃ (b : Fin midNum) (x : ℕ × LinEntry (midObj b)) (recB : OpRecord n (midObj b)),
      x ∈ taggedLBOf I subNum subBase Sub st LB b ∧ x.1 = u ∧
      recB ∈ (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records ∧
      recB.opId = x.2.opId ∧ subEntryStart I subNum subBase Sub st b x.2 = t ∧
      ∃ cId s0 sub0, st.log[t]? =
        some (StepLog.localStep (I := composeImpl I subNum subBase Sub)
          t cId recB.proc (.outer s0) (.inner s0 b sub0) none)) := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  dsimp only [taggedBucketActions] at hm
  cases hlog : st.log[u]? with
  | none => rw [hlog] at hm; simp at hm
  | some e =>
    rw [hlog] at hm
    cases e with
    | invoke t0 p op =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩
      have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid sched hs
      have ht_lt : t < st.log.length := (List.getElem?_eq_some_iff.1 hlog).1
      have hidx := (hex.comp_trace.log_indices t ht_lt).1
      rw [(List.getElem?_eq_some_iff.1 hlog).2] at hidx
      dsimp only [StepLog.stepIdx] at hidx
      exact Or.inl ⟨p, op, hidx ▸ hlog, rfl⟩
    | noop _ => simp at hm
    | objStep _ _ _ _ _ _ _ _ _ => simp at hm
    | localStep t0 cId p sb sa ret =>
      cases sb with
      | inner _ _ _ => simp at hm
      | outer s0 =>
        cases sa with
        | outer s1 =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          exact Or.inr (Or.inl ⟨t0, cId, p, s0, s1, ret, hlog, rfl⟩)
        | inner s1 b sub1 =>
          rcases List.mem_filterMap.1 hm with ⟨x, hx, hfx⟩
          cases hfd : findRecByOpId
              (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records x.2.opId with
          | none => rw [hfd] at hfx; cases hfx
          | some r =>
            rw [hfd] at hfx; cases hfx
            have hmem_tag : x ∈ taggedLBOf I subNum subBase Sub st LB b := (List.mem_filter.1 hx).1
            have hxu : x.1 = u := by simpa using (List.mem_filter.1 hx).2
            have hmem_lb : x.2 ∈ LB b := by
              rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b) 0 (LB b)]
              exact List.mem_map_of_mem hmem_tag
            have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
              hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b
            obtain ⟨recB, hrecB, hfind, hid, _, _, _, _, hlog_t⟩ := hbnd.1 x.2 hmem_lb
            exact Or.inr (Or.inr ⟨b, x, recB, hmem_tag, hxu, hrecB, hid, rfl, hlog_t⟩)

private theorem subEntryStart_inj_on_proc {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    (b : Fin midNum) {e1 e2 : LinEntry (midObj b)} (he1 : e1 ∈ LB b) (he2 : e2 ∈ LB b)
    {rec1 rec2 : OpRecord n (midObj b)}
    (hrec1 : rec1 ∈ (execTrace (Sub b)
      ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subActionOf b))).records)
    (hrec2 : rec2 ∈ (execTrace (Sub b)
      ((execTrace (composeImpl I subNum subBase Sub) sched).log.filterMap (subActionOf b))).records)
    (hid1 : rec1.opId = e1.opId) (hid2 : rec2.opId = e2.opId) (hproc : rec1.proc = rec2.proc)
    (hst_eq : subEntryStart I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) b e1 =
      subEntryStart I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) b e2) :
    e1 = e2 := by
  have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b
  obtain ⟨_, _, _, _, _, _, _, hlt1, _⟩ := hbnd.1 e1 he1
  obtain ⟨_, _, _, _, _, _, _, hlt2, _⟩ := hbnd.1 e2 he2
  obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.1 he1
  obtain ⟨j, hj, hrj⟩ := List.mem_iff_getElem.1 he2
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · have hlt_es := (List.pairwise_iff_getElem.1 hbnd.2.2) i j hi hj hij
      rec1 hrec1 rec2 hrec2 (hri.symm ▸ hid1) (hrj.symm ▸ hid2) hproc
    rw [hri, hrj] at hlt_es; omega
  · exact hri.symm.trans hrj
  · have hlt_es := (List.pairwise_iff_getElem.1 hbnd.2.2) j i hj hi hji
      rec2 hrec2 rec1 hrec1 (hrj.symm ▸ hid2) (hri.symm ▸ hid1) hproc.symm
    rw [hri, hrj] at hlt_es; omega

private theorem taggedBucketActions_flat_nodup {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    (k : ℕ) :
    (((List.range k).flatMap (taggedBucketActions I subNum subBase Sub
      (execTrace (composeImpl I subNum subBase Sub) sched) LB)).map Prod.snd).Nodup := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  have huniq : ∀ {u1 u2 : ℕ} {a1 a2 : ImplAction n Target} {t : ℕ},
      (a1, t) ∈ taggedBucketActions I subNum subBase Sub st LB u1 →
      (a2, t) ∈ taggedBucketActions I subNum subBase Sub st LB u2 → u1 = u2 := by
    intro u1 u2 a1 a2 t hm1 hm2
    have hc1 := taggedBucketActions_mem_char I subNum subBase Sub validTargetOp validSubOp ProcInv
      hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB u1 hm1
    have hc2 := taggedBucketActions_mem_char I subNum subBase Sub validTargetOp validSubOp ProcInv
      hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB u2 hm2
    rcases hc1 with ⟨_, _, h1, rfl⟩ | ⟨_, _, _, _, _, _, h1, rfl⟩ |
        ⟨b1, x1, rec1, hx1, rfl, hrec1, hid1, hst1, c1, s1, sub1, h1⟩ <;>
      rcases hc2 with ⟨_, _, h2, rfl⟩ | ⟨_, _, _, _, _, _, h2, rfl⟩ |
        ⟨b2, x2, rec2, hx2, rfl, hrec2, hid2, hst2, c2, s2, sub2, h2⟩
    · rfl
    · rw [h1] at h2; try cases h2
    · rw [h1] at h2; try cases h2
    · rw [h1] at h2; try cases h2
    · rfl
    · rw [h1] at h2; try cases h2
    · rw [h1] at h2; try cases h2
    · rw [h1] at h2; try cases h2
    · have hlog_eq := Option.some.inj (h1.symm.trans h2)
      have hproc : rec1.proc = rec2.proc := (StepLog.localStep.inj hlog_eq).2.2.1
      have hsa : (CompImplState.inner s1 b1 sub1 : CompImplState I subNum subBase Sub) =
          .inner s2 b2 sub2 := (StepLog.localStep.inj hlog_eq).2.2.2.2.1
      have hb : b1 = b2 := (CompImplState.inner.inj hsa).2.1
      subst hb
      have he1 : x1.2 ∈ LB b1 := by
        rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b1) 0 (LB b1)]
        exact List.mem_map_of_mem hx1
      have he2 : x2.2 ∈ LB b1 := by
        rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b1) 0 (LB b1)]
        exact List.mem_map_of_mem hx2
      have heq_e := subEntryStart_inj_on_proc I subNum subBase Sub validTargetOp validSubOp ProcInv
        hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b1 he1 he2 hrec1 hrec2 hid1 hid2 hproc
        (hst1.trans hst2.symm)
      have hm_nd : ((taggedLBOf I subNum subBase Sub st LB b1).map Prod.snd).Nodup := by
        cases hlb : LB b1 with
        | nil => simp [taggedLBOf, hlb, attachScanMax]
        | cons y0 ys =>
          simp only [taggedLBOf, hlb, attachScanMax_map_snd]
          rw [← hlb]; exact (hLB b1).nodup.of_map LinEntry.opId
      obtain ⟨i1, hi1, hxi1⟩ := List.mem_iff_getElem.1 hx1
      obtain ⟨i2, hi2, hxi2⟩ := List.mem_iff_getElem.1 hx2
      have hinj := List.nodup_iff_injective_getElem.1 hm_nd
      have hfin : (⟨i1, by simpa using hi1⟩ :
            Fin ((taggedLBOf I subNum subBase Sub st LB b1).map Prod.snd).length) =
          ⟨i2, by simpa using hi2⟩ := by
        apply hinj
        simp only [List.getElem_map]
        dsimp only [st] at hxi1 hxi2 ⊢
        rw [hxi1, hxi2]; exact heq_e
      have hi_eq : i1 = i2 := Fin.ext_iff.1 hfin
      subst hi_eq
      rw [← hxi1, ← hxi2]
  have hsingle : ∀ u : ℕ,
      ((taggedBucketActions I subNum subBase Sub st LB u).map Prod.snd).Nodup := by
    intro u
    dsimp only [taggedBucketActions]
    cases hlog : st.log[u]? with
    | none => simp
    | some e =>
      cases e with
      | invoke _ _ _ => simp
      | noop _ => simp
      | objStep _ _ _ _ _ _ _ _ _ => simp
      | localStep _ _ _ sb sa _ =>
        cases sb with
        | inner _ _ _ => simp
        | outer _ =>
          cases sa with
          | outer _ => simp
          | inner _ b _ =>
            dsimp only
            set entries := subBucketEntries I subNum subBase Sub st LB b u
            set subSt := execTrace (Sub b) (st.log.filterMap (subActionOf b))
            let f (x : ℕ × LinEntry (midObj b)) : Option ℕ :=
              (findRecByOpId subSt.records x.2.opId).map
                (fun _ => subEntryStart I subNum subBase Sub st b x.2)
            have hfmap : (entries.filterMap (fun x =>
                  (findRecByOpId subSt.records x.2.opId).map
                    (fun r => (@ImplAction.step n Target r.proc,
                      subEntryStart I subNum subBase Sub st b x.2)))).map Prod.snd =
                entries.filterMap f := by
              induction entries with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.filterMap_cons]
                cases hfd : findRecByOpId subSt.records x.2.opId with
                | none => simp only [Option.map, f, hfd]; exact ih
                | some r => simp only [Option.map, List.map_cons, f, hfd]; exact congrArg (_ :: ·) ih
            rw [hfmap]
            have hnd_e : (entries.map (fun x => x.2.opId)).Nodup := by
              have h1 : (taggedLBOf I subNum subBase Sub st LB b).map (fun x => x.2.opId) =
                  (LB b).map LinEntry.opId := by
                have hm := congrArg (List.map LinEntry.opId)
                  (attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b) 0 (LB b))
                rw [List.map_map] at hm; exact hm
              exact (h1 ▸ (hLB b).nodup).sublist (List.Sublist.map _ List.filter_sublist)
            refine list_nodup_filterMap_of_inj f (fun x => x.2.opId) entries hnd_e
              fun x hx y hy t hfx hfy => ?_
            have hmx : x.2 ∈ LB b := by
              rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b) 0 (LB b)]
              exact List.mem_map_of_mem (List.mem_filter.1 hx).1
            have hmy : y.2 ∈ LB b := by
              rw [← attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b) 0 (LB b)]
              exact List.mem_map_of_mem (List.mem_filter.1 hy).1
            have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
              hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b
            obtain ⟨recX, hrecX, hfdX, hidX, _, _, _, _, hlogX⟩ := hbnd.1 x.2 hmx
            obtain ⟨recY, hrecY, hfdY, hidY, _, _, _, _, hlogY⟩ := hbnd.1 y.2 hmy
            dsimp only [f] at hfx hfy; rw [hfdX] at hfx; rw [hfdY] at hfy
            have heq_t : subEntryStart I subNum subBase Sub st b x.2 =
                subEntryStart I subNum subBase Sub st b y.2 :=
              (Option.some.inj hfx).trans (Option.some.inj hfy).symm
            rcases hlogX with ⟨_, _, _, hlogX'⟩
            rcases hlogY with ⟨_, _, _, hlogY'⟩
            have heq_t' := heq_t
            dsimp only [st] at heq_t'
            rw [← heq_t'] at hlogY'
            have hproc_eq := (StepLog.localStep.inj (Option.some.inj (hlogX'.symm.trans hlogY'))).2.2.1
            have heq_e := subEntryStart_inj_on_proc I subNum subBase Sub validTargetOp validSubOp
              ProcInv hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b hmx hmy hrecX hrecY
              hidX hidY hproc_eq heq_t
            rw [heq_e]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.nodup_append]
    refine ⟨ih, by simpa using hsingle k, fun t1 ht1 t2 ht2 hteq => ?_⟩
    rcases List.mem_map.1 ht1 with ⟨⟨a1, t1'⟩, hm1, h1'⟩
    rcases List.mem_map.1 ht2 with ⟨⟨a2, t2'⟩, hm2, h2'⟩
    simp only [List.mem_flatMap, List.mem_range] at hm1 hm2
    rcases hm1 with ⟨u1, hu1, hmu1⟩
    rcases hm2 with ⟨u2, hu2, hmu2⟩
    have hu2k : u2 = k := by simp at hu2; exact hu2
    subst hu2k
    have htt : t1' = t2' := h1'.trans (hteq.trans h2'.symm)
    subst htt
    have hu_eq := huniq hmu1 hmu2
    omega

private theorem log_localStep_outer_proc {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    {t t0 cId : ℕ} {p : Fin n} {s0 : I.State}
    {sa : CompImplState I subNum subBase Sub} {ret : Option Target.Resp}
    (ht : t < sched.length)
    (hlog : (execTrace (composeImpl I subNum subBase Sub) sched).log[t]? =
      some (StepLog.localStep (I := composeImpl I subNum subBase Sub) t0 cId p (.outer s0) sa ret)) :
    sched[t] = .step p ∧
    ∃ inv, (execTrace (composeImpl I subNum subBase Sub) (sched.take t)).proc p = some inv ∧
      inv.localSt = .outer s0 := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  set stT := execTrace (composeImpl I subNum subBase Sub) (sched.take t)
  set stT1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (t + 1))
  obtain ⟨hk_log, _, htake_succ, hlog_take_succ, hstT1_eq, _⟩ := prefix_log_sync I subNum subBase Sub
    validTargetOp validSubOp ProcInv hinv_start hinv_loc hinv_obj hinv_valid sched hs ht
  have hsT1 := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (t + 1)
  have hact : ValidAction validTargetOp stT sched[t] := by
    rw [ValidSched, htake_succ, validScheduleFrom_append] at hsT1; exact hsT1.2.1
  have hlogT := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs t
  have hlogT1 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs (t + 1)
  cases ha : sched[t] with
  | invoke q op =>
    rw [ha] at hact hstT1_eq
    have hstep := stepTrace_invoke_none (composeImpl I subNum subBase Sub) stT q op hact.1
    have h1 := congrArg ImplTraceState.log (hstT1_eq.trans hstep)
    rw [hlogT1, hlogT, hlog_take_succ] at h1
    have heq := (List.cons.inj (List.append_cancel_left h1)).1
    rw [List.getElem?_eq_getElem hk_log, heq] at hlog; cases hlog
  | step q =>
    rw [ha] at hact hstT1_eq
    obtain ⟨inv, hpinv⟩ := Option.isSome_iff_exists.1 hact
    cases hna : (composeImpl I subNum subBase Sub).nextAct q inv.localSt with
    | some act =>
      have hstep := stepTrace_step_some_act (composeImpl I subNum subBase Sub)
        stT q inv hpinv act.1 act.2 hna
      have h1 := congrArg ImplTraceState.log (hstT1_eq.trans hstep)
      rw [hlogT1, hlogT, hlog_take_succ] at h1
      have heq := (List.cons.inj (List.append_cancel_left h1)).1
      rw [List.getElem?_eq_getElem hk_log, heq] at hlog; cases hlog
    | none =>
      have hstep := stepTrace_step_none_act (composeImpl I subNum subBase Sub) stT q inv hpinv hna
      have h1 := congrArg ImplTraceState.log (hstT1_eq.trans hstep)
      rw [hlogT1, hlogT, hlog_take_succ] at h1
      have heq := (List.cons.inj (List.append_cancel_left h1)).1
      rw [List.getElem?_eq_getElem hk_log, heq] at hlog
      have hinj := StepLog.localStep.inj (Option.some.inj hlog)
      exact ⟨congrArg ImplAction.step hinj.2.2.1, inv, hinj.2.2.1 ▸ hpinv, hinj.2.2.2.1⟩

private theorem composeOuterStepCount_take_eq {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validTargetOp : Fin n → Target.Op → Prop)
    (sched : List (ImplAction n Target))
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched)
    (p : Fin n) {k : ℕ} (hk : k ≤ sched.length) :
    composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched.take k)) p =
      ((List.range k).filter (fun t =>
        match (execTrace (composeImpl I subNum subBase Sub) sched).log[t]? with
        | some e => isComposeOuterStep p e
        | none => false)).length := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  have hex := traceInv_exec (composeImpl I subNum subBase Sub) validTargetOp hs
  have hlen : st.log.length = sched.length := by
    rw [← hex.stepIdx_eq_log_len]
    simpa [st, execTrace, initTraceState] using
      execTraceFrom_stepIdx (composeImpl I subNum subBase Sub) (initTraceState _) sched
  have hlogK := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs k
  dsimp only [composeOuterStepCount]; rw [hlogK]
  clear hlogK
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_log : k < st.log.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk_log, List.range_succ,
      List.filter_append, List.length_append]
    dsimp only [Option.toList]
    rw [List.countP_append, List.countP_cons, List.countP_nil, ih (Nat.le_of_lt hk)]
    simp only [List.filter_cons, List.filter_nil, List.getElem?_eq_getElem hk_log]
    cases isComposeOuterStep p st.log[k] <;> simp

/-- Prefix-witness characterization of simulated `I`-schedules for `composeImpl` executions:
each bucket prefix `simK` of length `≤ k` is valid, preserves `.outer` local states, and
captures all but at most one outer step of each process `p`. -/
theorem composeImpl_sim_prefix_witness {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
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
    (hlinSub : ∀ b : Fin midNum, LinearizableImpl (Sub b) (validSubOp b))
    (sched : List (ImplAction n Target))
    (hs : ValidSched (composeImpl I subNum subBase Sub) validTargetOp sched) :
    ∃ buckets : List (List (ImplAction n Target)),
      buckets.length = sched.length ∧
      ∀ k ≤ sched.length,
        let stK := execTrace (composeImpl I subNum subBase Sub) (sched.take k)
        let simK := (buckets.take k).flatten
        let simStK := execTrace I simK
        ValidSched I validTargetOp simK ∧
        simK.length ≤ k ∧
        (∀ p inv s, stK.proc p = some inv → inv.localSt = .outer s →
          ∃ invI, simStK.proc p = some invI ∧ invI.op = inv.op ∧ invI.localSt = s) ∧
        (∀ p, composeOuterStepCount stK p - 1 ≤
          simK.countP (fun a => match a with | .step q => decide (q = p) | .invoke _ _ => false)) := by
  set st := execTrace (composeImpl I subNum subBase Sub) sched
  have hex := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs
  let LB : ∀ b : Fin midNum, List (LinEntry (midObj b)) := fun b => Classical.choose (hlinSub b _ (hex.sub_val b))
  have hLB : ∀ b : Fin midNum, IsLinearization (midObj b) (st.log.filterMap (subActionOf b)).length
      (execTrace (Sub b) (st.log.filterMap (subActionOf b))).records (LB b) :=
    fun b => Classical.choose_spec (hlinSub b _ (hex.sub_val b))
  have hsim := composeImpl_simulation I subNum subBase Sub validTargetOp validSubOp ProcInv
    hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB
  refine ⟨(List.range sched.length).map (bucketActions I subNum subBase Sub st LB), by simp, ?_⟩
  intro k hk
  have htake_eq : ((List.range sched.length).map
        (bucketActions I subNum subBase Sub st LB) |>.take k).flatten =
      simSchedPrefix I subNum subBase Sub st LB k := by
    rw [← List.map_take]
    have hrt : (List.range sched.length).take k = List.range k := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hk]
      · intro i hi1 hi2; simp at hi2; simp
    have hflat : ∀ (l : List ℕ) (fn : ℕ → List (ImplAction n Target)),
        (l.map fn).flatten = l.flatMap fn := fun l fn => by
      induction l <;> simp [*]
    rw [hrt, hflat]; rfl
  rw [htake_eq]
  have hsimK := hsim k hk
  refine ⟨hsimK.validI, ?_, ?_, ?_⟩
  · have hflat_fst : simSchedPrefix I subNum subBase Sub st LB k =
        ((List.range k).flatMap (taggedBucketActions I subNum subBase Sub st LB)).map Prod.fst := by
      simp only [simSchedPrefix, List.map_flatMap]
      congr 1; funext u; exact (taggedBucketActions_map_fst I subNum subBase Sub st LB u).symm
    rw [hflat_fst, List.length_map, ← List.length_map Prod.snd]
    have hnd := taggedBucketActions_flat_nodup I subNum subBase Sub validTargetOp validSubOp ProcInv
      hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB k
    have hsub : (((List.range k).flatMap (taggedBucketActions I subNum subBase Sub st LB)).map Prod.snd) ⊆
        List.range k := by
      intro t ht
      rcases List.mem_map.1 ht with ⟨⟨a, t'⟩, hm, rfl⟩
      rcases List.mem_flatMap.1 hm with ⟨u, hu, hmu⟩
      rw [List.mem_range] at hu ⊢
      exact Nat.lt_of_le_of_lt (taggedBucketActions_tag_le I subNum subBase Sub st LB u hmu) hu
    simpa [List.length_range] using List.Nodup.length_le_of_subset hnd hsub
  · intro p inv s hpinv hloc
    obtain ⟨invI, hpI, _, hopI, hlocI⟩ := hsimK.proc_outer p inv s hpinv hloc
    exact ⟨invI, hpI, hopI, hlocI⟩
  · intro p
    rw [composeOuterStepCount_take_eq I subNum subBase Sub validTargetOp sched hs p hk]
    let outerPred (t : ℕ) : Bool :=
      match st.log[t]? with | some e => isComposeOuterStep p e | none => false
    let S := (List.range k).filter outerPred
    let isStepP (a : ImplAction n Target) : Bool :=
      match a with | .step q => decide (q = p) | .invoke _ _ => false
    let tagged := (List.range k).flatMap (taggedBucketActions I subNum subBase Sub st LB)
    have hflat_fst : simSchedPrefix I subNum subBase Sub st LB k = tagged.map Prod.fst := by
      simp only [simSchedPrefix, tagged, List.map_flatMap]
      congr 1; funext u; exact (taggedBucketActions_map_fst I subNum subBase Sub st LB u).symm
    rw [hflat_fst]
    have hcount_eq : (tagged.map Prod.fst).countP isStepP =
        ((tagged.filter (fun ap => isStepP ap.1)).map Prod.snd).length := by
      rw [List.length_map, List.countP_eq_length_filter, List.filter_map, List.length_map]; rfl
    rw [hcount_eq]
    cases hS : S with
    | nil =>
      change S.length - 1 ≤ _
      rw [hS]; simp
    | cons t0 rest =>
      have hlen_drop : S.length - 1 = S.dropLast.length := by rw [List.length_dropLast]
      rw [hlen_drop]
      have hnd_drop : S.dropLast.Nodup :=
        ((@List.nodup_range k).filter outerPred).sublist (List.dropLast_sublist S)
      have hnd_snd : ((tagged.filter (fun ap => isStepP ap.1)).map Prod.snd).Nodup :=
        (taggedBucketActions_flat_nodup I subNum subBase Sub validTargetOp validSubOp ProcInv
          hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB k).sublist
          (List.Sublist.map _ List.filter_sublist)
      refine List.Nodup.length_le_of_subset hnd_drop fun t ht => ?_
      have ht_S : t ∈ S := (List.dropLast_sublist S).subset ht
      have hne_nil : S ≠ [] := by rw [hS]; exact List.cons_ne_nil _ _
      have hlast_mem : S.getLast hne_nil ∈ S := List.getLast_mem hne_nil
      have hpair_S : List.Pairwise (· < ·) S :=
        List.pairwise_lt_range.filter outerPred
      have hlt_last : t < S.getLast hne_nil := by
        have happ := List.dropLast_append_getLast hne_nil
        have hpair_app : List.Pairwise (· < ·) (S.dropLast ++ [S.getLast hne_nil]) := by
          rw [happ]; exact hpair_S
        exact (List.pairwise_append.1 hpair_app).2.2 t ht _ List.mem_cons_self
      set t2 := S.getLast hne_nil
      have ht_mem_range : t ∈ List.range k := (List.mem_filter.1 ht_S).1
      have ht2_mem_range : t2 ∈ List.range k := (List.mem_filter.1 hlast_mem).1
      have ht_lt_k : t < k := List.mem_range.1 ht_mem_range
      have ht2_lt_k : t2 < k := List.mem_range.1 ht2_mem_range
      have hpred_t : outerPred t = true := (List.mem_filter.1 ht_S).2
      have hpred_t2 : outerPred t2 = true := (List.mem_filter.1 hlast_mem).2
      have hlen_st : st.log.length = sched.length := by
        rw [← hex.comp_trace.stepIdx_eq_log_len]
        simpa [st, execTrace, initTraceState] using
          execTraceFrom_stepIdx (composeImpl I subNum subBase Sub) (initTraceState _) sched
      have ht_log : t < st.log.length := by omega
      have ht2_log : t2 < st.log.length := by omega
      dsimp only [outerPred] at hpred_t hpred_t2
      rw [List.getElem?_eq_getElem ht_log] at hpred_t
      rw [List.getElem?_eq_getElem ht2_log] at hpred_t2
      have hmem_pair : (.step p, t) ∈ tagged := by
        cases hlog_t : st.log[t] with
        | invoke _ _ _ => rw [hlog_t] at hpred_t; cases hpred_t
        | noop _ => rw [hlog_t] at hpred_t; cases hpred_t
        | objStep _ _ _ _ _ _ _ _ _ => rw [hlog_t] at hpred_t; cases hpred_t
        | localStep t0' cId p' sb sa ret =>
          rw [hlog_t] at hpred_t
          cases sb with
          | inner _ _ _ => cases hpred_t
          | outer s0 =>
            simp only [isComposeOuterStep, decide_eq_true_eq] at hpred_t
            rw [hpred_t] at hlog_t
            have hshape := hex.log_shape _ (hlog_t ▸ List.getElem_mem ht_log)
            cases sa with
            | outer s1 =>
              refine List.mem_flatMap.2 ⟨t, ht_mem_range, ?_⟩
              simp [taggedBucketActions, List.getElem?_eq_getElem ht_log, hlog_t]
            | inner s1 b0 sub1 =>
              dsimp only [compLogShape] at hshape
              rcases hshape with ⟨_, _, mop, hna, _⟩
              have ht_sched : t < sched.length := by omega
              have ht2_sched : t2 < sched.length := by omega
              obtain ⟨ha_t, invT, hpinvT, hlocT⟩ := log_localStep_outer_proc I subNum subBase Sub
                validTargetOp validSubOp ProcInv hinv_start hinv_loc hinv_obj hinv_valid sched hs
                ht_sched (by rw [List.getElem?_eq_getElem ht_log, hlog_t])
              have hlog_t2_outer : ∃ t2' cId2 s2 sa2 ret2, st.log[t2]? =
                  some (StepLog.localStep (I := composeImpl I subNum subBase Sub)
                    t2' cId2 p (.outer s2) sa2 ret2) := by
                cases h2 : st.log[t2] with
                | invoke _ _ _ => rw [h2] at hpred_t2; cases hpred_t2
                | noop _ => rw [h2] at hpred_t2; cases hpred_t2
                | objStep _ _ _ _ _ _ _ _ _ => rw [h2] at hpred_t2; cases hpred_t2
                | localStep a1 a2 q2 sb2 sa2 ret2 =>
                  rw [h2] at hpred_t2
                  cases sb2 with
                  | inner _ _ _ => cases hpred_t2
                  | outer s2 =>
                    simp only [isComposeOuterStep, decide_eq_true_eq] at hpred_t2
                    rw [hpred_t2] at h2
                    exact ⟨a1, a2, s2, sa2, ret2, by rw [List.getElem?_eq_getElem ht2_log, h2]⟩
              rcases hlog_t2_outer with ⟨_, _, s2, _, _, hlog_t2⟩
              obtain ⟨_, invT2, hpinvT2, hlocT2⟩ := log_localStep_outer_proc I subNum subBase Sub
                validTargetOp validSubOp ProcInv hinv_start hinv_loc hinv_obj hinv_valid sched hs
                ht2_sched hlog_t2
              set stT := execTrace (composeImpl I subNum subBase Sub) (sched.take t)
              set stT1 := execTrace (composeImpl I subNum subBase Sub) (sched.take (t + 1))
              set stT2 := execTrace (composeImpl I subNum subBase Sub) (sched.take t2)
              have hsT := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs t
              have hsT1 := validScheduleFrom_take (composeImpl I subNum subBase Sub)
                validTargetOp sched hs (t + 1)
              have hsT2 := validScheduleFrom_take (composeImpl I subNum subBase Sub) validTargetOp sched hs t2
              have hexT := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
                hinv_start hinv_loc hinv_obj hinv_valid (sched.take t) hsT
              have hexT2 := extractInv_exec I subNum subBase Sub validTargetOp validSubOp ProcInv
                hinv_start hinv_loc hinv_obj hinv_valid (sched.take t2) hsT2
              obtain ⟨_, _, htake_succT, hlog_take_succT, hstT1_eqT, hstepIdxT⟩ :=
                prefix_log_sync I subNum subBase Sub validTargetOp validSubOp ProcInv
                  hinv_start hinv_loc hinv_obj hinv_valid sched hs ht_sched
              have hlogT := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs t
              have hlogT1 := execTrace_log_take (composeImpl I subNum subBase Sub)
                validTargetOp sched hs (t + 1)
              have hlogT2 := execTrace_log_take (composeImpl I subNum subBase Sub) validTargetOp sched hs t2
              have hlog_eq_T : st.log[t] = StepLog.localStep (I := composeImpl I subNum subBase Sub)
                  t invT.opId p (.outer s0) (.inner s0 b0 ((Sub b0).startOp p mop)) none := by
                have hstepC := (compose_step_outer_some I subNum subBase Sub
                  stT p invT s0 b0 mop hpinvT hlocT hna).2
                have h1 : stT1.log = stT.log ++ [StepLog.localStep (I := composeImpl I subNum subBase Sub)
                    t invT.opId p (.outer s0) (.inner s0 b0 ((Sub b0).startOp p mop)) none] := by
                  dsimp only [stT1, stT]
                  rw [hstT1_eqT, ha_t, hstepC, hstepIdxT]
                rw [hlogT1, hlogT, hlog_take_succT] at h1
                exact (List.cons.inj (List.append_cancel_left h1)).1
              have hsub_log_b0 : stT1.log.filterMap (subActionOf b0) =
                  stT.log.filterMap (subActionOf b0) ++ [.invoke p mop] := by
                dsimp only [stT1, stT]
                rw [hlogT1, hlogT, hlog_take_succT, list_filterMap_append, List.filterMap_cons, hlog_eq_T]
                simp [subActionOf, hna]
              have htimes_b0 : stT1.log.filterMap (subTimeOf b0) =
                  stT.log.filterMap (subTimeOf b0) ++ [t] := by
                dsimp only [stT1, stT]
                rw [hlogT1, hlogT, hlog_take_succT, list_filterMap_append, List.filterMap_cons, hlog_eq_T]
                simp [subTimeOf, subActionOf, hna]; rfl
              set subStT := execTrace (Sub b0) (stT.log.filterMap (subActionOf b0))
              set subStT1 := execTrace (Sub b0) (stT1.log.filterMap (subActionOf b0))
              set subStT2 := execTrace (Sub b0) (stT2.log.filterMap (subActionOf b0))
              set subSt := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
              have hsub_recs1 : subStT1.records = subStT.records ++
                  [{ opId := subStT.stepIdx, proc := p, op := mop,
                     startTime := subStT.stepIdx, retInfo := none }] := by
                dsimp only [subStT1, subStT, execTrace]; rw [hsub_log_b0, execTraceFrom_append]
                exact congrArg ImplTraceState.records
                  (stepTrace_invoke_none (Sub b0) subStT p mop ((hexT.proc_outer p invT s0 hpinvT hlocT).2 b0))
              have ht1_le_t2 : t + 1 ≤ t2 := hlt_last
              have hlog_t1_t2 : stT2.log = stT1.log ++ (st.log.take t2).drop (t + 1) := by
                rw [hlogT2, hlogT1]
                have := List.take_append_drop (t + 1) (st.log.take t2)
                rw [List.take_take, Nat.min_eq_left ht1_le_t2] at this; exact this.symm
              have hsched_t1_t2 : stT2.log.filterMap (subActionOf b0) =
                  stT1.log.filterMap (subActionOf b0) ++
                  ((st.log.take t2).drop (t + 1)).filterMap (subActionOf b0) := by
                conv_lhs => rw [hlog_t1_t2]
                exact list_filterMap_append _ _ _
              rcases (execTrace_prefix_records_sync (Sub b0) (validSubOp b0)
                  (stT1.log.filterMap (subActionOf b0))
                  (((st.log.take t2).drop (t + 1)).filterMap (subActionOf b0))
                  (by rw [← hsched_t1_t2]; exact hexT2.sub_val b0)).2 _
                  (by rw [hsub_recs1]; exact List.mem_append_right _ List.mem_cons_self) with
                ⟨recB_t2, hrecB_t2, h2_id, h2_p, _, h2_st, _⟩
              rw [← hsched_t1_t2] at hrecB_t2
              have hsub_trT2 := traceInv_exec (Sub b0) (validSubOp b0) (hexT2.sub_val b0)
              have hret_t2 : ∃ kr r, recB_t2.retInfo = some (kr, r) := by
                cases hri : recB_t2.retInfo with
                | some val => exact ⟨val.1, val.2, rfl⟩
                | none =>
                  obtain ⟨invB, hinvB, _⟩ := (trace_record_history (Sub b0) (validSubOp b0)
                    (stT2.log.filterMap (subActionOf b0)) (hexT2.sub_val b0)).1 recB_t2 hrecB_t2 hri
                  rw [h2_p] at hinvB
                  rw [(hexT2.proc_outer p invT2 s2 hpinvT2 hlocT2).2 b0] at hinvB; cases hinvB
              rcases hret_t2 with ⟨kr, r, hkr_ret⟩
              have hlog_t2_full : st.log = stT2.log ++ st.log.drop t2 := by
                rw [hlogT2]; exact (List.take_append_drop t2 st.log).symm
              have hsched_t2_full : st.log.filterMap (subActionOf b0) =
                  stT2.log.filterMap (subActionOf b0) ++ (st.log.drop t2).filterMap (subActionOf b0) := by
                conv_lhs => rw [hlog_t2_full]
                exact list_filterMap_append _ _ _
              rcases (execTrace_prefix_records_sync (Sub b0) (validSubOp b0)
                  (stT2.log.filterMap (subActionOf b0))
                  ((st.log.drop t2).filterMap (subActionOf b0))
                  (by rw [← hsched_t2_full]; exact hex.sub_val b0)).2 recB_t2 hrecB_t2 with
                ⟨recB_full, hrecB_full, hf_id, hf_p, _, hf_st, hf_ret⟩
              rw [← hsched_t2_full] at hrecB_full
              have hfull_ret := hf_ret kr r hkr_ret
              have hin_lb := (hLB b0).completed_included recB_full hrecB_full (by simp [hfull_ret])
              rcases List.mem_map.1 hin_lb with ⟨e, he, he_id⟩
              have htag_snd := attachScanMax_map_snd (subEntryStart I subNum subBase Sub st b0) 0 (LB b0)
              have hx_mem : ∃ x ∈ taggedLBOf I subNum subBase Sub st LB b0, x.2 = e := by
                rw [← htag_snd] at he; rcases List.mem_map.1 he with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
              rcases hx_mem with ⟨x, hx, rfl⟩
              have hbnd := subEntry_bounds I subNum subBase Sub validTargetOp validSubOp ProcInv
                hinv_start hinv_loc hinv_obj hinv_valid sched hs LB hLB b0
              obtain ⟨recBf2, hrecBf2, hfind, hid_f2, _, _, _, _, _⟩ := hbnd.1 x.2 he
              have hsub_tr := traceInv_exec (Sub b0) (validSubOp b0) (hex.sub_val b0)
              have hreq_f : recBf2 = recB_full :=
                opRecord_eq_of_opId_eq hsub_tr.records_nodup hrecBf2 hrecB_full (hid_f2.trans he_id)
              have htm := subTime_full_getElem?_eq I subNum subBase Sub validTargetOp sched hs b0 t htimes_b0
              have hstart_t : subEntryStart I subNum subBase Sub st b0 x.2 = t := by
                dsimp only [subEntryStart]
                change (match findRecByOpId subSt.records x.2.opId with
                  | some recB => (st.log.filterMap (subTimeOf b0))[recB.startTime]?.getD 0 | none => 0) = t
                rw [hfind, hreq_f]; dsimp only; rw [hf_st, h2_st]; dsimp only; rw [htm]; rfl
              have hkr_len2 : kr < (stT2.log.filterMap (subTimeOf b0)).length := by
                rw [subTimes_length_eq]
                have hlen2 : (stT2.log.filterMap (subActionOf b0)).length = subStT2.stepIdx := by
                  symm; simpa [subStT2, execTrace, initTraceState] using
                    execTraceFrom_stepIdx (Sub b0) (initTraceState (Sub b0))
                      (stT2.log.filterMap (subActionOf b0))
                rw [hlen2]; exact ((hsub_trT2.records_bounds recB_t2 hrecB_t2).2.2.2 kr r hkr_ret).2
              have htimes_t2_full : st.log.filterMap (subTimeOf b0) =
                  stT2.log.filterMap (subTimeOf b0) ++ (st.log.drop t2).filterMap (subTimeOf b0) := by
                conv_lhs => rw [hlog_t2_full]
                exact list_filterMap_append _ _ _
              have htRet_mem : (stT2.log.filterMap (subTimeOf b0))[kr] ∈
                  stT2.log.filterMap (subTimeOf b0) := List.getElem_mem hkr_len2
              have htRet_lt_t2 : (stT2.log.filterMap (subTimeOf b0))[kr] < t2 := by
                have hlt := (hexT2.subTimes_lt b0).2 _ htRet_mem
                have hidx2 : stT2.stepIdx = t2 := by
                  rw [hexT2.comp_trace.stepIdx_eq_log_len, hlogT2, List.length_take, Nat.min_eq_left ht2_log.le]
                dsimp only [stT2] at hlt hidx2 ⊢
                rw [hidx2] at hlt; exact hlt
              have hend_lt_k : subEntryEnd I subNum subBase Sub st b0 x.2 < k := by
                dsimp only [subEntryEnd]
                change (match findRecByOpId subSt.records x.2.opId with
                  | some recB => match recB.retInfo with
                    | some (kr, _) => (st.log.filterMap (subTimeOf b0))[kr]?.getD st.stepIdx
                    | none => st.stepIdx
                  | none => st.stepIdx) < k
                rw [hfind, hreq_f]; dsimp only; rw [hfull_ret]; dsimp only
                rw [htimes_t2_full, List.getElem?_append_left hkr_len2, List.getElem?_eq_getElem hkr_len2]
                simp only [Option.getD_some]; exact Nat.lt_trans htRet_lt_t2 ht2_lt_k
              have hx_lt_end : x.1 < subEntryEnd I subNum subBase Sub st b0 x.2 := by
                apply attachScanMax_lt_end (subEntryStart I subNum subBase Sub st b0)
                  (subEntryEnd I subNum subBase Sub st b0) 0 (LB b0)
                · intro j hj; obtain ⟨_, _, _, _, _, _, h0, h1, _⟩ := hbnd.1 (LB b0)[j] (List.getElem_mem hj)
                  exact Nat.lt_trans h0 h1
                · exact hbnd.2.1
                · exact hx
              have hx1_lt_k : x.1 < k := Nat.lt_trans hx_lt_end hend_lt_k
              have hx1_in : x.1 ∈ List.range k := List.mem_range.2 hx1_lt_k
              have hex_y : ∃ y ∈ LB b0, x.1 = subEntryStart I subNum subBase Sub st b0 y := by
                cases hlb0 : LB b0 with
                | nil => rw [hlb0] at he; cases he
                | cons y0 ys =>
                  have htag : taggedLBOf I subNum subBase Sub st LB b0 =
                      (subEntryStart I subNum subBase Sub st b0 y0, y0) ::
                        attachScanMax (subEntryStart I subNum subBase Sub st b0)
                          (subEntryStart I subNum subBase Sub st b0 y0) ys := by
                    simp [taggedLBOf, hlb0, attachScanMax]
                  rw [htag, List.mem_cons] at hx
                  rcases hx with rfl | hx'
                  · exact ⟨y0, List.mem_cons_self, rfl⟩
                  · obtain ⟨y, hy, hx1_eq⟩ := attachScanMax_fst_mem (subEntryStart I subNum subBase Sub st b0)
                        (subEntryStart I subNum subBase Sub st b0 y0) ys
                        (fun z => ∃ y ∈ y0 :: ys, z = subEntryStart I subNum subBase Sub st b0 y)
                        ⟨y0, List.mem_cons_self, rfl⟩ (fun z hz => ⟨z, List.mem_cons_of_mem _ hz, rfl⟩) x hx'
                    exact ⟨y, hy, hx1_eq⟩
              rcases hex_y with ⟨y, hy, hx1_eq⟩
              obtain ⟨recY, _, _, _, _, _, _, _, cIdY, s0Y, sub0Y, hlog_y⟩ := hbnd.1 y hy
              rw [← hx1_eq] at hlog_y
              have hbucket_x1 : (.step p, t) ∈ taggedBucketActions I subNum subBase Sub st LB x.1 := by
                dsimp only [taggedBucketActions]; rw [hlog_y]; dsimp only
                refine List.mem_filterMap.2 ⟨x, List.mem_filter.2 ⟨hx, by simp⟩, ?_⟩
                rw [hfind, hreq_f]; dsimp only [Option.map]; rw [hf_p, h2_p, hstart_t]
              exact List.mem_flatMap.2 ⟨x.1, hx1_in, hbucket_x1⟩
      exact List.mem_map.2 ⟨(.step p, t), List.mem_filter.2 ⟨hmem_pair, by simp [isStepP]⟩, rfl⟩

private inductive CompDetMatch {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Input Output : Type}
    (A : DetAlgo n midNum midObj Input Output) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (inp : Fin n → Input) :
    CompDetAlgoState A subNum subBase Sub →
    CompImplState (detAlgoAsObjImpl A inp) subNum subBase Sub → Prop where
  | outer (s : A.State) : CompDetMatch A subNum subBase Sub inp (.outer s) (.outer s)
  | inner (s : A.State) (b : Fin midNum) (sub : (Sub b).State) (hnd : A.decided s = none) :
    CompDetMatch A subNum subBase Sub inp (.inner s b sub) (.inner s b sub)

private theorem composeDetAlgo_initSched_sync {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Input Output : Type} (A : DetAlgo n midNum midObj Input Output)
    (subNum : Fin midNum → ℕ) (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (inp : Fin n → Input) :
    let I := detAlgoAsObjImpl A inp
    let C0 := (composeDetAlgoWithImpl A subNum subBase Sub).initConfig inp
    let initSched : List (ImplAction n unitObjSpec) :=
      (List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ())
    let st0 := execTrace (composeImpl I subNum subBase Sub) initSched
    ValidSched (composeImpl I subNum subBase Sub) (fun _ _ => True) initSched ∧
    st0.baseVal = C0.objVal ∧
    ∀ p : Fin n, ∃ inv, st0.proc p = some inv ∧
      CompDetMatch A subNum subBase Sub inp (C0.procState p) inv.localSt := by
  intro I C0 initSched st0
  have hprefix : ∀ (ps : List (Fin n)) (st : ImplTraceState (composeImpl I subNum subBase Sub)),
      ps.Nodup → (∀ p ∈ ps, st.proc p = none) → st.baseVal = C0.objVal →
      ValidScheduleFrom (composeImpl I subNum subBase Sub) (fun _ _ => True)
        st (ps.map (fun p => @ImplAction.invoke n unitObjSpec p ())) ∧
      (execTraceFrom (composeImpl I subNum subBase Sub) st
        (ps.map (fun p => @ImplAction.invoke n unitObjSpec p ()))).baseVal = C0.objVal ∧
      (∀ p ∈ ps, ∃ inv, (execTraceFrom (composeImpl I subNum subBase Sub) st
          (ps.map (fun p => @ImplAction.invoke n unitObjSpec p ()))).proc p = some inv ∧
        inv.localSt = .outer (A.initState p (inp p))) ∧
      (∀ q ∉ ps, (execTraceFrom (composeImpl I subNum subBase Sub) st
          (ps.map (fun p => @ImplAction.invoke n unitObjSpec p ()))).proc q = st.proc q) := by
    intro ps
    induction ps with
    | nil =>
      intro st _ _ hbv
      exact ⟨by simp [ValidScheduleFrom], hbv, fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
    | cons p rest ih =>
      intro st hnd hnone hbv
      simp only [List.nodup_cons] at hnd
      have hp_none := hnone p List.mem_cons_self
      have hstep := stepTrace_invoke_none (composeImpl I subNum subBase Sub) st p (() : unitObjSpec.Op) hp_none
      have hnone' : ∀ q ∈ rest,
          (stepTrace (composeImpl I subNum subBase Sub) st
            (@ImplAction.invoke n unitObjSpec p ())).proc q = none := by
        intro q hq; rw [hstep]; dsimp only
        have hqp : q ≠ p := fun heq => hnd.1 (heq ▸ hq)
        rw [Function.update_of_ne hqp]; exact hnone q (List.mem_cons_of_mem _ hq)
      have hbv' : (stepTrace (composeImpl I subNum subBase Sub) st
          (@ImplAction.invoke n unitObjSpec p ())).baseVal = C0.objVal := by
        rw [hstep]; exact hbv
      obtain ⟨hv_r, hbv_r, hmem_r, hnot_r⟩ := ih _ hnd.2 hnone' hbv'
      refine ⟨⟨⟨hp_none, trivial⟩, hv_r⟩, hbv_r, fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hqr
        · rw [List.map_cons, execTraceFrom.eq_def, hnot_r q hnd.1, hstep]; dsimp only
          exact ⟨⟨st.stepIdx, (() : unitObjSpec.Op), (composeImpl I subNum subBase Sub).startOp q ()⟩,
            by simp [Function.update_self], rfl⟩
        · exact hmem_r q hqr
      · rw [List.map_cons, execTraceFrom.eq_def, hnot_r q fun h => hq (List.mem_cons_of_mem _ h), hstep]
        dsimp only
        have hqp : q ≠ p := fun heq => hq (heq ▸ List.mem_cons_self)
        rw [Function.update_of_ne hqp]
  obtain ⟨hv, hbv, hmem, _⟩ := hprefix (List.finRange n)
    (initTraceState (composeImpl I subNum subBase Sub)) (List.nodup_finRange n) (fun _ _ => rfl) rfl
  refine ⟨hv, hbv, fun p => ?_⟩
  obtain ⟨inv, hpinv, hloc⟩ := hmem p (List.mem_finRange p)
  exact ⟨inv, hpinv, by rw [hloc]; exact CompDetMatch.outer (A.initState p (inp p))⟩

private theorem composeDetAlgo_step_sync {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Input Output : Type} (A : DetAlgo n midNum midObj Input Output)
    (subNum : Fin midNum → ℕ) (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (inp : Fin n → Input) (C : DetConfig (composeDetAlgoWithImpl A subNum subBase Sub))
    (st : ImplTraceState (composeImpl (detAlgoAsObjImpl A inp) subNum subBase Sub))
    (hbv : st.baseVal = C.objVal)
    (hm : ∀ p : Fin n, ∃ inv, st.proc p = some inv ∧
      CompDetMatch A subNum subBase Sub inp (C.procState p) inv.localSt)
    (q : Fin n) :
    let I := detAlgoAsObjImpl A inp
    let C' := (composeDetAlgoWithImpl A subNum subBase Sub).step C q
    let st' := stepTrace (composeImpl I subNum subBase Sub) st (.step q)
    ValidAction (fun _ _ => True) st (.step q) ∧
    st'.baseVal = C'.objVal ∧
    ∀ p : Fin n, ∃ inv', st'.proc p = some inv' ∧
      CompDetMatch A subNum subBase Sub inp (C'.procState p) inv'.localSt := by
  intro I C' st'
  obtain ⟨invq, hq, hmq⟩ := hm q
  refine ⟨by dsimp only [ValidAction]; rw [hq]; rfl, ?_, ?_⟩
  · cases hcq : C.procState q with
    | outer s =>
      have hinvq : invq.localSt = .outer s := by
        rw [hcq] at hmq; generalize invq.localSt = loc at hmq; cases hmq; rfl
      have hnaC : (composeImpl I subNum subBase Sub).nextAct q invq.localSt = none := by
        rw [hinvq]; rfl
      dsimp only [st', C', DetAlgo.step, composeDetAlgoWithImpl]
      rw [hcq, stepTrace_step_none_act (composeImpl I subNum subBase Sub) st q invq hq hnaC]
      dsimp only
      cases A.decided s with
      | some _ => exact hbv
      | none => cases A.nextAct q s <;> exact hbv
    | inner s b sub =>
      have hnd_inv : A.decided s = none ∧ invq.localSt = .inner s b sub := by
        rw [hcq] at hmq; generalize invq.localSt = loc at hmq
        cases hmq with | inner _ _ _ hnd => exact ⟨hnd, rfl⟩
      rcases hnd_inv with ⟨hnd, hinvq⟩
      dsimp only [st', C', DetAlgo.step, composeDetAlgoWithImpl]
      rw [hcq]; dsimp only
      cases hna_sub : (Sub b).nextAct q sub with
      | none =>
        have hnaC : (composeImpl I subNum subBase Sub).nextAct q invq.localSt = none := by
          simp [composeImpl, hinvq, hna_sub]
        rw [stepTrace_step_none_act (composeImpl I subNum subBase Sub) st q invq hq hnaC]
        exact hbv
      | some act =>
        rcases act with ⟨j, sop⟩
        have hnaC : (composeImpl I subNum subBase Sub).nextAct q invq.localSt =
            some ⟨flatPack b j, cast (congrArg ObjSpec.Op (flatBaseObj_pack b j).symm) sop⟩ := by
          simp [composeImpl, hinvq, hna_sub]
        rw [stepTrace_step_some_act (composeImpl I subNum subBase Sub) st q invq hq _ _ hnaC]
        dsimp only; rw [hbv]
  · intro p
    by_cases hqp : p = q
    · subst hqp
      cases hcp : C.procState p with
      | outer s =>
        have hinvq : invq.localSt = .outer s := by
          rw [hcp] at hmq; generalize invq.localSt = loc at hmq; cases hmq; rfl
        have hnaC : (composeImpl I subNum subBase Sub).nextAct p invq.localSt = none := by
          rw [hinvq]; rfl
        dsimp only [st', C', DetAlgo.step, composeDetAlgoWithImpl]
        rw [hcp, stepTrace_step_none_act (composeImpl I subNum subBase Sub) st p invq hq hnaC]
        dsimp only [composeImpl]; rw [hinvq]; dsimp only
        cases hdec : A.decided s with
        | some v =>
          dsimp only [I, detAlgoAsObjImpl]; rw [hdec]; dsimp only
          exact ⟨⟨invq.opId, invq.op, .outer s⟩, by simp only [Function.update_self],
            by rw [hcp]; exact CompDetMatch.outer s⟩
        | none =>
          dsimp only [I, detAlgoAsObjImpl]; rw [hdec]; dsimp only
          cases hnaA : A.nextAct p s with
          | none =>
            dsimp only; simp only [Function.update_self]
            exact ⟨⟨invq.opId, invq.op, .outer (A.stepLocal p s)⟩, rfl, CompDetMatch.outer _⟩
          | some act =>
            rcases act with ⟨b, mop⟩; dsimp only; simp only [Function.update_self]
            exact ⟨⟨invq.opId, invq.op, .inner s b ((Sub b).startOp p mop)⟩, rfl,
              CompDetMatch.inner s b _ hdec⟩
      | inner s b sub =>
        have hnd_inv : A.decided s = none ∧ invq.localSt = .inner s b sub := by
          rw [hcp] at hmq; generalize invq.localSt = loc at hmq
          cases hmq with | inner _ _ _ hnd => exact ⟨hnd, rfl⟩
        rcases hnd_inv with ⟨hnd, hinvq⟩
        dsimp only [st', C']
        cases hna_sub : (Sub b).nextAct p sub with
        | none =>
          have hnaC : (composeImpl I subNum subBase Sub).nextAct p invq.localSt = none := by
            simp [composeImpl, hinvq, hna_sub]
          rw [stepTrace_step_none_act (composeImpl I subNum subBase Sub) st p invq hq hnaC]
          dsimp only [composeImpl, DetAlgo.step, composeDetAlgoWithImpl]
          rw [hcp, hinvq]; dsimp only; rw [hna_sub]; dsimp only
          cases hres : (Sub b).result ((Sub b).stepLocal p sub) with
          | none =>
            dsimp only; simp only [Function.update_self]
            exact ⟨⟨invq.opId, invq.op, .inner s b ((Sub b).stepLocal p sub)⟩, rfl,
              CompDetMatch.inner s b _ hnd⟩
          | some res =>
            dsimp only; simp only [I, detAlgoAsObjImpl, hnd]; simp only [Function.update_self]
            exact ⟨⟨invq.opId, invq.op, .outer (A.stepObj p s b res)⟩, rfl, CompDetMatch.outer _⟩
        | some act =>
          rcases act with ⟨j, sop⟩
          have hnaC : (composeImpl I subNum subBase Sub).nextAct p invq.localSt =
              some ⟨flatPack b j, cast (congrArg ObjSpec.Op (flatBaseObj_pack b j).symm) sop⟩ := by
            simp [composeImpl, hinvq, hna_sub]
          rw [stepTrace_step_some_act (composeImpl I subNum subBase Sub) st p invq hq _ _ hnaC]
          dsimp only [composeImpl, DetAlgo.step, composeDetAlgoWithImpl]
          rw [hbv, hinvq, hcp]; dsimp only; rw [hna_sub]; dsimp only
          let bresp := ((flatBaseObj subNum subBase (flatPack b j)).spec
            (C.objVal (flatPack b j))
            (cast (congrArg ObjSpec.Op (flatBaseObj_pack b j).symm) sop)).2
          have hcast_id : ∀ {S1 S2 : ObjSpec} (he : S1 = S2) (x : S1.Resp),
              cast (congrArg ObjSpec.Resp he.symm) (cast (congrArg ObjSpec.Resp he) x) = x := by
            intro S1 S2 he x; subst he; rfl
          have h1 : compStepObjSigma I subNum subBase Sub p s b sub (flatUnpack (flatPack b j)) bresp =
              match (Sub b).result ((Sub b).stepObj p sub j
                (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b j)) bresp)) with
              | none => .inner s b ((Sub b).stepObj p sub j
                  (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b j)) bresp))
              | some res => .outer (I.stepObj p s b res) := by
            have h := compStepObjSigma_pack I subNum subBase Sub p s b sub j
              (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b j)) bresp)
            exact Eq.trans (congrArg (compStepObjSigma I subNum subBase Sub p s b sub (flatUnpack (flatPack b j)))
              (hcast_id (flatBaseObj_pack b j) bresp).symm) h
          have h2 : compDetStepObjSigma A subNum subBase Sub p s b sub (flatUnpack (flatPack b j)) bresp =
              match (Sub b).result ((Sub b).stepObj p sub j
                (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b j)) bresp)) with
              | none => .inner s b ((Sub b).stepObj p sub j
                  (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b j)) bresp))
              | some res => .outer (A.stepObj p s b res) := by
            have h := compDetStepObjSigma_pack A subNum subBase Sub p s b sub j
              (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b j)) bresp)
            exact Eq.trans (congrArg (compDetStepObjSigma A subNum subBase Sub p s b sub (flatUnpack (flatPack b j)))
              (hcast_id (flatBaseObj_pack b j) bresp).symm) h
          rw [h1, h2]
          cases hres : (Sub b).result ((Sub b).stepObj p sub j
              (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b j)) bresp)) with
          | none =>
            dsimp only; simp only [Function.update_self]
            exact ⟨⟨invq.opId, invq.op, .inner s b _⟩, rfl, CompDetMatch.inner s b _ hnd⟩
          | some res =>
            dsimp only; simp only [I, detAlgoAsObjImpl, hnd]; simp only [Function.update_self]
            exact ⟨⟨invq.opId, invq.op, .outer (A.stepObj p s b res)⟩, rfl, CompDetMatch.outer _⟩
    · obtain ⟨invp, hp, hmp⟩ := hm p
      have hc_ne : C'.procState p = C.procState p :=
        (composeDetAlgoWithImpl A subNum subBase Sub).step_procState_ne C q hqp
      rw [hc_ne]
      dsimp only [st']
      cases hna : (composeImpl I subNum subBase Sub).nextAct q invq.localSt with
      | none =>
        rw [stepTrace_step_none_act (composeImpl I subNum subBase Sub) st q invq hq hna]
        cases (composeImpl I subNum subBase Sub).result
            ((composeImpl I subNum subBase Sub).stepLocal q invq.localSt) <;>
          exact ⟨invp, by simpa [Function.update_of_ne hqp] using hp, hmp⟩
      | some act =>
        rw [stepTrace_step_some_act (composeImpl I subNum subBase Sub) st q invq hq _ _ hna]
        cases (composeImpl I subNum subBase Sub).result _ <;>
          exact ⟨invp, by simpa [Function.update_of_ne hqp] using hp, hmp⟩

private theorem composeDetAlgo_exec_sync {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Input Output : Type} (A : DetAlgo n midNum midObj Input Output)
    (subNum : Fin midNum → ℕ) (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (inp : Fin n → Input) (α : List (Fin n)) :
    let I := detAlgoAsObjImpl A inp
    let sched := (List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ()) ++ α.map .step
    let C := (composeDetAlgoWithImpl A subNum subBase Sub).exec
      ((composeDetAlgoWithImpl A subNum subBase Sub).initConfig inp) α
    let st := execTrace (composeImpl I subNum subBase Sub) sched
    ValidSched (composeImpl I subNum subBase Sub) (fun _ _ => True) sched ∧
    st.baseVal = C.objVal ∧
    ∀ p : Fin n, ∃ inv, st.proc p = some inv ∧
      CompDetMatch A subNum subBase Sub inp (C.procState p) inv.localSt := by
  intro I
  obtain ⟨hv0, hbv0, hm0⟩ := composeDetAlgo_initSched_sync A subNum subBase Sub inp
  suffices h : ∀ (β : List (Fin n)) (C : DetConfig (composeDetAlgoWithImpl A subNum subBase Sub))
      (st : ImplTraceState (composeImpl I subNum subBase Sub)),
      st.baseVal = C.objVal →
      (∀ p, ∃ inv, st.proc p = some inv ∧
        CompDetMatch A subNum subBase Sub inp (C.procState p) inv.localSt) →
      ValidScheduleFrom (composeImpl I subNum subBase Sub) (fun _ _ => True) st (β.map .step) ∧
      (execTraceFrom (composeImpl I subNum subBase Sub) st (β.map .step)).baseVal =
        ((composeDetAlgoWithImpl A subNum subBase Sub).exec C β).objVal ∧
      ∀ p, ∃ inv, (execTraceFrom (composeImpl I subNum subBase Sub) st (β.map .step)).proc p = some inv ∧
        CompDetMatch A subNum subBase Sub inp
          (((composeDetAlgoWithImpl A subNum subBase Sub).exec C β).procState p) inv.localSt by
    obtain ⟨hv_r, hbv_r, hm_r⟩ := h α _ _ hbv0 hm0
    refine ⟨?_, ?_, ?_⟩
    · rw [ValidSched, validScheduleFrom_append]; exact ⟨hv0, hv_r⟩
    · simpa [execTrace, execTraceFrom_append] using hbv_r
    · simpa [execTrace, execTraceFrom_append] using hm_r
  intro β
  induction β with
  | nil => intro C st hbv hm; exact ⟨trivial, hbv, hm⟩
  | cons q rest ih =>
    intro C st hbv hm
    obtain ⟨hact, hbv1, hm1⟩ := composeDetAlgo_step_sync A subNum subBase Sub inp C st hbv hm q
    obtain ⟨hv_r, hbv_r, hm_r⟩ := ih _ _ hbv1 hm1
    exact ⟨⟨hact, hv_r⟩, hbv_r, hm_r⟩

private def unitActToFin {n : ℕ} : ImplAction n unitObjSpec → Option (Fin n)
  | .step q => some q
  | .invoke _ _ => none

private theorem sim_detAlgo_bridge {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Input Output : Type} (A : DetAlgo n midNum midObj Input Output)
    (inp : Fin n → Input) (sc : List (ImplAction n unitObjSpec))
    (hs : ValidSched (detAlgoAsObjImpl A inp) (fun _ _ => True) sc) :
    let stI := execTrace (detAlgoAsObjImpl A inp) sc
    let CA := A.exec (A.initConfig inp) (sc.filterMap unitActToFin)
    stI.baseVal = CA.objVal ∧
    ∀ p : Fin n, match stI.proc p with
      | none => CA.procState p = A.initState p (inp p)
      | some inv => inv.localSt = CA.procState p := by
  suffices h : ∀ (l : List (ImplAction n unitObjSpec)) (st : ImplTraceState (detAlgoAsObjImpl A inp))
      (CA : DetConfig A),
      ValidScheduleFrom (detAlgoAsObjImpl A inp) (fun _ _ => True) st l →
      st.baseVal = CA.objVal →
      (∀ p, match st.proc p with
        | none => CA.procState p = A.initState p (inp p)
        | some inv => inv.localSt = CA.procState p) →
      let st' := execTraceFrom (detAlgoAsObjImpl A inp) st l
      let CA' := A.exec CA (l.filterMap unitActToFin)
      st'.baseVal = CA'.objVal ∧
      ∀ p, match st'.proc p with
        | none => CA'.procState p = A.initState p (inp p)
        | some inv => inv.localSt = CA'.procState p by
    exact h sc (initTraceState _) (A.initConfig inp) hs rfl (fun _ => rfl)
  intro l
  induction l with
  | nil => intro st CA _ hbv hm; exact ⟨hbv, hm⟩
  | cons a rest ih =>
    intro st CA hv hbv hm
    cases a with
    | invoke q u =>
      rcases hv.1 with ⟨hq_none, _⟩
      have hstep := stepTrace_invoke_none (detAlgoAsObjImpl A inp) st q u hq_none
      have hm' : ∀ p, match (stepTrace (detAlgoAsObjImpl A inp) st (.invoke q u)).proc p with
          | none => CA.procState p = A.initState p (inp p)
          | some inv => inv.localSt = CA.procState p := by
        intro p; rw [hstep]; dsimp only
        by_cases hqp : p = q
        · subst hqp; simp only [Function.update_self]
          have hq0 := hm p; rw [hq_none] at hq0; exact hq0.symm
        · simp only [Function.update_of_ne hqp]; exact hm p
      exact ih _ CA hv.2 (by rw [hstep]; exact hbv) hm'
    | step q =>
      obtain ⟨invq, hq⟩ := Option.isSome_iff_exists.1 hv.1
      have hmq := hm q; rw [hq] at hmq; dsimp only at hmq
      have hbv' : (stepTrace (detAlgoAsObjImpl A inp) st (.step q)).baseVal = (A.step CA q).objVal := by
        cases hdec : A.decided invq.localSt with
        | some v =>
          have hna : (detAlgoAsObjImpl A inp).nextAct q invq.localSt = none := by
            simp [detAlgoAsObjImpl, hdec]
          rw [stepTrace_step_none_act (detAlgoAsObjImpl A inp) st q invq hq hna]
          dsimp only [DetAlgo.step]; rw [← hmq, hdec]; exact hbv
        | none =>
          cases hna : A.nextAct q invq.localSt with
          | none =>
            have hna' : (detAlgoAsObjImpl A inp).nextAct q invq.localSt = none := by
              simp [detAlgoAsObjImpl, hdec, hna]
            rw [stepTrace_step_none_act (detAlgoAsObjImpl A inp) st q invq hq hna']
            dsimp only [DetAlgo.step]; rw [← hmq, hdec, hna]; exact hbv
          | some act =>
            rcases act with ⟨o, bop⟩
            have hna' : (detAlgoAsObjImpl A inp).nextAct q invq.localSt = some ⟨o, bop⟩ := by
              simp [detAlgoAsObjImpl, hdec, hna]
            rw [stepTrace_step_some_act (detAlgoAsObjImpl A inp) st q invq hq o bop hna']
            dsimp only [DetAlgo.step]; rw [← hmq, hdec, hna, hbv]
      have hm' : ∀ p, match (stepTrace (detAlgoAsObjImpl A inp) st (.step q)).proc p with
          | none => (A.step CA q).procState p = A.initState p (inp p)
          | some inv => inv.localSt = (A.step CA q).procState p := by
        intro p; by_cases hqp : p = q
        · subst hqp
          cases hdec : A.decided invq.localSt with
          | some v =>
            have hna : (detAlgoAsObjImpl A inp).nextAct p invq.localSt = none := by
              simp [detAlgoAsObjImpl, hdec]
            rw [stepTrace_step_none_act (detAlgoAsObjImpl A inp) st p invq hq hna]
            dsimp only [detAlgoAsObjImpl, DetAlgo.step]; rw [hdec, ← hmq, hdec]
            simp only [Function.update_self]
            exact hmq
          | none =>
            cases hna : A.nextAct p invq.localSt with
            | none =>
              have hna' : (detAlgoAsObjImpl A inp).nextAct p invq.localSt = none := by
                simp [detAlgoAsObjImpl, hdec, hna]
              rw [stepTrace_step_none_act (detAlgoAsObjImpl A inp) st p invq hq hna']
              dsimp only [detAlgoAsObjImpl, DetAlgo.step]; rw [hdec, ← hmq, hdec, hna]
              simp [Function.update_self]
            | some act =>
              rcases act with ⟨o, bop⟩
              have hna' : (detAlgoAsObjImpl A inp).nextAct p invq.localSt = some ⟨o, bop⟩ := by
                simp [detAlgoAsObjImpl, hdec, hna]
              rw [stepTrace_step_some_act (detAlgoAsObjImpl A inp) st p invq hq o bop hna']
              dsimp only [detAlgoAsObjImpl, DetAlgo.step]; rw [hdec, ← hmq, hdec, hna, hbv]
              simp [Function.update_self]
        · have hc_ne : (A.step CA q).procState p = CA.procState p := A.step_procState_ne CA q hqp
          rw [hc_ne]
          cases hna : (detAlgoAsObjImpl A inp).nextAct q invq.localSt with
          | none =>
            rw [stepTrace_step_none_act (detAlgoAsObjImpl A inp) st q invq hq hna]
            dsimp only [detAlgoAsObjImpl]
            simp only [Function.update_of_ne hqp]; exact hm p
          | some act =>
            rw [stepTrace_step_some_act (detAlgoAsObjImpl A inp) st q invq hq _ _ hna]
            dsimp only [detAlgoAsObjImpl]
            simp only [Function.update_of_ne hqp]; exact hm p
      exact ih _ (A.step CA q) hv.2 hbv' hm'

private theorem filterMap_unitActToFin_count {n : ℕ}
    (sc : List (ImplAction n unitObjSpec)) (p : Fin n) :
    (sc.filterMap unitActToFin).count p =
      sc.countP (fun a => match a with | .step q => decide (q = p) | .invoke _ _ => false) := by
  induction sc with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | invoke _ _ => simp [unitActToFin]; exact ih
    | step q =>
      by_cases hqp : q = p
      · subst hqp; simp [unitActToFin, ih]
      · simp [unitActToFin, hqp, ih]

private theorem filterMap_prefix {α β : Type*} (f : α → Option β) {l₁ l₂ : List α} (hp : l₁ <+: l₂) :
    l₁.filterMap f <+: l₂.filterMap f := by
  rcases hp with ⟨suf, rfl⟩
  rw [list_filterMap_append]; exact List.prefix_append _ _

private theorem pigeonhole_fin_subset {n : ℕ} (P : ℕ → Prop) (hinf : ∀ N, ∃ m, N ≤ m ∧ P m)
    (c : ℕ → Fin n) : ∃ a : Fin n, ∀ N, ∃ m, N ≤ m ∧ P m ∧ c m = a := by
  by_contra hnone
  have hbound : ∀ a : Fin n, ∃ N : ℕ, ∀ m, N ≤ m → P m → c m ≠ a := by
    intro a; by_contra hinf_a; apply hnone
    exact ⟨a, fun N => by
      by_contra hno; apply hinf_a; exact ⟨N, fun m hm hp hc => hno ⟨m, hm, hp, hc⟩⟩⟩
  choose N hN using hbound
  let M : ℕ := (List.finRange n).foldl (fun acc a => max acc (N a)) 0
  have hle : ∀ a : Fin n, N a ≤ M := fun a =>
    (foldl_max_bounds N (List.finRange n) 0).2 a (List.mem_finRange a)
  obtain ⟨m, hm, hpm⟩ := hinf M
  exact hN (c m) m (Nat.le_trans (hle (c m)) hm) hpm rfl

private theorem pigeonhole_bounded_list {n : ℕ} (hn : 0 < n) (L : ℕ) (P : ℕ → Prop)
    (hinf : ∀ N, ∃ m, N ≤ m ∧ P m) (h : ℕ → List (Fin n)) (hlen : ∀ m, P m → (h m).length ≤ L) :
    ∃ v : List (Fin n), v.length ≤ L ∧ ∀ N, ∃ m, N ≤ m ∧ P m ∧ h m = v := by
  induction L generalizing P h with
  | zero =>
    refine ⟨[], Nat.zero_le _, fun N => ?_⟩
    obtain ⟨m, hm, hpm⟩ := hinf N
    exact ⟨m, hm, hpm, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen m hpm))⟩
  | succ L ih =>
    by_cases he : ∀ N, ∃ m, N ≤ m ∧ P m ∧ h m = []
    · exact ⟨[], Nat.zero_le _, he⟩
    · have hex : ∃ N0, ∀ m, N0 ≤ m → P m → h m ≠ [] := by
        by_contra hno; apply he; intro N
        by_contra hno2; apply hno; exact ⟨N, fun m hm hpm heq => hno2 ⟨m, hm, hpm, heq⟩⟩
      rcases hex with ⟨N0, hN0⟩
      let P' (m : ℕ) : Prop := N0 ≤ m ∧ P m
      have hinf' : ∀ N, ∃ m, N ≤ m ∧ P' m := fun N => by
        obtain ⟨m, hm, hpm⟩ := hinf (max N N0)
        exact ⟨m, Nat.le_trans (Nat.le_max_left _ _) hm, Nat.le_trans (Nat.le_max_right _ _) hm, hpm⟩
      let c (m : ℕ) : Fin n := (h m).head?.getD ⟨0, hn⟩
      obtain ⟨a, ha⟩ := pigeonhole_fin_subset P' hinf' c
      let P'' (m : ℕ) : Prop := P' m ∧ c m = a
      have hinf'' : ∀ N, ∃ m, N ≤ m ∧ P'' m := ha
      let tl (m : ℕ) : List (Fin n) := (h m).tail
      have hlen_tl : ∀ m, P'' m → (tl m).length ≤ L := fun m hm => by
        have h1 := hlen m hm.1.2
        have hne := hN0 m hm.1.1 hm.1.2
        cases hlist : h m with
        | nil => exact absurd hlist hne
        | cons x xs =>
          simp only [tl, hlist, List.tail_cons]
          simp only [hlist, List.length_cons] at h1; omega
      obtain ⟨v', hv'_len, hv'_inf⟩ := ih P'' hinf'' tl hlen_tl
      refine ⟨a :: v', by simp [hv'_len], fun N => ?_⟩
      obtain ⟨m, hm, ⟨hm', hcm⟩, htl⟩ := hv'_inf N
      refine ⟨m, hm, hm'.2, ?_⟩
      have hne := hN0 m hm'.1 hm'.2
      cases hlist : h m with
      | nil => exact absurd hlist hne
      | cons x xs =>
        have hx : x = a := by simpa [c, hlist] using hcm
        have hxs : xs = v' := by simpa [tl, hlist] using htl
        rw [hx, hxs]

private theorem infOften_of_ofFn_count_unbounded {n : ℕ} (g : ℕ → Fin n) (p : Fin n)
    (hub : ∀ r : ℕ, ∃ K : ℕ, r ≤ (List.ofFn (fun i : Fin K => g i)).count p) :
    InfOften g p := by
  intro N
  obtain ⟨K, hK⟩ := hub (N + 1)
  have hle_split : ∀ M, M ≤ K →
      (List.ofFn (fun i : Fin K => g i)).count p ≤
        M + ((List.ofFn (fun i : Fin K => g i)).drop M).count p := by
    intro M hMK
    have hsplit : List.ofFn (fun i : Fin K => g i) =
        (List.ofFn (fun i : Fin M => g i)) ++ ((List.ofFn (fun i : Fin K => g i)).drop M) := by
      have := List.take_append_drop M (List.ofFn (fun i : Fin K => g i))
      have htake : (List.ofFn (fun i : Fin K => g i)).take M = List.ofFn (fun i : Fin M => g i) := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hMK]
        · intro i hi1 hi2; simp at hi2; simp [List.getElem_take]
      rw [htake] at this; exact this.symm
    conv_lhs => rw [hsplit, List.count_append]
    have hleM : (List.ofFn (fun i : Fin M => g i)).count p ≤ M :=
      Nat.le_trans List.count_le_length (by simp)
    omega
  by_cases hNK : N ≤ K
  · have hdrop_pos : 0 < ((List.ofFn (fun i : Fin K => g i)).drop N).count p := by
      have := hle_split N hNK; omega
    have hmem : p ∈ (List.ofFn (fun i : Fin K => g i)).drop N :=
      List.count_pos_iff.1 hdrop_pos
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.1 hmem
    simp only [List.length_drop, List.length_ofFn] at hj
    refine ⟨N + j, Nat.le_add_right _ _, ?_⟩
    simpa [List.getElem_drop] using hgj
  · have hleK : (List.ofFn (fun i : Fin K => g i)).count p ≤ K :=
      Nat.le_trans List.count_le_length (by simp)
    omega

private theorem countP_step_inner_stay {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Input Output : Type} (A : DetAlgo n midNum midObj Input Output)
    (subNum : Fin midNum → ℕ) (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → A.State → Prop)
    (hinv_start : ∀ p inp, ProcInv p (A.initState p inp))
    (hinv_loc : ∀ p s, ProcInv p s → A.decided s = none → A.nextAct p s = none →
      ProcInv p (A.stepLocal p s))
    (hinv_obj : ∀ p s b r, ProcInv p s → A.decided s = none → ProcInv p (A.stepObj p s b r))
    (hinv_valid : ∀ p s b mop, ProcInv p s → A.decided s = none →
      A.nextAct p s = some ⟨b, mop⟩ → validSubOp b p mop)
    (inp : Fin n → Input) (f : ℕ → Fin n) (p0 : Fin n) (t0 : ℕ)
    (s0 : A.State) (b0 : Fin midNum) (sub0 : (Sub b0).State)
    (hinner0 : ((composeDetAlgoWithImpl A subNum subBase Sub).exec
      ((composeDetAlgoWithImpl A subNum subBase Sub).initConfig inp)
      (List.ofFn (fun i : Fin t0 => f i))).procState p0 = .inner s0 b0 sub0)
    (hstay : ∀ t ≥ t0, ¬ ∃ s, ((composeDetAlgoWithImpl A subNum subBase Sub).exec
      ((composeDetAlgoWithImpl A subNum subBase Sub).initConfig inp)
      (List.ofFn (fun i : Fin t => f i))).procState p0 = .outer s) :
    ∀ k : ℕ,
      let I := detAlgoAsObjImpl A inp
      let sched := (List.finRange n).map (fun p => ImplAction.invoke p ()) ++
        (List.ofFn (fun i : Fin (t0 + k) => f i)).map .step
      let st := execTrace (composeImpl I subNum subBase Sub) sched
      let subSt := execTrace (Sub b0) (st.log.filterMap (subActionOf b0))
      (∃ subk, ((composeDetAlgoWithImpl A subNum subBase Sub).exec
          ((composeDetAlgoWithImpl A subNum subBase Sub).initConfig inp)
          (List.ofFn (fun i : Fin (t0 + k) => f i))).procState p0 = .inner s0 b0 subk) ∧
      (subSt.proc p0).isSome = true ∧
      (List.ofFn (fun i : Fin k => f (t0 + i))).count p0 ≤ subSt.activeSteps p0 := by
  intro k
  let I := detAlgoAsObjImpl A inp
  have hIS : ∀ p op, True → ProcInv p (I.startOp p op) := fun p _ _ => hinv_start p (inp p)
  have hIL : ∀ p s, ProcInv p s → I.nextAct p s = none → ProcInv p (I.stepLocal p s) := by
    intro p s hp hna; dsimp only [I, detAlgoAsObjImpl] at hna ⊢
    cases hd : A.decided s with
    | some _ => exact hp
    | none => rw [hd] at hna; exact hinv_loc p s hp hd hna
  have hIO : ∀ p s b r, ProcInv p s → ProcInv p (I.stepObj p s b r) := by
    intro p s b r hp; dsimp only [I, detAlgoAsObjImpl]
    cases hd : A.decided s with
    | some _ => exact hp
    | none => exact hinv_obj p s b r hp hd
  have hIV : ∀ p s b mop, ProcInv p s → I.nextAct p s = some ⟨b, mop⟩ → validSubOp b p mop := by
    intro p s b mop hp hna; dsimp only [I, detAlgoAsObjImpl] at hna
    cases hd : A.decided s with
    | some _ => rw [hd] at hna; cases hna
    | none => rw [hd] at hna; exact hinv_valid p s b mop hp hd hna
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    set α0 := List.ofFn (fun i : Fin t0 => f i.val)
    set sched0 := (List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ()) ++ α0.map .step
    obtain ⟨hv0, _, hm0⟩ := composeDetAlgo_exec_sync A subNum subBase Sub inp α0
    obtain ⟨inv0, hpinv0, hmatch0⟩ := hm0 p0
    rw [hinner0] at hmatch0
    have hinv0_loc : inv0.localSt = .inner s0 b0 sub0 := by
      generalize inv0.localSt = loc at hmatch0; cases hmatch0; rfl
    have hex0 := extractInv_exec I subNum subBase Sub (fun _ _ => True) validSubOp ProcInv
      hIS hIL hIO hIV sched0 hv0
    obtain ⟨_, _, invB, hpB, _⟩ := hex0.proc_inner p0 inv0 s0 b0 sub0 hpinv0 hinv0_loc
    exact ⟨⟨sub0, hinner0⟩, by rw [hpB]; rfl, Nat.zero_le _⟩
  | succ k ih =>
    rcases ih with ⟨⟨subk, hinner_k⟩, hsub_some_k, hcount_k⟩
    set αk := List.ofFn (fun i : Fin (t0 + k) => f i.val)
    set αk1 := List.ofFn (fun i : Fin (t0 + (k + 1)) => f i.val)
    set schedk := (List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ()) ++ αk.map .step
    set schedk1 := (List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ()) ++ αk1.map .step
    set stk := execTrace (composeImpl I subNum subBase Sub) schedk
    set stk1 := execTrace (composeImpl I subNum subBase Sub) schedk1
    set Ck := (composeDetAlgoWithImpl A subNum subBase Sub).exec
      ((composeDetAlgoWithImpl A subNum subBase Sub).initConfig inp) αk
    set Ck1 := (composeDetAlgoWithImpl A subNum subBase Sub).exec
      ((composeDetAlgoWithImpl A subNum subBase Sub).initConfig inp) αk1
    have hα_split : αk1 = αk ++ [f (t0 + k)] := by
      dsimp only [αk1, αk]; rw [← Nat.add_assoc]; exact ofFn_succ_eq_append f (t0 + k)
    have hsched_split : schedk1 = schedk ++ [.step (f (t0 + k))] := by
      dsimp only [schedk1, schedk]; rw [hα_split, List.map_append, List.map_singleton, List.append_assoc]
    have hCk1_eq : Ck1 = (composeDetAlgoWithImpl A subNum subBase Sub).step Ck (f (t0 + k)) := by
      dsimp only [Ck1, Ck]; rw [hα_split, DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
    have hstk1_eq : stk1 = stepTrace (composeImpl I subNum subBase Sub) stk (.step (f (t0 + k))) := by
      dsimp only [stk1, stk, execTrace]; rw [hsched_split, execTraceFrom_append]; rfl
    obtain ⟨hvk, _, hmk⟩ := composeDetAlgo_exec_sync A subNum subBase Sub inp αk
    obtain ⟨hvk1, _, hmk1⟩ := composeDetAlgo_exec_sync A subNum subBase Sub inp αk1
    have hexk := extractInv_exec I subNum subBase Sub (fun _ _ => True) validSubOp ProcInv
      hIS hIL hIO hIV schedk hvk
    have hexk1 := extractInv_exec I subNum subBase Sub (fun _ _ => True) validSubOp ProcInv
      hIS hIL hIO hIV schedk1 hvk1
    obtain ⟨invk, hpinvk, hmatchk⟩ := hmk (f (t0 + k))
    have hinner_k1 : ∃ subk1, Ck1.procState p0 = .inner s0 b0 subk1 := by
      by_cases hfp : f (t0 + k) = p0
      · rw [hCk1_eq, hfp]
        dsimp only [DetAlgo.step, composeDetAlgoWithImpl]; rw [hinner_k]; dsimp only
        cases hna : (Sub b0).nextAct p0 subk with
        | none =>
          dsimp only
          cases hres : (Sub b0).result ((Sub b0).stepLocal p0 subk) with
          | none => dsimp only; rw [Function.update_self]; exact ⟨_, rfl⟩
          | some res =>
            exfalso; apply hstay (t0 + (k + 1)) (by omega)
            refine ⟨A.stepObj p0 s0 b0 res, ?_⟩
            change Ck1.procState p0 = .outer (A.stepObj p0 s0 b0 res)
            rw [hCk1_eq, hfp]; dsimp only [DetAlgo.step, composeDetAlgoWithImpl]
            rw [hinner_k]; dsimp only; rw [hna]; dsimp only; rw [hres]; dsimp only; rw [Function.update_self]
        | some act =>
          rcases act with ⟨j, sop⟩
          dsimp only
          let bresp := ((flatBaseObj subNum subBase (flatPack b0 j)).spec (Ck.objVal (flatPack b0 j))
            (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j).symm) sop)).2
          have hcast_id : ∀ {S1 S2 : ObjSpec} (he : S1 = S2) (x : S1.Resp),
              cast (congrArg ObjSpec.Resp he.symm) (cast (congrArg ObjSpec.Resp he) x) = x := by
            intro S1 S2 he x; subst he; rfl
          have hpack : compDetStepObjSigma A subNum subBase Sub p0 s0 b0 subk
              (flatUnpack (flatPack b0 j)) bresp =
              match (Sub b0).result ((Sub b0).stepObj p0 subk j
                  (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b0 j)) bresp)) with
              | none => .inner s0 b0 ((Sub b0).stepObj p0 subk j
                  (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b0 j)) bresp))
              | some res => .outer (A.stepObj p0 s0 b0 res) := by
            have h := compDetStepObjSigma_pack A subNum subBase Sub p0 s0 b0 subk j
              (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b0 j)) bresp)
            exact Eq.trans (congrArg (compDetStepObjSigma A subNum subBase Sub p0 s0 b0 subk
              (flatUnpack (flatPack b0 j))) (hcast_id (flatBaseObj_pack b0 j) bresp).symm) h
          rw [hpack]
          cases hres : (Sub b0).result _ with
          | none => dsimp only; rw [Function.update_self]; exact ⟨_, rfl⟩
          | some res =>
            exfalso; apply hstay (t0 + (k + 1)) (by omega)
            refine ⟨A.stepObj p0 s0 b0 res, ?_⟩
            change Ck1.procState p0 = .outer (A.stepObj p0 s0 b0 res)
            rw [hCk1_eq, hfp]; dsimp only [DetAlgo.step, composeDetAlgoWithImpl]
            rw [hinner_k]; dsimp only; rw [hna]; dsimp only; rw [hpack, hres]; dsimp only
            rw [Function.update_self]
      · rw [hCk1_eq, (composeDetAlgoWithImpl A subNum subBase Sub).step_procState_ne Ck _ (Ne.symm hfp)]
        exact ⟨subk, hinner_k⟩
    rcases hinner_k1 with ⟨subk1, hinner_k1⟩
    obtain ⟨invk1, hpinvk1, hmatchk1⟩ := hmk1 p0
    rw [hinner_k1] at hmatchk1
    have hsub_some_k1 : ((execTrace (Sub b0) (stk1.log.filterMap (subActionOf b0))).proc p0).isSome = true := by
      have hinvk1_loc : invk1.localSt = .inner s0 b0 subk1 := by
        generalize invk1.localSt = loc at hmatchk1; cases hmatchk1; rfl
      obtain ⟨_, _, invB1, hpB1, _⟩ := hexk1.proc_inner p0 invk1 s0 b0 subk1 hpinvk1 hinvk1_loc
      rw [hpB1]; rfl
    have hcount_split : (List.ofFn (fun i : Fin (k + 1) => f (t0 + i))).count p0 =
        (List.ofFn (fun i : Fin k => f (t0 + i))).count p0 + (if f (t0 + k) = p0 then 1 else 0) := by
      rw [ofFn_succ_eq_append (fun i => f (t0 + i)) k, List.count_append, List.count_cons, List.count_nil]
      by_cases hfp : f (t0 + k) = p0 <;> simp [hfp]
    refine ⟨⟨subk1, hinner_k1⟩, hsub_some_k1, ?_⟩
    rw [hcount_split]
    obtain ⟨e, he_log⟩ : ∃ e, stk1.log = stk.log ++ [e] := by
      rw [hstk1_eq]; exact stepTrace_log_ext_aux (composeImpl I subNum subBase Sub) stk _
    have hsub_log_eq : stk1.log.filterMap (subActionOf b0) =
        stk.log.filterMap (subActionOf b0) ++ [e].filterMap (subActionOf b0) := by
      rw [he_log, list_filterMap_append]
    set subSt := execTrace (Sub b0) (stk.log.filterMap (subActionOf b0))
    set subSt1 := execTrace (Sub b0) (stk1.log.filterMap (subActionOf b0))
    have hsub1_def : subSt1 = execTraceFrom (Sub b0) subSt ([e].filterMap (subActionOf b0)) := by
      dsimp only [subSt1, subSt, execTrace]; rw [hsub_log_eq, execTraceFrom_append]
    by_cases hfp : f (t0 + k) = p0
    · simp only [hfp, ↓reduceIte]
      obtain ⟨inv_p0, hp_p0, hmp0⟩ := hmk p0
      rw [hinner_k] at hmp0
      have hsub_e : subActionOf b0 e = some (.step p0) := by
        have hinvp0_loc : inv_p0.localSt = .inner s0 b0 subk := by
          generalize inv_p0.localSt = loc at hmp0; cases hmp0; rfl
        cases hna_sub : (Sub b0).nextAct p0 subk with
        | none =>
          have hstep := stepTrace_step_none_act (composeImpl I subNum subBase Sub) stk p0 inv_p0 hp_p0
            (by simp [composeImpl, hinvp0_loc, hna_sub])
          have h1 : stk.log ++ [e] = (stepTrace (composeImpl I subNum subBase Sub) stk (.step p0)).log := by
            rw [← he_log, hstk1_eq, hfp]
          rw [hstep] at h1
          have he_eq := (List.cons.inj (List.append_cancel_left h1)).1
          rw [he_eq]; simp [subActionOf, hinvp0_loc]
        | some act =>
          rcases act with ⟨j, sop⟩
          have hstep := stepTrace_step_some_act (composeImpl I subNum subBase Sub) stk p0 inv_p0 hp_p0
            (flatPack b0 j) (cast (congrArg ObjSpec.Op (flatBaseObj_pack b0 j).symm) sop)
            (by simp [composeImpl, hinvp0_loc, hna_sub])
          have h1 : stk.log ++ [e] = (stepTrace (composeImpl I subNum subBase Sub) stk (.step p0)).log := by
            rw [← he_log, hstk1_eq, hfp]
          rw [hstep] at h1
          have he_eq := (List.cons.inj (List.append_cancel_left h1)).1
          rw [he_eq]; simp [subActionOf, hinvp0_loc]
      have hsub1_step : subSt1 = stepTrace (Sub b0) subSt (.step p0) := by
        rw [hsub1_def, List.filterMap_cons, hsub_e, List.filterMap_nil]; rfl
      obtain ⟨invB, hinvB⟩ := Option.isSome_iff_exists.1 hsub_some_k
      have hchar := (stepTrace_activeSteps_char (Sub b0) subSt p0 (.step p0)).2.2 rfl invB hinvB
        (hsub1_step ▸ hsub_some_k1)
      rw [hsub1_step, hchar]; omega
    · simp only [hfp, ↓reduceIte, Nat.add_zero]
      have hsub_as : subSt1.activeSteps p0 = subSt.activeSteps p0 := by
        obtain ⟨inv_q, hp_q, hmq⟩ := hmk (f (t0 + k))
        cases hna_q : (composeImpl I subNum subBase Sub).nextAct (f (t0 + k)) inv_q.localSt with
        | none =>
          have hstep := stepTrace_step_none_act (composeImpl I subNum subBase Sub) stk
            (f (t0 + k)) inv_q hp_q hna_q
          have h1 : stk.log ++ [e] =
              (stepTrace (composeImpl I subNum subBase Sub) stk (.step (f (t0 + k)))).log := by
            rw [← he_log, hstk1_eq]
          rw [hstep] at h1
          have he_eq := (List.cons.inj (List.append_cancel_left h1)).1
          cases hloc_q : inv_q.localSt with
          | outer sq =>
            have hsub_none := (hexk.proc_outer (f (t0 + k)) inv_q sq hp_q hloc_q).2 b0
            cases hnaI : I.nextAct (f (t0 + k)) sq with
            | none =>
              have hnone : subActionOf b0 e = none := by
                rw [he_eq]; simp [subActionOf, composeImpl, hloc_q, hnaI]
              rw [hsub1_def, List.filterMap_cons, hnone, List.filterMap_nil]; rfl
            | some act =>
              rcases act with ⟨b', mop⟩
              by_cases hb' : b' = b0
              · subst hb'
                have hact_some : subActionOf b' e = some (.invoke (f (t0 + k)) mop) := by
                  rw [he_eq]; simp [subActionOf, composeImpl, hloc_q, hnaI]
                rw [hsub1_def, List.filterMap_cons, hact_some, List.filterMap_nil]
                exact ((stepTrace_activeSteps_char (Sub b') subSt p0 _).1
                  (f (t0 + k)) mop rfl hsub_none).2 hfp
              · have hnone : subActionOf b0 e = none := by
                  rw [he_eq]; simp [subActionOf, composeImpl, hloc_q, hnaI, hb']
                rw [hsub1_def, List.filterMap_cons, hnone, List.filterMap_nil]; rfl
          | inner sq b' subq =>
            by_cases hb' : b' = b0
            · subst hb'
              have hact_some : subActionOf b' e = some (.step (f (t0 + k))) := by
                rw [he_eq]; simp [subActionOf, hloc_q]
              rw [hsub1_def, List.filterMap_cons, hact_some, List.filterMap_nil]
              exact (stepTrace_activeSteps_char (Sub b') subSt p0 _).2.1 (f (t0 + k)) rfl hfp
            · have hnone : subActionOf b0 e = none := by
                rw [he_eq]; simp [subActionOf, hloc_q, hb']
              rw [hsub1_def, List.filterMap_cons, hnone, List.filterMap_nil]; rfl
        | some act =>
          rcases act with ⟨o, bop⟩
          have hstep := stepTrace_step_some_act (composeImpl I subNum subBase Sub) stk
            (f (t0 + k)) inv_q hp_q o bop hna_q
          have h1 : stk.log ++ [e] =
              (stepTrace (composeImpl I subNum subBase Sub) stk (.step (f (t0 + k)))).log := by
            rw [← he_log, hstk1_eq]
          rw [hstep] at h1
          have he_eq := (List.cons.inj (List.append_cancel_left h1)).1
          cases hloc_q : inv_q.localSt with
          | outer _ =>
            have hnone : subActionOf b0 e = none := by
              rw [he_eq]; simp [subActionOf, hloc_q]
            rw [hsub1_def, List.filterMap_cons, hnone, List.filterMap_nil]; rfl
          | inner sq b' subq =>
            by_cases hb' : b' = b0
            · subst hb'
              have hact_some : subActionOf b' e = some (.step (f (t0 + k))) := by
                rw [he_eq]; simp [subActionOf, hloc_q]
              rw [hsub1_def, List.filterMap_cons, hact_some, List.filterMap_nil]
              exact (stepTrace_activeSteps_char (Sub b') subSt p0 _).2.1 (f (t0 + k)) rfl hfp
            · have hnone : subActionOf b0 e = none := by
                rw [he_eq]; simp [subActionOf, hloc_q, hb']
              rw [hsub1_def, List.filterMap_cons, hnone, List.filterMap_nil]; rfl
      rw [hsub_as]; exact hcount_k

/-- Composing a wait-free consensus algorithm `A` over `midObj` with linearizable, bounded
wait-free implementations `Sub b` solves wait-free consensus over `flatBaseObj`. -/
theorem composeDetAlgoWithImpl_solvesWaitFreeConsensus {n midNum : ℕ}
    {midObj : Fin midNum → ObjSpec} {Val : Type}
    (A : DetAlgo n midNum midObj Val Val) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (ProcInv : Fin n → A.State → Prop)
    (hinv_start : ∀ p inp, ProcInv p (A.initState p inp))
    (hinv_loc : ∀ p s, ProcInv p s → A.decided s = none → A.nextAct p s = none →
      ProcInv p (A.stepLocal p s))
    (hinv_obj : ∀ p s b r, ProcInv p s → A.decided s = none → ProcInv p (A.stepObj p s b r))
    (hinv_valid : ∀ p s b mop, ProcInv p s → A.decided s = none →
      A.nextAct p s = some ⟨b, mop⟩ → validSubOp b p mop)
    (hsub_lin : ∀ b : Fin midNum, LinearizableImpl (Sub b) (validSubOp b))
    (hsub_bwf : ∀ b : Fin midNum, BoundedWaitFreeImpl (Sub b) (validSubOp b))
    (hA : SolvesWaitFreeConsensus A) :
    SolvesWaitFreeConsensus (composeDetAlgoWithImpl A subNum subBase Sub) := by
  let Acomp := composeDetAlgoWithImpl A subNum subBase Sub
  have mkInv : ∀ inp : Fin n → Val,
      (∀ p op, True → ProcInv p ((detAlgoAsObjImpl A inp).startOp p op)) ∧
      (∀ p s, ProcInv p s → (detAlgoAsObjImpl A inp).nextAct p s = none →
        ProcInv p ((detAlgoAsObjImpl A inp).stepLocal p s)) ∧
      (∀ p s b r, ProcInv p s → ProcInv p ((detAlgoAsObjImpl A inp).stepObj p s b r)) ∧
      (∀ p s b mop, ProcInv p s → (detAlgoAsObjImpl A inp).nextAct p s = some ⟨b, mop⟩ →
        validSubOp b p mop) := fun inp =>
    ⟨fun p _ _ => hinv_start p (inp p),
     fun p s hp hna => by
       dsimp only [detAlgoAsObjImpl] at hna ⊢
       cases hd : A.decided s with
       | some _ => exact hp
       | none => rw [hd] at hna; exact hinv_loc p s hp hd hna,
     fun p s b r hp => by
       dsimp only [detAlgoAsObjImpl]
       cases hd : A.decided s with
       | some _ => exact hp
       | none => exact hinv_obj p s b r hp hd,
     fun p s b mop hp hna => by
       dsimp only [detAlgoAsObjImpl] at hna
       cases hd : A.decided s with
       | some _ => rw [hd] at hna; cases hna
       | none => rw [hd] at hna; exact hinv_valid p s b mop hp hd hna⟩
  refine ⟨?_, ?_, ?_⟩
  · intro C hC p q u v hpu hqv
    rcases hC with ⟨inp, α, rfl⟩
    set I := detAlgoAsObjImpl A inp
    set sched := (List.finRange n).map (fun r => @ImplAction.invoke n unitObjSpec r ()) ++ α.map .step
    obtain ⟨hv, _, hm⟩ := composeDetAlgo_exec_sync A subNum subBase Sub inp α
    obtain ⟨hIS, hIL, hIO, hIV⟩ := mkInv inp
    obtain ⟨buckets, hblen, hbwit⟩ := composeImpl_sim_prefix_witness I subNum subBase Sub
      (fun _ _ => True) validSubOp ProcInv hIS hIL hIO hIV hsub_lin sched hv
    obtain ⟨hv_sim, _, hproc_sim, _⟩ := hbwit sched.length (Nat.le_refl _)
    rw [show buckets.take sched.length = buckets from List.take_of_length_le hblen.le] at hv_sim hproc_sim
    rw [List.take_length] at hproc_sim
    obtain ⟨hbr_v, hbr_p⟩ := sim_detAlgo_bridge A inp buckets.flatten hv_sim
    have hget : ∀ r w, Acomp.decided ((Acomp.exec (Acomp.initConfig inp) α).procState r) = some w →
        A.decided ((A.exec (A.initConfig inp) (buckets.flatten.filterMap unitActToFin)).procState r) = some w := by
      intro r w hrw
      obtain ⟨invr, hpinvr, hmr⟩ := hm r
      generalize hcr : (Acomp.exec (Acomp.initConfig inp) α).procState r = cr at hmr
      generalize hloc_r : invr.localSt = loc_r at hmr
      cases hmr with
      | inner _ _ _ _ => rw [hcr] at hrw; dsimp only [Acomp, composeDetAlgoWithImpl] at hrw; cases hrw
      | outer sr =>
        rw [hcr] at hrw; dsimp only [Acomp, composeDetAlgoWithImpl] at hrw
        obtain ⟨invIr, hpIr, _, hlocIr⟩ := hproc_sim r invr sr hpinvr hloc_r
        have hbr := hbr_p r; rw [hpIr] at hbr
        rw [← hbr, hlocIr]; exact hrw
    exact hA.agreement (A.exec (A.initConfig inp) (buckets.flatten.filterMap unitActToFin))
      (A.reachable_exec (A.reachable_init inp) _) p q u v (hget p u hpu) (hget q v hqv)
  · intro inp α p v hpv
    set I := detAlgoAsObjImpl A inp
    set sched := (List.finRange n).map (fun r => @ImplAction.invoke n unitObjSpec r ()) ++ α.map .step
    obtain ⟨hv, _, hm⟩ := composeDetAlgo_exec_sync A subNum subBase Sub inp α
    obtain ⟨hIS, hIL, hIO, hIV⟩ := mkInv inp
    obtain ⟨buckets, hblen, hbwit⟩ := composeImpl_sim_prefix_witness I subNum subBase Sub
      (fun _ _ => True) validSubOp ProcInv hIS hIL hIO hIV hsub_lin sched hv
    obtain ⟨hv_sim, _, hproc_sim, _⟩ := hbwit sched.length (Nat.le_refl _)
    rw [show buckets.take sched.length = buckets from List.take_of_length_le hblen.le] at hv_sim hproc_sim
    rw [List.take_length] at hproc_sim
    obtain ⟨_, hbr_p⟩ := sim_detAlgo_bridge A inp buckets.flatten hv_sim
    obtain ⟨invp, hpinvp, hmp⟩ := hm p
    generalize hcp : (Acomp.exec (Acomp.initConfig inp) α).procState p = cp at hmp
    generalize hloc_p : invp.localSt = loc_p at hmp
    cases hmp with
    | inner _ _ _ _ => rw [hcp] at hpv; dsimp only [Acomp, composeDetAlgoWithImpl] at hpv; cases hpv
    | outer sp =>
      rw [hcp] at hpv; dsimp only [Acomp, composeDetAlgoWithImpl] at hpv
      obtain ⟨invIp, hpIp, _, hlocIp⟩ := hproc_sim p invp sp hpinvp hloc_p
      have hbr := hbr_p p; rw [hpIp] at hbr
      exact hA.validity inp (buckets.flatten.filterMap unitActToFin) p v (by rw [← hbr, hlocIp]; exact hpv)
  · intro inp p0 f hf
    by_contra hnone
    have hndec : ∀ m : ℕ, Acomp.decided ((Acomp.exec (Acomp.initConfig inp)
        (List.ofFn (fun i : Fin m => f i))).procState p0) = none := fun m => by
      cases hd : Acomp.decided ((Acomp.exec (Acomp.initConfig inp)
          (List.ofFn (fun i : Fin m => f i))).procState p0) with
      | none => rfl
      | some v => exact False.elim (hnone ⟨m, by rw [hd]; rfl⟩)
    have hreach_outer : ∀ m : ℕ, ∃ t : ℕ, m ≤ t ∧ f t = p0 ∧
        ∃ s, (Acomp.exec (Acomp.initConfig inp) (List.ofFn (fun i : Fin t => f i))).procState p0 =
          .outer s := by
      intro m
      by_contra hno
      have houter_imp : ∀ d t : ℕ,
          (∃ s, (Acomp.exec (Acomp.initConfig inp) (List.ofFn (fun i : Fin t => f i))).procState p0 =
            .outer s) →
          f (t + d) = p0 →
          ∃ t2 : ℕ, t ≤ t2 ∧ f t2 = p0 ∧
            ∃ s2, (Acomp.exec (Acomp.initConfig inp) (List.ofFn (fun i : Fin t2 => f i))).procState p0 =
              .outer s2 := by
        intro d
        induction d with
        | zero => intro t hs hfp; exact ⟨t, Nat.le_refl _, hfp, hs⟩
        | succ d ih =>
          intro t hs hfp
          by_cases hft : f t = p0
          · exact ⟨t, Nat.le_refl _, hft, hs⟩
          · have hs1 : ∃ s, (Acomp.exec (Acomp.initConfig inp)
                (List.ofFn (fun i : Fin (t + 1) => f i))).procState p0 = .outer s := by
              rcases hs with ⟨s, hs⟩
              refine ⟨s, ?_⟩
              rw [ofFn_succ_eq_append f t, Acomp.exec_append, Acomp.exec_cons, Acomp.exec_nil,
                Acomp.step_procState_ne _ _ (Ne.symm hft)]
              exact hs
            obtain ⟨t2, ht2_ge, hft2, hs2⟩ := ih (t + 1) hs1 (by rw [Nat.add_right_comm]; exact hfp)
            exact ⟨t2, Nat.le_trans (Nat.le_succ t) ht2_ge, hft2, hs2⟩
      obtain ⟨t0, ht0_ge, ht0_fp⟩ := hf m
      have hstay : ∀ t ≥ t0, ¬ ∃ s, (Acomp.exec (Acomp.initConfig inp)
          (List.ofFn (fun i : Fin t => f i))).procState p0 = .outer s := by
        intro t htt hs
        obtain ⟨k_fp, hk_ge, hk_fp⟩ := hf t
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_ge
        obtain ⟨t2, ht2_ge, hft2, hs2⟩ := houter_imp d t hs (hd ▸ hk_fp)
        exact hno ⟨t2, Nat.le_trans ht0_ge (Nat.le_trans htt ht2_ge), hft2, hs2⟩
      cases hst0 : (Acomp.exec (Acomp.initConfig inp)
          (List.ofFn (fun i : Fin t0 => f i))).procState p0 with
      | outer s => exact hstay t0 (Nat.le_refl _) ⟨s, hst0⟩
      | inner s0 b0 sub0 =>
        let B0 := Classical.choose (hsub_bwf b0)
        have hB0 : ∀ sc, ValidSched (Sub b0) (validSubOp b0) sc → ∀ p,
            ((execTrace (Sub b0) sc).proc p).isSome → (execTrace (Sub b0) sc).activeSteps p < B0 :=
          Classical.choose_spec (hsub_bwf b0)
        have hinf_shift : InfOften (fun i => f (t0 + i)) p0 := fun N => by
          obtain ⟨k, hk, hfk⟩ := hf (t0 + N)
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right t0 N) hk)
          exact ⟨d, by omega, hfk⟩
        have hcount_ge : ∀ B : ℕ, ∃ k : ℕ,
            B ≤ (List.ofFn (fun i : Fin k => f (t0 + i))).count p0 := by
          intro B; induction B with
          | zero => exact ⟨0, Nat.zero_le _⟩
          | succ b ih =>
            rcases ih with ⟨k, hk⟩
            obtain ⟨m', hm', hfm'⟩ := hinf_shift k
            refine ⟨m' + 1, ?_⟩
            have hmono : ∀ t, k ≤ t → (List.ofFn (fun i : Fin k => f (t0 + i))).count p0 ≤
                (List.ofFn (fun i : Fin t => f (t0 + i))).count p0 := by
              intro t hkt; induction t with
              | zero => cases Nat.eq_zero_of_le_zero hkt; exact Nat.le_refl _
              | succ t' iht =>
                by_cases hkt' : k ≤ t'
                · rw [ofFn_succ_eq_append (fun i => f (t0 + i)) t', List.count_append]
                  exact Nat.le_trans (iht hkt') (Nat.le_add_right _ _)
                · have heq : k = t' + 1 := by omega
                  subst heq; exact Nat.le_refl _
            have hle_m' := hmono m' hm'
            rw [ofFn_succ_eq_append (fun i => f (t0 + i)) m', List.count_append,
              List.count_cons, List.count_nil]
            dsimp only at hfm'; rw [hfm']
            simp only [beq_self_eq_true, ↓reduceIte]; omega
        obtain ⟨k, hk⟩ := hcount_ge B0
        obtain ⟨_, hsub_some, hsub_cnt⟩ := countP_step_inner_stay A subNum subBase Sub validSubOp
          ProcInv hinv_start hinv_loc hinv_obj hinv_valid inp f p0 t0 s0 b0 sub0 hst0 hstay k
        set I := detAlgoAsObjImpl A inp
        set sched := (List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ()) ++
          (List.ofFn (fun i : Fin (t0 + k) => f i.val)).map .step
        obtain ⟨hv, _, _⟩ := composeDetAlgo_exec_sync A subNum subBase Sub inp
          (List.ofFn (fun i : Fin (t0 + k) => f i.val))
        obtain ⟨hIS, hIL, hIO, hIV⟩ := mkInv inp
        have hex := extractInv_exec I subNum subBase Sub (fun _ _ => True) validSubOp ProcInv
          hIS hIL hIO hIV sched hv
        have hlt := hB0 _ (hex.sub_val b0) p0 hsub_some
        omega
    let mkStep (m : ℕ) : ℕ :=
      let t1 := Classical.choose (hreach_outer m)
      Classical.choose (hreach_outer (t1 + 1))
    have hmkStep_spec : ∀ m,
        let I := detAlgoAsObjImpl A inp
        let sched (t : ℕ) := (List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ()) ++
          (List.ofFn (fun i : Fin t => f i.val)).map .step
        m < mkStep m ∧
        (∃ s, (Acomp.exec (Acomp.initConfig inp)
          (List.ofFn (fun i : Fin (mkStep m) => f i.val))).procState p0 = .outer s) ∧
        composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched m)) p0 + 1 ≤
          composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub)
            (sched (mkStep m))) p0 := by
      intro m I sched
      let t1 := Classical.choose (hreach_outer m)
      have ht1 := Classical.choose_spec (hreach_outer m)
      let t2 := Classical.choose (hreach_outer (t1 + 1))
      have ht2 := Classical.choose_spec (hreach_outer (t1 + 1))
      change m < t2 ∧ (∃ s, (Acomp.exec (Acomp.initConfig inp)
          (List.ofFn (fun i : Fin t2 => f i.val))).procState p0 = .outer s) ∧
        composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched m)) p0 + 1 ≤
          composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched t2)) p0
      have hlog_mono : ∀ {a b : ℕ}, a ≤ b →
          composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched a)) p0 ≤
            composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched b)) p0 := by
        intro a b hab
        have hα : List.ofFn (fun i : Fin a => f i.val) <+: List.ofFn (fun i : Fin b => f i.val) := by
          refine ⟨(List.ofFn (fun i : Fin b => f i.val)).drop a, ?_⟩
          have htake : (List.ofFn (fun i : Fin b => f i.val)).take a =
              List.ofFn (fun i : Fin a => f i.val) := by
            apply List.ext_getElem
            · simp [Nat.min_eq_left hab]
            · intro i hi1 hi2; simp at hi2; simp
          rw [← htake, List.take_append_drop]
        rcases hα with ⟨suf, hsuf⟩
        have hsc : sched b = sched a ++ suf.map .step := by
          dsimp only [sched]; rw [← hsuf, List.map_append, List.append_assoc]
        have hex_ext : ∀ (sc : List (ImplAction n unitObjSpec))
            (st0 : ImplTraceState (composeImpl I subNum subBase Sub)),
            ∃ logsuf, (execTraceFrom (composeImpl I subNum subBase Sub) st0 sc).log =
              st0.log ++ logsuf := by
          intro sc; induction sc with
          | nil => intro st0; exact ⟨[], by simp [execTraceFrom]⟩
          | cons act rest ih =>
            intro st0
            obtain ⟨ls, hls⟩ := ih (stepTrace _ st0 act)
            obtain ⟨e, he⟩ := stepTrace_log_ext_aux (composeImpl I subNum subBase Sub) st0 act
            exact ⟨e :: ls, by simp [execTraceFrom, hls, he, List.append_assoc]⟩
        obtain ⟨ls, hls⟩ := hex_ext (suf.map .step)
          (execTrace (composeImpl I subNum subBase Sub) (sched a))
        have hlog_eq : (execTrace (composeImpl I subNum subBase Sub) (sched b)).log =
            (execTrace (composeImpl I subNum subBase Sub) (sched a)).log ++ ls := by
          dsimp only [execTrace]; rw [hsc, execTraceFrom_append]; exact hls
        dsimp only [composeOuterStepCount]
        rw [hlog_eq, List.countP_append]; exact Nat.le_add_right _ _
      refine ⟨by omega, ht2.2.2, ?_⟩
      have hle1 : composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched m)) p0 ≤
          composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched t1)) p0 :=
        hlog_mono ht1.1
      have hle2 : composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched (t1 + 1))) p0 ≤
          composeOuterStepCount (execTrace (composeImpl I subNum subBase Sub) (sched t2)) p0 :=
        hlog_mono ht2.1
      have hstep_t1 : composeOuterStepCount
            (execTrace (composeImpl I subNum subBase Sub) (sched t1)) p0 + 1 ≤
          composeOuterStepCount
            (execTrace (composeImpl I subNum subBase Sub) (sched (t1 + 1))) p0 := by
        have hsc : sched (t1 + 1) = sched t1 ++ [.step p0] := by
          dsimp only [sched]
          rw [ofFn_succ_eq_append f t1, ht1.2.1, List.map_append, List.map_singleton, List.append_assoc]
        obtain ⟨_, _, hm1⟩ := composeDetAlgo_exec_sync A subNum subBase Sub inp
          (List.ofFn (fun i : Fin t1 => f i.val))
        obtain ⟨inv1, hpinv1, hm_p0⟩ := hm1 p0
        rcases ht1.2.2 with ⟨s1, hs1⟩
        rw [hs1] at hm_p0
        have hloc1 : inv1.localSt = .outer s1 := by
          generalize inv1.localSt = loc at hm_p0
          cases hm_p0; rfl
        have hnaC : (composeImpl I subNum subBase Sub).nextAct p0 inv1.localSt = none := by
          rw [hloc1]; rfl
        have hstep := stepTrace_step_none_act (composeImpl I subNum subBase Sub)
          (execTrace (composeImpl I subNum subBase Sub) (sched t1)) p0 inv1 hpinv1 hnaC
        have hlog_eq : (execTrace (composeImpl I subNum subBase Sub) (sched (t1 + 1))).log =
            (execTrace (composeImpl I subNum subBase Sub) (sched t1)).log ++
            [StepLog.localStep (I := composeImpl I subNum subBase Sub)
              (execTrace (composeImpl I subNum subBase Sub) (sched t1)).stepIdx inv1.opId p0
              inv1.localSt ((composeImpl I subNum subBase Sub).stepLocal p0 inv1.localSt)
              ((composeImpl I subNum subBase Sub).result
                ((composeImpl I subNum subBase Sub).stepLocal p0 inv1.localSt))] := by
          dsimp only [execTrace] at hstep ⊢
          rw [hsc, execTraceFrom_append, execTraceFrom, execTraceFrom, hstep]
        dsimp only [composeOuterStepCount]
        rw [hlog_eq, List.countP_append, List.countP_cons, List.countP_nil]
        simp [isComposeOuterStep, hloc1]
      exact Nat.le_trans (Nat.succ_le_succ hle1) (Nat.le_trans hstep_t1 hle2)
    let T : ℕ → ℕ := Nat.rec (mkStep 0) (fun _ prev => mkStep prev)
    have hT_prop : ∀ r : ℕ,
        (∃ s, (Acomp.exec (Acomp.initConfig inp)
          (List.ofFn (fun i : Fin (T r) => f i.val))).procState p0 = .outer s) ∧
        r + 1 ≤ composeOuterStepCount
          (execTrace (composeImpl (detAlgoAsObjImpl A inp) subNum subBase Sub)
            ((List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ()) ++
              (List.ofFn (fun i : Fin (T r) => f i.val)).map .step)) p0 := by
      intro r; induction r with
      | zero =>
        obtain ⟨_, hs, hcnt⟩ := hmkStep_spec 0
        exact ⟨hs, Nat.le_trans (Nat.le_add_left 1 _) hcnt⟩
      | succ r ih =>
        obtain ⟨_, hs, hcnt⟩ := hmkStep_spec (T r)
        exact ⟨hs, Nat.le_trans (Nat.succ_le_succ ih.2) hcnt⟩
    have hT_mono : ∀ r1 r2 : ℕ, r1 ≤ r2 → T r1 ≤ T r2 := by
      intro r1 r2 hr; induction hr with
      | refl => exact Nat.le_refl _
      | @step r2' _ ih =>
        exact Nat.le_trans ih (Nat.le_of_lt (hmkStep_spec (T r2')).1)
    let I := detAlgoAsObjImpl A inp
    let schedOf (m : ℕ) : List (ImplAction n unitObjSpec) :=
      (List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ()) ++
        (List.ofFn (fun i : Fin m => f i.val)).map .step
    let getBuckets (m : ℕ) := composeImpl_sim_prefix_witness I subNum subBase Sub
      (fun _ _ => True) validSubOp ProcInv (mkInv inp).1 (mkInv inp).2.1
      (mkInv inp).2.2.1 (mkInv inp).2.2.2 hsub_lin (schedOf m)
      (composeDetAlgo_exec_sync A subNum subBase Sub inp (List.ofFn (fun i : Fin m => f i.val))).1
    let bucketsOf (m : ℕ) := Classical.choose (getBuckets m)
    have hbucketsOf (m : ℕ) := Classical.choose_spec (getBuckets m)
    let u (m r : ℕ) : List (Fin n) :=
      (((bucketsOf m).take (n + T r)).flatten).filterMap unitActToFin
    have hu_prop : ∀ m r : ℕ, T r ≤ m →
        (u m r).length ≤ n + T r ∧
        r ≤ (u m r).count p0 ∧
        A.decided ((A.exec (A.initConfig inp) (u m r)).procState p0) = none := by
      intro m r hTm
      have hlen_sched : (schedOf m).length = n + m := by
        simp [schedOf, List.length_append, List.length_map, List.length_finRange, List.length_ofFn]
      have hk_le : n + T r ≤ (schedOf m).length := by omega
      have htake_sched : (schedOf m).take (n + T r) = schedOf (T r) := by
        dsimp only [schedOf]
        have hlen1 : ((List.finRange n).map (fun p => @ImplAction.invoke n unitObjSpec p ())).length = n := by
          simp
        have htake_app : ∀ {α : Type} (l1 l2 : List α) (k : ℕ), l1.length ≤ k →
            (l1 ++ l2).take k = l1 ++ l2.take (k - l1.length) := by
          intro α l1 l2 k hk; induction l1 generalizing k with
          | nil => simp
          | cons x xs ih => cases k with
            | zero => simp at hk
            | succ k => simp [ih k (by simp at hk; omega)]
        rw [htake_app _ _ _ (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left]
        congr 1; rw [← List.map_take]
        congr 1; apply List.ext_getElem
        · simp [Nat.min_eq_left hTm]
        · intro i hi1 hi2; simp at hi2; simp
      obtain ⟨hv_sim, hlen_sim, hproc_sim, hcnt_sim⟩ := (hbucketsOf m).2 (n + T r) hk_le
      rw [htake_sched] at hproc_sim hcnt_sim
      have hlen_fm : ∀ {α β : Type} (fn : α → Option β) (l : List α), (l.filterMap fn).length ≤ l.length := by
        intro α β fn l; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.filterMap_cons]; cases fn x <;> simp <;> omega
      have hlen_u : (u m r).length ≤ n + T r := by
        dsimp only [u, bucketsOf]; exact Nat.le_trans (hlen_fm unitActToFin _) hlen_sim
      have hcnt_u : r ≤ (u m r).count p0 := by
        dsimp only [u, bucketsOf]; rw [filterMap_unitActToFin_count]
        have h1 : r ≤ composeOuterStepCount
            (execTrace (composeImpl I subNum subBase Sub) (schedOf (T r))) p0 - 1 := by
          dsimp only [schedOf, I]
          have hT := (hT_prop r).2; omega
        have h2 : composeOuterStepCount
            (execTrace (composeImpl I subNum subBase Sub) (schedOf (T r))) p0 - 1 ≤
            ((bucketsOf m).take (n + T r)).flatten.countP
              (fun a => match a with | .step q => decide (q = p0) | .invoke _ _ => false) := by
          dsimp only [bucketsOf]
          refine Nat.le_trans (hcnt_sim p0) (Nat.le_of_eq ?_)
          congr 1; funext a; cases a <;> rfl
        exact Nat.le_trans h1 h2
      obtain ⟨_, _, hmTr⟩ := composeDetAlgo_exec_sync A subNum subBase Sub inp
        (List.ofFn (fun i : Fin (T r) => f i.val))
      obtain ⟨invr, hpinvr, hmr⟩ := hmTr p0
      obtain ⟨sr, hsr⟩ := (hT_prop r).1
      rw [hsr] at hmr
      have hnd_sr : A.decided sr = none := by
        have := hndec (T r); rw [hsr] at this
        dsimp only [Acomp, composeDetAlgoWithImpl] at this; exact this
      have hdec_u : A.decided ((A.exec (A.initConfig inp) (u m r)).procState p0) = none := by
        have hloc_r : invr.localSt = .outer sr := by
          generalize invr.localSt = loc at hmr
          cases hmr; rfl
        obtain ⟨invIr, hpIr, _, hlocIr⟩ := hproc_sim p0 invr sr hpinvr hloc_r
        obtain ⟨_, hbr⟩ := sim_detAlgo_bridge A inp _ hv_sim
        have hbr0 := hbr p0; rw [hpIr] at hbr0
        dsimp only [u]; rw [← hbr0, hlocIr]; exact hnd_sr
      exact ⟨hlen_u, hcnt_u, hdec_u⟩
    have hu_prefix : ∀ m r1 r2 : ℕ, r1 ≤ r2 → T r2 ≤ m → u m r1 <+: u m r2 := by
      intro m r1 r2 hr _
      have hT12 : n + T r1 ≤ n + T r2 := Nat.add_le_add_left (hT_mono r1 r2 hr) n
      have htake_pref : (bucketsOf m).take (n + T r1) <+: (bucketsOf m).take (n + T r2) := by
        refine ⟨((bucketsOf m).take (n + T r2)).drop (n + T r1), ?_⟩
        have h1 := List.take_append_drop (n + T r1) ((bucketsOf m).take (n + T r2))
        rw [List.take_take, Nat.min_eq_left hT12] at h1; exact h1
      rcases htake_pref with ⟨suf, hsuf⟩
      apply filterMap_prefix
      rw [← hsuf, List.flatten_append]
      exact List.prefix_append _ _
    let GoodAt (r : ℕ) (v : List (Fin n)) (P : ℕ → Prop) : Prop :=
      (∀ N, ∃ m, N ≤ m ∧ P m) ∧
      (∀ m, P m → T r ≤ m ∧ u m r = v) ∧
      v.length ≤ n + T r ∧ r ≤ v.count p0 ∧
      A.decided ((A.exec (A.initConfig inp) v).procState p0) = none
    have hbase : ∃ v0 P0, GoodAt 0 v0 P0 := by
      let P_init (m : ℕ) : Prop := T 0 ≤ m
      have hinf_init : ∀ N, ∃ m, N ≤ m ∧ P_init m := fun N => ⟨max N (T 0), Nat.le_max_left _ _, Nat.le_max_right _ _⟩
      obtain ⟨v0, hv0_len, hv0_inf⟩ := pigeonhole_bounded_list (Fin.pos p0) (n + T 0) P_init hinf_init
        (fun m => u m 0) (fun m hm => (hu_prop m 0 hm).1)
      let P0 (m : ℕ) : Prop := P_init m ∧ u m 0 = v0
      obtain ⟨m0, _, hm0_p, hm0_eq⟩ := hv0_inf 0
      obtain ⟨_, h0_cnt, h0_dec⟩ := hu_prop m0 0 hm0_p
      rw [hm0_eq] at h0_cnt h0_dec
      exact ⟨v0, P0, hv0_inf, fun m hm => ⟨hm.1, hm.2⟩, hv0_len, h0_cnt, h0_dec⟩
    have hstep_chain : ∀ (r : ℕ) (v : List (Fin n)) (P : ℕ → Prop), GoodAt r v P →
        ∃ v' P', GoodAt (r + 1) v' P' ∧ (∀ m, P' m → P m) ∧ v <+: v' := by
      intro r v P ⟨hinf, hP, _, _, _⟩
      let Q (m : ℕ) : Prop := P m ∧ T (r + 1) ≤ m
      have hinfQ : ∀ N, ∃ m, N ≤ m ∧ Q m := fun N => by
        obtain ⟨m, hm, hpm⟩ := hinf (max N (T (r + 1)))
        exact ⟨m, Nat.le_trans (Nat.le_max_left _ _) hm, hpm, Nat.le_trans (Nat.le_max_right _ _) hm⟩
      obtain ⟨v', hv'_len, hv'_inf⟩ := pigeonhole_bounded_list (Fin.pos p0) (n + T (r + 1)) Q hinfQ
        (fun m => u m (r + 1)) (fun m hm => (hu_prop m (r + 1) hm.2).1)
      let P' (m : ℕ) : Prop := Q m ∧ u m (r + 1) = v'
      obtain ⟨m1, _, ⟨hpm1, hTm1⟩, hm1_eq⟩ := hv'_inf 0
      obtain ⟨_, h1_cnt, h1_dec⟩ := hu_prop m1 (r + 1) hTm1
      rw [hm1_eq] at h1_cnt h1_dec
      have hpref : v <+: v' := by
        rw [← (hP m1 hpm1).2, ← hm1_eq]
        exact hu_prefix m1 r (r + 1) (Nat.le_succ r) hTm1
      exact ⟨v', P', ⟨hv'_inf, fun m hm => ⟨hm.1.2, hm.2⟩, hv'_len, h1_cnt, h1_dec⟩, fun _ hm => hm.1.1, hpref⟩
    let chain : (r : ℕ) → Σ' (v : List (Fin n)) (P : ℕ → Prop), GoodAt r v P :=
      Nat.rec
        ⟨Classical.choose hbase, Classical.choose (Classical.choose_spec hbase),
          Classical.choose_spec (Classical.choose_spec hbase)⟩
        (fun r prev =>
          let hex := hstep_chain r prev.1 prev.2.1 prev.2.2
          ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
            (Classical.choose_spec (Classical.choose_spec hex)).1⟩)
    let v (r : ℕ) : List (Fin n) := (chain r).1
    have hv_good : ∀ r, GoodAt r (v r) (chain r).2.1 := fun r => (chain r).2.2
    have hv_succ_pref : ∀ r, v r <+: v (r + 1) := fun r => by
      dsimp only [v, chain]
      exact (Classical.choose_spec (Classical.choose_spec
        (hstep_chain r (chain r).1 (chain r).2.1 (chain r).2.2))).2.2
    have hv_pref : ∀ r1 r2, r1 ≤ r2 → v r1 <+: v r2 := by
      intro r1 r2 hr; induction hr with
      | refl => exact List.prefix_refl _
      | @step r2' _ ih => exact List.IsPrefix.trans ih (hv_succ_pref r2')
    have hv_len_ge : ∀ r, r ≤ (v r).length := fun r =>
      Nat.le_trans (hv_good r).2.2.2.1 List.count_le_length
    let g (i : ℕ) : Fin n := (v (i + 1))[i]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hv_len_ge (i + 1)))
    have hv_eq_ofFn : ∀ r : ℕ, List.ofFn (fun i : Fin (v r).length => g i) = v r := by
      intro r
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        simp only [List.getElem_ofFn, g]
        by_cases hir : i + 1 ≤ r
        · exact (hv_pref (i + 1) r hir).getElem (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hv_len_ge (i + 1)))
        · have hri : r ≤ i + 1 := by omega
          exact ((hv_pref r (i + 1) hri).getElem hi2).symm
    have hinf_g : InfOften g p0 := infOften_of_ofFn_count_unbounded g p0 fun r =>
      ⟨(v r).length, by rw [hv_eq_ofFn r]; exact (hv_good r).2.2.2.1⟩
    obtain ⟨k, hk_dec⟩ := hA.waitFree inp p0 g hinf_g
    have hk_le_vk : k ≤ (v k).length := hv_len_ge k
    have hpref_k : List.ofFn (fun i : Fin k => g i) <+: v k := by
      rw [← hv_eq_ofFn k]
      refine ⟨(List.ofFn (fun i : Fin (v k).length => g i)).drop k, ?_⟩
      have htake : (List.ofFn (fun i : Fin (v k).length => g i)).take k =
          List.ofFn (fun i : Fin k => g i) := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hk_le_vk]
        · intro i hi1 hi2; simp at hi2; simp
      rw [← htake, List.take_append_drop]
    rcases hpref_k with ⟨suf, hsuf⟩
    cases hd : A.decided ((A.exec (A.initConfig inp) (List.ofFn (fun i : Fin k => g i))).procState p0) with
    | none => rw [hd] at hk_dec; simp at hk_dec
    | some val =>
      have hmono := A.exec_decided_mono (A.exec (A.initConfig inp) (List.ofFn (fun i : Fin k => g i))) suf hd
      rw [← A.exec_append, hsuf] at hmono
      rw [(hv_good k).2.2.2.2] at hmono; cases hmono

/-- Wait-free consensus impossibility lifts across any linearizable, bounded wait-free
implementation using only `(r + 2)`-consensus objects and read/write registers. -/
theorem not_waitFreeConsensus_via_impl (r n midNum : ℕ) (hn : r + 3 ≤ n)
    (midObj : Fin midNum → ObjSpec)
    (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (validSubOp : ∀ b : Fin midNum, Fin n → (midObj b).Op → Prop)
    (hsub_base : ∀ b j, IsConsOrReg (r + 2) (subBase b j))
    (hsub_lin : ∀ b : Fin midNum, LinearizableImpl (Sub b) (validSubOp b))
    (hsub_bwf : ∀ b : Fin midNum, BoundedWaitFreeImpl (Sub b) (validSubOp b))
    (A : DetAlgo n midNum midObj Bool Bool)
    (ProcInv : Fin n → A.State → Prop)
    (hinv_start : ∀ p inp, ProcInv p (A.initState p inp))
    (hinv_loc : ∀ p s, ProcInv p s → A.decided s = none → A.nextAct p s = none →
      ProcInv p (A.stepLocal p s))
    (hinv_obj : ∀ p s b res, ProcInv p s → A.decided s = none → ProcInv p (A.stepObj p s b res))
    (hinv_valid : ∀ p s b mop, ProcInv p s → A.decided s = none →
      A.nextAct p s = some ⟨b, mop⟩ → validSubOp b p mop) :
    ¬ SolvesWaitFreeConsensus A := by
  intro hA
  exact not_waitFreeConsensus_mConsensus_succ r n (flatSum subNum) hn
    (flatBaseObj subNum subBase) (composeImpl_isConsOrReg hsub_base)
    (composeDetAlgoWithImpl A subNum subBase Sub)
    (composeDetAlgoWithImpl_solvesWaitFreeConsensus A subNum subBase Sub validSubOp
      ProcInv hinv_start hinv_loc hinv_obj hinv_valid hsub_lin hsub_bwf hA)

end WaitFreeConsensusReduction

end PNP.Qadri16ConsensusReductionCore

