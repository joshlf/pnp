/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KhanchandaniW19CASPaperLemmas

/-!
# Khanchandani–Wattenhofer (2019/2020) `CAS` Linearizability (`Theorem 14`) & Consensus Numbers

This module formalizes complete Herlihy–Wing linearizability (`Theorem 14`) for Algorithm 1 across
both single-CAS (`2n + 2` registers) and multi-CAS (`2m + 2n` registers) instantiations, together
with the Section 7 deterministic wait-free `CN = 1` impossibility theorems (`rwMaxWriteObjSpec`,
`rwHalfMaxObjSpec`, including repaired Case 5 `write` vs `max-write`/`half-max`) and the 2-step
wait-free `CAS` binary consensus solver over `Ovens23.DetAlgo`.
-/

set_option autoImplicit false

namespace PNP.KhanchandaniW19CASLinearizabilityTheorem

open PNP.Ovens23SwapModelCore
open PNP.KhanchandaniW19TwoElemCASCore
open PNP.KhanchandaniW19CASHistoryInv
open PNP.KhanchandaniW19CASPaperLemmas

/-! ## Section 4: Complete Herlihy–Wing Linearizability (`Theorem 14`) -/

section LinearizabilityTheorem

/-- Candidate linearization pair `(call, resp)` for `call` in `s.calls`:
keeps all `ci = 0` calls with their return values, keeps all Case 3a winning slow-path calls
(`seq5 + 2 ≤ V[o].seq ∧ callId = vOwner o (seq5 + 2)`, even if pending) with `.casAck true`,
keeps all finished Case 3b losing slow-path calls with `.casAck false`, and drops pending
Case 4 calls. -/
def linPairOfCall {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val)
    (c : CallRecord m n Val) : Option (CallRecord m n Val × CASResp Val) :=
  let e := h.callHist c.callId
  if e.ci = 0 then
    c.ret.map (fun r => (c, r))
  else if e.seq5 + 2 ≤ (s.V c.obj).seq ∧ c.callId = h.vOwner c.obj (e.seq5 + 2) then
    some (c, .casAck true)
  else if c.endStep.isSome then
    some (c, .casAck false)
  else
    none

/-- List of linearized `(CallRecord, CASResp)` pairs extracted from `(s, h)`. -/
def keptCalls {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (h : AuxHist m n Val) :
    List (CallRecord m n Val × CASResp Val) :=
  s.calls.filterMap (linPairOfCall s h)

/-- Total lexicographic linearization timestamp `(stepIdx, subOrder, pid)` (`[E5]`, `[P2-3]`):
`ci = 0` calls linearize at `(startStep, 0, pid)`; Case 3a winners at `(vWriteStep, 0, pid)`;
Case 3b finished losers immediately after at `(vWriteStep, 1, pid)`. -/
def keyOfCall {m n : ℕ} {Val : Type} (h : AuxHist m n Val)
    (x : CallRecord m n Val × CASResp Val) : LinKey :=
  let c := x.1
  let e := h.callHist c.callId
  if e.ci = 0 then
    { stepIdx := c.startStep, subOrder := 0, pid := c.proc.val }
  else
    match x.2 with
    | .casAck true => { stepIdx := h.vWriteStep c.obj (e.seq5 + 2), subOrder := 0, pid := c.proc.val }
    | _ => { stepIdx := h.vWriteStep c.obj (e.seq5 + 2), subOrder := 1, pid := c.proc.val }

private theorem nodup_map_filterMap {α β γ : Type} {l : List α} {f : α → Option β}
    {g : β → γ} {k : α → γ}
    (hcompat : ∀ a b, f a = some b → g b = k a) (hnodup : (l.map k).Nodup) :
    ((l.filterMap f).map g).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    cases hfa : f a with
    | none => simp [hfa, ih hnodup.2]
    | some b =>
      simp only [List.filterMap_cons, hfa, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnodup.2⟩
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b', hb', hgb'⟩
      rw [List.mem_filterMap] at hb'
      rcases hb' with ⟨a', ha', hfa'⟩
      apply hnodup.1
      rw [← hcompat a b hfa, ← hgb', hcompat a' b' hfa']
      exact List.mem_map_of_mem ha'

private theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnodup : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.map_cons] at hnodup ⊢
    refine ⟨fun hmem => ?_,
      ih hnodup.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    rcases List.mem_map.1 hmem with ⟨y, hy, hfy⟩
    have heq := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hfy
    subst heq
    exact hnodup.1 hy

private theorem calls_map_callId_nodup {m n : ℕ} {Val : Type}
    {calls : List (CallRecord m n Val)} (hids : ∀ i (hi : i < calls.length), calls[i].callId = i) :
    (calls.map CallRecord.callId).Nodup := by
  refine List.nodup_iff_injective_getElem.2 ?_
  intro i j heq
  have hi : i.val < calls.length := by simpa using i.isLt
  have hj : j.val < calls.length := by simpa using j.isLt
  have heq' : (calls.map CallRecord.callId)[i.val] = (calls.map CallRecord.callId)[j.val] := heq
  simp only [List.getElem_map] at heq'
  rw [hids i.val hi, hids j.val hj] at heq'
  exact Fin.ext heq'

/-- Any finished slow-path call has `seq5 + 2 ≤ (V o).seq` and `vWriteStep o (seq5 + 2) < te`. -/
private theorem slow_finished_vWriteStep_lt {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val))
    {i : ℕ} (hi_lt : i < (stAt hn initVal defaultVal false sched sched.length).1.calls.length)
    (hci : 1 ≤ ((stAt hn initVal defaultVal false sched sched.length).2.callHist i).ci)
    {te : ℕ}
    (hte : (stAt hn initVal defaultVal false sched sched.length).1.calls[i].endStep = some te) :
    let st := stAt hn initVal defaultVal false sched sched.length
    let c := st.1.calls[i]
    let e := st.2.callHist i
    e.seq5 + 2 ≤ (st.1.V c.obj).seq ∧ st.2.vWriteStep c.obj (e.seq5 + 2) < te := by
  obtain ⟨htek, _, hpc20, _⟩ :=
    endStep_slow_witness hn initVal defaultVal false sched sched.length le_rfl i hi_lt hci te hte
  have hv_te := casL20_vSeq_ge hn initVal defaultVal false sched (le_of_lt htek) hpc20
  have hmono := (execCfgWith_mono hn initVal defaultVal false sched (le_of_lt htek)).1
    (stAt hn initVal defaultVal false sched sched.length).1.calls[i].obj
  rw [← stAt_fst, ← stAt_fst] at hmono
  have hi_k := stAt_inv hn initVal defaultVal false sched sched.length
  have h5ev : ((stAt hn initVal defaultVal false sched sched.length).2.callHist i).seq5 % 2 = 0 :=
    (hi_k.calls_meta i hi_lt).1
  have hi_te := stAt_inv hn initVal defaultVal false sched te
  have hv_lt_te : (stAt hn initVal defaultVal false sched te).2.vWriteStep
      ((stAt hn initVal defaultVal false sched sched.length).1.calls[i].obj)
      (((stAt hn initVal defaultVal false sched sched.length).2.callHist i).seq5 + 2) < te := by
    have hlt := (hi_te.vReg_ok _).2.2 _ (by omega) (by omega) hv_te
    rcases hlt with ⟨_, _, _, _, _, _, _, hstep, _⟩
    have hsc := stAt_stepCount hn initVal defaultVal false sched (le_of_lt htek)
    omega
  have hstab := execHist_stable hn initVal defaultVal false sched (le_of_lt htek) le_rfl
  have hweq := (hstab.2.2.2 _ _ hv_te).2
  exact ⟨le_trans hv_te hmono, by rw [hweq]; exact hv_lt_te⟩

private theorem mem_keptCalls_spec {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val))
    {x : CallRecord m n Val × CASResp Val}
    (hx : x ∈ keptCalls (stAt hn initVal defaultVal false sched sched.length).1
      (stAt hn initVal defaultVal false sched sched.length).2) :
    let st := stAt hn initVal defaultVal false sched sched.length
    ∃ hi : x.1.callId < st.1.calls.length,
      st.1.calls[x.1.callId] = x.1 ∧
      linPairOfCall st.1 st.2 x.1 = some x := by
  unfold keptCalls at hx
  rw [List.mem_filterMap] at hx
  rcases hx with ⟨c, hc, hlin⟩
  have hfst : x.1 = c := by
    unfold linPairOfCall at hlin
    by_cases h0 : ((stAt hn initVal defaultVal false sched sched.length).2.callHist c.callId).ci = 0
    · simp only [h0, ↓reduceIte] at hlin
      cases hret : c.ret <;> simp [hret] at hlin
      rw [← hlin]
    · simp only [h0, ↓reduceIte] at hlin
      split_ifs at hlin
      · cases hlin; rfl
      · cases hlin; rfl
  rcases x with ⟨c', r'⟩; dsimp only at hfst; subst hfst
  obtain ⟨i, hi_lt, hic⟩ := List.mem_iff_getElem.1 hc
  have hi_inv := stAt_inv hn initVal defaultVal false sched sched.length
  have hid : c'.callId = i := by rw [← hic]; exact hi_inv.calls_id i hi_lt
  exact ⟨hid ▸ hi_lt, by simpa [hid] using hic, hlin⟩

/-- Slow-path structural summary for any kept call with `ci ≥ 1`. -/
private theorem slow_kept_props {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val))
    {x : CallRecord m n Val × CASResp Val}
    (hx : x ∈ keptCalls (stAt hn initVal defaultVal false sched sched.length).1
      (stAt hn initVal defaultVal false sched sched.length).2)
    (hci : ((stAt hn initVal defaultVal false sched sched.length).2.callHist x.1.callId).ci ≠ 0) :
    let st := stAt hn initVal defaultVal false sched sched.length
    let e := st.2.callHist x.1.callId
    ∃ hi_x : x.1.callId < st.1.calls.length,
      st.1.calls[x.1.callId] = x.1 ∧
      e.seq5 + 2 ≤ (st.1.V x.1.obj).seq ∧ (e.seq5 + 2) % 2 = 0 ∧
      ((x.2 = .casAck true ∧ x.1.callId = st.2.vOwner x.1.obj (e.seq5 + 2) ∧
          keyOfCall st.2 x =
            { stepIdx := st.2.vWriteStep x.1.obj (e.seq5 + 2), subOrder := 0,
              pid := x.1.proc.val }) ∨
       (x.2 = .casAck false ∧ x.1.callId ≠ st.2.vOwner x.1.obj (e.seq5 + 2) ∧
          x.1.endStep.isSome = true ∧
          keyOfCall st.2 x =
            { stepIdx := st.2.vWriteStep x.1.obj (e.seq5 + 2), subOrder := 1,
              pid := x.1.proc.val })) := by
  intro st e
  dsimp only [st, e] at hci ⊢
  obtain ⟨hix, hcx, hlinx⟩ := mem_keptCalls_spec hn initVal defaultVal sched hx
  have hi_inv := stAt_inv hn initVal defaultVal false sched sched.length
  have hev : (e.seq5 + 2) % 2 = 0 := by
    have := (hi_inv.calls_meta x.1.callId hix).1
    dsimp only [e, st] at *; omega
  unfold linPairOfCall at hlinx
  dsimp only at hlinx
  rw [ite_eq_right_of_eq_false _ _ (eq_false hci)] at hlinx
  by_cases hwin : e.seq5 + 2 ≤ (st.1.V x.1.obj).seq ∧ x.1.callId = st.2.vOwner x.1.obj (e.seq5 + 2)
  · dsimp only [e, st] at hwin
    rw [ite_eq_left_of_eq_true _ _ (eq_true hwin)] at hlinx
    have hx2 : x.2 = .casAck true := (congrArg Prod.snd (Option.some.inj hlinx)).symm
    refine ⟨hix, hcx, hwin.1, hev, Or.inl ⟨hx2, hwin.2, ?_⟩⟩
    unfold keyOfCall; dsimp only [e, st]; rw [hx2]; simp [hci]
  · have hwin' : ¬(((stAt hn initVal defaultVal false sched sched.length).2.callHist x.1.callId).seq5 + 2 ≤
        ((stAt hn initVal defaultVal false sched sched.length).1.V x.1.obj).seq ∧
        x.1.callId = (stAt hn initVal defaultVal false sched sched.length).2.vOwner x.1.obj
          (((stAt hn initVal defaultVal false sched sched.length).2.callHist x.1.callId).seq5 + 2)) := hwin
    rw [ite_eq_right_of_eq_false _ _ (eq_false hwin')] at hlinx
    by_cases hfin : x.1.endStep.isSome
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfin)] at hlinx
      have hx2 : x.2 = .casAck false := (congrArg Prod.snd (Option.some.inj hlinx)).symm
      obtain ⟨te, hte⟩ := Option.isSome_iff_exists.1 hfin
      have hte' : (st.1.calls[x.1.callId]'hix).endStep = some te := by rw [hcx]; exact hte
      have hv := (slow_finished_vWriteStep_lt hn initVal defaultVal sched hix (by omega) hte').1
      rw [hcx] at hv
      have hne : x.1.callId ≠ st.2.vOwner x.1.obj (e.seq5 + 2) := fun heq => hwin ⟨hv, heq⟩
      refine ⟨hix, hcx, hv, hev, Or.inr ⟨hx2, hne, hfin, ?_⟩⟩
      unfold keyOfCall; dsimp only [e, st]; rw [hx2]; simp [hci]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfin)] at hlinx; cases hlinx

/-- Every even `2 ≤ y ≤ V[o].seq` has a unique Case-3a winning kept pair in `keptCalls`. -/
private theorem vOwner_kept_spec {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val))
    {o : Fin m} {y : ℕ} (hy2 : 2 ≤ y) (hyev : y % 2 = 0)
    (hyV : y ≤ ((stAt hn initVal defaultVal false sched sched.length).1.V o).seq) :
    let st := stAt hn initVal defaultVal false sched sched.length
    let w := st.2.vOwner o y
    let wrec := (st.1.calls[w]'(
      ((stAt_inv hn initVal defaultVal false sched sched.length).vReg_ok o).2.2 y hy2 hyev hyV).1,
      .casAck true)
    wrec ∈ keptCalls st.1 st.2 ∧
    wrec.1.callId = w ∧
    keyOfCall st.2 wrec =
      { stepIdx := st.2.vWriteStep o y, subOrder := 0, pid := wrec.1.proc.val } ∧
    (∀ x ∈ keptCalls st.1 st.2, x.1.callId = w → x = wrec) := by
  intro st w wrec
  dsimp only [st, w, wrec] at *
  have hi_inv := stAt_inv hn initVal defaultVal false sched sched.length
  obtain ⟨hw, ho, hw1, _, _, hw5, _⟩ := (hi_inv.vReg_ok o).2.2 y hy2 hyev hyV
  have hwid : (st.1.calls[w]'hw).callId = w := by dsimp only [st, w]; exact hi_inv.calls_id _ hw
  have hci0 : (st.2.callHist w).ci ≠ 0 := by dsimp only [st, w]; omega
  have hy_eq : (st.2.callHist w).seq5 + 2 = y := by dsimp only [st, w]; omega
  have hlin : linPairOfCall st.1 st.2 (st.1.calls[w]'hw) = some wrec := by
    unfold linPairOfCall
    dsimp only [st, w, wrec] at *
    rw [hwid, ho, hy_eq]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hci0), ite_eq_left_of_eq_true _ _ (eq_true ⟨hyV, rfl⟩)]
  have hmem : wrec ∈ keptCalls st.1 st.2 := by
    unfold keptCalls; rw [List.mem_filterMap]
    exact ⟨st.1.calls[w]'hw, List.getElem_mem hw, hlin⟩
  have hkey : keyOfCall st.2 wrec =
      { stepIdx := st.2.vWriteStep o y, subOrder := 0, pid := wrec.1.proc.val } := by
    unfold keyOfCall; dsimp only [st, w, wrec] at *; rw [hwid, ho, hy_eq]; simp [hci0]
  refine ⟨hmem, hwid, hkey, fun x hx hxid => ?_⟩
  obtain ⟨_, hcx, hlinx⟩ := mem_keptCalls_spec hn initVal defaultVal sched hx
  simp only [hxid] at hcx
  have hx1 : x.1 = st.1.calls[w]'hw := by dsimp only [st, w]; exact hcx.symm
  rw [hx1, hlin] at hlinx
  exact (Option.some.inj hlinx).symm

private theorem keptCalls_key_inj_lt {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val)) :
    let st := stAt hn initVal defaultVal false sched sched.length
    ∀ x ∈ keptCalls st.1 st.2, ∀ y ∈ keptCalls st.1 st.2,
      x.1.callId < y.1.callId → keyOfCall st.2 x ≠ keyOfCall st.2 y := by
  intro st x hx y hy hlt hkeq
  obtain ⟨hix, hcx, _⟩ := mem_keptCalls_spec hn initVal defaultVal sched hx
  obtain ⟨hiy, hcy, _⟩ := mem_keptCalls_spec hn initVal defaultVal sched hy
  have hi_inv := stAt_inv hn initVal defaultVal false sched sched.length
  have hmono_st := (startStep_strict_mono hn initVal defaultVal false sched sched.length le_rfl).2
    x.1.callId y.1.callId hix hiy hlt
  rw [hcx, hcy] at hmono_st
  by_cases hx0 : (st.2.callHist x.1.callId).ci = 0 <;>
    by_cases hy0 : (st.2.callHist y.1.callId).ci = 0
  · unfold keyOfCall at hkeq; simp [hx0, hy0] at hkeq; omega
  · obtain ⟨_, _, hyv, hyev, hyc⟩ := slow_kept_props hn initVal defaultVal sched hy hy0
    have hnv := (startStep_vWriteAtStep_none hn initVal defaultVal false sched sched.length le_rfl
      y.1.obj ((st.2.callHist y.1.callId).seq5 + 2) (by omega) hyev hyv).2 x.1.callId hix
    rw [hcx] at hnv
    have hkx : keyOfCall st.2 x = { stepIdx := x.1.startStep, subOrder := 0, pid := x.1.proc.val } := by
      unfold keyOfCall; simp [hx0]
    rcases hyc with ⟨_, _, hky⟩ | ⟨_, _, _, hky⟩ <;>
      (rw [hkx, hky] at hkeq; simp only [LinKey.mk.injEq] at hkeq; exact hnv hkeq.1)
  · obtain ⟨_, _, hxv, hxev, hxc⟩ := slow_kept_props hn initVal defaultVal sched hx hx0
    have hnv := (startStep_vWriteAtStep_none hn initVal defaultVal false sched sched.length le_rfl
      x.1.obj ((st.2.callHist x.1.callId).seq5 + 2) (by omega) hxev hxv).2 y.1.callId hiy
    rw [hcy] at hnv
    have hky : keyOfCall st.2 y = { stepIdx := y.1.startStep, subOrder := 0, pid := y.1.proc.val } := by
      unfold keyOfCall; simp [hy0]
    rcases hxc with ⟨_, _, hkx⟩ | ⟨_, _, _, hkx⟩ <;>
      (rw [hkx, hky] at hkeq; simp only [LinKey.mk.injEq] at hkeq; exact hnv hkeq.1.symm)
  · obtain ⟨_, _, hxv, hxev, hxc⟩ := slow_kept_props hn initVal defaultVal sched hx hx0
    obtain ⟨_, _, hyv, hyev, hyc⟩ := slow_kept_props hn initVal defaultVal sched hy hy0
    obtain ⟨_, _, _, _, _, _, _, _, hwat_x, _⟩ :=
      (hi_inv.vReg_ok x.1.obj).2.2 _ (by omega) hxev hxv
    obtain ⟨_, _, _, _, _, _, _, _, hwat_y, _⟩ :=
      (hi_inv.vReg_ok y.1.obj).2.2 _ (by omega) hyev hyv
    rcases hxc with ⟨_, hwx, hkx⟩ | ⟨_, _, hfx, hkx⟩ <;>
      rcases hyc with ⟨_, hwy, hky⟩ | ⟨_, _, _, hky⟩ <;>
      (rw [hkx, hky] at hkeq; simp only [LinKey.mk.injEq] at hkeq) <;>
      try exact absurd hkeq.2.1 (by decide)
    · rw [hkeq.1] at hwat_x
      have heq_oy : x.1.obj = y.1.obj ∧
          (st.2.callHist x.1.callId).seq5 + 2 = (st.2.callHist y.1.callId).seq5 + 2 := by
        have htmp := hwat_x.symm.trans hwat_y
        simp only [Option.some.injEq, Prod.mk.injEq] at htmp
        dsimp only [st]; exact htmp
      have hwin_eq : x.1.callId = y.1.callId := by
        dsimp only [st] at *; rw [hwx, hwy, heq_oy.1, heq_oy.2]
      omega
    · have hpr_eq : x.1.proc = y.1.proc := Fin.ext hkeq.2.2
      have hprec := same_proc_calls_precede hn initVal defaultVal false sched le_rfl
        x.1.callId y.1.callId hix hiy hlt (by rw [hcx, hcy, hpr_eq])
      rcases hprec with ⟨te, hte, hlt_start⟩
      rw [hcy] at hlt_start
      dsimp only [st] at hx0
      have hv_lt_te := (slow_finished_vWriteStep_lt hn initVal defaultVal sched hix (by omega) hte).2
      rw [hcx] at hv_lt_te
      have hwm := (hi_inv.calls_meta y.1.callId hiy).2.2.2.1 ((st.2.callHist y.1.callId).seq5 + 2)
        (by omega) hyev (by rw [hcy]; exact hyv)
      rw [hcy] at hwm
      have hy_start_le : y.1.startStep ≤ st.2.vWriteStep y.1.obj ((st.2.callHist y.1.callId).seq5 + 2) := by
        by_contra hlt_y
        have := hwm.mpr (Nat.lt_of_not_le hlt_y)
        dsimp only [st] at *; omega
      dsimp only [st] at *; omega

/-- Distinct kept calls in `keptCalls` always receive distinct `keyOfCall` timestamps. -/
theorem keptCalls_key_inj {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val)) :
    let st := stAt hn initVal defaultVal false sched sched.length
    ∀ x ∈ keptCalls st.1 st.2, ∀ y ∈ keptCalls st.1 st.2,
      keyOfCall st.2 x = keyOfCall st.2 y → x = y := by
  intro st x hx y hy hkeq
  obtain ⟨_, hcx, hlinx⟩ := mem_keptCalls_spec hn initVal defaultVal sched hx
  obtain ⟨_, hcy, hliny⟩ := mem_keptCalls_spec hn initVal defaultVal sched hy
  rcases Nat.lt_trichotomy x.1.callId y.1.callId with hlt | heq | hgt
  · exact False.elim (keptCalls_key_inj_lt hn initVal defaultVal sched x hx y hy hlt hkeq)
  · have hx1 : x.1 = y.1 := by simp only [heq] at hcx; exact hcx.symm.trans hcy
    rw [← hx1] at hliny
    exact Option.some.inj (hlinx.symm.trans hliny)
  · exact False.elim (keptCalls_key_inj_lt hn initVal defaultVal sched y hy x hx hgt hkeq.symm)

/-- The `sortByLinKey`-ordered completion of `keptCalls` is sequentially valid under `seqCASExec`. -/
theorem keptCalls_seqValid {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val)) :
    let st := stAt hn initVal defaultVal false sched sched.length
    let sorted := sortByLinKey (keyOfCall st.2) (keptCalls st.1 st.2)
    (seqCASExec initVal (sorted.map (fun x => (x.1.obj, x.1.op, x.2)))).isSome := by
  intro st sorted
  let keyOf := keyOfCall st.2
  let kept := keptCalls st.1 st.2
  have hi_inv := stAt_inv hn initVal defaultVal false sched sched.length
  have hnodup_id : (kept.map (fun x => x.1.callId)).Nodup :=
    nodup_map_filterMap (fun c b h => by
      unfold linPairOfCall at h
      by_cases h0 : (st.2.callHist c.callId).ci = 0
      · simp only [h0, ↓reduceIte] at h
        cases hr : c.ret <;> simp [hr] at h
        rw [← h]
      · simp only [h0, ↓reduceIte] at h
        split_ifs at h <;> (cases h; rfl)) (calls_map_callId_nodup hi_inv.calls_id)
  have hnodup_key : (kept.map keyOf).Nodup :=
    nodup_map_of_inj_on (List.Nodup.of_map (fun x => x.1.callId) hnodup_id)
      (keptCalls_key_inj hn initVal defaultVal sched)
  have hmain : ∀ (l : List (CallRecord m n Val × CASResp Val)) (ver : Fin m → ℕ),
      l.Pairwise (fun a b => LinKey.lt (keyOf a) (keyOf b)) →
      (∀ x ∈ l, x ∈ kept) →
      (∀ z ∈ kept, z ∈ l ∨ (∀ hd ∈ l, LinKey.lt (keyOf z) (keyOf hd))) →
      (∀ o, (ver o) % 2 = 0 ∧ ver o ≤ (st.1.V o).seq) →
      (∀ o y, 2 ≤ y → y % 2 = 0 → y ≤ (st.1.V o).seq →
        (ver o < y ↔ ∃ x ∈ l, x.1.callId = st.2.vOwner o y)) →
      (seqCASExec (fun o => expectedVal initVal st.2 o (ver o))
        (l.map (fun x => (x.1.obj, x.1.op, x.2)))).isSome := by
    intro l
    induction l with
    | nil => intro ver _ _ _ _ _; simp [seqCASExec]
    | cons hd tl ih =>
      intro ver hpair hsub hsuff hver hwin_mem
      rcases List.pairwise_cons.1 hpair with ⟨h_hd_lt, hpair_tl⟩
      have hhd_mem : hd ∈ kept := hsub hd List.mem_cons_self
      obtain ⟨hix, hcx, hlinx⟩ := mem_keptCalls_spec hn initVal defaultVal sched hhd_mem
      have hsub_tl : ∀ x ∈ tl, x ∈ kept := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hsuff_tl : ∀ z ∈ kept, z ∈ tl ∨ (∀ hd' ∈ tl, LinKey.lt (keyOf z) (keyOf hd')) := by
        intro z hz
        rcases hsuff z hz with hzin | hz_lt
        · rcases List.mem_cons.1 hzin with rfl | hztl
          · exact Or.inr h_hd_lt
          · exact Or.inl hztl
        · exact Or.inr (fun hd' hhd' => hz_lt hd' (List.mem_cons_of_mem _ hhd'))
      rcases hi_inv.calls_meta hd.1.callId hix with ⟨h5ev, h5V, _, hwin_before, _, _, hrd, hc0, hc1⟩
      rw [hcx] at h5V hwin_before hrd hc0 hc1
      let o := hd.1.obj
      by_cases hci0 : (st.2.callHist hd.1.callId).ci = 0
      · have hver_eq : ver o = (st.2.callHist hd.1.callId).seq5 := by
          have h_lt_iff : ∀ y, 2 ≤ y → y % 2 = 0 → y ≤ (st.1.V o).seq →
              (ver o < y ↔ (st.2.callHist hd.1.callId).seq5 < y) := by
            intro y hy2 hyev hyV
            have hwb := hwin_before y hy2 hyev hyV
            have hwm := hwin_mem o y hy2 hyev hyV
            obtain ⟨hwy_mem, hwy_id, hwy_key, hwy_uniq⟩ :=
              vOwner_kept_spec hn initVal defaultVal sched hy2 hyev hyV
            have h_k_ne : hd.1.startStep ≠ st.2.vWriteStep o y := by
              have hnv := (startStep_vWriteAtStep_none hn initVal defaultVal false sched sched.length le_rfl
                o y hy2 hyev hyV).2 hd.1.callId hix
              rw [hcx] at hnv; exact hnv
            have h_hd_lin : keyOf hd = ⟨hd.1.startStep, 0, hd.1.proc.val⟩ := by
              dsimp only [keyOf]; unfold keyOfCall; simp [hci0]
            constructor
            · intro hvy
              rcases hwm.1 hvy with ⟨x', hx', hx'id⟩
              have hx'eq : x' = _ := hwy_uniq x' (hsub x' hx') hx'id
              have hlt_k : LinKey.lt (keyOf hd) (keyOf x') := by
                rcases List.mem_cons.1 hx' with rfl | hxtl
                · exfalso
                  obtain ⟨_, _, hw1, _⟩ := (hi_inv.vReg_ok o).2.2 y hy2 hyev hyV
                  dsimp only [st] at *
                  rw [← hx'id] at hw1; omega
                · exact h_hd_lt x' hxtl
              dsimp only [keyOf, st, o] at *
              rw [hx'eq, h_hd_lin, hwy_key] at hlt_k
              unfold LinKey.lt at hlt_k; dsimp only [st, o] at hlt_k ⊢
              have hstep_lt :
                  hd.1.startStep <
                    (stAt hn initVal defaultVal false sched sched.length).2.vWriteStep hd.1.obj y := by
                omega
              by_contra hle_y
              exact Nat.lt_asymm hstep_lt (hwb.1 (by omega))
            · intro h5y
              dsimp only [st, o] at *
              have hle_step : hd.1.startStep < st.2.vWriteStep o y := by
                by_contra hge
                dsimp only [st, o] at hge h_k_ne ⊢
                have := hwb.2 (by omega)
                omega
              exact hwm.2 ⟨_, (by
                rcases hsuff _ hwy_mem with h | hnot
                · exact h
                · exfalso
                  have hnot_hd := hnot hd List.mem_cons_self
                  dsimp only [keyOf, st, o] at hnot_hd h_hd_lin
                  rw [hwy_key, h_hd_lin] at hnot_hd
                  unfold LinKey.lt at hnot_hd; dsimp only [st, o] at hnot_hd; omega), hwy_id⟩
          have hve := (hver o).1; have hvV := (hver o).2
          have h5e_o : (st.2.callHist hd.1.callId).seq5 % 2 = 0 := by dsimp only [st]; exact h5ev
          have h5V_o : (st.2.callHist hd.1.callId).seq5 ≤ (st.1.V o).seq := by dsimp only [st, o]; exact h5V
          by_cases hlt5 : ver o < (st.2.callHist hd.1.callId).seq5
          · dsimp only [st, o] at *
            have hlt_v := (h_lt_iff (ver hd.1.obj + 2) (by omega) (by omega) (by omega)).1 (by omega)
            omega
          · by_cases hgt5 : (st.2.callHist hd.1.callId).seq5 < ver o
            · have hgt_v := (h_lt_iff (ver o) (by omega) hve hvV).2 hgt5
              dsimp only [st, o] at *; omega
            · dsimp only [st, o] at *; omega
        have hstep_ok :
            let state := fun o' => expectedVal initVal st.2 o' (ver o')
            let res := applyCASStep state o hd.1.op
            res.2 = hd.2 ∧ res.1 = state := by
          dsimp only
          unfold linPairOfCall at hlinx
          dsimp only [st] at hci0 hlinx
          rw [ite_eq_left_of_eq_true _ _ (eq_true hci0)] at hlinx
          obtain ⟨_, _, hcas⟩ := hc0 hci0
          cases hop : hd.1.op with
          | read =>
            obtain ⟨_, _, _, hret_r⟩ := hrd hop
            rw [hret_r] at hlinx; simp only [Option.map_some, Option.some.injEq] at hlinx
            have hr_eq : hd.2 = CASResp.readVal (expectedVal initVal st.2 o (ver o)) := by
              rw [← hlinx, hver_eq]
            unfold applyCASStep; dsimp only [casObjSpec]
            exact ⟨hr_eq.symm, Function.update_eq_self _ _⟩
          | cas a b =>
            rcases hcas a b hop with ⟨hne_a, hret_f⟩ | ⟨heq_a, heq_ab, hret_t⟩
            · rw [hret_f] at hlinx; simp only [Option.map_some, Option.some.injEq] at hlinx
              have hne_a' : expectedVal initVal st.2 o (ver o) ≠ a := by rw [hver_eq]; exact hne_a.symm
              unfold applyCASStep; dsimp only [casObjSpec]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hne_a')]
              exact ⟨by rw [← hlinx], Function.update_eq_self _ _⟩
            · rw [hret_t] at hlinx; simp only [Option.map_some, Option.some.injEq] at hlinx
              have heq_a' : expectedVal initVal st.2 o (ver o) = a := by rw [hver_eq]; exact heq_a.symm
              unfold applyCASStep; dsimp only [casObjSpec]
              rw [ite_eq_left_of_eq_true _ _ (eq_true heq_a')]
              refine ⟨by rw [← hlinx], ?_⟩
              rw [← heq_ab, ← heq_a']
              exact Function.update_eq_self _ _
        simp only [List.map_cons, seqCASExec]
        rw [hstep_ok.1]
        split_ifs with h_eq
        swap; · exact False.elim (h_eq rfl)
        rw [hstep_ok.2]
        refine ih ver hpair_tl hsub_tl hsuff_tl hver ?_
        intro o' y hy2 hyev hyV
        constructor
        · intro hvy
          rcases (hwin_mem o' y hy2 hyev hyV).1 hvy with ⟨x', hx', hx'id⟩
          rcases List.mem_cons.1 hx' with rfl | hxtl
          · exfalso
            obtain ⟨_, _, hw1, _⟩ := (hi_inv.vReg_ok o').2.2 y hy2 hyev hyV
            dsimp only [st] at *; rw [← hx'id] at hw1; omega
          · exact ⟨x', hxtl, hx'id⟩
        · rintro ⟨x', hxtl, hx'id⟩
          exact (hwin_mem o' y hy2 hyev hyV).2 ⟨x', List.mem_cons_of_mem _ hxtl, hx'id⟩
      · have hci1 : 1 ≤ (st.2.callHist hd.1.callId).ci := by dsimp only [st] at *; omega
        obtain ⟨_, _, hy0_V, hy0_ev, hdc⟩ := slow_kept_props hn initVal defaultVal sched hhd_mem hci0
        let y0 := (st.2.callHist hd.1.callId).seq5 + 2
        have hy0_2 : 2 ≤ y0 := by dsimp [y0, st]; omega
        rcases hdc with ⟨hd_r, hd_win, hd_key⟩ | ⟨hd_r, hd_lose, hd_fin, hd_key⟩
        · have hver_eq : ver o = (st.2.callHist hd.1.callId).seq5 := by
            have hlt_y0 : ver o < y0 :=
              (hwin_mem o y0 hy0_2 hy0_ev hy0_V).2 ⟨hd, List.mem_cons_self, hd_win⟩
            have hge_y0 : y0 - 2 ≤ ver o := by
              by_cases hy4 : y0 = 2
              · rw [hy4]; omega
              · have hy_prev_2 : 2 ≤ y0 - 2 := by dsimp only [y0, st] at *; omega
                have hy_prev_ev : (y0 - 2) % 2 = 0 := by dsimp only [y0, st] at *; omega
                have hy_prev_V : y0 - 2 ≤ (st.1.V o).seq := by dsimp only [st, y0, o] at *; omega
                have hlt_steps : st.2.vWriteStep o (y0 - 2) < st.2.vWriteStep o y0 := by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmono⟩ :=
                    (hi_inv.vReg_ok o).2.2 y0 hy0_2 hy0_ev hy0_V
                  exact (hmono (y0 - 2) hy_prev_2 hy_prev_ev (by omega)).1 (by omega)
                obtain ⟨_, hwp_id, hwp_key, hwp_uniq⟩ :=
                  vOwner_kept_spec hn initVal defaultVal sched hy_prev_2 hy_prev_ev hy_prev_V
                by_contra hlt_bad
                rcases (hwin_mem o (y0 - 2) hy_prev_2 hy_prev_ev hy_prev_V).1 (by omega) with
                  ⟨x', hx', hx'id⟩
                rw [hwp_uniq x' (hsub x' hx') hx'id] at hx'
                rcases List.mem_cons.1 hx' with heq_hd | hwtl
                · obtain ⟨_, _, _, _, _, hw_seq, _⟩ :=
                    (hi_inv.vReg_ok o).2.2 y0 hy0_2 hy0_ev hy0_V
                  obtain ⟨_, _, _, _, _, hwp_seq, _⟩ :=
                    (hi_inv.vReg_ok o).2.2 (y0 - 2) hy_prev_2 hy_prev_ev hy_prev_V
                  have hid_eq : st.2.vOwner o (y0 - 2) = st.2.vOwner o y0 :=
                    hwp_id.symm.trans ((congrArg (fun z => z.1.callId) heq_hd).trans hd_win)
                  rw [hid_eq] at hwp_seq
                  dsimp only [st, y0, o] at *
                  omega
                · have hlt_k := h_hd_lt _ hwtl
                  dsimp only [keyOf] at hlt_k
                  rw [hd_key, hwp_key] at hlt_k
                  unfold LinKey.lt at hlt_k
                  dsimp only [st, y0, o] at hlt_steps hlt_k ⊢
                  omega
            have hve := (hver o).1; dsimp only [st, y0, o] at *; omega
          rcases (hi_inv.calls_meta hd.1.callId hix).2.2.2.2.2.2.2.2 hci1 with
            ⟨_, _, ⟨oldV, newV, hop⟩, hcas_eq, _⟩
          rw [hcx] at hcas_eq hop
          have hcas_spec := hcas_eq oldV newV hop
          have hstep_ok :
              let state := fun o' => expectedVal initVal st.2 o' (ver o')
              let res := applyCASStep state o hd.1.op
              res.2 = hd.2 ∧
              res.1 = fun o' => expectedVal initVal st.2 o' (Function.update ver o y0 o') := by
            dsimp only
            have ha_eq : expectedVal initVal st.2 o (ver o) = oldV := by
              rw [hver_eq]; exact hcas_spec.1.symm
            have hnext_eq : newV = expectedVal initVal st.2 o y0 := by
              unfold expectedVal
              have hy0_ne : y0 ≠ 0 := by omega
              dsimp only [st, y0, o] at *
              rw [ite_eq_right_of_eq_false _ _ (eq_false hy0_ne), ← hd_win, hcas_spec.2.2]
            simp only [applyCASStep, casObjSpec, hop, ha_eq, ↓reduceIte, hd_r, true_and]
            funext o'
            by_cases hoo : o' = o
            · subst hoo; simp [Function.update_self, hnext_eq]
            · simp [Function.update_of_ne hoo]
          simp only [List.map_cons, seqCASExec]
          rw [hstep_ok.1]
          split_ifs with h_eq
          swap; · exact False.elim (h_eq rfl)
          rw [hstep_ok.2]
          refine ih (Function.update ver o y0) hpair_tl hsub_tl hsuff_tl ?_ ?_
          · intro o'
            by_cases hoo : o' = o
            · subst hoo
              try dsimp only [o, st] at hy0_V
              simp only [Function.update_self]; exact ⟨hy0_ev, hy0_V⟩
            · simp [Function.update_of_ne hoo, hver o']
          · intro o' y hy2 hyev hyV
            by_cases hoo : o' = o
            · subst hoo
              rw [Function.update_self]
              by_cases hy_eq : y = y0
              · subst hy_eq
                constructor
                · intro hlt; omega
                · rintro ⟨x', hxtl, hx'id⟩
                  have hne_hd : x' ≠ hd := fun heq => by
                    rw [heq] at hxtl; exact linKey_lt_irrefl _ (h_hd_lt hd hxtl)
                  have hx'eq : x'.1.callId = hd.1.callId := hx'id.trans hd_win.symm
                  obtain ⟨_, hcx', hlinx'⟩ := mem_keptCalls_spec hn initVal defaultVal sched (hsub_tl x' hxtl)
                  simp only [hx'eq] at hcx'
                  have hxs : x'.1 = hd.1 := hcx'.symm.trans hcx
                  rw [← hxs] at hlinx
                  exact False.elim (hne_hd (Option.some.inj (hlinx'.symm.trans hlinx)))
              · have h_lt_iff : y0 < y ↔ ver o < y := by have hve := (hver o).1; dsimp only [st, y0] at *; omega
                rw [h_lt_iff, hwin_mem o y hy2 hyev hyV]
                constructor
                · rintro ⟨x', hx', hx'id⟩
                  rcases List.mem_cons.1 hx' with rfl | hxtl
                  · exfalso
                    obtain ⟨_, _, _, _, _, hseq_y, _⟩ := (hi_inv.vReg_ok o).2.2 y hy2 hyev hyV
                    obtain ⟨_, _, _, _, _, hseq_y0, _⟩ := (hi_inv.vReg_ok o).2.2 y0 hy0_2 hy0_ev hy0_V
                    dsimp only [st, y0] at *
                    rw [← hx'id] at hseq_y; rw [← hd_win] at hseq_y0; omega
                  · exact ⟨x', hxtl, hx'id⟩
                · rintro ⟨x', hxtl, hx'id⟩
                  exact ⟨x', List.mem_cons_of_mem _ hxtl, hx'id⟩
            · rw [Function.update_of_ne hoo, hwin_mem o' y hy2 hyev hyV]
              constructor
              · rintro ⟨x', hx', hx'id⟩
                rcases List.mem_cons.1 hx' with rfl | hxtl
                · exfalso
                  obtain ⟨_, ho_eq, _⟩ := (hi_inv.vReg_ok o').2.2 y hy2 hyev hyV
                  have hco := hcx; dsimp only [st] at *; simp only [hx'id] at hco
                  rw [hco] at ho_eq; exact hoo ho_eq.symm
                · exact ⟨x', hxtl, hx'id⟩
              · rintro ⟨x', hxtl, hx'id⟩
                exact ⟨x', List.mem_cons_of_mem _ hxtl, hx'id⟩
        · have hver_eq : ver o = y0 := by
            obtain ⟨hwy0_mem, hwy0_id, hwy0_key, hwy0_uniq⟩ :=
              vOwner_kept_spec hn initVal defaultVal sched hy0_2 hy0_ev hy0_V
            have hwy0_not : ¬ ∃ x' ∈ hd :: tl, x'.1.callId = st.2.vOwner o y0 := by
              rintro ⟨x', hx', hx'id⟩
              rcases List.mem_cons.1 hx' with heq_hd | htl
              · exact hd_lose ((congrArg (fun z => z.1.callId) heq_hd.symm).trans hx'id)
              · have h_lt := h_hd_lt _ htl
                rw [hwy0_uniq x' (hsub x' hx') hx'id] at h_lt
                dsimp only [keyOf, st, o] at h_lt
                rw [hd_key, hwy0_key] at h_lt
                unfold LinKey.lt at h_lt; dsimp only [st, o, y0] at h_lt; omega
            have hge_y0 : y0 ≤ ver o := by
              by_contra hlt
              rcases (hwin_mem o y0 hy0_2 hy0_ev hy0_V).1 (by omega) with ⟨x', hx', hx'id⟩
              exact hwy0_not ⟨x', hx', hx'id⟩
            have hle_y0 : ver o ≤ y0 := by
              by_contra hgt
              have hve := (hver o).1; have hvV := (hver o).2
              have hprev_2 : 2 ≤ ver o := by dsimp only [y0, st] at *; omega
              have hlt_steps : st.2.vWriteStep o y0 < st.2.vWriteStep o (ver o) := by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, hmono⟩ :=
                  (hi_inv.vReg_ok o).2.2 (ver o) hprev_2 hve hvV
                exact (hmono y0 hy0_2 hy0_ev (by dsimp only [st, y0] at *; omega)).1 (by omega)
              obtain ⟨hwv_mem, hwv_id, hwv_key, _⟩ :=
                vOwner_kept_spec hn initVal defaultVal sched hprev_2 hve hvV
              have hlt_v := (hwin_mem o (ver o) hprev_2 hve hvV).2 ⟨_, (by
                rcases hsuff _ hwv_mem with h | hnot
                · exact h
                · exfalso
                  have hnot_hd := hnot hd List.mem_cons_self
                  dsimp only [keyOf, st, o] at hnot_hd hd_key
                  rw [hwv_key, hd_key] at hnot_hd
                  unfold LinKey.lt at hnot_hd; dsimp only [st, o, y0] at hlt_steps hnot_hd; omega), hwv_id⟩
              omega
            omega
          rcases (hi_inv.calls_meta hd.1.callId hix).2.2.2.2.2.2.2.2 hci1 with
            ⟨_, _, ⟨oldV, newV, hop⟩, hcas_eq, _⟩
          rw [hcx] at hcas_eq hop
          have hcas_spec := hcas_eq oldV newV hop
          let w := st.2.vOwner o y0
          obtain ⟨hw, hwo, hw1, _, _, hw5, _⟩ := (hi_inv.vReg_ok o).2.2 y0 hy0_2 hy0_ev hy0_V
          rcases (hi_inv.calls_meta w hw).2.2.2.2.2.2.2.2 hw1 with
            ⟨_, _, ⟨oldW, newW, hopW⟩, hcasW, _⟩
          have hcasW_spec := hcasW oldW newW hopW
          have hstate_ne : expectedVal initVal st.2 o (ver o) ≠ oldV := by
            rw [hver_eq]
            unfold expectedVal
            have hy0_ne : y0 ≠ 0 := by omega
            dsimp only [st, y0, w, o] at *
            rw [ite_eq_right_of_eq_false _ _ (eq_false hy0_ne)]
            have hseq_eq : (st.2.callHist w).seq5 = (st.2.callHist hd.1.callId).seq5 := by
              dsimp only [st, w, y0, o] at *; omega
            have hold_eq : oldW = oldV := by
              have h1 := hcasW_spec.1
              dsimp only [st, w] at *
              rw [hwo, hseq_eq] at h1
              exact h1.trans hcas_spec.1.symm
            rw [hcasW_spec.2.2, ← hold_eq]
            exact hcasW_spec.2.1.symm
          have hstep_ok :
              let state := fun o' => expectedVal initVal st.2 o' (ver o')
              let res := applyCASStep state o hd.1.op
              res.2 = hd.2 ∧ res.1 = state := by
            dsimp only
            simp [applyCASStep, casObjSpec, hop, hstate_ne, hd_r]
          simp only [List.map_cons, seqCASExec]
          rw [hstep_ok.1]
          split_ifs with h_eq
          swap; · exact False.elim (h_eq rfl)
          rw [hstep_ok.2]
          refine ih ver hpair_tl hsub_tl hsuff_tl hver ?_
          intro o' y hy2 hyev hyV
          constructor
          · intro hvy
            rcases (hwin_mem o' y hy2 hyev hyV).1 hvy with ⟨x', hx', hx'id⟩
            rcases List.mem_cons.1 hx' with rfl | hxtl
            · exfalso
              obtain ⟨_, ho_eq, _, _, _, hy_seq, _⟩ := (hi_inv.vReg_ok o').2.2 y hy2 hyev hyV
              have hco := hcx; dsimp only [st, y0] at *; simp only [hx'id] at hco
              rw [hco] at ho_eq; subst ho_eq
              rw [← hx'id] at hy_seq
              have : y = y0 := by dsimp [y0, st] at *; omega
              subst this
              exact hd_lose hx'id
            · exact ⟨x', hxtl, hx'id⟩
          · rintro ⟨x', hxtl, hx'id⟩
            exact (hwin_mem o' y hy2 hyev hyV).2 ⟨x', List.mem_cons_of_mem _ hxtl, hx'id⟩
  have hpair_sorted : sorted.Pairwise (fun a b => LinKey.lt (keyOf a) (keyOf b)) :=
    pairwise_sortByLinKey keyOf kept hnodup_key
  have hsub_sorted : ∀ x ∈ sorted, x ∈ kept := fun x hx => (mem_sortByLinKey keyOf x kept).1 hx
  have hsuff_sorted : ∀ z ∈ kept, z ∈ sorted ∨ (∀ hd ∈ sorted, LinKey.lt (keyOf z) (keyOf hd)) :=
    fun z hz => Or.inl ((mem_sortByLinKey keyOf z kept).2 hz)
  have hver0 : ∀ o : Fin m, (0 : ℕ) % 2 = 0 ∧ 0 ≤ (st.1.V o).seq := fun _ => ⟨rfl, Nat.zero_le _⟩
  have hwin0 : ∀ (o : Fin m) (y : ℕ), 2 ≤ y → y % 2 = 0 → y ≤ (st.1.V o).seq →
      ((0 : ℕ) < y ↔ ∃ x ∈ sorted, x.1.callId = st.2.vOwner o y) := by
    intro o y hy2 hyev hyV
    constructor
    · intro _
      have hvo := vOwner_kept_spec hn initVal defaultVal sched hy2 hyev hyV
      exact ⟨_, (mem_sortByLinKey keyOf _ kept).2 hvo.1, hvo.2.1⟩
    · intro _; omega
  have hres := hmain sorted (fun _ => 0) hpair_sorted hsub_sorted hsuff_sorted hver0 hwin0
  simpa [expectedVal] using hres

/-- **Theorem 14 (Wait-Free Linearizable `CAS` Implementation over `{read, write, half-max,
max-write}`):** For any `m ≥ 1` `CAS` objects and `n ≥ 1` processes, Algorithm 1:
1. Uses `2 * m + 2 * n` shared registers (`2 * n + 2` for `m = 1`).
2. Is **wait-free `O(1)`-time**: `read()` takes `1` step, `cas(a, b)` finishes within `10` steps.
3. Is **Herlihy–Wing linearizable** for every finite schedule `sched`.
4. Has `O(log T + log n + W)` register field bit-width (`bitWidth_bounds_exec`). -/
theorem theorem14_alg1_waitFree_linearizable {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val)) :
    let finalState := execCfg (initCfg hn initVal defaultVal) sched
    regCount m n = 2 * m + 2 * n ∧
    (∀ (s : CASSimState m n Val) (p : Fin n) (o : Fin m),
      s.pc p = .idle → (stepCfg s (.invoke p o .read)).pc p = .idle) ∧
    (∀ (s : CASSimState m n Val) (p : Fin n) (o : Fin m) (a b : Val) (rest : List (SchedAct m n Val)),
      (∀ act ∈ rest, act.proc = p → act = .advance p) →
      9 ≤ rest.count (.advance p) →
      (execCfg (stepCfg s (.invoke p o (.cas a b))) rest).pc p = .idle) ∧
    IsLinearizable initVal finalState.calls := by
  refine ⟨rfl, fun s p o hp => read_takes_1_step false s p o hp,
    fun s p o a b rest hno hcnt => cas_finishes_within_10_steps false s p o a b rest hno hcnt, ?_⟩
  let st := stAt hn initVal defaultVal false sched sched.length
  have hst_eq : execCfg (initCfg hn initVal defaultVal) sched = st.1 := by
    dsimp only [st]; rw [stAt_fst, List.take_length]
  rw [hst_eq]
  have hi_inv := stAt_inv hn initVal defaultVal false sched sched.length
  let kept := keptCalls st.1 st.2
  let keyOf := keyOfCall st.2
  have hmem : ∀ x ∈ kept, x.1 ∈ st.1.calls ∧ (x.1.endStep.isSome → x.1.ret = some x.2) := by
    intro x hx
    obtain ⟨hix, hcx, hlinx⟩ := mem_keptCalls_spec hn initVal defaultVal sched hx
    refine ⟨List.mem_iff_getElem.2 ⟨x.1.callId, hix, hcx⟩, fun hend => ?_⟩
    by_cases hci0 : (st.2.callHist x.1.callId).ci = 0
    · unfold linPairOfCall at hlinx
      dsimp only [st] at hlinx hci0 ⊢
      rw [ite_eq_left_of_eq_true _ _ (eq_true hci0)] at hlinx
      cases hret : x.1.ret <;> simp [hret] at hlinx
      rw [← hlinx]
    · have hci1 : 1 ≤ (st.2.callHist x.1.callId).ci := by dsimp only [st] at *; omega
      have hcas_iff := (cas_ret_true_iff_vOwner hn initVal defaultVal sched le_rfl hix hci1).2
      have hcas_true := (cas_ret_true_iff_vOwner hn initVal defaultVal sched le_rfl hix hci1).1
      rw [hcx] at hcas_iff hcas_true
      obtain ⟨_, _, hv, _, hbr⟩ := slow_kept_props hn initVal defaultVal sched hx hci0
      rcases hbr with ⟨hx2, hwin, _⟩ | ⟨hx2, hne, _, _⟩
      · rw [hx2]; exact hcas_iff.mpr ⟨hend, hv, hwin⟩
      · rw [hx2]; have hrt := hcas_true hend; rw [decide_eq_false hne] at hrt; exact hrt
  have hfin : ∀ c ∈ st.1.calls, c.endStep.isSome → ∃ r, (c, r) ∈ kept := by
    intro c hc hend
    obtain ⟨i, hi_lt, hic⟩ := List.mem_iff_getElem.1 hc
    have hid : c.callId = i := by rw [← hic]; exact hi_inv.calls_id i hi_lt
    by_cases hci0 : (st.2.callHist c.callId).ci = 0
    · obtain ⟨_, _, _, _, _, _, hrd, hc0_fn, _⟩ := hi_inv.calls_meta i hi_lt
      rw [hic] at hrd hc0_fn
      obtain ⟨_, _, hop_cases⟩ := hc0_fn (by dsimp only [st] at hci0; rw [hid] at hci0; exact hci0)
      have hret_isSome : ∃ r, c.ret = some r := by
        cases hop : c.op with
        | read => exact ⟨_, (hrd hop).2.2.2⟩
        | cas a b => rcases hop_cases a b hop with ⟨_, hrt⟩ | ⟨_, _, hrt⟩ <;> exact ⟨_, hrt⟩
      rcases hret_isSome with ⟨r, hr⟩
      exact ⟨r, by
        unfold kept keptCalls; rw [List.mem_filterMap]
        refine ⟨c, hc, ?_⟩
        unfold linPairOfCall; dsimp only [st] at hci0 ⊢
        rw [ite_eq_left_of_eq_true _ _ (eq_true hci0), hr]; rfl⟩
    · unfold kept keptCalls
      dsimp only [st] at hci0 ⊢
      by_cases hwin : (st.2.callHist c.callId).seq5 + 2 ≤ (st.1.V c.obj).seq ∧
          c.callId = st.2.vOwner c.obj ((st.2.callHist c.callId).seq5 + 2)
      · exact ⟨.casAck true, by
          rw [List.mem_filterMap]
          refine ⟨c, hc, ?_⟩
          unfold linPairOfCall; dsimp only [st] at *
          rw [ite_eq_right_of_eq_false _ _ (eq_false hci0), ite_eq_left_of_eq_true _ _ (eq_true hwin)]⟩
      · exact ⟨.casAck false, by
          rw [List.mem_filterMap]
          refine ⟨c, hc, ?_⟩
          unfold linPairOfCall; dsimp only [st] at *
          rw [ite_eq_right_of_eq_false _ _ (eq_false hci0), ite_eq_right_of_eq_false _ _ (eq_false hwin),
            ite_eq_left_of_eq_true _ _ (eq_true hend)]⟩
  have hnodup_id : (kept.map (fun x => x.1.callId)).Nodup :=
    nodup_map_filterMap (fun c b h => by
      unfold linPairOfCall at h
      by_cases h0 : (st.2.callHist c.callId).ci = 0
      · simp only [h0, ↓reduceIte] at h
        cases hr : c.ret <;> simp [hr] at h; rw [← h]
      · simp only [h0, ↓reduceIte] at h; split_ifs at h <;> (cases h; rfl))
      (calls_map_callId_nodup hi_inv.calls_id)
  have hnodup_key : (kept.map keyOf).Nodup :=
    nodup_map_of_inj_on (List.Nodup.of_map _ hnodup_id)
      (keptCalls_key_inj hn initVal defaultVal sched)
  have hin_interval : ∀ x ∈ kept,
      x.1.startStep ≤ (keyOf x).stepIdx ∧ (∀ t, x.1.endStep = some t → (keyOf x).stepIdx ≤ t) := by
    intro x hx
    obtain ⟨hix, hcx, _⟩ := mem_keptCalls_spec hn initVal defaultVal sched hx
    by_cases hci0 : (st.2.callHist x.1.callId).ci = 0
    · have hkx : keyOf x = { stepIdx := x.1.startStep, subOrder := 0, pid := x.1.proc.val } := by
        dsimp only [keyOf]; unfold keyOfCall; simp [hci0]
      rw [hkx]
      have hend_eq := ((hi_inv.calls_meta x.1.callId hix).2.2.2.2.2.2.2.1 hci0).1
      rw [hcx] at hend_eq
      exact ⟨le_rfl, fun t ht => by rw [hend_eq] at ht; cases ht; exact le_rfl⟩
    · have hci1 : 1 ≤ (st.2.callHist x.1.callId).ci := by omega
      obtain ⟨_, _, hv, hev, hbr⟩ := slow_kept_props hn initVal defaultVal sched hx hci0
      have hstart_le : x.1.startStep ≤
          st.2.vWriteStep x.1.obj ((st.2.callHist x.1.callId).seq5 + 2) := by
        have hwm := (hi_inv.calls_meta x.1.callId hix).2.2.2.1
          ((st.2.callHist x.1.callId).seq5 + 2) (by omega) hev (by rw [hcx]; exact hv)
        rw [hcx] at hwm
        by_contra hlt_x
        have := hwm.mpr (Nat.lt_of_not_le hlt_x)
        dsimp only [st] at *; omega
      have hend_le : ∀ t, x.1.endStep = some t →
          st.2.vWriteStep x.1.obj ((st.2.callHist x.1.callId).seq5 + 2) ≤ t := by
        intro t ht
        have ht' : st.1.calls[x.1.callId].endStep = some t := by rw [hcx]; exact ht
        have hlt_t := (slow_finished_vWriteStep_lt hn initVal defaultVal sched hix hci1 ht').2
        rw [hcx] at hlt_t; exact le_of_lt hlt_t
      rcases hbr with ⟨_, _, hkx⟩ | ⟨_, _, _, hkx⟩ <;>
        (dsimp only [keyOf]; rw [hkx]; exact ⟨hstart_le, hend_le⟩)
  exact linearizable_of_sorted_keys kept keyOf hmem hfin hnodup_id hnodup_key hin_interval
    (keptCalls_seqValid hn initVal defaultVal sched)

end LinearizabilityTheorem

/-! ## Section 5: Consensus Numbers (`CN = 1`) and `CAS` Consensus over `Ovens23.DetAlgo` -/

section ConsensusNumbers

/-- Finite schedule prefix of length `t` drawn from an infinite schedule `s : ℕ → Fin n`. -/
def schedPrefix {n : ℕ} (s : ℕ → Fin n) : ℕ → List (Fin n)
  | 0 => []
  | t + 1 => schedPrefix s t ++ [s t]

/-- `schedPrefix` on a constant solo schedule equals `List.replicate t p`. -/
theorem schedPrefix_solo {n : ℕ} (p : Fin n) (t : ℕ) :
    schedPrefix (fun _ => p) t = List.replicate t p := by
  induction t with
  | zero => rfl
  | succ t ih => simp [schedPrefix, ih, List.replicate_succ']

private theorem schedPrefix_solo_procOnly {n : ℕ} (p : Fin n) (t : ℕ) :
    ProcOnly (fun r => r = p) (schedPrefix (fun _ => p) t) := by
  rw [schedPrefix_solo]; exact fun _ h => List.eq_of_mem_replicate h

private theorem exec_schedPrefix_mono {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (C : DetConfig A) (s : ℕ → Fin n) {k m : ℕ} (hkm : k ≤ m) :
    ∃ γ : List (Fin n), A.exec C (schedPrefix s m) = A.exec (A.exec C (schedPrefix s k)) γ := by
  induction hkm with
  | refl => exact ⟨[], rfl⟩
  | @step m _ ih =>
    rcases ih with ⟨γ, hγ⟩
    exact ⟨γ ++ [s m], by rw [schedPrefix, A.exec_append, hγ, ← A.exec_append]⟩

/-- Deterministic wait-freedom over `Ovens23.DetAlgo`: every fair infinite schedule `s` decides
every process `p` from any reachable configuration. -/
def DetWaitFree {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) : Prop :=
  ∀ (C : DetConfig A), A.Reachable C → ∀ (s : ℕ → Fin n) (p : Fin n),
    (∀ k : ℕ, ∃ i ≥ k, s i = p) → ∃ t : ℕ, (A.decided ((A.exec C (schedPrefix s t)).procState p)).isSome

/-- Wait-free binary consensus correctness predicate over `Ovens23.DetAlgo`. -/
structure SolvesWFBinaryConsensus {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) : Prop where
  -- All deciding processes agree on the same Boolean value.
  agreement : A.BinaryAgreement
  -- Every decided value equals some process's input.
  validity : A.Validity
  -- Every fair infinite schedule decides every process from any reachable configuration.
  waitFree : DetWaitFree A

/-- Every wait-free binary consensus algorithm solves obstruction-free binary consensus. -/
theorem SolvesWFBinaryConsensus.toSolvesOF {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo n numObj obj Bool Bool} (h : SolvesWFBinaryConsensus A) :
    A.SolvesOFBinaryConsensus where
  agreement := h.agreement; validity := h.validity
  obstructionFree := fun C hC p => by
    rcases h.waitFree C hC (fun _ => p) p (fun k => ⟨k, le_rfl, rfl⟩) with ⟨t, ht⟩
    rw [schedPrefix_solo] at ht; exact ⟨t, ht⟩

/-- Reachability predicate for decision value `v : Bool` from `C`. -/
def DetCanDecide {n numObj : ℕ} {obj : Fin numObj → ObjSpec} (A : DetAlgo n numObj obj Bool Bool)
    (C : DetConfig A) (v : Bool) : Prop :=
  ∃ (α : List (Fin n)) (q : Fin n), A.decided ((A.exec C α).procState q) = some v

/-- Bivalence predicate from `C`. -/
def DetBivalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} (A : DetAlgo n numObj obj Bool Bool)
    (C : DetConfig A) : Prop := DetCanDecide A C false ∧ DetCanDecide A C true

/-- `v`-univalence predicate from `C`. -/
def DetUnivalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} (A : DetAlgo n numObj obj Bool Bool)
    (C : DetConfig A) (v : Bool) : Prop := DetCanDecide A C v ∧ ¬ DetCanDecide A C (!v)

private theorem fin2_eq (p : Fin 2) : p = 0 ∨ p = 1 := by
  rcases p with ⟨_ | _ | _, hk⟩; exact Or.inl rfl; exact Or.inr rfl; omega

private theorem bivalent_no_decided {numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo 2 numObj obj Bool Bool} (hsol : SolvesWFBinaryConsensus A)
    {C : DetConfig A} (hR : A.Reachable C) (hB : DetBivalent A C) (q : Fin 2) :
    A.decided (C.procState q) = none := by
  by_contra hne; obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
  have hnot : ¬ DetCanDecide A C (!v) := fun ⟨α, r, hr⟩ => by
    have heq := hsol.agreement (A.exec C α) (A.reachable_exec hR α) q r v (!v) (A.exec_decided_mono C α hv) hr
    cases v <;> simp at heq
  cases v <;> [exact hnot hB.2; exact hnot hB.1]

private theorem detUnivalent_step {numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo 2 numObj obj Bool Bool} (hsol : SolvesWFBinaryConsensus A)
    {C : DetConfig A} (hR : A.Reachable C) {v : Bool} (hU : DetUnivalent A C v) (p : Fin 2) :
    DetUnivalent A (A.step C p) v := by
  refine ⟨?_, fun ⟨α, q, hq⟩ => hU.2 ⟨p :: α, q, hq⟩⟩
  have hRp : A.Reachable (A.step C p) := by simpa [DetAlgo.exec_cons] using A.reachable_exec hR [p]
  obtain ⟨t, ht⟩ := hsol.waitFree (A.step C p) hRp (fun _ => p) p (fun k => ⟨k, le_rfl, rfl⟩)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
  by_cases hwv : w = v
  · exact ⟨schedPrefix (fun _ => p) t, p, hwv ▸ hw⟩
  · have hne : w = !v := by cases v <;> cases w <;> simp_all
    exact absurd ⟨p :: schedPrefix (fun _ => p) t, p, by simpa [DetAlgo.exec_cons, hne] using hw⟩ hU.2

private theorem detUnivalent_of_not_bivalent {numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo 2 numObj obj Bool Bool} (hsol : SolvesWFBinaryConsensus A)
    {C : DetConfig A} (hR : A.Reachable C) (hNB : ¬ DetBivalent A C) : ∃ v : Bool, DetUnivalent A C v := by
  obtain ⟨t, ht⟩ := hsol.waitFree C hR (fun _ => 0) 0 (fun k => ⟨k, le_rfl, rfl⟩)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht
  have hcan : DetCanDecide A C v := ⟨schedPrefix (fun _ => 0) t, 0, hv⟩
  refine ⟨v, hcan, fun hnv => ?_⟩; cases v <;> [exact hNB ⟨hcan, hnv⟩; exact hNB ⟨hnv, hcan⟩]

private theorem init_detBivalent {numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo 2 numObj obj Bool Bool} (hsol : SolvesWFBinaryConsensus A) :
    DetBivalent A (A.initConfig (fun p => p.val != 0)) := by
  let inp : Fin 2 → Bool := fun p => p.val != 0
  have hsolo : ∀ b : Fin 2, DetCanDecide A (A.initConfig inp) (inp b) := fun b => by
    let inpB : Fin 2 → Bool := fun _ => inp b
    obtain ⟨t, ht⟩ := hsol.waitFree (A.initConfig inpB) (A.reachable_init inpB) (fun _ => b) b
      (fun k => ⟨k, le_rfl, rfl⟩)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
    have hw_val : w = inp b := by rcases hsol.validity inpB _ b w hw with ⟨_, hq⟩; exact hq.symm
    have hind := A.exec_indist_all_obj (P := fun r => r = b) (A.initConfig inp) (A.initConfig inpB)
      (schedPrefix (fun _ => b) t) (fun r hr => by subst hr; rfl) rfl (schedPrefix_solo_procOnly b t)
    exact ⟨schedPrefix (fun _ => b) t, b, by rw [hind.1 b rfl, hw, hw_val]⟩
  exact ⟨(show inp 0 = false from rfl) ▸ hsolo 0, (show inp 1 = true from rfl) ▸ hsolo 1⟩

private def concatBlocks : (ℕ → List (Fin 2)) → ℕ → List (Fin 2)
  | _, 0 => []
  | b, k + 1 => concatBlocks b k ++ b k

private theorem concatBlocks_len_ge (b : ℕ → List (Fin 2)) (hne : ∀ k, b k ≠ []) (k : ℕ) :
    k ≤ (concatBlocks b k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := List.length_pos_of_ne_nil (hne k); simp only [concatBlocks, List.length_append]; omega

private theorem concatBlocks_len_mono (b : ℕ → List (Fin 2)) {m n : ℕ} (hmn : m ≤ n) :
    (concatBlocks b m).length ≤ (concatBlocks b n).length := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => simp only [concatBlocks, List.length_append]; omega

private theorem concatBlocks_getElem_mono (b : ℕ → List (Fin 2)) {m n i : ℕ}
    (hmn : m ≤ n) (hi : i < (concatBlocks b m).length) :
    (concatBlocks b m)[i] =
      (concatBlocks b n)[i]'(Nat.lt_of_lt_of_le hi (concatBlocks_len_mono b hmn)) := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    simp only [concatBlocks]
    rw [List.getElem_append_left (Nat.lt_of_lt_of_le hi (concatBlocks_len_mono b hmk))]
    exact ih

private theorem exists_critical_config {numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo 2 numObj obj Bool Bool} (hsol : SolvesWFBinaryConsensus A) :
    ∃ (C : DetConfig A) (p_f p_t : Fin 2), A.Reachable C ∧ DetBivalent A C ∧ p_f ≠ p_t ∧
      DetUnivalent A (A.step C p_f) false ∧ DetUnivalent A (A.step C p_t) true := by
  let C₀ := A.initConfig (fun p => p.val != 0)
  have hR₀ : A.Reachable C₀ := A.reachable_init _; have hB₀ : DetBivalent A C₀ := init_detBivalent hsol
  have hcrit : ∃ C : DetConfig A, A.Reachable C ∧ DetBivalent A C ∧
      ¬ DetBivalent A (A.step C 0) ∧ ¬ DetBivalent A (A.step C 1) := by
    by_contra hno
    have hext : ∀ (C : DetConfig A), A.Reachable C → DetBivalent A C → ∀ p : Fin 2,
        ∃ α : List (Fin 2), p ∈ α ∧ DetBivalent A (A.exec C α) := fun C hRC hBC p => by
      let q : Fin 2 := p + 1
      obtain ⟨t, ht⟩ := hsol.waitFree C hRC (fun _ => q) q (fun k => ⟨k, le_rfl, rfl⟩)
      rw [schedPrefix_solo] at ht
      have hnt : ¬ DetBivalent A (A.exec C (List.replicate t q)) := fun hbt => by
        obtain ⟨_, hv⟩ := Option.isSome_iff_exists.mp ht
        rw [bivalent_no_decided hsol (A.reachable_exec hRC _) hbt q] at hv; cases hv
      have hfind : ∀ k : ℕ, k ≤ t → DetBivalent A (A.exec C (List.replicate k q)) →
          ∃ m : ℕ, DetBivalent A (A.exec C (List.replicate m q)) ∧
            ¬ DetBivalent A (A.step (A.exec C (List.replicate m q)) q) := by
        intro k; induction hk : t - k generalizing k with
        | zero =>
          intro hle hbk
          have heq : k = t := by omega
          exact absurd (heq ▸ hbk) hnt
        | succ _ ih =>
          intro hle hbk; by_cases hnext : DetBivalent A (A.step (A.exec C (List.replicate k q)) q)
          · exact ih (k + 1) (by omega) (by omega) (by rwa [List.replicate_succ', A.exec_append])
          · exact ⟨k, hbk, hnext⟩
      obtain ⟨m, hbm, hnbm⟩ := hfind 0 (Nat.zero_le t) hBC
      let Cm := A.exec C (List.replicate m q)
      have hbp : DetBivalent A (A.step Cm p) := by
        by_contra hnbp; apply hno; refine ⟨Cm, A.reachable_exec hRC _, hbm, ?_⟩
        rcases fin2_eq p with rfl | rfl <;> [exact ⟨hnbp, hnbm⟩; exact ⟨hnbm, hnbp⟩]
      exact ⟨List.replicate m q ++ [p], by simp, by rwa [A.exec_append]⟩
    let stepFn : ℕ → { C : DetConfig A // A.Reachable C ∧ DetBivalent A C } :=
      Nat.rec ⟨C₀, hR₀, hB₀⟩ fun k s =>
        let p : Fin 2 := if k % 2 = 0 then 0 else 1
        ⟨A.exec s.1 (Classical.choose (hext s.1 s.2.1 s.2.2 p)), A.reachable_exec s.2.1 _,
          (Classical.choose_spec (hext s.1 s.2.1 s.2.2 p)).2⟩
    let blk : ℕ → List (Fin 2) := fun k =>
      Classical.choose (hext (stepFn k).1 (stepFn k).2.1 (stepFn k).2.2 (if k % 2 = 0 then 0 else 1))
    have hblk_ne : ∀ k, blk k ≠ [] := fun k he => by
      have hp := (Classical.choose_spec (hext (stepFn k).1 (stepFn k).2.1 (stepFn k).2.2
        (if k % 2 = 0 then 0 else 1))).1
      simp [blk, he] at hp
    have hexec_eq : ∀ k, (stepFn k).1 = A.exec C₀ (concatBlocks blk k) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => dsimp only [stepFn, blk, concatBlocks]; rw [A.exec_append, ← ih]
    let s : ℕ → Fin 2 := fun i =>
      (concatBlocks blk (i + 1))[i]'(by have := concatBlocks_len_ge blk hblk_ne (i + 1); omega)
    have hs_pref : ∀ k, schedPrefix s (concatBlocks blk k).length = concatBlocks blk k := fun k => by
      have hsub : ∀ t ≤ (concatBlocks blk k).length, schedPrefix s t = (concatBlocks blk k).take t := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro hlt; rw [schedPrefix, iht (by omega), List.take_succ_eq_append_getElem (by omega)]
          congr 2; dsimp only [s]
          rcases Nat.le_total k (t + 1) with hle | hle
          · exact (concatBlocks_getElem_mono blk hle (by omega : t < (concatBlocks blk k).length)).symm
          · exact concatBlocks_getElem_mono blk hle
              (by have := concatBlocks_len_ge blk hblk_ne (t + 1); omega :
                t < (concatBlocks blk (t + 1)).length)
      simpa using hsub (concatBlocks blk k).length le_rfl
    have hfair : ∀ p : Fin 2, ∀ K : ℕ, ∃ i ≥ K, s i = p := fun p K => by
      let m := if p = 0 then 2 * K else 2 * K + 1
      have hm_mod : (if m % 2 = 0 then (0 : Fin 2) else 1) = p := by
        rcases fin2_eq p with rfl | rfl <;> [simp [m]; simp [m]]
      have hmem : p ∈ blk m := by
        rw [← hm_mod]
        exact (Classical.choose_spec (hext (stepFn m).1 (stepFn m).2.1 (stepFn m).2.2
          (if m % 2 = 0 then 0 else 1))).1
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨(concatBlocks blk m).length + j, ?_, ?_⟩
      · have := concatBlocks_len_ge blk hblk_ne m
        have : K ≤ m := by rcases fin2_eq p with rfl | rfl <;> [simp [m]; simp [m]] <;> omega
        omega
      · have hle_m : m + 1 ≤ (concatBlocks blk m).length + j + 1 := by
          have := concatBlocks_len_ge blk hblk_ne m; omega
        have hlt_idx : (concatBlocks blk m).length + j < (concatBlocks blk (m + 1)).length := by
          simp only [concatBlocks, List.length_append]; omega
        dsimp only [s]; rw [← concatBlocks_getElem_mono blk hle_m hlt_idx]
        simp only [concatBlocks]; rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hj_eq
    obtain ⟨t, ht⟩ := hsol.waitFree C₀ hR₀ s 0 (hfair 0)
    obtain ⟨γ, hγ⟩ := exec_schedPrefix_mono A C₀ s (concatBlocks_len_ge blk hblk_ne t)
    rw [hs_pref t, ← hexec_eq t] at hγ
    obtain ⟨_, hv⟩ := Option.isSome_iff_exists.mp ht
    have hv' := A.exec_decided_mono (A.exec C₀ (schedPrefix s t)) γ hv
    rw [← hγ, bivalent_no_decided hsol (stepFn t).2.1 (stepFn t).2.2 0] at hv'; cases hv'
  obtain ⟨C, hRC, hBC, h0, h1⟩ := hcrit
  have hR0 : A.Reachable (A.step C 0) := by simpa [DetAlgo.exec_cons] using A.reachable_exec hRC [0]
  have hR1 : A.Reachable (A.step C 1) := by simpa [DetAlgo.exec_cons] using A.reachable_exec hRC [1]
  obtain ⟨v0, hv0⟩ := detUnivalent_of_not_bivalent hsol hR0 h0
  obtain ⟨v1, hv1⟩ := detUnivalent_of_not_bivalent hsol hR1 h1
  have hne : v0 ≠ v1 := fun heq => by
    have hcan : DetCanDecide A C (!v0) := by cases v0 <;> [exact hBC.2; exact hBC.1]
    rcases hcan with ⟨α, q, hq⟩
    cases α with
    | nil => rw [A.exec_nil, bivalent_no_decided hsol hRC hBC q] at hq; cases hq
    | cons p β => rcases fin2_eq p with rfl | rfl <;> [exact hv0.2 ⟨β, q, hq⟩; exact hv1.2 ⟨β, q, heq ▸ hq⟩]
  cases v0
  · exact ⟨C, 0, 1, hRC, hBC, by decide, hv0, (by cases v1 <;> simp_all : v1 = true) ▸ hv1⟩
  · exact ⟨C, 1, 0, hRC, hBC, by decide, (by cases v1 <;> simp_all : v1 = false) ▸ hv1, hv0⟩

private theorem contradiction_of_agree_at {numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo 2 numObj obj Bool Bool} (hsol : SolvesWFBinaryConsensus A)
    {C_f C_t : DetConfig A} (hRf : A.Reachable C_f) (hUf : DetUnivalent A C_f false)
    (hUt : DetUnivalent A C_t true) (q : Fin 2)
    (hobj : C_f.objVal = C_t.objVal) (hproc : C_f.procState q = C_t.procState q) : False := by
  obtain ⟨t, ht⟩ := hsol.waitFree C_f hRf (fun _ => q) q (fun k => ⟨k, le_rfl, rfl⟩)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht
  have hind := A.exec_indist_all_obj (P := fun r => r = q) C_f C_t (schedPrefix (fun _ => q) t)
    (fun r hr => by subst hr; exact hproc) hobj (schedPrefix_solo_procOnly q t)
  have hv_t : A.decided ((A.exec C_t (schedPrefix (fun _ => q) t)).procState q) = some v := by
    rw [← hind.1 q rfl]; exact hv
  cases v <;> [exact hUt.2 ⟨schedPrefix (fun _ => q) t, q, hv_t⟩; exact hUf.2 ⟨schedPrefix (fun _ => q) t, q, hv⟩]

private theorem step_nextAct_eq {numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo 2 numObj obj Bool Bool} (C : DetConfig A) (p : Fin 2)
    (hdec : A.decided (C.procState p) = none) {o : Fin numObj} {op : (obj o).Op}
    (hact : A.nextAct p (C.procState p) = some ⟨o, op⟩) :
    (A.step C p).objVal o = ((obj o).spec (C.objVal o) op).1 ∧
    (∀ o' ≠ o, (A.step C p).objVal o' = C.objVal o') ∧
    (A.step C p).procState p = A.stepObj p (C.procState p) o ((obj o).spec (C.objVal o) op).2 :=
  ⟨by unfold DetAlgo.step; rw [hdec, hact]; simp,
   fun o' hne => by unfold DetAlgo.step; rw [hdec, hact]; simp [hne],
   by unfold DetAlgo.step; rw [hdec, hact]; simp [Function.update_self]⟩

private theorem critical_two_step_agree {numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {A : DetAlgo 2 numObj obj Bool Bool} (hsol : SolvesWFBinaryConsensus A)
    (hsame : ∀ (C : DetConfig A) (o : Fin numObj) (op_f op_t : (obj o).Op),
      let sp := (obj o).spec; let x := C.objVal o
      sp (sp x op_f).1 op_t = sp x op_t ∨ sp (sp x op_t).1 op_f = sp x op_f) : False := by
  obtain ⟨C, p_f, p_t, hRC, hBC, hne_p, hUf, hUt⟩ := exists_critical_config hsol
  have hRf : A.Reachable (A.step C p_f) := by simpa [DetAlgo.exec_cons] using A.reachable_exec hRC [p_f]
  have hRt : A.Reachable (A.step C p_t) := by simpa [DetAlgo.exec_cons] using A.reachable_exec hRC [p_t]
  have hRft : A.Reachable (A.step (A.step C p_f) p_t) := by
    simpa [DetAlgo.exec_cons] using A.reachable_exec hRf [p_t]
  have hUft := detUnivalent_step hsol hRf hUf p_t; have hUtf := detUnivalent_step hsol hRt hUt p_f
  have hdf := bivalent_no_decided hsol hRC hBC p_f; have hdt := bivalent_no_decided hsol hRC hBC p_t
  have hpf := A.step_procState_ne C p_t hne_p; have hpt := A.step_procState_ne C p_f hne_p.symm
  cases haf : A.nextAct p_f (C.procState p_f) with
  | none =>
    let Cf := A.step C p_f
    have hobj : Cf.objVal = C.objVal := by dsimp only [Cf]; unfold DetAlgo.step; rw [hdf, haf]
    have hpt' : Cf.procState p_t = C.procState p_t := hpt
    have hobj_ft : (A.step Cf p_t).objVal = (A.step C p_t).objVal := by
      unfold DetAlgo.step; rw [hpt', hdt]; cases A.nextAct p_t (C.procState p_t) <;> simp [hobj]
    have hproc_ft : (A.step Cf p_t).procState p_t = (A.step C p_t).procState p_t := by
      unfold DetAlgo.step; rw [hpt', hdt]; cases A.nextAct p_t (C.procState p_t) <;>
        simp [Function.update_self, hobj]
    exact contradiction_of_agree_at hsol hRft hUft hUt p_t hobj_ft hproc_ft
  | some af =>
    rcases af with ⟨o_f, op_f⟩
    cases hat : A.nextAct p_t (C.procState p_t) with
    | none =>
      let Ct := A.step C p_t
      have hobj : Ct.objVal = C.objVal := by dsimp only [Ct]; unfold DetAlgo.step; rw [hdt, hat]
      have hpf' : Ct.procState p_f = C.procState p_f := hpf
      have hobj_tf : (A.step Ct p_f).objVal = (A.step C p_f).objVal := by
        unfold DetAlgo.step; rw [hpf', hdf, haf]; simp [hobj]
      have hproc_tf : (A.step Ct p_f).procState p_f = (A.step C p_f).procState p_f := by
        unfold DetAlgo.step; rw [hpf', hdf, haf]; simp [Function.update_self, hobj]
      exact contradiction_of_agree_at hsol hRf hUf hUtf p_f hobj_tf.symm hproc_tf.symm
    | some at_ =>
      rcases at_ with ⟨o_t, op_t⟩
      obtain ⟨hf1, hf2, hf3⟩ := step_nextAct_eq C p_f hdf haf
      obtain ⟨ht1, ht2, ht3⟩ := step_nextAct_eq C p_t hdt hat
      obtain ⟨hft1, hft2, hft3⟩ := step_nextAct_eq (A.step C p_f) p_t
        (by rw [hpt]; exact hdt) (by rw [hpt]; exact hat)
      obtain ⟨htf1, htf2, htf3⟩ := step_nextAct_eq (A.step C p_t) p_f
        (by rw [hpf]; exact hdf) (by rw [hpf]; exact haf)
      by_cases hoo : o_f = o_t
      · subst hoo; rcases hsame C o_f op_f op_t with heq | heq
        · have hobj : (A.step (A.step C p_f) p_t).objVal = (A.step C p_t).objVal := by
            funext o'; by_cases h : o' = o_f
            · subst h; rw [hft1, hf1, ht1]; exact congrArg Prod.fst heq
            · rw [hft2 o' h, hf2 o' h, ht2 o' h]
          exact contradiction_of_agree_at hsol hRft hUft hUt p_t hobj
            (by rw [hft3, hpt, hf1, ht3, congrArg Prod.snd heq])
        · have hobj : (A.step C p_f).objVal = (A.step (A.step C p_t) p_f).objVal := by
            funext o'; by_cases h : o' = o_f
            · subst h; rw [hf1, htf1, ht1]; exact (congrArg Prod.fst heq).symm
            · rw [hf2 o' h, htf2 o' h, ht2 o' h]
          exact contradiction_of_agree_at hsol hRf hUf hUtf p_f hobj
            (by rw [hf3, htf3, hpf, ht1, congrArg Prod.snd heq])
      · have hobj_eq : (A.step (A.step C p_f) p_t).objVal = (A.step (A.step C p_t) p_f).objVal := by
          funext o'; by_cases ho1 : o' = o_f
          · rw [ho1, hft2 o_f hoo, hf1, htf1, ht2 o_f hoo]
          · by_cases ho2 : o' = o_t
            · rw [ho2, hft1, hf2 o_t (Ne.symm hoo), htf2 o_t (Ne.symm hoo), ht1]
            · rw [hft2 o' ho2, hf2 o' ho1, htf2 o' ho1, ht2 o' ho2]
        exact contradiction_of_agree_at hsol hRft hUft hUtf p_f hobj_eq
          (by rw [A.step_procState_ne _ p_t hne_p, hf3, htf3, ht2 o_f hoo, hpf])

/-- **Paper Theorem 16 (`CN({read, write, max-write}) = 1`):** No deterministic wait-free
2-process protocol over arbitrary `{read, write, max-write}` registers solves binary consensus. -/
theorem cn_eq_1_maxWrite {numObj : ℕ} (First Second : Fin numObj → Type)
    [∀ o, LE (First o)] [∀ o, DecidableRel (· ≤ · : First o → First o → Prop)]
    (htotal : ∀ (o : Fin numObj) (x y : First o), x ≤ y ∨ y ≤ x)
    (init : (o : Fin numObj) → First o × Second o) :
    ∀ A : DetAlgo 2 numObj (fun o => rwMaxWriteObjSpec (First o) (Second o) (init o)) Bool Bool,
      ¬ SolvesWFBinaryConsensus A := fun _ hsol =>
  critical_two_step_agree hsol fun C o op_f op_t => by
    cases op_f with
    | read => exact Or.inl rfl
    | write _ => cases op_t <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inr (by simp [rwMaxWriteObjSpec])]
    | maxWrite xf yf =>
      cases op_t with
      | read => exact Or.inr rfl
      | write _ => exact Or.inl (by simp [rwMaxWriteObjSpec])
      | maxWrite xt yt =>
        by_cases hcf : (C.objVal o).1 ≤ xf
        · by_cases hct : (C.objVal o).1 ≤ xt
          · rcases htotal o xf xt with hle | hle
            · exact Or.inl (by simp [rwMaxWriteObjSpec, hcf, hct, hle])
            · exact Or.inr (by simp [rwMaxWriteObjSpec, hcf, hct, hle])
          · exact Or.inr (by simp [rwMaxWriteObjSpec, hct])
        · exact Or.inl (by simp [rwMaxWriteObjSpec, hcf])

/-- **Paper Theorem 17 (`CN({read, write, half-max}) = 1`):** No deterministic wait-free
2-process protocol over arbitrary `{read, write, half-max}` registers solves binary consensus. -/
theorem cn_eq_1_halfMax {numObj : ℕ} (First Second : Fin numObj → Type)
    [∀ o, LE (First o)] [∀ o, DecidableRel (· ≤ · : First o → First o → Prop)]
    (htotal : ∀ (o : Fin numObj) (x y : First o), x ≤ y ∨ y ≤ x)
    (init : (o : Fin numObj) → First o × Second o) :
    ∀ A : DetAlgo 2 numObj (fun o => rwHalfMaxObjSpec (First o) (Second o) (init o)) Bool Bool,
      ¬ SolvesWFBinaryConsensus A := fun _ hsol =>
  critical_two_step_agree hsol fun C o op_f op_t => by
    cases op_f with
    | read => exact Or.inl rfl
    | write _ => cases op_t <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inr (by simp [rwHalfMaxObjSpec])]
    | halfMax xf =>
      cases op_t with
      | read => exact Or.inr rfl
      | write _ => exact Or.inl (by simp [rwHalfMaxObjSpec])
      | halfMax xt =>
        by_cases hcf : (C.objVal o).1 ≤ xf
        · by_cases hct : (C.objVal o).1 ≤ xt
          · rcases htotal o xf xt with hle | hle
            · exact Or.inl (by simp [rwHalfMaxObjSpec, hcf, hct, hle])
            · exact Or.inr (by simp [rwHalfMaxObjSpec, hcf, hct, hle])
          · exact Or.inr (by simp [rwHalfMaxObjSpec, hct])
        · exact Or.inl (by simp [rwHalfMaxObjSpec, hcf])

/-- Local process state for 2-step wait-free `n`-process binary consensus from one `CAS` register. -/
inductive CASConsState where | propose (b : Bool) | readWinner | decided (v : Bool)
  deriving DecidableEq, Repr

/-- Standard `2`-step wait-free `n`-process binary consensus protocol using one `casObjSpec` object. -/
def casConsensusAlgo (n : ℕ) : DetAlgo n 1 (fun _ => casObjSpec (Option Bool) none) Bool Bool where
  State := CASConsState
  initState := fun _ b => .propose b
  decided := fun s => match s with | .decided v => some v | _ => none
  nextAct := fun _ s => match s with
    | .propose b => some ⟨0, .cas none (some b)⟩ | .readWinner => some ⟨0, .read⟩ | .decided _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp => match s, resp with
    | .propose b, .casAck true => .decided b | .propose _, _ => .readWinner
    | .readWinner, .readVal (some v) => .decided v | _, _ => s
  stepLocal_decided_mono := fun _ _ _ h => h
  stepObj_decided_mono := fun _ s _ _ _ h => by cases s <;> simp_all

private theorem casConsensus_step_decided {n : ℕ} {C : DetConfig (casConsensusAlgo n)}
    {p : Fin n} {v : Bool} (hst : C.procState p = .decided v) :
    (casConsensusAlgo n).step C p = C := by
  unfold DetAlgo.step
  rw [show (casConsensusAlgo n).decided (C.procState p) = some v by rw [hst]; rfl]

private theorem casConsensus_step_propose_none {n : ℕ} (C : DetConfig (casConsensusAlgo n))
    (p : Fin n) (b : Bool) (hst : C.procState p = .propose b) (hobj : C.objVal 0 = none) :
    ((casConsensusAlgo n).step C p).objVal 0 = some b ∧
    ((casConsensusAlgo n).step C p).procState p = .decided b := by
  unfold DetAlgo.step
  rw [show (casConsensusAlgo n).decided (C.procState p) = none by rw [hst]; rfl]
  rw [show (casConsensusAlgo n).nextAct p (C.procState p) =
    some ⟨0, CASOp.cas none (some b)⟩ by rw [hst]; rfl]
  dsimp only
  rw [hobj]
  refine ⟨by simp, ?_⟩
  exact (Function.update_self p _ C.procState).trans (by rw [hst]; rfl)

private theorem casConsensus_step_propose_some {n : ℕ} (C : DetConfig (casConsensusAlgo n))
    (p : Fin n) (b w : Bool) (hst : C.procState p = .propose b) (hobj : C.objVal 0 = some w) :
    ((casConsensusAlgo n).step C p).objVal 0 = some w ∧
    ((casConsensusAlgo n).step C p).procState p = .readWinner := by
  unfold DetAlgo.step
  rw [show (casConsensusAlgo n).decided (C.procState p) = none by rw [hst]; rfl]
  rw [show (casConsensusAlgo n).nextAct p (C.procState p) =
    some ⟨0, CASOp.cas none (some b)⟩ by rw [hst]; rfl]
  dsimp only
  rw [hobj]
  refine ⟨by simp, ?_⟩
  exact (Function.update_self p _ C.procState).trans (by rw [hst]; rfl)

private theorem casConsensus_step_readWinner_none {n : ℕ} (C : DetConfig (casConsensusAlgo n))
    (p : Fin n) (hst : C.procState p = .readWinner) (hobj : C.objVal 0 = none) :
    ((casConsensusAlgo n).step C p).procState p = .readWinner := by
  unfold DetAlgo.step
  rw [show (casConsensusAlgo n).decided (C.procState p) = none by rw [hst]; rfl]
  rw [show (casConsensusAlgo n).nextAct p (C.procState p) =
    some ⟨0, CASOp.read⟩ by rw [hst]; rfl]
  dsimp only
  rw [hobj]
  exact (Function.update_self p _ C.procState).trans (by rw [hst]; rfl)

private theorem casConsensus_step_readWinner_some {n : ℕ} (C : DetConfig (casConsensusAlgo n))
    (p : Fin n) (w : Bool) (hst : C.procState p = .readWinner) (hobj : C.objVal 0 = some w) :
    ((casConsensusAlgo n).step C p).objVal 0 = some w ∧
    ((casConsensusAlgo n).step C p).procState p = .decided w := by
  unfold DetAlgo.step
  rw [show (casConsensusAlgo n).decided (C.procState p) = none by rw [hst]; rfl]
  rw [show (casConsensusAlgo n).nextAct p (C.procState p) =
    some ⟨0, CASOp.read⟩ by rw [hst]; rfl]
  dsimp only
  rw [hobj]
  refine ⟨by simp, ?_⟩
  exact (Function.update_self p _ C.procState).trans (by rw [hst]; rfl)

private def CASConsInv {n : ℕ} (inp : Fin n → Bool) (C : DetConfig (casConsensusAlgo n)) : Prop :=
  (C.objVal 0 = none → ∀ p, C.procState p = .propose (inp p)) ∧
  (∀ v : Bool, C.objVal 0 = some v → (∃ q, inp q = v) ∧
    ∀ p, C.procState p = .propose (inp p) ∨ C.procState p = .readWinner ∨ C.procState p = .decided v)

private theorem casConsInv_step {n : ℕ} {inp : Fin n → Bool} {C : DetConfig (casConsensusAlgo n)}
    (hinv : CASConsInv inp C) (p : Fin n) : CASConsInv inp ((casConsensusAlgo n).step C p) := by
  cases hst : C.procState p with
  | decided _ => rw [casConsensus_step_decided hst]; exact hinv
  | propose b =>
    cases hobj : C.objVal 0 with
    | none =>
      have hbp : b = inp p := by have := hinv.1 hobj p; rw [hst] at this; cases this; rfl
      obtain ⟨ho, hp⟩ := casConsensus_step_propose_none C p b hst hobj
      refine ⟨fun h => (by rw [ho] at h; cases h), fun v hv => ?_⟩
      rw [ho] at hv; cases hv
      refine ⟨⟨p, hbp.symm⟩, fun q => ?_⟩
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr (by rw [hp, hbp]))
      · exact Or.inl (by rw [(casConsensusAlgo n).step_procState_ne C p hqp, hinv.1 hobj q])
    | some w =>
      obtain ⟨hqw, hps⟩ := hinv.2 w hobj
      obtain ⟨ho, hp⟩ := casConsensus_step_propose_some C p b w hst hobj
      refine ⟨fun h => (by rw [ho] at h; cases h), fun v hv => ?_⟩
      rw [ho] at hv; cases hv
      refine ⟨hqw, fun q => ?_⟩
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inl hp)
      · rw [(casConsensusAlgo n).step_procState_ne C p hqp]; exact hps q
  | readWinner =>
    cases hobj : C.objVal 0 with
    | none => have := hinv.1 hobj p; rw [hst] at this; cases this
    | some w =>
      obtain ⟨hqw, hps⟩ := hinv.2 w hobj
      obtain ⟨ho, hp⟩ := casConsensus_step_readWinner_some C p w hst hobj
      refine ⟨fun h => (by rw [ho] at h; cases h), fun v hv => ?_⟩
      rw [ho] at hv; cases hv
      refine ⟨hqw, fun q => ?_⟩
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr hp)
      · rw [(casConsensusAlgo n).step_procState_ne C p hqp]; exact hps q

private theorem casConsInv_exec {n : ℕ} (inp : Fin n → Bool) (C : DetConfig (casConsensusAlgo n))
    (α : List (Fin n)) (h : CASConsInv inp C) : CASConsInv inp ((casConsensusAlgo n).exec C α) := by
  induction α generalizing C with
  | nil => exact h
  | cons q α ih => exact ih _ (casConsInv_step h q)

/-- `casConsensusAlgo n` solves wait-free binary consensus for every `n : ℕ`. -/
theorem casConsensus_solvesWF (n : ℕ) : SolvesWFBinaryConsensus (casConsensusAlgo n) where
  agreement := fun C ⟨inp, α, hC⟩ p q u v hp hq => by
    have hinv := hC ▸ casConsInv_exec inp ((casConsensusAlgo n).initConfig inp) α
      ⟨fun _ _ => rfl, fun _ h => by simp [DetAlgo.initConfig, casObjSpec] at h⟩
    cases hobj : C.objVal 0 with
    | none => rw [hinv.1 hobj p] at hp; cases hp
    | some w =>
      rcases (hinv.2 w hobj).2 p with h | h | h <;> rw [h] at hp <;> simp [casConsensusAlgo] at hp
      rcases (hinv.2 w hobj).2 q with h | h | h <;> rw [h] at hq <;> simp [casConsensusAlgo] at hq
      exact hp.symm.trans hq
  validity := fun inp α p v hv => by
    have hinv := casConsInv_exec inp ((casConsensusAlgo n).initConfig inp) α
      ⟨fun _ _ => rfl, fun _ h => by simp [DetAlgo.initConfig, casObjSpec] at h⟩
    cases hobj : ((casConsensusAlgo n).exec ((casConsensusAlgo n).initConfig inp) α).objVal 0 with
    | none => rw [hinv.1 hobj p] at hv; cases hv
    | some w =>
      obtain ⟨⟨q, hq⟩, hps⟩ := hinv.2 w hobj
      rcases hps p with h | h | h <;> rw [h] at hv <;> simp [casConsensusAlgo] at hv
      exact ⟨q, hv ▸ hq⟩
  waitFree := fun C hR s p hfair => by
    obtain ⟨i₁, _, hi₁⟩ := hfair 0; obtain ⟨i₂, hi₂_ge, hi₂⟩ := hfair (i₁ + 1)
    let A := casConsensusAlgo n
    let C₀ := A.exec C (schedPrefix s i₁); let C₁ := A.exec C (schedPrefix s (i₁ + 1))
    have hC₁ : C₁ = A.step C₀ (s i₁) := by simp [C₁, C₀, schedPrefix, A.exec_append]
    rcases A.reachable_exec hR (schedPrefix s i₁) with ⟨inp, α, hα⟩
    have hinv0 := hα ▸ casConsInv_exec inp (A.initConfig inp) α
      ⟨fun _ _ => rfl, fun _ h => by simp [DetAlgo.initConfig, casObjSpec] at h⟩
    have hstep1 : C₁.procState p = .readWinner ∨ ∃ v, C₁.procState p = .decided v := by
      rw [hC₁, hi₁]
      cases hst : C₀.procState p with
      | decided v => exact Or.inr ⟨v, by rw [casConsensus_step_decided hst, hst]⟩
      | readWinner =>
        cases hobj : C₀.objVal 0 with
        | none => have := hinv0.1 hobj p; rw [hst] at this; cases this
        | some w => exact Or.inr ⟨w, (casConsensus_step_readWinner_some C₀ p w hst hobj).2⟩
      | propose b =>
        cases hobj : C₀.objVal 0 with
        | none => exact Or.inr ⟨b, (casConsensus_step_propose_none C₀ p b hst hobj).2⟩
        | some w => exact Or.inl (casConsensus_step_propose_some C₀ p b w hst hobj).2
    have hmono : ∀ D (β : List (Fin n)), (D.procState p = .readWinner ∨ ∃ v, D.procState p = .decided v) →
        (A.exec D β).procState p = .readWinner ∨ ∃ v, (A.exec D β).procState p = .decided v := by
      intro D β hD
      induction β generalizing D with
      | nil => exact hD
      | cons q β ih =>
        apply ih; by_cases hqp : q = p
        · subst hqp; rcases hD with h | ⟨v, h⟩
          · cases hobj : D.objVal 0 with
            | none => exact Or.inl (casConsensus_step_readWinner_none D q h hobj)
            | some w => exact Or.inr ⟨w, (casConsensus_step_readWinner_some D q w h hobj).2⟩
          · exact Or.inr ⟨v, by rw [casConsensus_step_decided h, h]⟩
        · rwa [A.step_procState_ne D q (Ne.symm hqp)]
    obtain ⟨γ, hγ⟩ := exec_schedPrefix_mono A C s (by omega : i₁ + 1 ≤ i₂)
    have hC₂_st : (A.exec C (schedPrefix s i₂)).procState p = .readWinner ∨
        ∃ v, (A.exec C (schedPrefix s i₂)).procState p = .decided v := by rw [hγ]; exact hmono C₁ γ hstep1
    rcases A.reachable_exec hR (schedPrefix s i₂) with ⟨inp₂, α₂, hα₂⟩
    have hinv₂ := hα₂ ▸ casConsInv_exec inp₂ (A.initConfig inp₂) α₂
      ⟨fun _ _ => rfl, fun _ h => by simp [DetAlgo.initConfig, casObjSpec] at h⟩
    refine ⟨i₂ + 1, ?_⟩
    rw [show A.exec C (schedPrefix s (i₂ + 1)) = A.step (A.exec C (schedPrefix s i₂)) p by
      simp [schedPrefix, A.exec_append, hi₂]]
    rcases hC₂_st with h | ⟨v, h⟩
    · cases hobj : (A.exec C (schedPrefix s i₂)).objVal 0 with
      | none => have := hinv₂.1 hobj p; rw [h] at this; cases this
      | some w => rw [(casConsensus_step_readWinner_some _ p w h hobj).2]; rfl
    · rw [casConsensus_step_decided h, h]; rfl

end ConsensusNumbers

end PNP.KhanchandaniW19CASLinearizabilityTheorem
