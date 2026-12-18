/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ChistikovM14UnaryPDASLPCore
import PNP.ChistikovM14DPNormalizationCore

/-!
# Chistikov and Majumdar (2014) Module 2b: UDPDA-to-SLP Translation Theorem and Automata Bounds

This module completes the forward direction of the linear-size translation theorem (`Theorem 1(1)`),
together with the unary finite-automaton, context-free grammar, and exponential succinctness bounds
from Dmitry Chistikov and Rupak Majumdar, *"Unary Pushdown Automata and Straight-Line Programs"*
(*ICALP 2014*, Part II, LNCS 8573, pp. 146-157, `doi:10.1007/978-3-662-43951-7_13`; full 24-page
proof version `arXiv:1403.0509v1`, 2014).

## Main Components

1. **Dynamic Programming UDPDA-to-Transcript Algorithm (`Lemma 4`, `Theorem 1(1)`):**
   - Formalizes rules `(R1)`-`(R4)`, invariants `(I1)`-`(I5)`, potential-based termination
     (`Claim 2`, `Claim 3`), bottom-of-stack lasso extraction, and linear `O(|Q|)` CNF rule bound
     (`Claim 4`), yielding `lemma4_norm_udpda_to_trans`, `theorem1_part1_udpda_to_ip`, and
     bidirectional `theorem1_translation`.
2. **Section 7 Unary Automata, CFG Bounds, and Exponential Separation:**
   - Compiles any `IndicatorPair` into an equivalent unary `RS59DFA` of size `<= 2^{O(m)}` and
     an equivalent `CS63CFG` / `CNFGrammar` of size `O(m)`, and proves an exponential separation
     between `O(k)`-size `UDPDA`s and `>= 2^k + 2`-state `RS59DFA`s on `{a^{2^k}}`.
-/

set_option autoImplicit false

namespace PNP.ChistikovM14TranslationTheorem

open PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
open PNP.ChistikovM14UnaryPDASLPCore
open PNP.ChistikovM14DPNormalizationCore
open PNP.RS59FiniteAutomataCore
open PNP.CS63DyckAndCFGCore

/-! ## Section 1: Dynamic Programming Rules `(R1)`-`(R4)`, Bottom-of-Stack Lasso, and `Theorem 1(1)` -/

private def dpGNext {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (status : Fin n -> DPStatus n) (q : Fin n) : Option (Fin n) :=
  match status q with
  | .horiz target _ => some target
  | .push => some (N.transPush q).1
  | .exit _ _ => none
  | .nonret _ _ => none

private def dpGVar {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (status : Fin n -> DPStatus n) (q : Fin n) : OptVar :=
  match status q with
  | .horiz _ expr => expr
  | .push => stateTokVar N q
  | .exit _ _ => none
  | .nonret _ _ => none

private theorem dpGNext_spec {n : Nat} {Gamma : Type} {N : NormUDPDA (Fin n) Gamma}
    {st : DPState n N} {q q' : Fin n}
    (hnext : dpGNext N st.status q = some q') :
    1 <= dpWeight (st.status q) /\
    OptVar.Valid st.slp (dpGVar N st.status q) /\
    EdgeRun N q q' (OptVar.eval st.slp (dpGVar N st.status q)) := by
  have hv := st.valid q
  cases hs : st.status q with
  | horiz target expr =>
    simp only [dpGNext, hs, Option.some.injEq] at hnext
    subst hnext
    rw [hs] at hv
    rcases hv with ⟨hval, ⟨T, hT, hrun⟩⟩
    refine ⟨by simp [dpWeight], by simp [dpGVar, hs, hval],
      ⟨T, hT, fun stk hne => ?_⟩⟩
    obtain ⟨hr, ht⟩ := hrun stk hne
    simp only [dpGVar, hs]
    rw [hr]
    exact ⟨hne, rfl, ht⟩
  | push =>
    simp only [dpGNext, hs, Option.some.injEq] at hnext
    subst hnext
    rw [hs] at hv
    have hk : N.kind q = .push := hv
    have hst := stateTokVar_spec N q st.extInit
    refine ⟨by simp [dpWeight], by simp [dpGVar, hs, hst.1],
      ⟨1, Nat.le_refl 1, fun stk _ => ?_⟩⟩
    simp only [dpGVar, hs, hst.2]
    refine ⟨by simp [NormUDPDA.run, NormUDPDA.step, hk],
      by simp [NormUDPDA.run, NormUDPDA.step, hk], by simp [normTranscript]⟩
  | exit _ _ => simp [dpGNext, hs] at hnext
  | nonret _ _ => simp [dpGNext, hs] at hnext

private def dpApplyR1 {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N) (q q' : Fin n) (pref' loop' : OptVar)
    (hnext : dpGNext N st.status q = some q')
    (hNR : st.status q' = .nonret pref' loop') :
    Subtype (fun st' : DPState n N => dpPhi st'.status < dpPhi st.status) :=
  let hg := dpGNext_spec hnext
  let gVar := dpGVar N st.status q
  let hNR_val := st.valid q'
  let res := optConcat st.slp gVar pref' hg.2.1 (by rw [hNR] at hNR_val; exact hNR_val.1)
  have sres := optConcat_spec st.slp gVar pref' hg.2.1 (by rw [hNR] at hNR_val; exact hNR_val.1)
  let status' : Fin n -> DPStatus n := fun x =>
    if x = q then .nonret res.2 loop' else st.status x
  have hphi : dpPhi status' + 1 <= dpPhi st.status :=
    dpPhi_update_drop st.status status' q 1
      (fun x hne => by simp [status', hne])
      (by
        simp only [status', ↓reduceIte, dpWeight, Nat.zero_add]
        exact hg.1)
  let st' : DPState n N :=
    { slp := res.1
      status := status'
      extInit := st.extInit.trans sres.1
      bound := by
        have hb : st.slp.size + 2 * dpPhi st.status <= 4 * n + 3 := st.bound
        have hsz : res.1.size <= st.slp.size + 1 := sres.2.1
        have hp : dpPhi status' + 1 <= dpPhi st.status := hphi
        change res.1.size + 2 * dpPhi status' <= 4 * n + 3
        omega
      valid := fun x => by
        by_cases hxq : x = q
        · subst hxq
          simp only [status', ↓reduceIte, DPStatus.Valid]
          rw [hNR] at hNR_val
          refine ⟨sres.2.2.1, hNR_val.2.1.extends sres.1, ?_⟩
          rw [sres.2.2.2, OptVar.Extends.eval_eq sres.1 hNR_val.2.1]
          exact nonRetTrans_of_edge hg.2.2 hNR_val.2.2
        · simp only [status', hxq, ↓reduceIte]
          exact dpStatus_valid_extends sres.1 (st.valid x) }
  ⟨st', by
    change dpPhi status' < dpPhi st.status
    have hp : dpPhi status' + 1 <= dpPhi st.status := hphi
    omega⟩

private def dpApplyR2 {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N) (q q' q'' : Fin n) (exprH exprE : OptVar)
    (hH : st.status q = .horiz q' exprH)
    (hE : st.status q' = .exit q'' exprE) :
    Subtype (fun st' : DPState n N => dpPhi st'.status < dpPhi st.status) :=
  let hvH := st.valid q
  let hvE := st.valid q'
  let res := optConcat st.slp exprH exprE
    (by rw [hH] at hvH; exact hvH.1) (by rw [hE] at hvE; exact hvE.1)
  have sres := optConcat_spec st.slp exprH exprE
    (by rw [hH] at hvH; exact hvH.1) (by rw [hE] at hvE; exact hvE.1)
  let status' : Fin n -> DPStatus n := fun x =>
    if x = q then .exit q'' res.2 else st.status x
  have hphi : dpPhi status' + 1 <= dpPhi st.status :=
    dpPhi_update_drop st.status status' q 1
      (fun x hne => by simp [status', hne])
      (by simp [status', hH, dpWeight])
  let st' : DPState n N :=
    { slp := res.1
      status := status'
      extInit := st.extInit.trans sres.1
      bound := by
        have hb : st.slp.size + 2 * dpPhi st.status <= 4 * n + 3 := st.bound
        have hsz : res.1.size <= st.slp.size + 1 := sres.2.1
        have hp : dpPhi status' + 1 <= dpPhi st.status := hphi
        change res.1.size + 2 * dpPhi status' <= 4 * n + 3
        omega
      valid := fun x => by
        by_cases hxq : x = q
        · subst hxq
          simp only [status', ↓reduceIte, DPStatus.Valid]
          rw [hH] at hvH; rw [hE] at hvE
          rcases hvH.2 with ⟨T1, _, hrun1⟩
          rcases hvE.2.2 with ⟨T2, hrun2⟩
          refine ⟨sres.2.2.1, hvE.2.1, ⟨T1 + T2, ?_⟩⟩
          rw [sres.2.2.2]
          exact stackOpaqueRun_comp hrun1 hrun2
        · simp only [status', hxq, ↓reduceIte]
          exact dpStatus_valid_extends sres.1 (st.valid x) }
  ⟨st', by
    change dpPhi status' < dpPhi st.status
    have hp : dpPhi status' + 1 <= dpPhi st.status := hphi
    omega⟩

private def dpApplyR3 {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N) (q q'' : Fin n) (exprE : OptVar)
    (hP : st.status q = .push)
    (hE : st.status (N.transPush q).1 = .exit q'' exprE) :
    Subtype (fun st' : DPState n N => dpPhi st'.status < dpPhi st.status) :=
  let hvP := st.valid q
  let hvE := st.valid (N.transPush q).1
  let hstQ := stateTokVar_spec N q st.extInit
  let hstQ'' := stateTokVar_spec N q'' st.extInit
  let res := optConcat3 st.slp (stateTokVar N q) exprE (stateTokVar N q'')
    hstQ.1 (by rw [hE] at hvE; exact hvE.1) hstQ''.1
  let qbar := N.transPop q'' (N.transPush q).2
  let status' : Fin n -> DPStatus n := fun x =>
    if x = q then .horiz qbar res.1.2 else st.status x
  have hphi : dpPhi status' + 1 <= dpPhi st.status :=
    dpPhi_update_drop st.status status' q 1
      (fun x hne => by simp [status', hne])
      (by simp [status', hP, dpWeight])
  let st' : DPState n N :=
    { slp := res.1.1
      status := status'
      extInit := st.extInit.trans res.2.1
      bound := by
        have hb : st.slp.size + 2 * dpPhi st.status <= 4 * n + 3 := st.bound
        have hsz : res.1.1.size <= st.slp.size + 2 := res.2.2.1
        have hp : dpPhi status' + 1 <= dpPhi st.status := hphi
        change res.1.1.size + 2 * dpPhi status' <= 4 * n + 3
        omega
      valid := fun x => by
        by_cases hxq : x = q
        · subst hxq
          simp only [status', ↓reduceIte, DPStatus.Valid]
          rw [hP] at hvP; rw [hE] at hvE
          rcases hvE.2.2 with ⟨T2, hrun2⟩
          refine ⟨res.2.2.2.1, ⟨1 + T2 + 1, by omega, ?_⟩⟩
          rw [res.2.2.2.2, hstQ.2, hstQ''.2]
          exact stackOpaqueRun_pushPop hvP hrun2 hvE.2.1
        · simp only [status', hxq, ↓reduceIte]
          exact dpStatus_valid_extends res.2.1 (st.valid x) }
  ⟨st', by
    change dpPhi status' < dpPhi st.status
    have hp : dpPhi status' + 1 <= dpPhi st.status := hphi
    omega⟩

private theorem dpPhi_setNonret_list {n : Nat} (xs : List (Fin n)) (hnodup : xs.Nodup)
    (status : Fin n -> DPStatus n)
    (hact : forall q : Fin n, Membership.mem xs q -> 1 <= dpWeight (status q))
    (vars : Fin n -> OptVar) (loopVar : OptVar) :
    dpPhi (fun x => if Membership.mem xs x then .nonret (vars x) loopVar else status x) + xs.length <=
      dpPhi status := by
  induction xs generalizing status with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    let statusMid : Fin n -> DPStatus n :=
      fun x => if Membership.mem rest x then .nonret (vars x) loopVar else status x
    have ih' := ih hnodup.2 status (fun q hq => hact q (List.mem_cons_of_mem a hq))
    have hdrop : dpPhi (fun x => if Membership.mem (a :: rest) x then .nonret (vars x) loopVar else status x) + 1 <=
        dpPhi statusMid :=
      dpPhi_update_drop statusMid _ a 1
        (fun x hne => by simp [statusMid, List.mem_cons, hne])
        (by
          have ha_not : Not (Membership.mem rest a) := hnodup.1
          have hwa : 1 <= dpWeight (status a) := hact a List.mem_cons_self
          have hmem_self : Membership.mem (a :: rest) a := List.mem_cons_self
          simp only [statusMid, ha_not, hmem_self, ↓reduceIte, dpWeight, Nat.zero_add]
          exact hwa)
    have ih'' : dpPhi statusMid + rest.length <= dpPhi status := ih'
    simp only [List.length_cons]
    omega

private def IsGChain {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (status : Fin n -> DPStatus n) (target : Fin n) : List (Fin n) -> Prop
  | [] => False
  | [x] => dpGNext N status x = some target
  | x :: y :: rest => dpGNext N status x = some y /\ IsGChain N status target (y :: rest)

private noncomputable def buildCycleSLPAux {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N) (target : Fin n) :
    forall (xs : List (Fin n)), IsGChain N st.status target xs ->
      Subtype (fun res : Prod (SLP HistSym) (List (Prod (Fin n) OptVar)) =>
        st.slp.Extends res.1 /\
        res.1.size + 1 <= st.slp.size + xs.length /\
        (forall p : Prod (Fin n) OptVar, Membership.mem res.2 p ->
          OptVar.Valid res.1 p.2 /\ EdgeRun N p.1 target (OptVar.eval res.1 p.2)) /\
        (forall x : Fin n, Membership.mem xs x ->
          Exists (fun v : OptVar => Membership.mem res.2 (x, v))) /\
        match xs with
        | [] => True
        | x :: _ => Exists (fun v0 : OptVar =>
            Membership.mem res.2 (x, v0) /\ OptVar.Valid res.1 v0 /\
            EdgeRun N x target (OptVar.eval res.1 v0)))
  | [], h => False.elim h
  | [x], hx =>
    let hg := dpGNext_spec hx
    let v := dpGVar N st.status x
    ⟨(st.slp, [(x, v)]), SLP.Extends.refl _, Nat.le_refl _,
      fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨hg.2.1, hg.2.2⟩,
      fun y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact ⟨v, List.mem_singleton.mpr rfl⟩,
      ⟨v, List.mem_singleton.mpr rfl, hg.2.1, hg.2.2⟩⟩
  | x :: y :: rest, ⟨hxy, hrest⟩ =>
    let sub := buildCycleSLPAux N st target (y :: rest) hrest
    let slp1 := sub.1.1
    let pairs1 := sub.1.2
    have hext1 := sub.2.1
    have hsz1 := sub.2.2.1
    have hvalid1 := sub.2.2.2.1
    have hcov1 := sub.2.2.2.2.1
    have hhead1 := sub.2.2.2.2.2
    let vTail := hhead1.choose
    have hvTail := hhead1.choose_spec
    have hg := dpGNext_spec hxy
    let vx := dpGVar N st.status x
    let conc := optConcat slp1 vx vTail (hg.2.1.extends hext1) hvTail.2.1
    have sconc := optConcat_spec slp1 vx vTail (hg.2.1.extends hext1) hvTail.2.1
    ⟨(conc.1, (x, conc.2) :: pairs1), hext1.trans sconc.1,
      by
        have h1 : conc.1.size <= slp1.size + 1 := sconc.2.1
        have h2 : slp1.size + 1 <= st.slp.size + (y :: rest).length := hsz1
        simp only [List.length_cons] at h2 ⊢
        omega,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · refine ⟨sconc.2.2.1, ?_⟩
          rw [sconc.2.2.2, OptVar.Extends.eval_eq hext1 hg.2.1]
          exact edgeRun_comp hg.2.2 hvTail.2.2
        · obtain ⟨hvP, heP⟩ := hvalid1 p hp1
          exact ⟨hvP.extends sconc.1, by rw [OptVar.Extends.eval_eq sconc.1 hvP]; exact heP⟩,
      fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact ⟨conc.2, List.mem_cons_self⟩
        · obtain ⟨v, hv⟩ := hcov1 z hz1
          exact ⟨v, List.mem_cons_of_mem _ hv⟩,
      ⟨conc.2, List.mem_cons_self, sconc.2.2.1, by
        rw [sconc.2.2.2, OptVar.Extends.eval_eq hext1 hg.2.1]
        exact edgeRun_comp hg.2.2 hvTail.2.2⟩⟩

private noncomputable def dpApplyR4 {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N) (c0 : Fin n) (rest : List (Fin n))
    (hnodup : (c0 :: rest).Nodup)
    (hchain : IsGChain N st.status c0 (c0 :: rest)) :
    Subtype (fun st' : DPState n N => dpPhi st'.status < dpPhi st.status) :=
  let sub := buildCycleSLPAux N st c0 (c0 :: rest) hchain
  let slp1 := sub.1.1
  let pairs := sub.1.2
  have hext := sub.2.1
  have hsz := sub.2.2.1
  have hvalid := sub.2.2.2.1
  have hcov := sub.2.2.2.2.1
  have hhead := sub.2.2.2.2.2
  let vLoop := hhead.choose
  have hvLoop := hhead.choose_spec
  let lookupVar (q : Fin n) : OptVar :=
    match pairs.find? (fun p => p.1 == q) with
    | some p => p.2
    | none => none
  have hlookup_spec : forall q : Fin n, Membership.mem (c0 :: rest) q ->
      OptVar.Valid slp1 (lookupVar q) /\ EdgeRun N q c0 (OptVar.eval slp1 (lookupVar q)) := by
    intro q hq
    obtain ⟨v, hv⟩ := hcov q hq
    cases hfind : pairs.find? (fun p => p.1 == q) with
    | none =>
      have hff := List.find?_eq_none.mp hfind (q, v) hv
      simp at hff
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hpeq := List.find?_some hfind
      simp only [beq_iff_eq] at hpeq
      have hres := hvalid p hp_mem
      rw [hpeq] at hres
      simpa only [lookupVar, hfind] using hres
  have hact : forall q : Fin n, Membership.mem (c0 :: rest) q -> 1 <= dpWeight (st.status q) := by
    intro q hq
    have hc : forall (target : Fin n) (xs : List (Fin n)),
        IsGChain N st.status target xs -> Membership.mem xs q ->
        Exists (fun nxt : Fin n => dpGNext N st.status q = some nxt) := by
      intro target xs hc1 hmem
      induction xs with
      | nil => exact False.elim hc1
      | cons a bs ih =>
        cases bs with
        | nil =>
          simp only [List.mem_singleton] at hmem
          subst hmem
          exact ⟨target, hc1⟩
        | cons b bs' =>
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact ⟨b, hc1.1⟩
          · exact ih hc1.2 hmem'
    obtain ⟨nxt, hnext⟩ := hc c0 (c0 :: rest) hchain hq
    exact (dpGNext_spec hnext).1
  let status' : Fin n -> DPStatus n := fun q =>
    if Membership.mem (c0 :: rest) q then .nonret (lookupVar q) vLoop else st.status q
  have hphi : dpPhi status' + (c0 :: rest).length <= dpPhi st.status := by
    simpa only [status'] using dpPhi_setNonret_list (c0 :: rest) hnodup st.status hact lookupVar vLoop
  have hiter := edgeRun_iter hvLoop.2.2
  let st' : DPState n N :=
    { slp := slp1
      status := status'
      extInit := st.extInit.trans hext
      bound := by
        have hb : st.slp.size + 2 * dpPhi st.status <= 4 * n + 3 := st.bound
        have h1 : slp1.size + 1 <= st.slp.size + (c0 :: rest).length := hsz
        have h2 : dpPhi status' + (c0 :: rest).length <= dpPhi st.status := hphi
        change slp1.size + 2 * dpPhi status' <= 4 * n + 3
        omega
      valid := fun q => by
        by_cases hq : Membership.mem (c0 :: rest) q
        · simp only [status', hq, ↓reduceIte, DPStatus.Valid]
          obtain ⟨hvq, heq⟩ := hlookup_spec q hq
          refine ⟨hvq, hvLoop.2.1, ?_⟩
          rcases hiter with ⟨L, hL, hloop⟩
          rcases heq with ⟨Pq, _, hpref⟩
          refine ⟨Pq, L, hL, fun stk m hne => ?_⟩
          obtain ⟨hneq, hqq, htrq⟩ := hpref stk hne
          have hcfg : N.run (q, stk) Pq = (c0, (N.run (q, stk) Pq).2) := Prod.ext hqq rfl
          rw [normTranscript_add, htrq, hcfg, (hloop _ m hneq).2.2]
        · simp only [status', hq, ↓reduceIte]
          exact dpStatus_valid_extends hext (st.valid q) }
  ⟨st', by
    change dpPhi status' < dpPhi st.status
    have hp : dpPhi status' + (c0 :: rest).length <= dpPhi st.status := hphi
    simp only [List.length_cons] at hp
    omega⟩

private inductive DPAction (n : Nat) where
  | r1 (q q' : Fin n) (pref' loop' : OptVar)
  | r2 (q q' q'' : Fin n) (exprH exprE : OptVar)
  | r3 (q q'' : Fin n) (exprE : OptVar)

private def dpCheckNode {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (status : Fin n -> DPStatus n) (q : Fin n) : Option (DPAction n) :=
  match status q with
  | .horiz q' exprH =>
    match status q' with
    | .exit q'' exprE => some (.r2 q q' q'' exprH exprE)
    | .nonret pref' loop' => some (.r1 q q' pref' loop')
    | _ => none
  | .push =>
    match status (N.transPush q).1 with
    | .exit q'' exprE => some (.r3 q q'' exprE)
    | .nonret pref' loop' => some (.r1 q (N.transPush q).1 pref' loop')
    | _ => none
  | _ => none

private def dpApplyAction {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N) (q : Fin n) :
    (a : DPAction n) -> dpCheckNode N st.status q = some a ->
      Subtype (fun st' : DPState n N => dpPhi st'.status < dpPhi st.status)
  | .r1 q1 q' pref' loop', ha => by
    cases hs : st.status q with
    | horiz qh exprH =>
      cases hnext : st.status qh with
      | nonret p l =>
        simp only [dpCheckNode, hs, hnext, Option.some.injEq] at ha
        injection ha with h1 h2 h3 h4
        subst h1 h2 h3 h4
        exact dpApplyR1 N st q qh p l (by simp [dpGNext, hs]) hnext
      | _ => simp [dpCheckNode, hs, hnext] at ha
    | push =>
      cases hnext : st.status (N.transPush q).1 with
      | nonret p l =>
        simp only [dpCheckNode, hs, hnext, Option.some.injEq] at ha
        injection ha with h1 h2 h3 h4
        subst h1 h2 h3 h4
        exact dpApplyR1 N st q (N.transPush q).1 p l (by simp [dpGNext, hs]) hnext
      | _ => simp [dpCheckNode, hs, hnext] at ha
    | _ => simp [dpCheckNode, hs] at ha
  | .r2 q1 q' q'' exprH exprE, ha => by
    cases hs : st.status q with
    | horiz qh eh =>
      cases hnext : st.status qh with
      | exit qt ee =>
        simp only [dpCheckNode, hs, hnext, Option.some.injEq] at ha
        injection ha with h1 h2 h3 h4 h5
        subst h1 h2 h3 h4 h5
        exact dpApplyR2 N st q qh qt eh ee hs hnext
      | _ => simp [dpCheckNode, hs, hnext] at ha
    | push =>
      cases hnext : st.status (N.transPush q).1 <;> simp [dpCheckNode, hs, hnext] at ha
    | _ => simp [dpCheckNode, hs] at ha
  | .r3 q1 q'' exprE, ha => by
    cases hs : st.status q with
    | push =>
      cases hnext : st.status (N.transPush q).1 with
      | exit qt ee =>
        simp only [dpCheckNode, hs, hnext, Option.some.injEq] at ha
        injection ha with h1 h2 h3
        subst h1 h2 h3
        exact dpApplyR3 N st q qt ee hs hnext
      | _ => simp [dpCheckNode, hs, hnext] at ha
    | horiz tgt _ =>
      cases hnext : st.status tgt <;> simp [dpCheckNode, hs, hnext] at ha
    | _ => simp [dpCheckNode, hs] at ha

private def findR123Aux {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N) : forall (k : Nat), k <= n ->
      Option (Subtype (fun st' : DPState n N => dpPhi st'.status < dpPhi st.status))
  | 0, _ => none
  | k + 1, hk =>
    match findR123Aux N st k (Nat.le_of_succ_le hk) with
    | some res => some res
    | none =>
      let q : Fin n := ⟨k, hk⟩
      if ha : (dpCheckNode N st.status q).isSome then
        let act := (dpCheckNode N st.status q).get ha
        some (dpApplyAction N st q act (Option.some_get ha).symm)
      else none

private theorem findR123_none_closed {n : Nat} {Gamma : Type} {N : NormUDPDA (Fin n) Gamma}
    {st : DPState n N} :
    forall (k : Nat) (hk : k <= n), findR123Aux N st k hk = none ->
      forall (q q' : Fin n), q.1 < k -> dpGNext N st.status q = some q' ->
        Exists (fun nxt : Fin n => dpGNext N st.status q' = some nxt)
  | 0, _, _, _, _, hq, _ => by omega
  | k + 1, hk, hnone, q, q', hqk, hgn => by
    unfold findR123Aux at hnone
    cases hf : findR123Aux N st k (Nat.le_of_succ_le hk) with
    | some _ => simp [hf] at hnone
    | none =>
      rw [hf] at hnone
      by_cases hqk_lt : q.1 < k
      · exact findR123_none_closed k (Nat.le_of_succ_le hk) hf q q' hqk_lt hgn
      · have hqeq : q = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hqeq
        have hchk_none : dpCheckNode N st.status ⟨k, hk⟩ = none := by
          by_cases ha : (dpCheckNode N st.status ⟨k, hk⟩).isSome
          · simp only [ha, ↓reduceDIte] at hnone
            cases hnone
          · exact Option.not_isSome_iff_eq_none.mp ha
        cases hs : st.status ⟨k, hk⟩ with
        | exit _ _ => simp [dpGNext, hs] at hgn
        | nonret _ _ => simp [dpGNext, hs] at hgn
        | horiz qh exprH =>
          simp only [dpGNext, hs, Option.some.injEq] at hgn
          subst hgn
          cases hnext : st.status qh with
          | exit _ _ => simp [dpCheckNode, hs, hnext] at hchk_none
          | nonret _ _ => simp [dpCheckNode, hs, hnext] at hchk_none
          | horiz tgt _ => exact ⟨tgt, by simp [dpGNext, hnext]⟩
          | push => exact ⟨(N.transPush qh).1, by simp [dpGNext, hnext]⟩
        | push =>
          simp only [dpGNext, hs, Option.some.injEq] at hgn
          subst hgn
          cases hnext : st.status (N.transPush ⟨k, hk⟩).1 with
          | exit _ _ => simp [dpCheckNode, hs, hnext] at hchk_none
          | nonret _ _ => simp [dpCheckNode, hs, hnext] at hchk_none
          | horiz tgt _ => exact ⟨tgt, by simp [dpGNext, hnext]⟩
          | push => exact ⟨(N.transPush (N.transPush ⟨k, hk⟩).1).1, by simp [dpGNext, hnext]⟩

private def findActiveAux {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (status : Fin n -> DPStatus n) : forall (k : Nat), k <= n -> Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    match findActiveAux N status k (Nat.le_of_succ_le hk) with
    | some q => some q
    | none =>
      let q : Fin n := ⟨k, hk⟩
      if (dpGNext N status q).isSome then some q else none

private theorem findActive_some_spec {n : Nat} {Gamma : Type} {N : NormUDPDA (Fin n) Gamma}
    {status : Fin n -> DPStatus n} :
    forall (k : Nat) (hk : k <= n) (q : Fin n),
      findActiveAux N status k hk = some q ->
      Exists (fun nxt : Fin n => dpGNext N status q = some nxt)
  | 0, _, _, h => by simp [findActiveAux] at h
  | k + 1, hk, q, h => by
    unfold findActiveAux at h
    cases hf : findActiveAux N status k (Nat.le_of_succ_le hk) with
    | some r =>
      simp only [hf, Option.some.injEq] at h
      subst h
      exact findActive_some_spec k (Nat.le_of_succ_le hk) r hf
    | none =>
      simp only [hf] at h
      by_cases hs : (dpGNext N status ⟨k, hk⟩).isSome = true
      · simp only [hs, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact Option.isSome_iff_exists.mp hs
      · simp [hs] at h

private theorem findActive_none_spec {n : Nat} {Gamma : Type} {N : NormUDPDA (Fin n) Gamma}
    {status : Fin n -> DPStatus n} :
    forall (k : Nat) (hk : k <= n), findActiveAux N status k hk = none ->
      forall q : Fin n, q.1 < k -> dpGNext N status q = none
  | 0, _, _, _, hq => by omega
  | k + 1, hk, hnone, q, hqk => by
    unfold findActiveAux at hnone
    cases hf : findActiveAux N status k (Nat.le_of_succ_le hk) with
    | some _ => simp [hf] at hnone
    | none =>
      rw [hf] at hnone
      by_cases hqk_lt : q.1 < k
      · exact findActive_none_spec k (Nat.le_of_succ_le hk) hf q hqk_lt
      · have hqeq : q = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hqeq
        by_cases hs : (dpGNext N status ⟨k, hk⟩).isSome = true
        · simp [hs] at hnone
        · exact Option.not_isSome_iff_eq_none.mp hs

private theorem list_nodup_fin_le {n : Nat} (xs : List (Fin n)) (hn : xs.Nodup) :
    xs.length <= n := by
  have h1 : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hn
  have h2 : xs.toFinset.card <= Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

private def RevGChain {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (status : Fin n -> DPStatus n) : List (Fin n) -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => dpGNext N status b = some a /\ RevGChain N status (b :: rest)

private def peelCycleFromRev {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (status : Fin n -> DPStatus n) (tgt : Fin n) :
    forall (revPath acc : List (Fin n)),
      revPath.Nodup ->
      acc.Nodup ->
      Membership.mem revPath tgt ->
      RevGChain N status revPath ->
      (forall a : Fin n, Membership.mem acc a -> Not (Membership.mem revPath a)) ->
      (match revPath with
       | [] => True
       | p :: _ =>
         match acc with
         | [] => dpGNext N status p = some tgt
         | a :: _ => dpGNext N status p = some a /\ IsGChain N status tgt acc) ->
      Subtype (fun cyc : Prod (Fin n) (List (Fin n)) =>
        (cyc.1 :: cyc.2).Nodup /\ IsGChain N status cyc.1 (cyc.1 :: cyc.2))
  | [], _, _, _, hmem, _, _, _ => False.elim (by cases hmem)
  | p :: ps, acc, hnd, hndAcc, hmem, hrev, hdisj, hlink =>
    if hpt : p = tgt then
      ⟨(p, acc),
        List.nodup_cons.mpr ⟨fun ha => hdisj p ha List.mem_cons_self, hndAcc⟩,
        by
          subst hpt
          cases acc with
          | nil => exact hlink
          | cons a acs => exact ⟨hlink.1, hlink.2⟩⟩
    else
      match ps with
      | [] => False.elim (by
          simp only [List.mem_singleton] at hmem
          exact hpt hmem.symm)
      | q :: qs =>
        peelCycleFromRev N status tgt (q :: qs) (p :: acc)
          (List.nodup_cons.mp hnd).2
          (List.nodup_cons.mpr ⟨fun ha => hdisj p ha List.mem_cons_self, hndAcc⟩)
          (by
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact False.elim (hpt rfl)
            · exact hmem')
          hrev.2
          (fun a ha hmem_q => by
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact (List.nodup_cons.mp hnd).1 hmem_q
            · exact hdisj a ha' (List.mem_cons_of_mem p hmem_q))
          ⟨hrev.1, by
            cases acc with
            | nil => exact hlink
            | cons a acs => exact ⟨hlink.1, hlink.2⟩⟩

private noncomputable def walkCycleAux {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N)
    (hclosed : forall q q' : Fin n, dpGNext N st.status q = some q' ->
      Exists (fun nxt : Fin n => dpGNext N st.status q' = some nxt)) :
    forall (fuel : Nat) (revPath : List (Fin n)) (cur : Fin n),
      revPath.Nodup ->
      RevGChain N st.status revPath ->
      (match revPath with | [] => False | p :: _ => p = cur) ->
      Exists (fun nxt : Fin n => dpGNext N st.status cur = some nxt) ->
      revPath.length + fuel = n + 1 ->
      Subtype (fun st' : DPState n N => dpPhi st'.status < dpPhi st.status)
  | 0, revPath, _, hnd, _, _, _, hlen =>
    False.elim (by have := list_nodup_fin_le revPath hnd; omega)
  | fuel + 1, revPath, cur, hnd, hrev, htop, hcur, hlen =>
    let nxt := hcur.choose
    have hnxt : dpGNext N st.status cur = some nxt := hcur.choose_spec
    if hmem : Membership.mem revPath nxt then
      let cyc := peelCycleFromRev N st.status nxt revPath [] hnd List.nodup_nil hmem hrev
        (fun _ h => by cases h)
        (by
          rcases revPath with _ | ⟨p, ps⟩
          · exact False.elim htop
          · subst htop; exact hnxt)
      dpApplyR4 N st cyc.1.1 cyc.1.2 cyc.2.1 cyc.2.2
    else
      walkCycleAux N st hclosed fuel (nxt :: revPath) nxt
        (List.nodup_cons.mpr ⟨hmem, hnd⟩)
        (by
          rcases revPath with _ | ⟨p, ps⟩
          · exact False.elim htop
          · subst htop; exact ⟨hnxt, hrev⟩)
        rfl
        (hclosed cur nxt hnxt)
        (by simp only [List.length_cons]; omega)

private noncomputable def dpStep {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N) :
    Option (Subtype (fun st' : DPState n N => dpPhi st'.status < dpPhi st.status)) :=
  if hr : (findR123Aux N st n (Nat.le_refl n)).isSome then
    findR123Aux N st n (Nat.le_refl n)
  else if ha : (findActiveAux N st.status n (Nat.le_refl n)).isSome then
    let qAct := (findActiveAux N st.status n (Nat.le_refl n)).get ha
    have hact : Exists (fun nxt : Fin n => dpGNext N st.status qAct = some nxt) :=
      findActive_some_spec n (Nat.le_refl n) qAct (Option.some_get ha).symm
    some (walkCycleAux N st
      (fun q q' hgn => findR123_none_closed n (Nat.le_refl n)
        (Option.not_isSome_iff_eq_none.mp hr) q q' q.2 hgn)
      n [qAct] qAct (List.nodup_singleton qAct) trivial rfl hact (by simp [Nat.add_comm]))
  else
    none

private theorem dpStep_none_spec {n : Nat} {Gamma : Type} {N : NormUDPDA (Fin n) Gamma}
    {st : DPState n N} (hnone : dpStep N st = none) (q : Fin n) :
    dpGNext N st.status q = none := by
  by_cases hr : (findR123Aux N st n (Nat.le_refl n)).isSome
  · simp only [dpStep, hr, ↓reduceDIte] at hnone
    rcases Option.isSome_iff_exists.mp hr with ⟨res, hres⟩
    rw [hres] at hnone
    cases hnone
  · by_cases ha : (findActiveAux N st.status n (Nat.le_refl n)).isSome
    · simp only [dpStep, hr, ha, ↓reduceDIte] at hnone
      cases hnone
    · exact findActive_none_spec n (Nat.le_refl n)
        (Option.not_isSome_iff_eq_none.mp ha) q q.2

private noncomputable def dpLoopAux {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma) :
    forall (fuel : Nat) (st : DPState n N), dpPhi st.status <= fuel ->
      Subtype (fun st' : DPState n N => forall q : Fin n, dpGNext N st'.status q = none)
  | 0, st, hphi =>
    ⟨st, fun q =>
      match hgn : dpGNext N st.status q with
      | none => rfl
      | some _ => False.elim (by
          have hw := (dpGNext_spec hgn).1
          have hp := dpPhi_update_drop st.status
            (fun x => if x = q then .nonret none none else st.status x) q 1
            (fun q' hne => by simp [hne])
            (by simp [dpWeight]; exact hw)
          omega)⟩
  | fuel + 1, st, hphi =>
    match hstep : dpStep N st with
    | none => ⟨st, dpStep_none_spec hstep⟩
    | some res => dpLoopAux N fuel res.1 (by have := res.2; omega)

private def BotPath {Q Gamma : Type} (N : NormUDPDA Q Gamma) (q q' : Q) (tr : List HistSym) : Prop :=
  Exists (fun T : Nat => 1 <= T /\ N.run (q, [N.bot]) T = (q', [N.bot]) /\
    normTranscript N (q, [N.bot]) T = tr)

private theorem botPath_of_exit {Q Gamma : Type} {N : NormUDPDA Q Gamma} {q q' : Q}
    {T : Nat} {trE : List HistSym}
    (hRun : StackOpaqueRun N T q q' trE) (hkPop : N.kind q' = .pop) :
    BotPath N q (N.transPop q' N.bot) (trE ++ stateTok N q') := by
  obtain ⟨hr, ht⟩ := hRun [N.bot] (List.cons_ne_nil N.bot [])
  refine ⟨T + 1, by omega, ?_, ?_⟩
  · rw [NormUDPDA.run_add, hr]; simp [NormUDPDA.run, NormUDPDA.step, hkPop]
  · rw [normTranscript_add, ht, hr]; simp [normTranscript]

private theorem botPath_comp {Q Gamma : Type} {N : NormUDPDA Q Gamma} {q1 q2 q3 : Q}
    {tr1 tr2 : List HistSym} (h1 : BotPath N q1 q2 tr1) (h2 : BotPath N q2 q3 tr2) :
    BotPath N q1 q3 (tr1 ++ tr2) := by
  rcases h1 with ⟨T1, hT1, r1, t1⟩; rcases h2 with ⟨T2, hT2, r2, t2⟩
  exact ⟨T1 + T2, by omega,
    by rw [NormUDPDA.run_add, r1, r2], by rw [normTranscript_add, t1, r1, t2]⟩

private theorem botPath_iter {Q Gamma : Type} {N : NormUDPDA Q Gamma} {q0 : Q} {tr : List HistSym}
    (h : BotPath N q0 q0 tr) :
    Exists (fun L : Nat => 1 <= L /\ forall m : Nat,
      N.run (q0, [N.bot]) (m * L) = (q0, [N.bot]) /\
      normTranscript N (q0, [N.bot]) (m * L) = repeatList tr m) := by
  rcases h with ⟨L, hL, hr, ht⟩
  refine ⟨L, hL, fun m => ?_⟩
  induction m with
  | zero => simp [NormUDPDA.run, normTranscript, ChistikovM14DPNormalizationCore.repeatList]
  | succ k ih =>
    rw [Nat.succ_mul, NormUDPDA.run_add, normTranscript_add, ih.1, ih.2,
      ChistikovM14DPNormalizationCore.repeatList]
    exact ⟨hr, congrArg (repeatList tr k ++ ·) ht⟩

private def BotRevChain {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (slp : SLP HistSym) (start cur : Fin n) : List (Prod (Fin n) OptVar) -> Prop
  | [] => start = cur
  | (p, v) :: rest => OptVar.Valid slp v /\ BotPath N p cur (OptVar.eval slp v) /\
      BotRevChain N slp start p rest

private theorem botRevChain_extends {n : Nat} {Gamma : Type} {N : NormUDPDA (Fin n) Gamma}
    {slp1 slp2 : SLP HistSym} (hext : slp1.Extends slp2) {start cur : Fin n} :
    forall steps : List (Prod (Fin n) OptVar),
      BotRevChain N slp1 start cur steps -> BotRevChain N slp2 start cur steps
  | [], h => h
  | (_, v) :: rest, ⟨hv, hp, hrest⟩ =>
    ⟨hv.extends hext, by rw [OptVar.Extends.eval_eq hext hv]; exact hp,
      botRevChain_extends hext rest hrest⟩

private def BotNR {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    (q : Q) (trPref trLoop : List HistSym) : Prop :=
  Exists (fun P : Nat => Exists (fun L : Nat => 1 <= L /\ forall m : Nat,
    normTranscript N (q, [N.bot]) (P + m * L) = trPref ++ repeatList trLoop m))

private theorem botNR_of_botPath {Q Gamma : Type} {N : NormUDPDA Q Gamma} {p cur : Q}
    {trE trPref trLoop : List HistSym}
    (hp : BotPath N p cur trE) (h : BotNR N cur trPref trLoop) :
    BotNR N p (trE ++ trPref) trLoop := by
  rcases hp with ⟨T, _, hrp, htp⟩
  rcases h with ⟨P, L, hL, htr⟩
  refine ⟨T + P, L, hL, fun m => ?_⟩
  rw [Nat.add_assoc, normTranscript_add, htp, hrp, htr m, List.append_assoc]

private def optConcatChecked {α : Type} (slp : SLP α) (x y : OptVar) : Prod (SLP α) OptVar :=
  match x, y with
  | none, _ => (slp, y)
  | _, none => (slp, x)
  | some i, some j =>
    if h : i < slp.size /\ j < slp.size then
      let res := slp.pushConcat i j h.1 h.2
      (res.1, some res.2)
    else (slp, none)

private theorem optConcatChecked_eq {α : Type} (slp : SLP α) (x y : OptVar)
    (hx : OptVar.Valid slp x) (hy : OptVar.Valid slp y) :
    optConcatChecked slp x y = optConcat slp x y hx hy := by
  cases x with
  | none => rfl
  | some i =>
    cases y with
    | none => rfl
    | some j =>
      have hi : i < slp.size := hx
      have hj : j < slp.size := hy
      simp [optConcatChecked, optConcat, hi, hj]

private def foldBotSLP {n : Nat} :
    List (Prod (Fin n) OptVar) -> SLP HistSym -> OptVar -> Prod (SLP HistSym) OptVar
  | [], slp, pref => (slp, pref)
  | (_, v) :: rest, slp, pref =>
    let c := optConcatChecked slp v pref
    foldBotSLP rest c.1 c.2

private theorem foldBotSLP_spec {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (start : Fin n) :
    forall (steps : List (Prod (Fin n) OptVar)) (slp : SLP HistSym)
      (cur : Fin n) (pref loop : OptVar),
      BotRevChain N slp start cur steps ->
      OptVar.Valid slp pref -> OptVar.Valid slp loop ->
      BotNR N cur (OptVar.eval slp pref) (OptVar.eval slp loop) ->
      let res := foldBotSLP steps slp pref
      slp.Extends res.1 /\ res.1.size <= slp.size + steps.length /\
      OptVar.Valid res.1 res.2 /\ OptVar.Valid res.1 loop /\
      BotNR N start (OptVar.eval res.1 res.2) (OptVar.eval res.1 loop)
  | [], slp, cur, pref, loop, hch, hpv, hlv, hnr =>
    ⟨SLP.Extends.refl _, Nat.le_refl _, hpv, hlv, by subst hch; exact hnr⟩
  | (p, v) :: rest, slp, cur, pref, loop, ⟨hv, hp, hrest⟩, hpv, hlv, hnr => by
    have heq := optConcatChecked_eq slp v pref hv hpv
    have sc := optConcat_spec slp v pref hv hpv
    let c := optConcat slp v pref hv hpv
    have hnr_p : BotNR N p (OptVar.eval c.1 c.2) (OptVar.eval c.1 loop) := by
      rw [sc.2.2.2, OptVar.Extends.eval_eq sc.1 hlv]
      exact botNR_of_botPath hp hnr
    have ih := foldBotSLP_spec N start rest c.1 p c.2 loop
      (botRevChain_extends sc.1 rest hrest) sc.2.2.1 (hlv.extends sc.1) hnr_p
    dsimp only
    rw [foldBotSLP, heq]
    refine ⟨sc.1.trans ih.1, ?_, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
    exact Nat.le_trans ih.2.1 (Nat.le_trans (Nat.add_le_add_right sc.2.1 rest.length)
      (Nat.le_of_eq (by rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length])))

private def peelBotSLP {n : Nat} (tgt : Fin n) :
    List (Prod (Fin n) OptVar) -> SLP HistSym -> OptVar -> Prod (SLP HistSym) (Prod OptVar OptVar)
  | [], slp, loopAcc => (slp, none, loopAcc)
  | (p, v) :: rest, slp, loopAcc =>
    let cLoop := optConcatChecked slp v loopAcc
    if p = tgt then
      let f := foldBotSLP rest cLoop.1 none
      (f.1, f.2, cLoop.2)
    else
      peelBotSLP tgt rest cLoop.1 cLoop.2

private theorem peelBotSLP_spec {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (start tgt : Fin n) :
    forall (steps : List (Prod (Fin n) OptVar)) (slp : SLP HistSym)
      (cur : Fin n) (loopAcc : OptVar),
      Membership.mem (steps.map Prod.fst) tgt ->
      BotRevChain N slp start cur steps ->
      OptVar.Valid slp loopAcc ->
      BotPath N cur tgt (OptVar.eval slp loopAcc) ->
      let res := peelBotSLP tgt steps slp loopAcc
      slp.Extends res.1 /\ res.1.size <= slp.size + steps.length /\
      OptVar.Valid res.1 res.2.1 /\ OptVar.Valid res.1 res.2.2 /\
      BotNR N start (OptVar.eval res.1 res.2.1) (OptVar.eval res.1 res.2.2)
  | [], _, _, _, hmem, _, _, _ => False.elim (by cases hmem)
  | (p, v) :: rest, slp, cur, loopAcc, hmem, ⟨hv, hp, hrest⟩, hla, hloop => by
    have heq := optConcatChecked_eq slp v loopAcc hv hla
    have scL := optConcat_spec slp v loopAcc hv hla
    let cLoop := optConcat slp v loopAcc hv hla
    have hlp : BotPath N p tgt (OptVar.eval cLoop.1 cLoop.2) := by
      rw [scL.2.2.2]; exact botPath_comp hp hloop
    dsimp only
    rw [peelBotSLP, heq]
    by_cases hpt : p = tgt
    · simp only [hpt, ↓reduceIte]
      have hnr_t : BotNR N p (OptVar.eval cLoop.1 none) (OptVar.eval cLoop.1 cLoop.2) := by
        subst hpt
        obtain ⟨L, hL, hiter⟩ := botPath_iter hlp
        refine ⟨0, L, hL, fun m => ?_⟩
        simp only [Nat.zero_add, OptVar.eval, List.nil_append]
        exact (hiter m).2
      have hsub := foldBotSLP_spec N start rest cLoop.1 p none cLoop.2
        (botRevChain_extends scL.1 rest hrest) trivial scL.2.2.1 hnr_t
      refine ⟨scL.1.trans hsub.1, ?_, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2⟩
      exact Nat.le_trans hsub.2.1 (Nat.le_trans (Nat.add_le_add_right scL.2.1 rest.length)
        (Nat.le_of_eq (by rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length])))
    · simp only [hpt, ↓reduceIte]
      have hmem' : Membership.mem (rest.map Prod.fst) tgt := by
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact False.elim (hpt rfl)
        · exact hmem'
      have hsub := peelBotSLP_spec N start tgt rest cLoop.1 p cLoop.2 hmem'
        (botRevChain_extends scL.1 rest hrest) scL.2.2.1 hlp
      refine ⟨scL.1.trans hsub.1, ?_, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2⟩
      exact Nat.le_trans hsub.2.1 (Nat.le_trans (Nat.add_le_add_right scL.2.1 rest.length)
        (Nat.le_of_eq (by rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length])))

private def botWalkAux {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma)
    (st : DPState n N) (hdone : forall q : Fin n, dpGNext N st.status q = none) :
    forall (fuel : Nat) (slp : SLP HistSym) (steps : List (Prod (Fin n) OptVar)) (cur : Fin n),
      st.slp.Extends slp ->
      slp.size <= st.slp.size + steps.length ->
      (steps.map Prod.fst).Nodup ->
      Not (Membership.mem (steps.map Prod.fst) cur) ->
      BotRevChain N slp N.start cur steps ->
      steps.length + fuel = n + 1 ->
      Subtype (fun res : Prod (SLP HistSym) (Prod OptVar OptVar) =>
        res.1.size <= st.slp.size + 2 * n /\
        OptVar.Valid res.1 res.2.1 /\ OptVar.Valid res.1 res.2.2 /\
        BotNR N N.start (OptVar.eval res.1 res.2.1) (OptVar.eval res.1 res.2.2))
  | 0, _, steps, cur, _, _, hnd, hfresh, _, hlen =>
    False.elim (by
      have hnd' : (cur :: steps.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hfresh, hnd⟩
      have h1 := list_nodup_fin_le (cur :: steps.map Prod.fst) hnd'
      simp only [List.length_cons, List.length_map] at h1
      omega)
  | fuel + 1, slp, steps, cur, hext, hsz, hnd, hfresh, hchain, hlen =>
    match hs : st.status cur with
    | .horiz _ _ => False.elim (by have := hdone cur; simp [dpGNext, hs] at this)
    | .push => False.elim (by have := hdone cur; simp [dpGNext, hs] at this)
    | .nonret pref loop =>
      have hv := st.valid cur
      have hv_ext : DPStatus.Valid N slp cur (.nonret pref loop) :=
        dpStatus_valid_extends hext (hs ▸ hv)
      have hnr : BotNR N cur (OptVar.eval slp pref) (OptVar.eval slp loop) := by
        rcases hv_ext.2.2 with ⟨P, L, hL, htr⟩
        exact ⟨P, L, hL, fun m => htr [N.bot] m (List.cons_ne_nil _ _)⟩
      have hres := foldBotSLP_spec N N.start steps slp cur pref loop hchain hv_ext.1 hv_ext.2.1 hnr
      ⟨((foldBotSLP steps slp pref).1, (foldBotSLP steps slp pref).2, loop),
        by
          have hnd' : (cur :: steps.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hfresh, hnd⟩
          have h1 := list_nodup_fin_le (cur :: steps.map Prod.fst) hnd'
          simp only [List.length_cons, List.length_map] at h1
          have h2 : (foldBotSLP steps slp pref).1.size <= slp.size + steps.length := hres.2.1
          dsimp only
          omega,
        hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
    | .exit q' expr =>
      have hv := st.valid cur
      have hv_ext : DPStatus.Valid N slp cur (.exit q' expr) :=
        dpStatus_valid_extends hext (hs ▸ hv)
      have hstQ' := stateTokVar_spec N q' (st.extInit.trans hext)
      let cBot := optConcat slp expr (stateTokVar N q') hv_ext.1 hstQ'.1
      have scB := optConcat_spec slp expr (stateTokVar N q') hv_ext.1 hstQ'.1
      let nxt := N.transPop q' N.bot
      have hbp : BotPath N cur nxt (OptVar.eval cBot.1 cBot.2) := by
        rcases hv_ext.2.2 with ⟨T, hrun⟩
        rw [scB.2.2.2, hstQ'.2]
        exact botPath_of_exit hrun hv_ext.2.1
      have hlen_c : steps.length + 1 <= n := by
        have hnd' : (cur :: steps.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hfresh, hnd⟩
        have h1 := list_nodup_fin_le (cur :: steps.map Prod.fst) hnd'
        simp only [List.length_cons, List.length_map] at h1
        exact h1
      if hself : nxt = cur then
        have hnr_self : BotNR N cur (OptVar.eval cBot.1 none) (OptVar.eval cBot.1 cBot.2) := by
          obtain ⟨L, hL, hiter⟩ := botPath_iter (hself ▸ hbp)
          refine ⟨0, L, hL, fun m => ?_⟩
          simp only [Nat.zero_add, OptVar.eval, List.nil_append]
          exact (hiter m).2
        have hres := foldBotSLP_spec N N.start steps cBot.1 cur none cBot.2
          (botRevChain_extends scB.1 steps hchain) trivial scB.2.2.1 hnr_self
        ⟨((foldBotSLP steps cBot.1 none).1, (foldBotSLP steps cBot.1 none).2, cBot.2),
          Nat.le_trans hres.2.1 (by have h1 : cBot.1.size <= slp.size + 1 := scB.2.1; omega),
          hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
      else if hmem : Membership.mem (steps.map Prod.fst) nxt then
        have hres := peelBotSLP_spec N N.start nxt steps cBot.1 cur cBot.2 hmem
          (botRevChain_extends scB.1 steps hchain) scB.2.2.1 hbp
        ⟨peelBotSLP nxt steps cBot.1 cBot.2,
          Nat.le_trans hres.2.1 (by have h1 : cBot.1.size <= slp.size + 1 := scB.2.1; omega),
          hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
      else
        botWalkAux N st hdone fuel cBot.1 ((cur, cBot.2) :: steps) nxt (hext.trans scB.1)
          (by have h1 : cBot.1.size <= slp.size + 1 := scB.2.1; simp only [List.length_cons]; omega)
          (by simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hfresh, hnd⟩)
          (by
            simp only [List.map_cons, List.mem_cons]
            rintro (rfl | hrest)
            · exact hself rfl
            · exact hmem hrest)
          ⟨scB.2.2.1, hbp, botRevChain_extends scB.1 steps hchain⟩
          (by simp only [List.length_cons]; omega)

private def reindexNormUDPDA {Q Gamma : Type} [Fintype Q]
    (N : NormUDPDA Q Gamma) (e : Q ≃ Fin (Fintype.card Q)) :
    NormUDPDA (Fin (Fintype.card Q)) Gamma where
  bot := N.bot
  start := e N.start
  accept := fun i => N.accept (e.symm i)
  kind := fun i => N.kind (e.symm i)
  readsA := fun i => N.readsA (e.symm i)
  transInt := fun i => e (N.transInt (e.symm i))
  transPush := fun i => let p := N.transPush (e.symm i); (e p.1, p.2)
  transPop := fun i g => e (N.transPop (e.symm i) g)
  push_ne_bot := fun i hk => N.push_ne_bot (e.symm i) hk

private theorem reindexNormUDPDA_run_readCount {Q Gamma : Type} [Fintype Q]
    (N : NormUDPDA Q Gamma) (e : Q ≃ Fin (Fintype.card Q)) :
    forall (k : Nat) (q : Q) (stk : List Gamma),
      (reindexNormUDPDA N e).run (e q, stk) k = (e (N.run (q, stk) k).1, (N.run (q, stk) k).2) /\
      (reindexNormUDPDA N e).readCount (e q, stk) k = N.readCount (q, stk) k
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, q, stk => by
    have hstep : (reindexNormUDPDA N e).step (e q, stk) =
        (e (N.step (q, stk)).1, (N.step (q, stk)).2) := by
      unfold NormUDPDA.step
      simp only [reindexNormUDPDA, Equiv.symm_apply_apply]
      cases N.kind q with
      | internal => rfl
      | push => rfl
      | pop => cases stk with | nil => rfl | cons g rest => cases rest <;> rfl
    have ih := reindexNormUDPDA_run_readCount N e k (N.step (q, stk)).1 (N.step (q, stk)).2
    refine ⟨?_, ?_⟩
    · rw [NormUDPDA.run, hstep]
      exact ih.1
    · rw [NormUDPDA.readCount, hstep]
      conv_rhs => rw [NormUDPDA.readCount]
      rw [← ih.2]
      simp only [reindexNormUDPDA, Equiv.symm_apply_apply]

private theorem reindexNormUDPDA_accepts_iff {Q Gamma : Type} [Fintype Q]
    (N : NormUDPDA Q Gamma) (e : Q ≃ Fin (Fintype.card Q)) (n : Nat) :
    (reindexNormUDPDA N e).Accepts n <-> N.Accepts n := by
  have hstart : (reindexNormUDPDA N e).start = e N.start := rfl
  have hbot : (reindexNormUDPDA N e).bot = N.bot := rfl
  constructor
  · rintro ⟨k, hk, hacc⟩
    have hrr := reindexNormUDPDA_run_readCount N e k N.start [N.bot]
    refine ⟨k, ?_, ?_⟩
    · rw [hstart, hbot] at hk; rw [← hrr.2]; exact hk
    · change (reindexNormUDPDA N e).accept ((reindexNormUDPDA N e).run (e N.start, [N.bot]) k).1 = true at hacc
      rw [hrr.1] at hacc
      simpa [reindexNormUDPDA] using hacc
  · rintro ⟨k, hk, hacc⟩
    have hrr := reindexNormUDPDA_run_readCount N e k N.start [N.bot]
    refine ⟨k, ?_, ?_⟩
    · rw [hstart, hbot, hrr.2]; exact hk
    · change (reindexNormUDPDA N e).accept ((reindexNormUDPDA N e).run (e N.start, [N.bot]) k).1 = true
      rw [hrr.1]
      simpa [reindexNormUDPDA] using hacc

/-- **Lemma 4 (Normal-Form UDPDA to Transcript SLPs, Section 4.2, Claims 2–4 & `[ChistikovM14-E2]`):**
Compiles any `NormUDPDA` `N` over `Q` into a pair of `OptVar`s `(pref, loop)` inside an SLP `G` over
`HistSym` of size `<= 6 * |Q| + 3 = O(|Q|)` whose infinite word `pref · loop^omega` encodes exact
acceptance of `N`. -/
theorem lemma4_norm_udpda_to_trans {Q Gamma : Type} [Fintype Q] [DecidableEq Q]
    (N : NormUDPDA Q Gamma) :
    Exists (fun G : SLP HistSym => Exists (fun pref : OptVar => Exists (fun loop : OptVar =>
      G.size <= 6 * Fintype.card Q + 3 /\ OptVar.Valid G pref /\ OptVar.Valid G loop /\
      forall n : Nat, N.Accepts n <->
        Exists (fun m : Nat => HasFAtCount (OptVar.eval G pref ++ repeatList (OptVar.eval G loop) m) n)))) := by
  let e := Fintype.equivFin Q
  let Nm := reindexNormUDPDA N e
  let init := dpInitState Nm
  let finDP := dpLoopAux Nm (2 * Fintype.card Q) init (dpPhi_le_two_mul init.status)
  let walk := botWalkAux Nm finDP.1 finDP.2 (Fintype.card Q + 1) finDP.1.slp [] Nm.start
    (SLP.Extends.refl _) (Nat.le_refl _) List.nodup_nil (fun h => by cases h) rfl
    (by simp)
  have hsz : walk.1.1.size <= 6 * Fintype.card Q + 3 := by
    have h1 : walk.1.1.size <= finDP.1.slp.size + 2 * Fintype.card Q := walk.2.1
    have h2 : finDP.1.slp.size + 2 * dpPhi finDP.1.status <= 4 * Fintype.card Q + 3 := finDP.1.bound
    omega
  refine ⟨walk.1.1, walk.1.2.1, walk.1.2.2, hsz, walk.2.2.1, walk.2.2.2.1, fun n => ?_⟩
  rcases walk.2.2.2.2 with ⟨P, L, hL, htr⟩
  rw [← reindexNormUDPDA_accepts_iff N e n]
  exact upTranscript_accepts_iff Nm _ _ P L hL htr n

/-- **Theorem 1(1) (UDPDA to Linear-Size Indicator Pair, Section 4.1–4.2):** Any deterministic
unary pushdown automaton `A` of size `m = |Q| * |Gamma|` can be converted into an equivalent binary
`IndicatorPair` of size `<= 384 * pdaSize A + 220 = O(m)`. -/
theorem theorem1_part1_udpda_to_ip {Q Gamma : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) :
    Exists (fun ip : IndicatorPair =>
      ip.size <= 384 * pdaSize A + 220 /\ forall n : Nat, ip.Accepts n <-> A.Accepts n) := by
  obtain ⟨Q', hF', hD', N, hQ', _, hNacc⟩ := claim1_normalize_udpda A hdet
  let _ := hF'; let _ := hD'
  obtain ⟨G, pref, loop, hGsz, hvp, hvl, hGacc⟩ := lemma4_norm_udpda_to_trans N
  obtain ⟨ip, hipsz, hipacc⟩ := lemma3_trans_to_char G pref loop hvp hvl
  refine ⟨ip, ?_, fun n => ?_⟩
  · omega
  · rw [hipacc n, ← hGacc n, hNacc n]

/-- **Theorem 1 (Full Translation Equivalence, Section 4):** Deterministic unary pushdown automata
and binary `IndicatorPair`s are linearly inter-translatable (`O(m)` in both directions). -/
theorem theorem1_translation {Q Gamma : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) :
    Exists (fun ip : IndicatorPair =>
      ip.size <= 384 * pdaSize A + 220 /\
      (forall n : Nat, ip.Accepts n <-> A.Accepts n) /\
      Exists (fun Q2 : Type => Exists (fun (_ : Fintype Q2) => Exists (fun (_ : DecidableEq Q2) =>
        Exists (fun A2 : UnaryPDA Q2 (Option Bool) =>
          IsUDPDA A2 /\ pdaSize A2 <= 20736 * pdaSize A + 11889 /\
          forall n : Nat, A2.Accepts n <-> A.Accepts n))))) := by
  obtain ⟨ip, hsz1, heq1⟩ := theorem1_part1_udpda_to_ip A hdet
  obtain ⟨Q2, hF2, hD2, A2, hdet2, hsz2, heq2⟩ := lemma2_ip_to_udpda ip
  exact ⟨ip, hsz1, heq1, Q2, hF2, hD2, A2, hdet2, by omega, fun n => (heq2 n).trans (heq1 n)⟩

/-! ## Section 2: Section 7 Unary Regularity, Linear CNF, and Exponential Separation -/

/-- State type of the exponential-size unary `RS59DFA` compiled from an `IndicatorPair`. -/
abbrev IPDFAState (ip : IndicatorPair) : Type :=
  Sum (Fin ip.pref.eval.length) (Fin ip.loop.eval.length)

/-- Explicit unary `RS59DFA` recognizing `L(ip)` over `Unit`. -/
def ipToDFA (ip : IndicatorPair) : RS59DFA (IPDFAState ip) Unit where
  start := Sum.inl ⟨0, ip.pref.length_pos⟩
  step q _ :=
    match q with
    | .inl i =>
      if h : i.1 + 1 < ip.pref.eval.length then .inl ⟨i.1 + 1, h⟩
      else .inr ⟨0, ip.loop.length_pos⟩
    | .inr j => .inr ⟨(j.1 + 1) % ip.loop.eval.length, Nat.mod_lt _ ip.loop.length_pos⟩
  accept
    | .inl i => ip.pref.eval[i.1]'i.2
    | .inr j => ip.loop.eval[j.1]'j.2

private theorem ipToDFA_evalFrom_inl (ip : IndicatorPair) :
    forall (n i : Nat) (h : i + n < ip.pref.eval.length),
      (ipToDFA ip).evalFrom (Sum.inl ⟨i, by omega⟩) (List.replicate n ()) =
        Sum.inl ⟨i + n, h⟩
  | 0, _, _ => rfl
  | n + 1, i, h => by
    have hi1 : i + 1 < ip.pref.eval.length := by omega
    have hstep : (ipToDFA ip).step (Sum.inl ⟨i, by omega⟩) () = Sum.inl ⟨i + 1, hi1⟩ := by
      simp [ipToDFA, hi1]
    rw [List.replicate_succ, RS59DFA.evalFrom_cons, hstep]
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using
      ipToDFA_evalFrom_inl ip n (i + 1) (by omega)

private theorem ipToDFA_eval_prefLen (ip : IndicatorPair) :
    (ipToDFA ip).eval (List.replicate ip.pref.eval.length ()) =
      Sum.inr ⟨0, ip.loop.length_pos⟩ := by
  have hp := ip.pref.length_pos
  have hlen : List.replicate ip.pref.eval.length () =
      List.replicate (ip.pref.eval.length - 1) () ++ [()] := by
    rw [← List.replicate_one, ← List.replicate_add, Nat.sub_add_cancel hp]
  change (ipToDFA ip).evalFrom (Sum.inl ⟨0, hp⟩) (List.replicate ip.pref.eval.length ()) = _
  rw [hlen, RS59DFA.evalFrom_append, ipToDFA_evalFrom_inl ip (ip.pref.eval.length - 1) 0 (by omega)]
  have hstep : (ipToDFA ip).step (Sum.inl ⟨0 + (ip.pref.eval.length - 1), by omega⟩) () =
      Sum.inr ⟨0, ip.loop.length_pos⟩ := by
    simp [ipToDFA]
    omega
  rw [RS59DFA.evalFrom_cons, hstep, RS59DFA.evalFrom_nil]

private theorem ipToDFA_evalFrom_inr (ip : IndicatorPair) :
    forall (m j : Nat) (hj : j < ip.loop.eval.length),
      (ipToDFA ip).evalFrom (Sum.inr ⟨j, hj⟩) (List.replicate m ()) =
        Sum.inr ⟨(j + m) % ip.loop.eval.length, Nat.mod_lt _ ip.loop.length_pos⟩
  | 0, j, hj => by simp only [List.replicate_zero, RS59DFA.evalFrom_nil, Nat.add_zero, Nat.mod_eq_of_lt hj]
  | m + 1, j, hj => by
    have hstep : (ipToDFA ip).step (Sum.inr ⟨j, hj⟩) () =
        Sum.inr ⟨(j + 1) % ip.loop.eval.length, Nat.mod_lt _ ip.loop.length_pos⟩ := rfl
    rw [List.replicate_succ, RS59DFA.evalFrom_cons, hstep,
      ipToDFA_evalFrom_inr ip m ((j + 1) % ip.loop.eval.length) (Nat.mod_lt _ ip.loop.length_pos)]
    congr 1; apply Fin.ext
    simp only [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m]

/-- Correctness and `<= 2^{ip.size + 1}` state bound for `ipToDFA`. -/
theorem ip_to_dfa_exp (ip : IndicatorPair) :
    Fintype.card (IPDFAState ip) <= 2 ^ (ip.size + 1) /\
    forall n : Nat, (ipToDFA ip).accepts (List.replicate n ()) <-> ip.Accepts n := by
  have hlen1 : ip.pref.eval.length <= 2 ^ ip.pref.root := by
    change (ip.pref.slp.evalVar ip.pref.root).length <= 2 ^ ip.pref.root
    rw [ip.pref.slp.evalVar_length_eq_varLen]
    exact ip.pref.slp.varLen_le_two_pow_idx ip.pref.root_lt
  have hlen2 : ip.loop.eval.length <= 2 ^ ip.loop.root := by
    change (ip.loop.slp.evalVar ip.loop.root).length <= 2 ^ ip.loop.root
    rw [ip.loop.slp.evalVar_length_eq_varLen]
    exact ip.loop.slp.varLen_le_two_pow_idx ip.loop.root_lt
  have hr1 : ip.pref.root <= ip.size := by
    have := ip.pref.root_lt; change ip.pref.root < ip.pref.size at this; unfold IndicatorPair.size; omega
  have hr2 : ip.loop.root <= ip.size := by
    have := ip.loop.root_lt; change ip.loop.root < ip.loop.size at this; unfold IndicatorPair.size; omega
  have hpow1 : 2 ^ ip.pref.root <= 2 ^ ip.size := Nat.pow_le_pow_right (by decide) hr1
  have hpow2 : 2 ^ ip.loop.root <= 2 ^ ip.size := Nat.pow_le_pow_right (by decide) hr2
  have hcard : Fintype.card (IPDFAState ip) <= 2 ^ (ip.size + 1) := by
    simp only [IPDFAState, Fintype.card_sum, Fintype.card_fin]
    rw [Nat.pow_succ]
    omega
  refine ⟨hcard, fun n => ?_⟩
  change (ipToDFA ip).accept ((ipToDFA ip).eval (List.replicate n ())) = true <-> ip.charAt n = true
  by_cases hn : n < ip.pref.eval.length
  · have hev : (ipToDFA ip).eval (List.replicate n ()) = Sum.inl ⟨0 + n, by omega⟩ :=
      ipToDFA_evalFrom_inl ip n 0 (by omega)
    rw [hev, IndicatorPair.charAt]
    simp only [hn, ↓reduceIte, ipToDFA, Nat.zero_add]
    rw [← getElem!_pos ip.pref.eval n hn]
  · have hsplit : n = ip.pref.eval.length + (n - ip.pref.eval.length) := by omega
    have hev : (ipToDFA ip).eval (List.replicate n ()) =
        Sum.inr ⟨(0 + (n - ip.pref.eval.length)) % ip.loop.eval.length,
          Nat.mod_lt _ ip.loop.length_pos⟩ := by
      conv_lhs =>
        rw [hsplit, List.replicate_add, RS59DFA.eval_append, ipToDFA_eval_prefLen,
          ipToDFA_evalFrom_inr ip (n - ip.pref.eval.length) 0 ip.loop.length_pos]
    rw [hev, IndicatorPair.charAt]
    simp only [hn, ↓reduceIte, ipToDFA, Nat.zero_add]
    rw [← getElem!_pos ip.loop.eval _ (Nat.mod_lt (n - ip.pref.eval.length) ip.loop.length_pos)]

/-- **Section 7 (Unary Regularity & Exponential DFA Bound):** Every deterministic unary PDA `A`
of size `m` accepts a regular language recognized by a unary `RS59DFA` with `<= 2^{384*m + 221}`
states (`2^{O(m)}`). -/
theorem udpda_to_dfa_exp {Q Gamma : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) :
    Exists (fun Q' : Type => Exists (fun (_ : Fintype Q') =>
      Exists (fun D : RS59DFA Q' Unit =>
        Fintype.card Q' <= 2 ^ (384 * pdaSize A + 221) /\
        forall n : Nat, D.accepts (List.replicate n ()) <-> A.Accepts n))) := by
  obtain ⟨ip, hipsz, hacc⟩ := theorem1_part1_udpda_to_ip A hdet
  obtain ⟨hcard, hdfa⟩ := ip_to_dfa_exp ip
  have hpow : 2 ^ (ip.size + 1) <= 2 ^ (384 * pdaSize A + 221) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨IPDFAState ip, inferInstance, ipToDFA ip, Nat.le_trans hcard hpow,
    fun n => (hdfa n).trans (hacc n)⟩

/-- Nonterminal index type for the `O(ip.size)` pre-CNF CFG compiled from an `IndicatorPair`. -/
inductive IPCFGNode (ip : IndicatorPair) where
  | prefFull (i : Fin ip.pref.size)
  | prefPos (i : Fin ip.pref.size)
  | loopFull (j : Fin ip.loop.size)
  | loopPos (j : Fin ip.loop.size)
  | loopStar
  | loopStarPos
  | start
  deriving DecidableEq

instance instFintypeIPCFGNode (ip : IndicatorPair) : Fintype (IPCFGNode ip) where
  elems :=
    (Finset.univ.image IPCFGNode.prefFull) ∪
    (Finset.univ.image IPCFGNode.prefPos) ∪
    (Finset.univ.image IPCFGNode.loopFull) ∪
    (Finset.univ.image IPCFGNode.loopPos) ∪
    {IPCFGNode.loopStar, IPCFGNode.loopStarPos, IPCFGNode.start}
  complete x := by
    cases x <;> simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and, IPCFGNode.prefFull.injEq,
      IPCFGNode.prefPos.injEq, IPCFGNode.loopFull.injEq, IPCFGNode.loopPos.injEq,
      exists_eq, or_true, true_or]

private theorem card_ipcfgNode (ip : IndicatorPair) :
    Fintype.card (IPCFGNode ip) <= 2 * ip.size + 3 := by
  have hinj1 : Function.Injective (IPCFGNode.prefFull (ip := ip)) := fun a b h => by injection h
  have hinj2 : Function.Injective (IPCFGNode.prefPos (ip := ip)) := fun a b h => by injection h
  have hinj3 : Function.Injective (IPCFGNode.loopFull (ip := ip)) := fun a b h => by injection h
  have hinj4 : Function.Injective (IPCFGNode.loopPos (ip := ip)) := fun a b h => by injection h
  let s1 := Finset.univ.image (IPCFGNode.prefFull (ip := ip))
  let s2 := Finset.univ.image (IPCFGNode.prefPos (ip := ip))
  let s3 := Finset.univ.image (IPCFGNode.loopFull (ip := ip))
  let s4 := Finset.univ.image (IPCFGNode.loopPos (ip := ip))
  let s5 : Finset (IPCFGNode ip) :=
    {IPCFGNode.loopStar, IPCFGNode.loopStarPos, IPCFGNode.start}
  have hc1 : s1.card = ip.pref.size := by
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_fin]
  have hc2 : s2.card = ip.pref.size := by
    rw [Finset.card_image_of_injective _ hinj2, Finset.card_fin]
  have hc3 : s3.card = ip.loop.size := by
    rw [Finset.card_image_of_injective _ hinj3, Finset.card_fin]
  have hc4 : s4.card = ip.loop.size := by
    rw [Finset.card_image_of_injective _ hinj4, Finset.card_fin]
  have h5 : s5.card <= 3 :=
    le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_singleton])))
  have hcard : Fintype.card (IPCFGNode ip) = (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5).card := rfl
  have h12 : (s1 ∪ s2).card <= s1.card + s2.card := Finset.card_union_le s1 s2
  have h123 : (s1 ∪ s2 ∪ s3).card <= (s1 ∪ s2).card + s3.card := Finset.card_union_le _ s3
  have h1234 : (s1 ∪ s2 ∪ s3 ∪ s4).card <= (s1 ∪ s2 ∪ s3).card + s4.card :=
    Finset.card_union_le _ s4
  have h12345 : (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5).card <= (s1 ∪ s2 ∪ s3 ∪ s4).card + s5.card :=
    Finset.card_union_le _ s5
  have hsz : ip.size = ip.pref.size + ip.loop.size := rfl
  omega

private def slpFirstBit (slp : SLP Bool) (i : Nat) : Bool :=
  (slp.evalVar i)[0]!

private def slpFullRules {α : Type} (slp : SLP Bool) (mkFull : Fin slp.size -> α) :
    List (α × List (CS63DyckAndCFGCore.Symbol Unit α)) :=
  (List.finRange slp.size).flatMap fun i =>
    match slp.rules[i.1]? with
    | some (SLPRule.term _) => [(mkFull i, [Sum.inl ()])]
    | some (SLPRule.concat l r) =>
      if hlt : l < slp.size /\ r < slp.size then
        [(mkFull i, [Sum.inr (mkFull ⟨l, hlt.1⟩), Sum.inr (mkFull ⟨r, hlt.2⟩)])]
      else []
    | none => []

private def slpPosRules {α : Type} (slp : SLP Bool) (mkFull mkPos : Fin slp.size -> α) :
    List (α × List (CS63DyckAndCFGCore.Symbol Unit α)) :=
  (List.finRange slp.size).flatMap fun i =>
    match slp.rules[i.1]? with
    | some (SLPRule.term _) => []
    | some (SLPRule.concat l r) =>
      if hlt : l < slp.size /\ r < slp.size then
        [(mkPos i, [Sum.inr (mkPos ⟨l, hlt.1⟩)]),
         (mkPos i, [Sum.inr (mkFull ⟨l, hlt.1⟩), Sum.inr (mkPos ⟨r, hlt.2⟩)])] ++
        (if slpFirstBit slp r then [(mkPos i, [Sum.inr (mkFull ⟨l, hlt.1⟩)])] else [])
      else []
    | none => []

/-- `ε`-free pre-CNF `CS63CFG` for the non-empty words `a^n ∈ L(ip)` (`1 <= n`). -/
def ipToPreCNF (ip : IndicatorPair) : CS63CFG Unit (IPCFGNode ip) where
  start := IPCFGNode.start
  rules :=
    slpFullRules ip.pref.slp IPCFGNode.prefFull ++
    slpPosRules ip.pref.slp IPCFGNode.prefFull IPCFGNode.prefPos ++
    slpFullRules ip.loop.slp IPCFGNode.loopFull ++
    slpPosRules ip.loop.slp IPCFGNode.loopFull IPCFGNode.loopPos ++
    [ (IPCFGNode.loopStar, [Sum.inr (IPCFGNode.loopFull ⟨ip.loop.root, ip.loop.root_lt⟩)]),
      (IPCFGNode.loopStar,
        [Sum.inr (IPCFGNode.loopFull ⟨ip.loop.root, ip.loop.root_lt⟩), Sum.inr IPCFGNode.loopStar]),
      (IPCFGNode.loopStarPos,
        [Sum.inr IPCFGNode.loopStar, Sum.inr (IPCFGNode.loopPos ⟨ip.loop.root, ip.loop.root_lt⟩)]),
      (IPCFGNode.start, [Sum.inr (IPCFGNode.prefPos ⟨ip.pref.root, ip.pref.root_lt⟩)]),
      (IPCFGNode.start,
        [Sum.inr (IPCFGNode.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩),
         Sum.inr (IPCFGNode.loopPos ⟨ip.loop.root, ip.loop.root_lt⟩)]),
      (IPCFGNode.start,
        [Sum.inr (IPCFGNode.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩),
         Sum.inr IPCFGNode.loopStarPos]) ] ++
    (if slpFirstBit ip.loop.slp ip.loop.root then
      [ (IPCFGNode.start, [Sum.inr (IPCFGNode.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩)]),
        (IPCFGNode.start,
          [Sum.inr (IPCFGNode.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩),
           Sum.inr IPCFGNode.loopStar]) ]
     else [])

/-- Start-separated Chomsky normal form grammar for `L(ip)` (`2 * ip.size + 4` nonterminals). -/
noncomputable def ipToCNF (ip : IndicatorPair) : CNFGrammar Unit (Option (IPCFGNode ip)) :=
  elimUnitToCNF (ipToPreCNF ip) (ip.charAt 0)

private theorem slpFullRules_mem_iff {α : Type} (slp : SLP Bool) (mkFull : Fin slp.size -> α)
    (hinj : Function.Injective mkFull) (i : Fin slp.size)
    (rhs : List (CS63DyckAndCFGCore.Symbol Unit α)) :
    (mkFull i, rhs) ∈ slpFullRules slp mkFull <->
      match slp.rules[i.1]? with
      | some (SLPRule.term _) => rhs = [Sum.inl ()]
      | some (SLPRule.concat l r) =>
        Exists (fun h : l < slp.size /\ r < slp.size =>
          rhs = [Sum.inr (mkFull ⟨l, h.1⟩), Sum.inr (mkFull ⟨r, h.2⟩)])
      | none => False := by
  simp only [slpFullRules, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases hr : slp.rules[j.1]? with
    | none => simp [hr] at hj
    | some rule =>
      cases rule with
      | term _ =>
        simp only [hr, List.mem_singleton, Prod.mk.injEq] at hj
        have : j = i := (hinj hj.1).symm
        subst this; simp [hr, hj.2]
      | concat l r =>
        simp only [hr] at hj
        by_cases hlt : l < slp.size /\ r < slp.size
        · simp only [hlt, and_self, ↓reduceDIte, List.mem_singleton, Prod.mk.injEq] at hj
          have : j = i := (hinj hj.1).symm
          subst this; simp [hr]; exact ⟨hlt, hj.2⟩
        · simp [hlt] at hj
  · intro h
    refine ⟨i, ?_⟩
    cases hr : slp.rules[i.1]? with
    | none => simp [hr] at h
    | some rule =>
      cases rule with
      | term _ => simp [hr] at h ⊢; exact h
      | concat l r =>
        simp only [hr] at h
        rcases h with ⟨hlt, rfl⟩
        simp [hlt]

private theorem slpFullRules_noeps {α : Type} (slp : SLP Bool) (mkFull : Fin slp.size -> α)
    {r : α × List (CS63DyckAndCFGCore.Symbol Unit α)}
    (hmem : r ∈ slpFullRules slp mkFull) :
    (Exists (fun a : Unit => r.2 = [Sum.inl a])) \/
    (Exists (fun B : α => Exists (fun C : α => r.2 = [Sum.inr B, Sum.inr C]))) := by
  simp only [slpFullRules, List.mem_flatMap, List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨i, hi⟩
  cases hr : slp.rules[i.1]? with
  | none => simp [hr] at hi
  | some rl =>
    cases rl with
    | term _ => simp [hr] at hi; left; exact ⟨(), congrArg Prod.snd hi⟩
    | concat l r' =>
      by_cases hlt : l < slp.size /\ r' < slp.size
      · simp only [hr, hlt, and_self, ↓reduceDIte, List.mem_singleton] at hi
        right; refine ⟨_, _, congrArg Prod.snd hi⟩
      · simp [hr, hlt] at hi

private theorem slpPosRules_noeps {α : Type} (slp : SLP Bool) (mkFull mkPos : Fin slp.size -> α)
    {r : α × List (CS63DyckAndCFGCore.Symbol Unit α)}
    (hmem : r ∈ slpPosRules slp mkFull mkPos) :
    (Exists (fun B : α => r.2 = [Sum.inr B])) \/
    (Exists (fun B : α => Exists (fun C : α => r.2 = [Sum.inr B, Sum.inr C]))) := by
  simp only [slpPosRules, List.mem_flatMap, List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨i, hi⟩
  cases hr : slp.rules[i.1]? with
  | none => simp [hr] at hi
  | some rl =>
    cases rl with
    | term _ => simp [hr] at hi
    | concat l r' =>
      by_cases hlt : l < slp.size /\ r' < slp.size
      · simp only [hr, hlt, and_self, ↓reduceDIte, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hi
        rcases hi with (h1 | h2) | h3
        · left; exact ⟨_, congrArg Prod.snd h1⟩
        · right; refine ⟨_, _, congrArg Prod.snd h2⟩
        · by_cases hf : slpFirstBit slp r' <;> simp [hf] at h3
          left; exact ⟨_, congrArg Prod.snd h3⟩
      · simp [hr, hlt] at hi

private theorem ipToPreCNF_noeps (ip : IndicatorPair) :
    forall r, r ∈ (ipToPreCNF ip).rules ->
      (Exists (fun a : Unit => r.2 = [Sum.inl a])) \/
      (Exists (fun B : IPCFGNode ip => r.2 = [Sum.inr B])) \/
      (Exists (fun B : IPCFGNode ip => Exists (fun C : IPCFGNode ip =>
        r.2 = [Sum.inr B, Sum.inr C]))) := by
  intro r hr
  simp only [ipToPreCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((((hpf | hpp) | hlf) | hlp) | hfix) | hcond)
  · rcases slpFullRules_noeps _ _ hpf with ha | hbc
    · left; exact ha
    · right; right; exact hbc
  · rcases slpPosRules_noeps _ _ _ hpp with hb | hbc
    · right; left; exact hb
    · right; right; exact hbc
  · rcases slpFullRules_noeps _ _ hlf with ha | hbc
    · left; exact ha
    · right; right; exact hbc
  · rcases slpPosRules_noeps _ _ _ hlp with hb | hbc
    · right; left; exact hb
    · right; right; exact hbc
  · rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl
    · right; left; exact ⟨_, rfl⟩
    · right; right; exact ⟨_, _, rfl⟩
    · right; right; exact ⟨_, _, rfl⟩
    · right; left; exact ⟨_, rfl⟩
    · right; right; exact ⟨_, _, rfl⟩
    · right; right; exact ⟨_, _, rfl⟩
  · by_cases hf : slpFirstBit ip.loop.slp ip.loop.root
    · simp only [hf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcond
      rcases hcond with rfl | rfl
      · right; left; exact ⟨_, rfl⟩
      · right; right; exact ⟨_, _, rfl⟩
    · simp [hf] at hcond

private theorem slp_rule_some_of_lt {α : Type} (slp : SLP α) {i : Nat} (hi : i < slp.size) :
    Exists (fun rl => slp.rules[i]? = some rl) := by
  cases h : slp.rules[i]? with
  | some rl => exact ⟨rl, rfl⟩
  | none =>
    exfalso
    have hle : slp.rules.length <= i := List.getElem?_eq_none_iff.mp h
    exact Nat.not_le_of_gt hi hle

private theorem slp_rules_children_lt {α : Type} (slp : SLP α) {i l r : Nat}
    (hi : i < slp.size) (hr : slp.rules[i]? = some (SLPRule.concat l r)) :
    l < slp.size /\ r < slp.size := by
  have hwf := slp.wf hr
  dsimp only [SLPRule.ValidBelow] at hwf
  exact ⟨Nat.lt_trans hwf.1 hi, Nat.lt_trans hwf.2 hi⟩

private theorem slpPosRules_mem_iff {α : Type} (slp : SLP Bool)
    (mkFull mkPos : Fin slp.size -> α) (_hdisj : forall a b, Ne (mkFull a) (mkPos b))
    (hinjPos : Function.Injective mkPos) (i : Fin slp.size)
    (rhs : List (CS63DyckAndCFGCore.Symbol Unit α)) :
    (mkPos i, rhs) ∈ slpPosRules slp mkFull mkPos <->
      match slp.rules[i.1]? with
      | some (SLPRule.term _) => False
      | some (SLPRule.concat l r) =>
        Exists (fun h : l < slp.size /\ r < slp.size =>
          rhs = [Sum.inr (mkPos ⟨l, h.1⟩)] \/
          rhs = [Sum.inr (mkFull ⟨l, h.1⟩), Sum.inr (mkPos ⟨r, h.2⟩)] \/
          (slpFirstBit slp r = true /\ rhs = [Sum.inr (mkFull ⟨l, h.1⟩)]))
      | none => False := by
  simp only [slpPosRules, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases hr : slp.rules[j.1]? with
    | none => simp [hr] at hj
    | some rule =>
      cases rule with
      | term _ => simp [hr] at hj
      | concat l r =>
        simp only [hr] at hj
        by_cases hlt : l < slp.size /\ r < slp.size
        · simp only [hlt, and_self, ↓reduceDIte, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hj
          rcases hj with (h1 | h2) | h3
          · have : j = i := (hinjPos (Prod.mk.inj h1).1).symm; subst this
            simp [hr]; exact ⟨hlt, Or.inl (Prod.mk.inj h1).2⟩
          · have : j = i := (hinjPos (Prod.mk.inj h2).1).symm; subst this
            simp [hr]; exact ⟨hlt, Or.inr (Or.inl (Prod.mk.inj h2).2)⟩
          · by_cases hf : slpFirstBit slp r <;> simp [hf] at h3
            have : j = i := (hinjPos h3.1).symm; subst this
            simp [hr]; exact ⟨hlt, Or.inr (Or.inr ⟨hf, h3.2⟩)⟩
        · simp [hlt] at hj
  · intro h
    refine ⟨i, ?_⟩
    cases hr : slp.rules[i.1]? with
    | none => simp [hr] at h
    | some rule =>
      cases rule with
      | term _ => simp [hr] at h
      | concat l r =>
        simp only [hr] at h
        rcases h with ⟨hlt, hrhs⟩
        simp only [hlt, and_self, ↓reduceDIte, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        rcases hrhs with rfl | rfl | ⟨hf, rfl⟩
        · left; left; rfl
        · left; right; rfl
        · right; simp [hf]

private theorem gen_nonterm_single {T N : Type} {G : CS63CFG T N} {A : N} {w : List T}
    (h : Gen G [Sum.inr A] w) : Generates G A w := by
  cases h with
  | cons_nonterm ha hb hc => cases hc; rw [List.append_nil]; exact Generates.rule ha hb

private theorem gen_nonterm_pair_iff {T N : Type} {G : CS63CFG T N} {A B : N} {w : List T} :
    Gen G [Sum.inr A, Sum.inr B] w <->
      Exists (fun w1 : List T => Exists (fun w2 : List T =>
        w = w1 ++ w2 /\ Generates G A w1 /\ Generates G B w2)) := by
  rw [show ([Sum.inr A, Sum.inr B] : List (CS63DyckAndCFGCore.Symbol T N)) =
      [Sum.inr A] ++ [Sum.inr B] from rfl, gen_append_iff]
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    exact ⟨w1, w2, rfl, gen_nonterm_single h1, gen_nonterm_single h2⟩
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    exact ⟨w1, w2, rfl, h1, h2⟩

private theorem slpFull_gen_iff (ip : IndicatorPair) (slp : SLP Bool)
    (mkFull : Fin slp.size -> IPCFGNode ip)
    (hinj : Function.Injective mkFull)
    (hmemRule : forall i : Fin slp.size, forall rhs,
      (mkFull i, rhs) ∈ (ipToPreCNF ip).rules <-> (mkFull i, rhs) ∈ slpFullRules slp mkFull) :
    forall (i : Nat) (hi : i < slp.size) (w : List Unit),
      Generates (ipToPreCNF ip) (mkFull ⟨i, hi⟩) w <->
        w = List.replicate (slp.evalVar i).length () := by
  intro i hi w
  induction i using Nat.strong_induction_on generalizing w with
  | h i ih =>
    rw [generates_iff_exists_rule]
    have hrule := slp_rule_some_of_lt slp hi
    rcases hrule with ⟨rl, hrl⟩
    constructor
    · rintro ⟨rhs, hmem, hgen⟩
      rw [hmemRule ⟨i, hi⟩ rhs, slpFullRules_mem_iff slp mkFull hinj ⟨i, hi⟩ rhs, hrl] at hmem
      cases rl with
      | term b =>
        subst hmem
        cases hgen with | cons_term hnil => cases hnil; rw [slp.evalVar_term hrl]; rfl
      | concat l r =>
        rcases hmem with ⟨hlt, rfl⟩
        rw [gen_nonterm_pair_iff] at hgen
        rcases hgen with ⟨w1, w2, rfl, hgl, hgr⟩
        have hwf := slp.wf hrl
        rw [(ih l hwf.1 hlt.1 w1).mp hgl, (ih r hwf.2 hlt.2 w2).mp hgr,
          ← List.replicate_add, slp.evalVar_concat hrl, List.length_append]
    · rintro rfl
      cases rl with
      | term b =>
        rw [slp.evalVar_term hrl, List.length_singleton, List.replicate_one]
        refine ⟨[Sum.inl ()], ?_, Gen.cons_term Gen.nil⟩
        rw [hmemRule ⟨i, hi⟩ _, slpFullRules_mem_iff slp mkFull hinj ⟨i, hi⟩ _, hrl]
      | concat l r =>
        have hwf := slp.wf hrl
        have hlt := slp_rules_children_lt slp hi hrl
        have h1 := (ih l hwf.1 hlt.1 _).mpr rfl
        have h2 := (ih r hwf.2 hlt.2 _).mpr rfl
        refine ⟨[Sum.inr (mkFull ⟨l, hlt.1⟩), Sum.inr (mkFull ⟨r, hlt.2⟩)], ?_, ?_⟩
        · rw [hmemRule ⟨i, hi⟩ _, slpFullRules_mem_iff slp mkFull hinj ⟨i, hi⟩ _, hrl]
          exact ⟨hlt, rfl⟩
        · rw [slp.evalVar_concat hrl, List.length_append, List.replicate_add]
          exact gen_append h1 (by simpa [Generates] using h2)

private theorem slpPos_gen_iff (ip : IndicatorPair) (slp : SLP Bool)
    (mkFull mkPos : Fin slp.size -> IPCFGNode ip)
    (hdisj : forall a b, Ne (mkFull a) (mkPos b))
    (hinjPos : Function.Injective mkPos)
    (hfull : forall (i : Nat) (hi : i < slp.size) (w : List Unit),
      Generates (ipToPreCNF ip) (mkFull ⟨i, hi⟩) w <->
        w = List.replicate (slp.evalVar i).length ())
    (hmemPos : forall i : Fin slp.size, forall rhs,
      (mkPos i, rhs) ∈ (ipToPreCNF ip).rules <-> (mkPos i, rhs) ∈ slpPosRules slp mkFull mkPos) :
    forall (i : Nat) (hi : i < slp.size) (w : List Unit),
      Generates (ipToPreCNF ip) (mkPos ⟨i, hi⟩) w <->
        Exists (fun k : Nat => 1 <= k /\ k < (slp.evalVar i).length /\
          (slp.evalVar i)[k]! = true /\ w = List.replicate k ()) := by
  intro i hi w
  induction i using Nat.strong_induction_on generalizing w with
  | h i ih =>
    rw [generates_iff_exists_rule]
    have hrule := slp_rule_some_of_lt slp hi
    rcases hrule with ⟨rl, hrl⟩
    constructor
    · rintro ⟨rhs, hmem, hgen⟩
      rw [hmemPos ⟨i, hi⟩ rhs, slpPosRules_mem_iff slp mkFull mkPos hdisj hinjPos ⟨i, hi⟩ rhs, hrl] at hmem
      cases rl with
      | term _ => exact False.elim hmem
      | concat l r =>
        rcases hmem with ⟨hlt, rfl | rfl | ⟨hf, rfl⟩⟩
        · have hwf := slp.wf hrl
          have hgl := gen_nonterm_single hgen
          obtain ⟨k, hk1, hk2, hbit, rfl⟩ := (ih l hwf.1 hlt.1 w).mp hgl
          refine ⟨k, hk1, ?_, ?_, rfl⟩
          · rw [slp.evalVar_concat hrl, List.length_append]; omega
          · rw [slp.evalVar_concat hrl,
              getElem!_pos (slp.evalVar l ++ slp.evalVar r) k (by rw [List.length_append]; omega),
              List.getElem_append_left hk2, ← getElem!_pos (slp.evalVar l) k hk2]; exact hbit
        · have hwf := slp.wf hrl
          rw [gen_nonterm_pair_iff] at hgen
          rcases hgen with ⟨w1, w2, rfl, hgl, hgr⟩
          rw [(hfull l hlt.1 w1).mp hgl]
          obtain ⟨k, hk1, hk2, hbit, rfl⟩ := (ih r hwf.2 hlt.2 w2).mp hgr
          refine ⟨(slp.evalVar l).length + k, by omega, ?_, ?_, by rw [List.replicate_add]⟩
          · rw [slp.evalVar_concat hrl, List.length_append]; omega
          · rw [slp.evalVar_concat hrl,
              getElem!_pos (slp.evalVar l ++ slp.evalVar r) ((slp.evalVar l).length + k)
                (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
            simp only [Nat.add_sub_cancel_left]
            rw [← getElem!_pos (slp.evalVar r) k hk2]
            exact hbit
        · have hgl := gen_nonterm_single hgen
          rw [(hfull l hlt.1 w).mp hgl]
          have hpos_l : 1 <= (slp.evalVar l).length :=
            (slp.evalVar_length_eq_varLen l).symm ▸ slp.varLen_pos hlt.1
          have hpos_r : 1 <= (slp.evalVar r).length :=
            (slp.evalVar_length_eq_varLen r).symm ▸ slp.varLen_pos hlt.2
          refine ⟨(slp.evalVar l).length, hpos_l, ?_, ?_, rfl⟩
          · rw [slp.evalVar_concat hrl, List.length_append]; omega
          · rw [slp.evalVar_concat hrl,
              getElem!_pos (slp.evalVar l ++ slp.evalVar r) (slp.evalVar l).length
                (by rw [List.length_append]; omega),
              List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self]
            rw [← getElem!_pos (slp.evalVar r) 0 hpos_r]
            exact hf
    · rintro ⟨k, hk1, hk2, hbit, rfl⟩
      cases rl with
      | term b =>
        rw [slp.evalVar_term hrl, List.length_singleton] at hk2; omega
      | concat l r =>
        have hwf := slp.wf hrl
        have hlt := slp_rules_children_lt slp hi hrl
        rw [slp.evalVar_concat hrl, List.length_append] at hk2
        by_cases hkl : k < (slp.evalVar l).length
        · have hbitL : (slp.evalVar l)[k]! = true := by
            rw [slp.evalVar_concat hrl,
              getElem!_pos (slp.evalVar l ++ slp.evalVar r) k (by rw [List.length_append]; omega),
              List.getElem_append_left hkl] at hbit
            rwa [getElem!_pos (slp.evalVar l) k hkl]
          have hg := (ih l hwf.1 hlt.1 (List.replicate k ())).mpr ⟨k, hk1, hkl, hbitL, rfl⟩
          refine ⟨[Sum.inr (mkPos ⟨l, hlt.1⟩)], ?_, by simpa [Generates] using hg⟩
          rw [hmemPos ⟨i, hi⟩ _, slpPosRules_mem_iff slp mkFull mkPos hdisj hinjPos ⟨i, hi⟩ _, hrl]
          exact ⟨hlt, Or.inl rfl⟩
        · have hge : (slp.evalVar l).length <= k := Nat.le_of_not_lt hkl
          have hbitR : (slp.evalVar r)[k - (slp.evalVar l).length]! = true := by
            rw [slp.evalVar_concat hrl,
              getElem!_pos (slp.evalVar l ++ slp.evalVar r) k (by rw [List.length_append]; omega),
              List.getElem_append_right hge] at hbit
            rwa [getElem!_pos (slp.evalVar r) (k - (slp.evalVar l).length) (by omega)]
          by_cases hzero : k = (slp.evalVar l).length
          · subst hzero
            have hf : slpFirstBit slp r = true := by simpa [slpFirstBit] using hbitR
            have hg := (hfull l hlt.1 (List.replicate (slp.evalVar l).length ())).mpr rfl
            refine ⟨[Sum.inr (mkFull ⟨l, hlt.1⟩)], ?_, by simpa [Generates] using hg⟩
            rw [hmemPos ⟨i, hi⟩ _, slpPosRules_mem_iff slp mkFull mkPos hdisj hinjPos ⟨i, hi⟩ _, hrl]
            exact ⟨hlt, Or.inr (Or.inr ⟨hf, rfl⟩)⟩
          · have hkR1 : 1 <= k - (slp.evalVar l).length := by omega
            have hg1 := (hfull l hlt.1 (List.replicate (slp.evalVar l).length ())).mpr rfl
            have hg2 := (ih r hwf.2 hlt.2 _).mpr ⟨k - (slp.evalVar l).length, hkR1, by omega, hbitR, rfl⟩
            refine ⟨[Sum.inr (mkFull ⟨l, hlt.1⟩), Sum.inr (mkPos ⟨r, hlt.2⟩)], ?_, ?_⟩
            · rw [hmemPos ⟨i, hi⟩ _, slpPosRules_mem_iff slp mkFull mkPos hdisj hinjPos ⟨i, hi⟩ _, hrl]
              exact ⟨hlt, Or.inr (Or.inl rfl)⟩
            · rw [show List.replicate k () = List.replicate (slp.evalVar l).length () ++
                  List.replicate (k - (slp.evalVar l).length) () from by
                rw [← List.replicate_add]; congr 1; omega]
              exact gen_append hg1 (by simpa [Generates] using hg2)

private theorem slpFullRules_fst_mem {α : Type} (slp : SLP Bool) (mkFull : Fin slp.size -> α)
    {a : α} {rhs : List (CS63DyckAndCFGCore.Symbol Unit α)}
    (h : (a, rhs) ∈ slpFullRules slp mkFull) :
    Exists (fun j : Fin slp.size => a = mkFull j) := by
  simp only [slpFullRules, List.mem_flatMap, List.mem_finRange, true_and] at h
  rcases h with ⟨j, hj⟩
  cases hr : slp.rules[j.1]? with
  | none => simp [hr] at hj
  | some rl =>
    cases rl with
    | term _ => simp [hr] at hj; exact ⟨j, hj.1⟩
    | concat l r =>
      by_cases hlt : l < slp.size /\ r < slp.size <;> simp [hr, hlt] at hj
      exact ⟨j, hj.1⟩

private theorem slpPosRules_fst_mem {α : Type} (slp : SLP Bool) (mkFull mkPos : Fin slp.size -> α)
    {a : α} {rhs : List (CS63DyckAndCFGCore.Symbol Unit α)}
    (h : (a, rhs) ∈ slpPosRules slp mkFull mkPos) :
    Exists (fun j : Fin slp.size => a = mkPos j) := by
  simp only [slpPosRules, List.mem_flatMap, List.mem_finRange, true_and] at h
  rcases h with ⟨j, hj⟩
  cases hr : slp.rules[j.1]? with
  | none => simp [hr] at hj
  | some rl =>
    cases rl with
    | term _ => simp [hr] at hj
    | concat l r =>
      by_cases hlt : l < slp.size /\ r < slp.size
      · simp only [hr, hlt, and_self, ↓reduceDIte, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hj
        rcases hj with (h1 | h2) | h3
        · exact ⟨j, (Prod.mk.inj h1).1⟩
        · exact ⟨j, (Prod.mk.inj h2).1⟩
        · by_cases hf : slpFirstBit slp r <;> simp [hf] at h3
          exact ⟨j, h3.1⟩
      · simp [hr, hlt] at hj

private theorem ipToPreCNF_mem_prefFull (ip : IndicatorPair) (i : Fin ip.pref.size)
    (rhs : List (CS63DyckAndCFGCore.Symbol Unit (IPCFGNode ip))) :
    (IPCFGNode.prefFull i, rhs) ∈ (ipToPreCNF ip).rules <->
      (IPCFGNode.prefFull i, rhs) ∈ slpFullRules ip.pref.slp IPCFGNode.prefFull := by
  simp only [ipToPreCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact h
    · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h; cases h'
    · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h; cases h'
    · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h; cases h'
    · rcases h with h | h | h | h | h | h <;> cases h
    · by_cases hf : slpFirstBit ip.loop.slp ip.loop.root <;> simp [hf] at h
  · intro h; left; left; left; left; left; exact h

private theorem ipToPreCNF_mem_prefPos (ip : IndicatorPair) (i : Fin ip.pref.size)
    (rhs : List (CS63DyckAndCFGCore.Symbol Unit (IPCFGNode ip))) :
    (IPCFGNode.prefPos i, rhs) ∈ (ipToPreCNF ip).rules <->
      (IPCFGNode.prefPos i, rhs) ∈ slpPosRules ip.pref.slp IPCFGNode.prefFull IPCFGNode.prefPos := by
  simp only [ipToPreCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h; cases h'
    · exact h
    · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h; cases h'
    · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h; cases h'
    · rcases h with h | h | h | h | h | h <;> cases h
    · by_cases hf : slpFirstBit ip.loop.slp ip.loop.root <;> simp [hf] at h
  · intro h; left; left; left; left; right; exact h

private theorem ipToPreCNF_mem_loopFull (ip : IndicatorPair) (j : Fin ip.loop.size)
    (rhs : List (CS63DyckAndCFGCore.Symbol Unit (IPCFGNode ip))) :
    (IPCFGNode.loopFull j, rhs) ∈ (ipToPreCNF ip).rules <->
      (IPCFGNode.loopFull j, rhs) ∈ slpFullRules ip.loop.slp IPCFGNode.loopFull := by
  simp only [ipToPreCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h; cases h'
    · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h; cases h'
    · exact h
    · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h; cases h'
    · rcases h with h | h | h | h | h | h <;> cases h
    · by_cases hf : slpFirstBit ip.loop.slp ip.loop.root <;> simp [hf] at h
  · intro h; left; left; left; right; exact h

private theorem ipToPreCNF_mem_loopPos (ip : IndicatorPair) (j : Fin ip.loop.size)
    (rhs : List (CS63DyckAndCFGCore.Symbol Unit (IPCFGNode ip))) :
    (IPCFGNode.loopPos j, rhs) ∈ (ipToPreCNF ip).rules <->
      (IPCFGNode.loopPos j, rhs) ∈ slpPosRules ip.loop.slp IPCFGNode.loopFull IPCFGNode.loopPos := by
  simp only [ipToPreCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h; cases h'
    · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h; cases h'
    · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h; cases h'
    · exact h
    · rcases h with h | h | h | h | h | h <;> cases h
    · by_cases hf : slpFirstBit ip.loop.slp ip.loop.root <;> simp [hf] at h
  · intro h; left; left; right; exact h

private theorem ipToPreCNF_loopStar_iff (ip : IndicatorPair) (w : List Unit) :
    Generates (ipToPreCNF ip) .loopStar w <->
      Exists (fun m : Nat => 1 <= m /\ w = List.replicate (m * ip.loop.eval.length) ()) := by
  have hfull : forall w' : List Unit,
      Generates (ipToPreCNF ip) (IPCFGNode.loopFull ⟨ip.loop.root, ip.loop.root_lt⟩) w' <->
        w' = List.replicate ip.loop.eval.length () := by
    have h0 := slpFull_gen_iff ip ip.loop.slp (fun j => IPCFGNode.loopFull ⟨j.1, j.2⟩)
      (fun a b h => Fin.ext (by injection h with h1; exact Fin.mk.inj h1))
      (fun j rhs => ipToPreCNF_mem_loopFull ip ⟨j.1, j.2⟩ rhs)
      ip.loop.root ip.loop.root_lt
    simpa only [RootedSLP.eval] using h0
  constructor
  · intro h
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | h len ih =>
      rw [generates_iff_exists_rule] at h
      rcases h with ⟨rhs, hmem, hgen⟩
      simp only [ipToPreCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hfix : (IPCFGNode.loopStar, rhs) ∈
          ([ (IPCFGNode.loopStar, [Sum.inr (IPCFGNode.loopFull ⟨ip.loop.root, ip.loop.root_lt⟩)]),
             (IPCFGNode.loopStar,
               [Sum.inr (IPCFGNode.loopFull ⟨ip.loop.root, ip.loop.root_lt⟩),
                Sum.inr IPCFGNode.loopStar]) ] :
            List (IPCFGNode ip × List (CS63DyckAndCFGCore.Symbol Unit (IPCFGNode ip)))) := by
        rcases hmem with (((((h1 | h1) | h1) | h1) | h1) | h1)
        · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h1; cases h'
        · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h1; cases h'
        · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h1; cases h'
        · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h1; cases h'
        · rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
          · rw [h1]; exact List.mem_cons_self
          · rw [h1]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h1
          · cases h1
          · cases h1
          · cases h1
        · by_cases hf : slpFirstBit ip.loop.slp ip.loop.root <;> simp [hf] at h1
      rcases List.mem_cons.mp hfix with h1 | h2
      · have hrhs : rhs = [Sum.inr (IPCFGNode.loopFull ⟨ip.loop.root, ip.loop.root_lt⟩)] :=
          (Prod.mk.inj h1).2
        subst hrhs
        have hg := gen_nonterm_single hgen
        rw [(hfull w).mp hg]
        exact ⟨1, le_rfl, by simp⟩
      · have hrhs : rhs =
            [Sum.inr (IPCFGNode.loopFull ⟨ip.loop.root, ip.loop.root_lt⟩), Sum.inr IPCFGNode.loopStar] :=
          (Prod.mk.inj (List.mem_singleton.mp h2)).2
        subst hrhs
        rw [gen_nonterm_pair_iff] at hgen
        rcases hgen with ⟨w1, w2, rfl, hg1', hg2'⟩
        have hw1 := (hfull w1).mp hg1'
        rw [hw1] at hn
        have hlen1 := ip.loop.length_pos
        have hlt : w2.length < len := by
          rw [← hn, List.length_append, List.length_replicate]
          omega
        obtain ⟨m, hm1, rfl⟩ := ih w2.length hlt w2 hg2' rfl
        exact ⟨m + 1, by omega, by rw [hw1, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]⟩
  · rintro ⟨m, hm1, rfl⟩
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        rw [Nat.zero_add, Nat.one_mul]
        refine Generates.rule
          (rhs := [Sum.inr (IPCFGNode.loopFull ⟨ip.loop.root, ip.loop.root_lt⟩)]) ?_
          (by simpa [Generates] using (hfull _).mpr rfl)
        simp only [ipToPreCNF, List.mem_append, List.mem_cons, true_or, or_true]
      | succ k' =>
        have hk := ih (by omega)
        have h1 := (hfull (List.replicate ip.loop.eval.length ())).mpr rfl
        rw [show (k' + 1 + 1) * ip.loop.eval.length =
            ip.loop.eval.length + (k' + 1) * ip.loop.eval.length from by
          rw [Nat.succ_mul, Nat.add_comm], List.replicate_add]
        refine Generates.rule
          (rhs := [Sum.inr (IPCFGNode.loopFull ⟨ip.loop.root, ip.loop.root_lt⟩),
            Sum.inr IPCFGNode.loopStar]) ?_
          (gen_nonterm_pair_iff.mpr ⟨_, _, rfl, h1, hk⟩)
        simp only [ipToPreCNF, List.mem_append, List.mem_cons, true_or, or_true]

private theorem ipToPreCNF_start_iff (ip : IndicatorPair) (w : List Unit) :
    Generates (ipToPreCNF ip) .start w <->
      Exists (fun n : Nat => 1 <= n /\ w = List.replicate n () /\ ip.charAt n = true) := by
  have hpf : forall w' : List Unit,
      Generates (ipToPreCNF ip) (IPCFGNode.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩) w' <->
        w' = List.replicate ip.pref.eval.length () := by
    have h0 := slpFull_gen_iff ip ip.pref.slp (fun j => IPCFGNode.prefFull ⟨j.1, j.2⟩)
      (fun a b h => Fin.ext (by injection h with h1; exact Fin.mk.inj h1))
      (fun j rhs => ipToPreCNF_mem_prefFull ip ⟨j.1, j.2⟩ rhs)
      ip.pref.root ip.pref.root_lt
    simpa only [RootedSLP.eval] using h0
  have hpp : forall w' : List Unit,
      Generates (ipToPreCNF ip) (IPCFGNode.prefPos ⟨ip.pref.root, ip.pref.root_lt⟩) w' <->
        Exists (fun k : Nat => 1 <= k /\ k < ip.pref.eval.length /\
          ip.pref.eval[k]! = true /\ w' = List.replicate k ()) := by
    have h0 := slpPos_gen_iff ip ip.pref.slp (fun j => IPCFGNode.prefFull ⟨j.1, j.2⟩)
      (fun j => IPCFGNode.prefPos ⟨j.1, j.2⟩) (fun _ _ h => by cases h)
      (fun a b h => Fin.ext (by injection h with h1; exact Fin.mk.inj h1))
      (slpFull_gen_iff ip ip.pref.slp (fun j => IPCFGNode.prefFull ⟨j.1, j.2⟩)
        (fun a b h => Fin.ext (by injection h with h1; exact Fin.mk.inj h1))
        (fun j rhs => ipToPreCNF_mem_prefFull ip ⟨j.1, j.2⟩ rhs))
      (fun j rhs => ipToPreCNF_mem_prefPos ip ⟨j.1, j.2⟩ rhs) ip.pref.root ip.pref.root_lt
    simpa only [RootedSLP.eval] using h0
  have hlp : forall w' : List Unit,
      Generates (ipToPreCNF ip) (IPCFGNode.loopPos ⟨ip.loop.root, ip.loop.root_lt⟩) w' <->
        Exists (fun k : Nat => 1 <= k /\ k < ip.loop.eval.length /\
          ip.loop.eval[k]! = true /\ w' = List.replicate k ()) := by
    have h0 := slpPos_gen_iff ip ip.loop.slp (fun j => IPCFGNode.loopFull ⟨j.1, j.2⟩)
      (fun j => IPCFGNode.loopPos ⟨j.1, j.2⟩) (fun _ _ h => by cases h)
      (fun a b h => Fin.ext (by injection h with h1; exact Fin.mk.inj h1))
      (slpFull_gen_iff ip ip.loop.slp (fun j => IPCFGNode.loopFull ⟨j.1, j.2⟩)
        (fun a b h => Fin.ext (by injection h with h1; exact Fin.mk.inj h1))
        (fun j rhs => ipToPreCNF_mem_loopFull ip ⟨j.1, j.2⟩ rhs))
      (fun j rhs => ipToPreCNF_mem_loopPos ip ⟨j.1, j.2⟩ rhs) ip.loop.root ip.loop.root_lt
    simpa only [RootedSLP.eval] using h0
  have hstar := ipToPreCNF_loopStar_iff ip
  have hlsp : forall w2 : List Unit, Generates (ipToPreCNF ip) .loopStarPos w2 <->
      Exists (fun q : Nat => Exists (fun j : Nat => 1 <= q /\ 1 <= j /\ j < ip.loop.eval.length /\
        ip.loop.eval[j]! = true /\ w2 = List.replicate (q * ip.loop.eval.length + j) ())) := by
    intro w2; rw [generates_iff_exists_rule]
    constructor
    · rintro ⟨rhs, hmem, hgen⟩
      have heq : rhs = [Sum.inr .loopStar, Sum.inr (.loopPos ⟨ip.loop.root, ip.loop.root_lt⟩)] := by
        simp only [ipToPreCNF, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with (((((h | h) | h) | h) | h) | h)
        · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h; cases h'
        · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h; cases h'
        · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h; cases h'
        · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h; cases h'
        · rcases h with h | h | h | h | h | h
          · cases h
          · cases h
          · exact (Prod.mk.inj h).2
          · cases h
          · cases h
          · cases h
        · by_cases hf : slpFirstBit ip.loop.slp ip.loop.root <;> simp [hf] at h
      subst heq
      rw [gen_nonterm_pair_iff] at hgen
      rcases hgen with ⟨wa, wb, rfl, hga', hgb'⟩
      obtain ⟨q, hq1, rfl⟩ := (hstar wa).mp hga'
      obtain ⟨j, hj1, hj2, hbit, rfl⟩ := (hlp wb).mp hgb'
      exact ⟨q, j, hq1, hj1, hj2, hbit, by rw [List.replicate_add]⟩
    · rintro ⟨q, j, hq1, hj1, hj2, hbit, rfl⟩
      rw [List.replicate_add]
      refine ⟨[Sum.inr IPCFGNode.loopStar,
          Sum.inr (IPCFGNode.loopPos ⟨ip.loop.root, ip.loop.root_lt⟩)],
        by simp only [ipToPreCNF, List.mem_append, List.mem_cons, true_or, or_true],
        gen_append ((hstar _).mpr ⟨q, hq1, rfl⟩)
          (by simpa [Generates] using (hlp _).mpr ⟨j, hj1, hj2, hbit, rfl⟩)⟩
  constructor
  · intro h
    rw [generates_iff_exists_rule] at h
    rcases h with ⟨rhs, hmem, hgen⟩
    simp only [ipToPreCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hcase : rhs = [Sum.inr (.prefPos ⟨ip.pref.root, ip.pref.root_lt⟩)] \/
        rhs = [Sum.inr (.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩),
          Sum.inr (.loopPos ⟨ip.loop.root, ip.loop.root_lt⟩)] \/
        rhs = [Sum.inr (.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩), Sum.inr .loopStarPos] \/
        (slpFirstBit ip.loop.slp ip.loop.root = true /\
          (rhs = [Sum.inr (.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩)] \/
           rhs = [Sum.inr (.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩), Sum.inr .loopStar])) := by
      rcases hmem with (((((h1 | h1) | h1) | h1) | h1) | h1)
      · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h1; cases h'
      · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h1; cases h'
      · obtain ⟨_, h'⟩ := slpFullRules_fst_mem _ _ h1; cases h'
      · obtain ⟨_, h'⟩ := slpPosRules_fst_mem _ _ _ h1; cases h'
      · rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
        · cases h1
        · cases h1
        · cases h1
        · left; exact (Prod.mk.inj h1).2
        · right; left; exact (Prod.mk.inj h1).2
        · right; right; left; exact (Prod.mk.inj h1).2
      · by_cases hf : slpFirstBit ip.loop.slp ip.loop.root
        · simp only [hf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h1
          right; right; right; refine ⟨hf, ?_⟩
          rcases h1 with h1 | h1
          · left; exact (Prod.mk.inj h1).2
          · right; exact (Prod.mk.inj h1).2
        · simp [hf] at h1
    rcases hcase with rfl | rfl | rfl | ⟨hf, rfl | rfl⟩
    · have hg := gen_nonterm_single hgen
      obtain ⟨k, hk1, hk2, hbit, rfl⟩ := (hpp w).mp hg
      refine ⟨k, hk1, rfl, ?_⟩
      unfold IndicatorPair.charAt; simp only [hk2, ↓reduceIte]; exact hbit
    · rw [gen_nonterm_pair_iff] at hgen
      rcases hgen with ⟨w1, w2, rfl, hg1', hg2'⟩
      rw [(hpf w1).mp hg1']
      obtain ⟨j, hj1, hj2, hbit, rfl⟩ := (hlp w2).mp hg2'
      refine ⟨ip.pref.eval.length + j, by have := ip.pref.length_pos; omega,
        by rw [List.replicate_add], ?_⟩
      unfold IndicatorPair.charAt
      have hnot : Not (ip.pref.eval.length + j < ip.pref.eval.length) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hj2]; exact hbit
    · rw [gen_nonterm_pair_iff] at hgen
      rcases hgen with ⟨w1, w2, rfl, hg1', hg2'⟩
      rw [(hpf w1).mp hg1']
      obtain ⟨q, j, _, hj1, hj2, hbit, rfl⟩ := (hlsp w2).mp hg2'
      refine ⟨ip.pref.eval.length + (q * ip.loop.eval.length + j), by have := ip.pref.length_pos; omega,
        by repeat rw [List.replicate_add], ?_⟩
      unfold IndicatorPair.charAt
      have hnot : Not (ip.pref.eval.length + (q * ip.loop.eval.length + j) < ip.pref.eval.length) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj2]; exact hbit
    · have hg := gen_nonterm_single hgen
      rw [(hpf w).mp hg]
      refine ⟨ip.pref.eval.length, ip.pref.length_pos, rfl, ?_⟩
      unfold IndicatorPair.charAt
      have hnot : Not (ip.pref.eval.length < ip.pref.eval.length) := Nat.lt_irrefl _
      simp only [hnot, ↓reduceIte, Nat.sub_self, Nat.zero_mod]; exact hf
    · rw [gen_nonterm_pair_iff] at hgen
      rcases hgen with ⟨w1, w2, rfl, hg1', hg2'⟩
      rw [(hpf w1).mp hg1']
      obtain ⟨q, _, rfl⟩ := (hstar w2).mp hg2'
      refine ⟨ip.pref.eval.length + q * ip.loop.eval.length, by have := ip.pref.length_pos; omega,
        by rw [List.replicate_add], ?_⟩
      unfold IndicatorPair.charAt
      have hnot : Not (ip.pref.eval.length + q * ip.loop.eval.length < ip.pref.eval.length) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_mod_left]; exact hf
  · rintro ⟨n, hn1, rfl, hchar⟩
    unfold IndicatorPair.charAt at hchar
    by_cases hn : n < ip.pref.eval.length
    · simp only [hn, ↓reduceIte] at hchar
      exact Generates.rule
        (rhs := [Sum.inr (IPCFGNode.prefPos ⟨ip.pref.root, ip.pref.root_lt⟩)])
        (by simp only [ipToPreCNF, List.mem_append, List.mem_cons, true_or, or_true])
        (by simpa [Generates] using (hpp _).mpr ⟨n, hn1, hn, hchar, rfl⟩)
    · simp only [hn, ↓reduceIte] at hchar
      have hge : ip.pref.eval.length <= n := Nat.le_of_not_lt hn
      let q := (n - ip.pref.eval.length) / ip.loop.eval.length
      let j := (n - ip.pref.eval.length) % ip.loop.eval.length
      have hj : j < ip.loop.eval.length := Nat.mod_lt _ ip.loop.length_pos
      have hdiv : q * ip.loop.eval.length + j = n - ip.pref.eval.length := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hsplit : n = ip.pref.eval.length + (q * ip.loop.eval.length + j) := by omega
      by_cases hj0 : j = 0
      · have hf : slpFirstBit ip.loop.slp ip.loop.root = true := by
          have hj_eq : (n - ip.pref.eval.length) % ip.loop.eval.length = 0 := hj0
          rw [hj_eq] at hchar
          exact hchar
        by_cases hq0 : q = 0
        · have heqn : n = ip.pref.eval.length := by
            rw [hsplit, hq0, hj0, Nat.zero_mul, Nat.add_zero]
          rw [heqn]
          exact Generates.rule
            (rhs := [Sum.inr (IPCFGNode.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩)])
            (by simp only [ipToPreCNF, hf, ↓reduceIte, List.mem_append, List.mem_cons,
              true_or, or_true])
            (by simpa [Generates] using (hpf _).mpr rfl)
        · have heqn : n = ip.pref.eval.length + q * ip.loop.eval.length := by
            rw [hsplit, hj0, Nat.add_zero]
          rw [heqn, List.replicate_add]
          exact Generates.rule
            (rhs := [Sum.inr (IPCFGNode.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩),
              Sum.inr IPCFGNode.loopStar])
            (by simp only [ipToPreCNF, hf, ↓reduceIte, List.mem_append, List.mem_cons,
              true_or, or_true])
            (gen_nonterm_pair_iff.mpr ⟨_, _, rfl, (hpf _).mpr rfl,
              (hstar _).mpr ⟨q, Nat.pos_of_ne_zero hq0, rfl⟩⟩)
      · by_cases hq0 : q = 0
        · have heqn : n = ip.pref.eval.length + j := by
            rw [hsplit, hq0, Nat.zero_mul, Nat.zero_add]
          rw [heqn, List.replicate_add]
          exact Generates.rule
            (rhs := [Sum.inr (IPCFGNode.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩),
              Sum.inr (IPCFGNode.loopPos ⟨ip.loop.root, ip.loop.root_lt⟩)])
            (by simp only [ipToPreCNF, List.mem_append, List.mem_cons, true_or, or_true])
            (gen_nonterm_pair_iff.mpr ⟨_, _, rfl, (hpf _).mpr rfl,
              (hlp _).mpr ⟨j, Nat.pos_of_ne_zero hj0, hj, hchar, rfl⟩⟩)
        · rw [hsplit, List.replicate_add]
          exact Generates.rule
            (rhs := [Sum.inr (IPCFGNode.prefFull ⟨ip.pref.root, ip.pref.root_lt⟩),
              Sum.inr IPCFGNode.loopStarPos])
            (by simp only [ipToPreCNF, List.mem_append, List.mem_cons, true_or, or_true])
            (gen_nonterm_pair_iff.mpr ⟨_, _, rfl, (hpf _).mpr rfl,
              (hlsp _).mpr ⟨q, j, Nat.pos_of_ne_zero hq0, Nat.pos_of_ne_zero hj0,
                hj, hchar, rfl⟩⟩)

/-- **Section 7 (Linear-Size Unary CFG / CNF Bound):** Every deterministic unary PDA `A` of size
`m` is accepted by a `CS63CFG` in Chomsky normal form (`IsCNF`) with `<= 768 * m + 444 = O(m)`
nonterminals. -/
theorem udpda_to_cfg_linear {Q Gamma : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) :
    Exists (fun N : Type => Exists (fun (_ : Fintype N) => Exists (fun G : CS63CFG Unit N =>
      IsCNF G /\ Fintype.card N <= 768 * pdaSize A + 444 /\
      forall w : List Unit, w ∈ G.lang <-> Exists (fun n : Nat => w = List.replicate n () /\ A.Accepts n)))) := by
  obtain ⟨ip, hipsz, hacc⟩ := theorem1_part1_udpda_to_ip A hdet
  let C := ipToCNF ip
  have hsep : C.StartSeparated := elimUnitToCNF_startSeparated (ipToPreCNF ip) (ip.charAt 0)
  have hcard : Fintype.card (Option (IPCFGNode ip)) <= 768 * pdaSize A + 444 := by
    rw [Fintype.card_option]
    have hc := card_ipcfgNode ip
    omega
  refine ⟨Option (IPCFGNode ip), inferInstance, C.toCFG, C.toCFG_isCNF hsep, hcard, fun w => ?_⟩
  have hst : C.toCFG.start = none := rfl
  have hcs : C.start = none := rfl
  have hac : C.acceptsEmpty = ip.charAt 0 := rfl
  rw [mem_lang_iff_generates, C.generates_toCFG_iff_nonempty hsep, hst, hcs, hac]
  dsimp only [C, ipToCNF]
  rw [elimUnitToCNF_nonempty_generates_iff (ipToPreCNF ip) (ipToPreCNF_noeps ip) (ip.charAt 0) none w]
  have hget : ((none : Option (IPCFGNode ip)).getD (ipToPreCNF ip).start) = IPCFGNode.start := rfl
  rw [hget, ipToPreCNF_start_iff]
  constructor
  · rintro (⟨n, hn1, rfl, hch⟩ | ⟨_, rfl, hch⟩)
    · exact ⟨n, rfl, (hacc n).mp hch⟩
    · exact ⟨0, rfl, (hacc 0).mp hch⟩
  · rintro ⟨n, rfl, hA⟩
    have hch := (hacc n).mpr hA
    cases n with
    | zero => exact Or.inr ⟨rfl, rfl, hch⟩
    | succ m => exact Or.inl ⟨m + 1, by omega, rfl, hch⟩

private def pow2ZeroChainAux : (m : Nat) -> { g : SLP Bool // g.size = m + 1 }
  | 0 => ⟨((SLP.empty Bool).pushTerm false).1, rfl⟩
  | m + 1 =>
    let ⟨prev, hp⟩ := pow2ZeroChainAux m
    ⟨(prev.pushConcat m m (by omega) (by omega)).1, by
      rw [(prev.pushConcat_spec m m (by omega) (by omega)).2.1, hp]⟩

private def pow2ZeroChain (m : Nat) : SLP Bool := (pow2ZeroChainAux m).1

private theorem pow2ZeroChain_size (m : Nat) : (pow2ZeroChain m).size = m + 1 :=
  (pow2ZeroChainAux m).2

private theorem pow2AppendTrue_props (k : Nat) :
    k < ((pow2ZeroChain k).pushTerm true).1.size /\
    k + 1 < ((pow2ZeroChain k).pushTerm true).1.size /\
    ((pow2ZeroChain k).pushTerm true).1.size = k + 2 /\
    ((pow2ZeroChain k).pushTerm true).2 = k + 1 := by
  have hsZ := pow2ZeroChain_size k
  have hsT := (pow2ZeroChain k).pushTerm_spec true
  exact ⟨by rw [hsT.2.1, hsZ]; omega, by rw [hsT.2.1, hsZ]; omega,
    by rw [hsT.2.1, hsZ], by rw [hsT.2.2.1, hsZ]⟩

/-- Prefix SLP of size `k + 3` generating `[false]^(2^k) ++ [true]` (`length = 2^k + 1`). -/
def pow2PrefSLP : Nat -> SLP Bool
  | 0 =>
    let g0 := (SLP.empty Bool).pushTerm false
    let g1 := g0.1.pushTerm true
    (g1.1.pushConcat g0.2 g1.2 (by decide) (by decide)).1
  | k + 1 =>
    -- Build iteratively via `pow2ZeroChain`: `0..k` gives `2^k` `false`s, then `true`, then concat.
    let hp := pow2AppendTrue_props (k + 1)
    (((pow2ZeroChain (k + 1)).pushTerm true).1.pushConcat (k + 1) (k + 2) hp.1 hp.2.1).1

private theorem pow2ZeroChain_eval : forall (m : Nat),
    (pow2ZeroChain m).evalVar m = List.replicate (2 ^ m) false
  | 0 => rfl
  | m + 1 => by
    have hs := pow2ZeroChain_size m
    have hlt : m < (pow2ZeroChain m).size := by omega
    have hpush := (pow2ZeroChain m).pushConcat_spec m m hlt hlt
    have hev := (pow2ZeroChain m).pushConcat_eval m m hlt hlt
    change ((pow2ZeroChain m).pushConcat m m hlt hlt).1.evalVar (m + 1) = _
    have hidx : ((pow2ZeroChain m).pushConcat m m hlt hlt).2 = m + 1 := by
      rw [hpush.2.2.1, hs]
    rw [← hidx, hev.1, hidx, pow2ZeroChain_eval m, ← List.replicate_add]
    congr 1; rw [Nat.pow_succ]; omega

/-- Exponential separation `IndicatorPair` of size `k + 4` recognizing `{a^{2^k}}`. -/
def pow2IP (k : Nat) : IndicatorPair where
  pref :=
    let hp := pow2AppendTrue_props k
    { slp := (((pow2ZeroChain k).pushTerm true).1.pushConcat k (k + 1) hp.1 hp.2.1).1
      root := k + 2
      root_lt := by
        have hp := pow2AppendTrue_props k
        have hpc := (((pow2ZeroChain k).pushTerm true).1.pushConcat_spec k (k + 1) hp.1 hp.2.1).2.1
        rw [hpc, hp.2.2.1]
        omega }
  loop :=
    { slp := ((SLP.empty Bool).pushTerm false).1
      root := 0
      root_lt := by decide }

/-- Exact language `{a^{2^k}}` and `size = k + 4` for `pow2IP k`. -/
theorem pow2IP_spec (k : Nat) :
    (pow2IP k).size = k + 4 /\ forall n : Nat, (pow2IP k).Accepts n <-> n = 2 ^ k := by
  have hsZ := pow2ZeroChain_size k
  have hklt : k < (pow2ZeroChain k).size := by omega
  have hp := pow2AppendTrue_props k
  have hsT := (pow2ZeroChain k).pushTerm_spec true
  have hevT := (pow2ZeroChain k).pushTerm_eval true
  have hevP : (pow2IP k).pref.eval = List.replicate (2 ^ k) false ++ [true] := by
    change (((pow2ZeroChain k).pushTerm true).1.pushConcat k (k + 1) hp.1 hp.2.1).1.evalVar (k + 2) = _
    have hpc := ((pow2ZeroChain k).pushTerm true).1.pushConcat_spec k (k + 1) hp.1 hp.2.1
    have hidx : (((pow2ZeroChain k).pushTerm true).1.pushConcat k (k + 1) hp.1 hp.2.1).2 = k + 2 := by
      rw [hpc.2.2.1, hp.2.2.1]
    have hevc := ((pow2ZeroChain k).pushTerm true).1.pushConcat_eval k (k + 1) hp.1 hp.2.1
    have hpc_ev := hevc.1
    rw [hidx] at hpc_ev
    rw [hpc_ev, hsT.1.evalVar_eq hklt, pow2ZeroChain_eval k, ← hp.2.2.2, hevT.1]
  have hevL : (pow2IP k).loop.eval = [false] := rfl
  have hsz : (pow2IP k).size = k + 4 := by
    have hpc := (((pow2ZeroChain k).pushTerm true).1.pushConcat_spec k (k + 1) hp.1 hp.2.1).2.1
    have hszP : (pow2IP k).pref.size = k + 3 := by
      change (((pow2ZeroChain k).pushTerm true).1.pushConcat k (k + 1) hp.1 hp.2.1).1.size = k + 3
      rw [hpc, hp.2.2.1]
    have hszL : (pow2IP k).loop.size = 1 := rfl
    change (pow2IP k).pref.size + (pow2IP k).loop.size = k + 4
    omega
  refine ⟨hsz, fun n => ?_⟩
  change (pow2IP k).charAt n = true <-> n = 2 ^ k
  rw [IndicatorPair.charAt, hevP, hevL]
  by_cases hn : n < (List.replicate (2 ^ k) false ++ [true]).length
  · have hlen : n < 2 ^ k + 1 := by
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hn
      exact hn
    simp only [hn, ↓reduceIte]
    rw [getElem!_pos (List.replicate (2 ^ k) false ++ [true]) n hn]
    by_cases hlt : n < 2 ^ k
    · rw [List.getElem_append_left (by simp [hlt])]
      simp [show Ne n (2 ^ k) from by omega]
    · have heqn : n = 2 ^ k := by omega
      subst heqn
      rw [List.getElem_append_right (by simp)]
      simp
  · simp only [hn, ↓reduceIte]
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hn
    rw [List.length_singleton, Nat.mod_one]
    have hfalse : ([false] : List Bool)[0]! = false := rfl
    rw [hfalse]
    simp [show Ne n (2 ^ k) from by omega]

/-- **Section 7 (Exponential Lower Bound on `{a^{2^k}}`):** Every unary `RS59DFA` recognizing
`{a^{2^k}}` requires at least `2^k + 2` states. -/
theorem pow2DFA_lower_bound {Q : Type} [Fintype Q] (D : RS59DFA Q Unit) (k : Nat)
    (hacc : forall n : Nat, D.accepts (List.replicate n ()) <-> n = 2 ^ k) :
    2 ^ k + 2 <= Fintype.card Q := by
  have hinj : Function.Injective (fun i : Fin (2 ^ k + 2) => D.eval (List.replicate i.1 ())) := by
    intro i j heq
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hcase : forall a b : Nat, a < b -> b < 2 ^ k + 2 ->
          D.eval (List.replicate a ()) = D.eval (List.replicate b ()) -> False := by
        intro a b hab hb hev
        by_cases hble : b <= 2 ^ k
        · let d := 2 ^ k - b
          have hd : D.eval (List.replicate (a + d) ()) = D.eval (List.replicate (b + d) ()) := by
            simp only [List.replicate_add, RS59DFA.eval_append, hev]
          have h1 : D.accepts (List.replicate (b + d) ()) := (hacc (b + d)).mpr (by omega)
          have h2 : D.accepts (List.replicate (a + d) ()) := by
            unfold RS59DFA.accepts at h1 ⊢; rw [hd]; exact h1
          have ha2 : a + d = 2 ^ k := (hacc (a + d)).mp h2
          omega
        · have hbe : b = 2 ^ k + 1 := by omega
          by_cases ha2 : a = 2 ^ k
          · have h1 : D.accepts (List.replicate a ()) := (hacc a).mpr ha2
            have h2 : D.accepts (List.replicate b ()) := by
              unfold RS59DFA.accepts at h1 ⊢; rw [← hev]; exact h1
            have hb2 := (hacc b).mp h2; omega
          · let d := 2 ^ k - a
            have hd : D.eval (List.replicate (a + d) ()) = D.eval (List.replicate (b + d) ()) := by
              simp only [List.replicate_add, RS59DFA.eval_append, hev]
            have h1 : D.accepts (List.replicate (a + d) ()) := (hacc (a + d)).mpr (by omega)
            have h2 : D.accepts (List.replicate (b + d) ()) := by
              unfold RS59DFA.accepts at h1 ⊢; rw [← hd]; exact h1
            have hb2 := (hacc (b + d)).mp h2; omega
      exact hcase i.1 j.1 hlt j.2 heq
    · have hcase : forall a b : Nat, a < b -> b < 2 ^ k + 2 ->
          D.eval (List.replicate a ()) = D.eval (List.replicate b ()) -> False := by
        intro a b hab hb hev
        by_cases hble : b <= 2 ^ k
        · let d := 2 ^ k - b
          have hd : D.eval (List.replicate (a + d) ()) = D.eval (List.replicate (b + d) ()) := by
            simp only [List.replicate_add, RS59DFA.eval_append, hev]
          have h1 : D.accepts (List.replicate (b + d) ()) := (hacc (b + d)).mpr (by omega)
          have h2 : D.accepts (List.replicate (a + d) ()) := by
            unfold RS59DFA.accepts at h1 ⊢; rw [hd]; exact h1
          have ha2 : a + d = 2 ^ k := (hacc (a + d)).mp h2
          omega
        · have hbe : b = 2 ^ k + 1 := by omega
          by_cases ha2 : a = 2 ^ k
          · have h1 : D.accepts (List.replicate a ()) := (hacc a).mpr ha2
            have h2 : D.accepts (List.replicate b ()) := by
              unfold RS59DFA.accepts at h1 ⊢; rw [← hev]; exact h1
            have hb2 := (hacc b).mp h2; omega
          · let d := 2 ^ k - a
            have hd : D.eval (List.replicate (a + d) ()) = D.eval (List.replicate (b + d) ()) := by
              simp only [List.replicate_add, RS59DFA.eval_append, hev]
            have h1 : D.accepts (List.replicate (a + d) ()) := (hacc (a + d)).mpr (by omega)
            have h2 : D.accepts (List.replicate (b + d) ()) := by
              unfold RS59DFA.accepts at h1 ⊢; rw [← hd]; exact h1
            have hb2 := (hacc (b + d)).mp h2; omega
      exact hcase j.1 i.1 hlt i.2 heq.symm
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- **Section 7 (Exponential Separation `UDPDA` vs `RS59DFA` on `{a^{2^k}}`):** For every `k`,
there exists a `UDPDA` of size `<= 54 * k + 225 = O(k)` recognizing `{a^{2^k}}`, while every
equivalent unary `RS59DFA` requires `>= 2^k + 2` states. -/
theorem exponential_separation_pow2 (k : Nat) :
    Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun A : UnaryPDA Q (Option Bool) =>
        IsUDPDA A /\ pdaSize A <= 54 * k + 225 /\
        (forall n : Nat, A.Accepts n <-> n = 2 ^ k))))) /\
    (forall (Q' : Type) [Fintype Q'] (D : RS59DFA Q' Unit),
      (forall n : Nat, D.accepts (List.replicate n ()) <-> n = 2 ^ k) ->
      2 ^ k + 2 <= Fintype.card Q') := by
  constructor
  · obtain ⟨Q, hF, hD, A, hdet, hsz, hacc⟩ := lemma2_ip_to_udpda (pow2IP k)
    have hsp := pow2IP_spec k
    exact ⟨Q, hF, hD, A, hdet, by omega, fun n => (hacc n).trans (hsp.2 n)⟩
  · intro Q' _ D hacc; exact pow2DFA_lower_bound D k hacc

/-- **Erratum `[ChistikovM14-E1]` Witness:** Demonstrates (i) non-associativity of naive
junction `a^{-1}` deletion when a pure-`f` word meets `.a`, and (ii) epsilon-loop handling on
`(pref = [.a], loop = [.f])` returning exact acceptance iff `n = 1`. -/
theorem e1_sentinel_refutation_witness :
    let G0 : SLP HistSym := (SLP.pushTerm (SLP.pushTerm (SLP.empty HistSym) .a).1 .f).1
    let ip := (lemma3_trans_to_char G0 (some 0) (some 1) (by decide) (by decide)).1
    Not (ip.Accepts 0) /\ ip.Accepts 1 /\ Not (ip.Accepts 2) /\
    applyH1 ([HistSym.a, HistSym.f] ++ [HistSym.a]) ≠
      (applyH1 [HistSym.a, HistSym.f]).dropLast ++ [MixSym.b1] ++ (applyH1 [HistSym.a]).tail := by
  dsimp only
  let G0 : SLP HistSym := (SLP.pushTerm (SLP.pushTerm (SLP.empty HistSym) .a).1 .f).1
  have hspec := (lemma3_trans_to_char G0 (some 0) (some 1) (by decide) (by decide)).2.2
  have h1a : OptVar.eval G0 (some 0) = [HistSym.a] := rfl
  have h1f : OptVar.eval G0 (some 1) = [HistSym.f] := rfl
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro ha0
    rcases (hspec 0).mp ha0 with ⟨m, u, v, heq, hcu⟩
    rw [h1a, h1f] at heq
    cases u with
    | nil => cases heq
    | cons x xs =>
      simp only [List.cons_append] at heq
      have hx : HistSym.a = x := (List.cons.inj heq).1
      subst hx
      simp [countA] at hcu
  · exact (hspec 1).mpr ⟨1, [HistSym.a], [], rfl, rfl⟩
  · intro ha2
    rcases (hspec 2).mp ha2 with ⟨m, u, v, heq, hcu⟩
    rw [h1a, h1f] at heq
    have hcnt := congrArg countA heq
    repeat rw [countA_append] at hcnt
    rw [countA_repeatList] at hcnt
    have hca : countA [HistSym.a] = 1 := rfl
    have hcf : countA [HistSym.f] = 0 := rfl
    rw [hca, hcf] at hcnt
    omega