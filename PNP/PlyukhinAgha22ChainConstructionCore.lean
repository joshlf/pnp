/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PlyukhinAgha22LifecycleCore

/-!
# DRL Full Preservation, Basic Properties, and Chain Lemma (Plyukhin and Agha 2022)

Completes single-step `FullCfgInv` preservation (`receive`, `info`, `release`), derives global
`StepStar` and `Exec` monotonicity, formalizes `Lemmas 4.1-4.3` and operational termination
(`ClosedBlocked`, `OperTerminated`), proves the Chain Lemma (`Lemma 5.2`), and establishes the
repaired simple-garbage criterion (`Theorem 5.3`).

## Main Contents

1. **Inbound Preservation, Full Step Preservation, and Monotonicity (`Section 2`):**
   - `receive`, `info`, `release`, `step_preserves_fullCfgInv`, `reachable_cfgInv`,
     `exec_cfgInv`, and domain/log monotonicity.
2. **Message Accounting and Basic Properties (`Section 3`):**
   - `sentAlong`, `recvAlong`, `Lemma 4.1`, `Lemma 4.2`, `Lemma 4.3`, and idle compaction runs.
3. **Termination, Chain Lemma, and Simple Garbage (`Section 4`):**
   - `PotentialAcq`, `PotReachable`, `Blocked`, `OperTerminated`, `ClosedBlocked`, `RootSet`,
     `ChainInCfg` (`Def 5.1`), `Lemma 5.2`, and repaired `Theorem 5.3`.
-/

set_option autoImplicit false

namespace PNP.PlyukhinAgha22

open PNP.GayMP24CAMPBroadcastCore
open PNP.Waldburger23SharedMemoryCore

section FullPreservation

private def recvTailPhi (src : Option Refob) (Phi : KnowledgeSet) : KnowledgeSet :=
  match src with | some x => incRecv x Phi | none => Phi

private def recvCntUpd (src : Option Refob) (r : Refob -> Nat) : Refob -> Nat :=
  match src with | some x => msAdd r x | none => r

/-- `Receive` transition preserves `FullCfgInv`. -/
theorem receive_preserves_fullCfgInv {cfg : Config} (hfull : FullCfgInv cfg)
    {src : Option Refob} {actor : ActorId} {refs : List Refob} {Phi : KnowledgeSet}
    (hact : cfg.actors actor = some (ActorState.mk ActorMode.idle Phi))
    (hmsg : LMem (Msg.app src refs) (cfg.msgs actor)) :
    FullCfgInv (receiveCfg cfg src actor refs Phi) := by
  have hinv := hfull.cfgInv; have hma := hinv.msgs_app actor src refs hmsg
  have hfuncR := hinv.func_recv actor _ hact
  let tailPhi : KnowledgeSet := recvTailPhi src Phi
  let phi' : KnowledgeSet := refs.map Fact.active ++ tailPhi
  have htail_nr : forall f, (forall w n, Not (f = Fact.received w n)) -> (LMem f tailPhi <-> LMem f Phi) := by
    intro f hnr; cases src with
    | none => exact Iff.rfl
    | some x => exact mem_incRecv_non_recv hfuncR (fun n h => hnr x n h)
  have hphi'_non : forall f, (forall w, Not (f = Fact.active w)) ->
      (forall w n, Not (f = Fact.received w n)) -> (LMem f phi' <-> LMem f Phi) := by
    intro f hna hnr; simp only [phi', LMem, List.mem_append, List.mem_map]
    exact Iff.intro (fun h => Or.elim h (fun hl => by cases hl with | intro w hw => exact absurd hw.2.symm (hna w))
      (fun hr => (htail_nr f hnr).1 hr)) (fun h => Or.inr ((htail_nr f hnr).2 h))
  have hmsgs_sub : forall C m1, LMem m1 (fnUpdate cfg.msgs actor ((cfg.msgs actor).erase (Msg.app src refs)) C) ->
      LMem m1 (cfg.msgs C) := by
    intro C m1 hm1; by_cases hca : C = actor
    . subst C; rw [fnUpdate_same] at hm1; exact erase_mem_of_ne hm1
    . rw [fnUpdate_ne _ hca] at hm1; exact hm1
  have hmsgs_ne : forall C m1, Not (m1 = Msg.app src refs) ->
      (LMem m1 (fnUpdate cfg.msgs actor ((cfg.msgs actor).erase (Msg.app src refs)) C) <-> LMem m1 (cfg.msgs C)) := by
    intro C m1 hne; by_cases hca : C = actor
    . subst C; rw [fnUpdate_same]; exact Iff.intro erase_mem_of_ne (fun h => mem_erase_of_ne h hne)
    . rw [fnUpdate_ne _ hca]
  refine @internal_erase_preserves_fullCfgInv cfg hfull actor ActorMode.idle ActorMode.busy Phi
    (refs.map Fact.active ++ recvTailPhi src Phi) hact (Msg.app src refs) cfg.releasedRefs
    (recvCntUpd src cfg.recvCnt)
    (fun w hw => And.intro (hinv.rel_subset_deact w hw) (hinv.rel_internal_target w hw)) (fun _ h => h)
    (fun _ h _ => h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . intro w hw; simp only [LMem, List.mem_append, List.mem_map] at hw; cases hw with
    | inl hl => cases hl with | intro z hz =>
      have hzm := hma.2.2 z hz.1; rw [<- Fact.active.inj hz.2]; exact And.intro hzm.1 (And.intro hzm.2.2.1 hzm.2.1)
    | inr hr => exact hinv.facts_active actor _ w hact ((htail_nr _ (fun _ _ h => by cases h)).1 hr)
  . intro w hw; exact hinv.facts_created actor _ w hact
      ((hphi'_non _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hw)
  . intro w hw; exact hinv.facts_released actor _ w hact
      ((hphi'_non _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hw)
  . intro w hw; simp only [LMem, List.mem_append]; exact Or.inr
      ((htail_nr _ (fun _ _ h => by cases h)).2 hw)
  . intro y z; exact hphi'_non _ (fun _ h => by cases h) (fun _ _ h => by cases h)
  . intro w n; exact hphi'_non _ (fun _ h => by cases h) (fun _ _ h => by cases h)
  . intro w n hw; simp only [LMem, List.mem_append, List.mem_map] at hw
    cases hw with
    | inl hl => cases hl with | intro _ h => cases h.2
    | inr hr =>
    cases hsq : src with
    | none =>
      have hr0 : LMem (Fact.received w n) Phi := by
        change LMem (Fact.received w n) tailPhi at hr; dsimp only [tailPhi, recvTailPhi] at hr; rw [hsq] at hr; exact hr
      exact hinv.facts_recv actor _ w n hact hr0
    | some x =>
      have hr0 : LMem (Fact.received w n) (incRecv x Phi) := by
        change LMem (Fact.received w n) tailPhi at hr; dsimp only [tailPhi, recvTailPhi] at hr; rw [hsq] at hr; exact hr
      rw [mem_incRecv_iff hfuncR] at hr0; by_cases hwx : w = x
      . subst hwx; have hx := hma.2.1; rw [hsq] at hx; exact And.intro hx.1 hx.2.2
      . exact hinv.facts_recv actor _ w n hact (hr0.2 (fun _ heq => hwx (Fact.received.inj heq).1))
  . intro w n1 n2 h1 h2; simp only [LMem, List.mem_append, List.mem_map] at h1 h2
    have h1' : LMem (Fact.received w n1) tailPhi := Or.elim h1 (fun hl => by cases hl with | intro _ h => cases h.2) id
    have h2' : LMem (Fact.received w n2) tailPhi := Or.elim h2 (fun hl => by cases hl with | intro _ h => cases h.2) id
    cases hsq : src with
    | none => dsimp only [tailPhi, recvTailPhi] at h1' h2'; rw [hsq] at h1' h2'; exact hfuncR w n1 n2 h1' h2'
    | some x =>
      dsimp only [tailPhi, recvTailPhi] at h1' h2'; rw [hsq] at h1' h2'
      exact incRecv_functionalRecv hfuncR w n1 n2 h1' h2'
  . intro w hw; exact hinv.no_stored_unrel actor _ w hact
      ((hphi'_non _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hw)
  . intro w hc ht hr n; change Derives (refs.map Fact.active ++ tailPhi) (Fact.received w n) <-> _
    rw [derives_recv_append_active]
    cases hsq : src with
    | none => dsimp only [tailPhi, recvTailPhi, recvCntUpd]; rw [hsq]; exact hinv.recv_eq_cnt actor _ w hact hc ht hr n
    | some x =>
      dsimp only [tailPhi, recvTailPhi, recvCntUpd]; rw [hsq]
      have hcnt := (hinv.recv_eq_cnt actor _ w hact hc ht hr (cfg.recvCnt w)).2 rfl
      exact @derives_recv_of_incRecv x w Phi hfuncR (cfg.recvCnt w) hcnt n
  . intro B w hba _ ht _; cases hsq : src with
    | none => dsimp only [recvCntUpd]
    | some x =>
      have hx := hma.2.1; rw [hsq] at hx
      have hne : Not (w = x) := fun heq => by rw [heq, hx.2.2] at ht; exact hba ht.symm
      dsimp only [recvCntUpd, msAdd]; simp only [hne, ite_false]
  . intro w hnw; cases hsq : src with
    | none => dsimp only [recvCntUpd]; exact (hfull.fresh_counts w hnw).2
    | some x =>
      have hx := hma.2.1; rw [hsq] at hx
      have hne : Not (w = x) := fun heq => by rw [heq] at hnw; exact hnw hx.1
      dsimp only [recvCntUpd, msAdd]; simp only [hne, ite_false, (hfull.fresh_counts w hnw).2]
  . intro w hc ho ht
    have hbal := hinv.count_balance w hc ho ht
    cases hsq : src with
    | none =>
      dsimp only [recvCntUpd]
      by_cases hwt : w.target = actor
      . rw [hwt] at hbal; rw [hwt, fnUpdate_same]; have he := countAlong_erase w hmsg; rw [hsq] at he
        have hf : isAppOrInfoAlongB w (Msg.app none refs) = false := by simp [isAppOrInfoAlongB]
        rw [hf] at he; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at he; rw [he]; exact hbal
      . rw [fnUpdate_ne _ hwt]; exact hbal
    | some x =>
      have hx := hma.2.1; rw [hsq] at hx; dsimp only [recvCntUpd, msAdd]
      by_cases hwx : w = x
      . subst hwx; rw [hx.2.2] at hbal; rw [hx.2.2, fnUpdate_same]; simp only [ite_true]
        have he := countAlong_erase w hmsg; rw [hsq] at he
        have ht1 : isAppOrInfoAlongB w (Msg.app (some w) refs) = true := by simp [isAppOrInfoAlongB]
        rw [ht1] at he; simp only [ite_true] at he; omega
      . simp only [hwx, ite_false]
        by_cases hwt : w.target = actor
        . rw [hwt] at hbal; rw [hwt, fnUpdate_same]; have he := countAlong_erase w hmsg; rw [hsq] at he
          have hf : isAppOrInfoAlongB w (Msg.app (some x) refs) = false := by
            simp [isAppOrInfoAlongB, beq_false_of_ne (fun h => hwx h.symm)]
          rw [hf] at he; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at he; rw [he]; exact hbal
        . rw [fnUpdate_ne _ hwt]; exact hbal
  . intro C s' rs' x hm' hsq; have h := (hinv.msgs_app C s' rs' (hmsgs_sub C _ hm')).2.1; rw [hsq] at h; exact h.2.1
  . intro C a b hm'; exact (hinv.msgs_info C a b (hmsgs_sub C _ hm')).2.2.2.2.2
  . intro B x n hm'; exact (hinv.msgs_release B x n (hmsgs_sub B _ hm')).2.2.2.2.1
  . intro B st a b hB hab hr hbt; simp only [LMem, List.mem_append]; exact Or.inr
      ((htail_nr _ (fun _ _ h => by cases h)).2
        ((hfull.createdUsing_lifecycle B st a b hB hab).2.2.1 _ (by rw [hbt]; exact hact) hr))
  . intro C a b hm' hr hbt; simp only [LMem, List.mem_append]; exact Or.inr
      ((htail_nr _ (fun _ _ h => by cases h)).2
        ((hfull.info_lifecycle C a b (hmsgs_sub C _ hm')).2.2.1 _ (by rw [hbt]; exact hact) hr))
  . intro w hd hr ht; cases hfull.deact_unrel_has_release w hd hr ht with | intro n hn =>
    exact Exists.intro n ((hmsgs_ne w.target _ (fun h => by cases h)).2 hn)
  . intro s' rs' z hm' hz ha
    have hm0 : LMem (Msg.app s' rs') (cfg.msgs actor) := erase_mem_of_ne hm'
    have hzm := (hinv.msgs_app actor s' rs' hm0).2.2 z hz
    simp only [LMem, List.mem_append, List.mem_map] at ha; cases ha with
    | inl hl => cases hl with | intro w hw =>
      have hzw : LMem z refs := by rw [<- Fact.active.inj hw.2]; exact hw.1
      have heq := hzm.2.2.2.2.2 actor src refs hmsg hzw
      rw [<- heq.2.1, <- heq.2.2] at hm' hzm; exact not_mem_erase_of_count_eq_one hzm.2.2.2.2.1 hm'
    | inr hr => exact hzm.2.2.2.1 _ hact ((htail_nr _ (fun _ _ h => by cases h)).1 hr)
  . intro w hw hnd hwo hna
    by_cases hwr : LMem w refs
    . exfalso; apply hna; simp only [LMem, List.mem_append, List.mem_map]
      exact Or.inl (Exists.intro w (And.intro hwr rfl))
    . have hna0 : Not (LMem (Fact.active w) Phi) := fun ha => hna (by
        simp only [LMem, List.mem_append]; exact Or.inr ((htail_nr _ (fun _ _ h => by cases h)).2 ha))
      cases hfull.pending_has_app w _ hw hnd (by rw [hwo]; exact hact) hna0 with | intro s hs =>
      cases hs with | intro rs hrs =>
      have hne : Not (Msg.app s rs = Msg.app src refs) := fun heq => by
        rw [(Msg.app.inj heq).2] at hrs; exact hwr hrs.2
      rw [<- hwo]; exact Exists.intro s (Exists.intro rs (And.intro (mem_erase_of_ne hrs.1 hne) hrs.2))
  . intro z hz
    have hz0 := (hphi'_non _ (fun _ h => by cases h) (fun _ _ h => by cases h)).1 hz
    have hzt := (hinv.facts_created actor _ z hact hz0).2
    exact And.intro
      (fun B st y hB hyz => (hfull.createdUsing_lifecycle B st y z hB hyz).1 _ (by rw [hzt]; exact hact) hz0)
      (fun C y hm' => (hfull.info_lifecycle C y z (hmsgs_sub C _ hm')).2.1 _ (by rw [hzt]; exact hact) hz0)

/-- `Info` transition preserves `FullCfgInv`. -/
theorem info_preserves_fullCfgInv {cfg : Config} (hfull : FullCfgInv cfg)
    {y z : Refob} {target : ActorId} {Phi : KnowledgeSet}
    (hact : cfg.actors target = some (ActorState.mk ActorMode.idle Phi))
    (hyt : y.target = target) (hzt : z.target = target)
    (hmsg : LMem (Msg.info y z) (cfg.msgs target)) :
    FullCfgInv (infoCfg cfg y z target Phi) := by
  have hinv := hfull.cfgInv; have hi := hinv.msgs_info target y z hmsg
  have hil := hfull.info_lifecycle target y z hmsg
  have hfuncR := hinv.func_recv target _ hact
  let phi' : KnowledgeSet := Fact.created z :: incRecv y Phi
  have hphi'_non : forall f, Not (f = Fact.created z) -> (forall n, Not (f = Fact.received y n)) ->
      (LMem f phi' <-> LMem f Phi) := by
    intro f hnc hnr; simp only [phi', LMem, List.mem_cons]
    exact Iff.intro (fun h => Or.elim h (fun he => absurd he hnc) (fun hr => (mem_incRecv_non_recv hfuncR hnr).1 hr))
      (fun h => Or.inr ((mem_incRecv_non_recv hfuncR hnr).2 h))
  have hmsgs_sub : forall C m1, LMem m1 (fnUpdate cfg.msgs target ((cfg.msgs target).erase (Msg.info y z)) C) ->
      LMem m1 (cfg.msgs C) := by
    intro C m1 hm1; by_cases hct : C = target
    . subst C; rw [fnUpdate_same] at hm1; exact erase_mem_of_ne hm1
    . rw [fnUpdate_ne _ hct] at hm1; exact hm1
  have hmsgs_ne : forall C m1, Not (m1 = Msg.info y z) ->
      (LMem m1 (fnUpdate cfg.msgs target ((cfg.msgs target).erase (Msg.info y z)) C) <-> LMem m1 (cfg.msgs C)) := by
    intro C m1 hne; by_cases hct : C = target
    . subst C; rw [fnUpdate_same]; exact Iff.intro erase_mem_of_ne (fun h => mem_erase_of_ne h hne)
    . rw [fnUpdate_ne _ hct]
  refine internal_erase_preserves_fullCfgInv hfull hact (Msg.info y z) cfg.releasedRefs (msAdd cfg.recvCnt y)
    (fun w hw => And.intro (hinv.rel_subset_deact w hw) (hinv.rel_internal_target w hw)) (fun _ h => h)
    (fun _ h _ => h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . intro w hw
    exact hinv.facts_active target _ w hact ((hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)).1 hw)
  . intro w hw; cases hw with
    | head => exact And.intro hi.2.2.1 hzt
    | tail _ hr => exact hinv.facts_created target _ w hact ((mem_incRecv_non_recv hfuncR (fun _ h => by cases h)).1 hr)
  . intro w hw
    exact hinv.facts_released target _ w hact ((hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)).1 hw)
  . intro w hw; exact (hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)).2 hw
  . intro a b; exact hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)
  . intro w n; exact hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)
  . intro w n hw; cases hw with | tail _ hr =>
    change LMem (Fact.received w n) (incRecv y Phi) at hr
    rw [mem_incRecv_iff hfuncR] at hr; by_cases hwy : w = y
    . subst hwy; exact And.intro hi.2.1 hyt
    . exact hinv.facts_recv target _ w n hact (hr.2 (fun _ h => hwy (Fact.received.inj h).1))
  . intro w n1 n2 h1 h2; cases h1 with | tail _ h1' => cases h2 with | tail _ h2' =>
    exact incRecv_functionalRecv hfuncR w n1 n2 h1' h2'
  . intro w hw; exact hinv.no_stored_unrel target _ w hact
      ((hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)).1 hw)
  . intro w hc ht hr n
    change Derives (Fact.created z :: incRecv y Phi) (Fact.received w n) <-> n = msAdd cfg.recvCnt y w
    rw [derives_recv_eq_of_mem_iff (fun m => by
      simp only [LMem, List.mem_cons]; exact Iff.intro (fun h => Or.elim h (fun h0 => by cases h0) id) Or.inr) n]
    have hcnt := (hinv.recv_eq_cnt target _ w hact hc ht hr (cfg.recvCnt w)).2 rfl
    exact @derives_recv_of_incRecv y w Phi hfuncR (cfg.recvCnt w) hcnt n
  . intro B w hbt _ ht _; have hne : Not (w = y) := fun h => by rw [h, hyt] at ht; exact hbt ht.symm
    dsimp only [msAdd]; simp only [hne, ite_false]
  . intro w hnw; have hne : Not (w = y) := fun h => by rw [h] at hnw; exact hnw hi.2.1
    dsimp only [msAdd]; simp only [hne, ite_false, (hfull.fresh_counts w hnw).2]
  . intro w hc ho ht; have hbal := hinv.count_balance w hc ho ht; dsimp only [msAdd]
    by_cases hwy : w = y
    . subst hwy; rw [hyt] at hbal; rw [hyt, fnUpdate_same]; simp only [ite_true]
      have he := countAlong_erase w hmsg; have ht1 : isAppOrInfoAlongB w (Msg.info w z) = true := by
        simp [isAppOrInfoAlongB]
      rw [ht1] at he; simp only [ite_true] at he; omega
    . simp only [hwy, ite_false]; by_cases hwt : w.target = target
      . rw [hwt] at hbal; rw [hwt, fnUpdate_same]; have he := countAlong_erase w hmsg
        have hf : isAppOrInfoAlongB w (Msg.info y z) = false := by
          simp [isAppOrInfoAlongB, beq_false_of_ne (fun h => hwy h.symm)]
        rw [hf] at he; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at he; rw [he]; exact hbal
      . rw [fnUpdate_ne _ hwt]; exact hbal
  . intro C s rs x hm' hsq; have h := (hinv.msgs_app C s rs (hmsgs_sub C _ hm')).2.1; rw [hsq] at h; exact h.2.1
  . intro C a b hm'; exact (hinv.msgs_info C a b (hmsgs_sub C _ hm')).2.2.2.2.2
  . intro B x n hm'; exact (hinv.msgs_release B x n (hmsgs_sub B _ hm')).2.2.2.2.1
  . intro B st a b hB hab hr hbt
    exact (hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)).2
      ((hfull.createdUsing_lifecycle B st a b hB hab).2.2.1 _ (by rw [hbt]; exact hact) hr)
  . intro C a b hm' hr hbt
    exact (hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)).2
      ((hfull.info_lifecycle C a b (hmsgs_sub C _ hm')).2.2.1 _ (by rw [hbt]; exact hact) hr)
  . intro w hd hr ht; cases hfull.deact_unrel_has_release w hd hr ht with | intro n hn =>
    exact Exists.intro n ((hmsgs_ne w.target _ (fun h => by cases h)).2 hn)
  . intro s rs w hm' hw ha
    have hzm := (hinv.msgs_app target s rs (erase_mem_of_ne hm')).2.2 w hw
    exact hzm.2.2.2.1 _ hact ((hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)).1 ha)
  . intro w hw hnd hwo hna
    have hna0 : Not (LMem (Fact.active w) Phi) := fun ha =>
      hna ((hphi'_non _ (fun h => by cases h) (fun _ h => by cases h)).2 ha)
    cases hfull.pending_has_app w _ hw hnd (by rw [hwo]; exact hact) hna0 with | intro s hs =>
    cases hs with | intro rs hrs =>
      rw [<- hwo]; exact Exists.intro s (Exists.intro rs (And.intro
        (mem_erase_of_ne hrs.1 (fun h => by cases h)) hrs.2))
  . intro z' hz'; cases hz' with
    | head =>
      refine And.intro (fun B st a hB haz => (hfull.createdUsing_lifecycle B st a z hB haz).2.1 target y hmsg)
        (fun C a hm' => by
          have hc := hil.2.2.2 C a (hmsgs_sub C _ hm')
          rw [hc.1, hc.2, fnUpdate_same] at hm'; exact not_mem_erase_of_count_eq_one hil.1 hm')
    | tail _ hr =>
      have hz0 := (mem_incRecv_non_recv hfuncR (fun _ h => by cases h)).1 hr
      have hzt' := (hinv.facts_created target _ z' hact hz0).2
      exact And.intro
        (fun B st a hB haz => (hfull.createdUsing_lifecycle B st a z' hB haz).1 _ (by rw [hzt']; exact hact) hz0)
        (fun C a hm' => (hfull.info_lifecycle C a z' (hmsgs_sub C _ hm')).2.1 _ (by rw [hzt']; exact hact) hz0)

/-- `Release` transition preserves `FullCfgInv`. -/
theorem release_preserves_fullCfgInv {cfg : Config} (hfull : FullCfgInv cfg)
    {x : Refob} {target : ActorId} {n : Nat} {Phi : KnowledgeSet}
    (hact : cfg.actors target = some (ActorState.mk ActorMode.idle Phi))
    (hxt : x.target = target)
    (hmsg : LMem (Msg.release x n) (cfg.msgs target))
    (hxrecv : Derives Phi (Fact.received x n)) :
    FullCfgInv (releaseCfg cfg x target n Phi) := by
  have hinv := hfull.cfgInv; have hr := hinv.msgs_release target x n hmsg
  have hu := hfull.unique_release target x n hmsg
  have hn_recv : n = cfg.recvCnt x := (hinv.recv_eq_cnt target _ x hact hr.2.1 hxt hr.2.2.2.2.1 n).1 hxrecv
  have hcnt0 : countAlong x (cfg.msgs target) = 0 := by
    have hbal := hinv.count_balance x hr.2.1 hr.2.2.2.2.2.1 (by rw [hxt, hact]; rfl)
    rw [hxt, <- hr.2.2.2.2.2.2, <- hn_recv] at hbal; omega
  have hno_app_x : forall C refs, Not (LMem (Msg.app (some x) refs) (cfg.msgs C)) := fun C refs hm => by
    have hma := hinv.msgs_app C (some x) refs hm
    have hpos : 0 < countAlong x (cfg.msgs C) := countAlong_pos_of_mem hm (by simp [isAppOrInfoAlongB])
    rw [<- hma.2.1.2.2, hxt, hcnt0] at hpos; exact Nat.lt_irrefl 0 hpos
  have hno_info_x : forall C z, Not (LMem (Msg.info x z) (cfg.msgs C)) := fun C z hm => by
    have hi := hinv.msgs_info C x z hm
    have hpos : 0 < countAlong x (cfg.msgs C) := countAlong_pos_of_mem hm (by simp [isAppOrInfoAlongB])
    rw [<- hi.2.2.2.1, hxt, hcnt0] at hpos; exact Nat.lt_irrefl 0 hpos
  let phi' : KnowledgeSet := Fact.released x :: Phi
  have hphi'_nr : forall f, Not (f = Fact.released x) -> (LMem f phi' <-> LMem f Phi) := fun f hne => by
    simp only [phi', LMem, List.mem_cons]; exact Iff.intro (fun h => Or.elim h (fun he => absurd he hne) id) Or.inr
  have hmsgs_sub : forall C m1, LMem m1 (fnUpdate cfg.msgs target ((cfg.msgs target).erase (Msg.release x n)) C) ->
      LMem m1 (cfg.msgs C) := by
    intro C m1 hm1; by_cases hct : C = target
    . subst C; rw [fnUpdate_same] at hm1; exact erase_mem_of_ne hm1
    . rw [fnUpdate_ne _ hct] at hm1; exact hm1
  refine internal_erase_preserves_fullCfgInv hfull hact (Msg.release x n) (x :: cfg.releasedRefs) cfg.recvCnt
    (fun w hw => by cases hw with
      | head => exact And.intro hr.2.2.2.1 (by rw [hxt, hact]; rfl)
      | tail _ ht => exact And.intro (hinv.rel_subset_deact w ht) (hinv.rel_internal_target w ht))
    (fun w hw => List.Mem.tail _ hw)
    (fun w hw hne => by cases hw with | head => exact absurd hxt hne | tail _ ht => exact ht)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . intro w hw; exact hinv.facts_active target _ w hact ((hphi'_nr _ (fun h => by cases h)).1 hw)
  . intro w hw; exact hinv.facts_created target _ w hact ((hphi'_nr _ (fun h => by cases h)).1 hw)
  . intro w hw; cases hw with
    | head => exact And.intro (List.Mem.head _) hxt
    | tail _ hl => have h := hinv.facts_released target _ w hact hl; exact And.intro (List.Mem.tail _ h.1) h.2
  . intro w hw; exact List.Mem.tail _ hw
  . intro a b; exact hphi'_nr _ (fun h => by cases h)
  . intro w m; exact hphi'_nr _ (fun h => by cases h)
  . intro w m hw; exact hinv.facts_recv target _ w m hact ((hphi'_nr _ (fun h => by cases h)).1 hw)
  . intro w n1 n2 h1 h2; cases h1 with
    | tail _ h1' => cases h2 with | tail _ h2' => exact hinv.func_recv target _ hact w n1 n2 h1' h2'
  . intro w hw; exact hinv.no_stored_unrel target _ w hact ((hphi'_nr _ (fun h => by cases h)).1 hw)
  . intro w hc ht hr' m
    have hnw : Not (LMem w cfg.releasedRefs) := fun h => hr' (List.Mem.tail _ h)
    rw [derives_recv_eq_of_mem_iff (fun k => hphi'_nr (Fact.received w k) (fun h => by cases h)) m]
    exact hinv.recv_eq_cnt target _ w hact hc ht hnw m
  . intro _ _ _ _ _ _; rfl
  . intro w hnw; exact (hfull.fresh_counts w hnw).2
  . intro w hc ho ht; have hbal := hinv.count_balance w hc ho ht
    by_cases hwt : w.target = target
    . rw [hwt] at hbal; rw [hwt, fnUpdate_same]; have he := countAlong_erase w hmsg
      have hf : isAppOrInfoAlongB w (Msg.release x n) = false := by simp [isAppOrInfoAlongB]
      rw [hf] at he; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at he; rw [he]; exact hbal
    . rw [fnUpdate_ne _ hwt]; exact hbal
  . intro C s rs w hm' hsq hmem; rw [hsq] at hm'
    cases hmem with
    | head => exact hno_app_x C rs (hmsgs_sub C _ hm')
    | tail _ ht => exact (hinv.msgs_app C (some w) rs (hmsgs_sub C _ hm')).2.1.2.1 ht
  . intro C a b hm' hmem; cases hmem with
    | head => exact hno_info_x C b (hmsgs_sub C _ hm')
    | tail _ ht => exact (hinv.msgs_info C a b (hmsgs_sub C _ hm')).2.2.2.2.2 ht
  . intro B w m hm' hmem; cases hmem with
    | head =>
      have hc := hu.2 B m (hmsgs_sub B _ hm'); rw [hc.1, hc.2, fnUpdate_same] at hm'
      exact not_mem_erase_of_count_eq_one hu.1 hm'
    | tail _ ht => exact (hinv.msgs_release B w m (hmsgs_sub B _ hm')).2.2.2.2.1 ht
  . intro B st a b hB hab hmem hbt
    cases hmem with
    | head => exact List.Mem.head _
    | tail _ ht =>
      exact List.Mem.tail _ ((hfull.createdUsing_lifecycle B st a b hB hab).2.2.1 _ (by rw [hbt]; exact hact) ht)
  . intro C a b hm' hmem hbt
    cases hmem with
    | head => exact List.Mem.head _
    | tail _ ht =>
      exact List.Mem.tail _ ((hfull.info_lifecycle C a b (hmsgs_sub C _ hm')).2.2.1 _ (by rw [hbt]; exact hact) ht)
  . intro w hd hr' ht
    have hne : Not (w = x) := fun h => hr' (by rw [h]; exact List.Mem.head _)
    have hwnr : Not (LMem w cfg.releasedRefs) := fun h => hr' (List.Mem.tail _ h)
    cases hfull.deact_unrel_has_release w hd hwnr ht with | intro m hm =>
    refine Exists.intro m ?_
    by_cases hwt : w.target = target
    . rw [hwt, fnUpdate_same]; exact mem_erase_of_ne (by rw [<- hwt]; exact hm) (fun h => hne (Msg.release.inj h).1)
    . rw [fnUpdate_ne _ hwt]; exact hm
  . intro s rs w hm' hw ha
    have hzm := (hinv.msgs_app target s rs (erase_mem_of_ne hm')).2.2 w hw
    exact hzm.2.2.2.1 _ hact ((hphi'_nr _ (fun h => by cases h)).1 ha)
  . intro w hw hnd hwo hna
    have hna0 : Not (LMem (Fact.active w) Phi) := fun ha => hna ((hphi'_nr _ (fun h => by cases h)).2 ha)
    cases hfull.pending_has_app w _ hw hnd (by rw [hwo]; exact hact) hna0 with | intro s hs =>
    cases hs with | intro rs hrs =>
      rw [<- hwo]
      exact Exists.intro s (Exists.intro rs (And.intro (mem_erase_of_ne hrs.1 (fun h => by cases h)) hrs.2))
  . intro z hz
    have hz0 := (hphi'_nr _ (fun h => by cases h)).1 hz
    have hzt := (hinv.facts_created target _ z hact hz0).2
    exact And.intro
      (fun B st a hB haz => (hfull.createdUsing_lifecycle B st a z hB haz).1 _ (by rw [hzt]; exact hact) hz0)
      (fun C a hm' => (hfull.info_lifecycle C a z (hmsgs_sub C _ hm')).2.1 _ (by rw [hzt]; exact hact) hz0)

/-- Single-step `Step` transition preserves `FullCfgInv` across all `14` DRL rules. -/
theorem step_preserves_fullCfgInv {cfg : Config} {ev : Event} {cfg' : Config}
    (hfull : FullCfgInv cfg) (hstep : Step cfg ev cfg') : FullCfgInv cfg' := by
  cases hstep with
  | spawn hact hc hx hy hne => exact spawn_preserves_fullCfgInv hfull hact hc hx hy hne
  | send hact hxo hxt hxact h1 h2 hnd hf hp =>
    exact send_preserves_fullCfgInv hfull hact hxo hxt hxact h1 h2 hnd hf hp
  | receive hact hm => exact receive_preserves_fullCfgInv hfull hact hm
  | idle hact => exact idle_preserves_fullCfgInv hfull hact
  | sendInfo hact hyo hyt _ hzt hcu => exact sendInfo_preserves_fullCfgInv hfull hact hyo hyt hzt hcu
  | info hact hyt _ hzt hm => exact info_preserves_fullCfgInv hfull hact hyt hzt hm
  | sendRelease hact hxo hxt hxact hxs hncu =>
    exact sendRelease_preserves_fullCfgInv hfull hact hxo hxt hxact hxs hncu
  | release hact _ hxt hm hxr => exact release_preserves_fullCfgInv hfull hact hxt hm hxr
  | compaction hact _ _ hcre hrel => exact compaction_preserves_fullCfgInv hfull hact hcre hrel
  | snapshot _ => exact snapshot_preserves_fullCfgInv hfull
  | inMsg hr hs h1 h2 h3 _ => exact inMsg_preserves_fullCfgInv hfull hr hs h1 h2 h3
  | outMsg hext _ => exact outMsg_preserves_fullCfgInv hfull hext
  | releaseOut hext _ => exact releaseOut_preserves_fullCfgInv hfull hext
  | infoOut hext _ => exact infoOut_preserves_fullCfgInv hfull hext

/-- Multi-step `StepStar` preserves `FullCfgInv`. -/
theorem stepStar_preserves_fullCfgInv {cfg cfg' : Config}
    (hfull : FullCfgInv cfg) (hstar : StepStar cfg cfg') : FullCfgInv cfg' := by
  induction hstar with
  | refl => exact hfull
  | tail _ hstep ih => exact step_preserves_fullCfgInv ih hstep

/-- Every reachable configuration satisfies `FullCfgInv`. -/
theorem reachable_fullCfgInv {cfg : Config} (hreach : Reachable cfg) : FullCfgInv cfg := by
  cases hreach with | intro cfg0 h =>
  exact stepStar_preserves_fullCfgInv (init_fullCfgInv h.1) h.2

/-- Every reachable configuration satisfies `CfgInv`. -/
theorem reachable_cfgInv {cfg : Config} (hreach : Reachable cfg) : CfgInv cfg :=
  (reachable_fullCfgInv hreach).cfgInv

/-- Every configuration along a valid execution satisfies `FullCfgInv`. -/
theorem exec_fullCfgInv (E : Exec) {t : Nat} (ht : t <= E.len) : FullCfgInv (E.cfgAt t) :=
  reachable_fullCfgInv (exec_cfgAt_reachable E ht)

/-- Every configuration along a valid execution satisfies `CfgInv`. -/
theorem exec_cfgInv (E : Exec) {t : Nat} (ht : t <= E.len) : CfgInv (E.cfgAt t) :=
  (exec_fullCfgInv E ht).cfgInv

/-- Generic execution monotonicity from a single-step `Step` monotonicity lemma. -/
theorem exec_step_lift (E : Exec) (P : Config -> Config -> Prop)
    (hrefl : forall c, P c c) (htrans : forall c1 c2 c3, P c1 c2 -> P c2 c3 -> P c1 c3)
    (hstep : forall c1 ev c2, Step c1 ev c2 -> P c1 c2)
    {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) : P (E.cfgAt t1) (E.cfgAt t2) := by
  induction t2 with
  | zero => cases Nat.eq_zero_of_le_zero h12; exact hrefl _
  | succ k ih =>
    cases Nat.lt_or_eq_of_le h12 with
    | inl hlt =>
      exact htrans _ _ _ (ih (Nat.lt_succ_iff.1 hlt) (Nat.le_of_lt h2)) (hstep _ _ _ (E.step_ok k h2))
    | inr heq => rw [<- heq]; exact hrefl _

/-- `createdRefs` grows monotonically along executions. -/
theorem exec_createdRefs_mono (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) :
    forall w, LMem w (E.cfgAt t1).createdRefs -> LMem w (E.cfgAt t2).createdRefs :=
  exec_step_lift E (fun c1 c2 => forall w, LMem w c1.createdRefs -> LMem w c2.createdRefs)
    (fun _ _ h => h) (fun _ _ _ h1 h2 w hw => h2 w (h1 w hw)) (fun _ _ _ hs w hw => by
      cases hs with
      | spawn => exact List.Mem.tail _ (List.Mem.tail _ hw)
      | send => exact List.mem_append.2 (Or.inr hw)
      | inMsg => exact List.mem_append.2 (Or.inr hw)
      | _ => exact hw) h12 h2

/-- `deactivatedRefs` grows monotonically along executions. -/
theorem exec_deactivatedRefs_mono (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) :
    forall w, LMem w (E.cfgAt t1).deactivatedRefs -> LMem w (E.cfgAt t2).deactivatedRefs :=
  exec_step_lift E (fun c1 c2 => forall w, LMem w c1.deactivatedRefs -> LMem w c2.deactivatedRefs)
    (fun _ _ h => h) (fun _ _ _ h1 h2 w hw => h2 w (h1 w hw)) (fun _ _ _ hs w hw => by
      cases hs with | sendRelease => exact List.Mem.tail _ hw | _ => exact hw) h12 h2

/-- `releasedRefs` grows monotonically along executions. -/
theorem exec_releasedRefs_mono (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) :
    forall w, LMem w (E.cfgAt t1).releasedRefs -> LMem w (E.cfgAt t2).releasedRefs :=
  exec_step_lift E (fun c1 c2 => forall w, LMem w c1.releasedRefs -> LMem w c2.releasedRefs)
    (fun _ _ h => h) (fun _ _ _ h1 h2 w hw => h2 w (h1 w hw)) (fun _ _ _ hs w hw => by
      cases hs with | release => exact List.Mem.tail _ hw | _ => exact hw) h12 h2

/-- External actor set `chi` grows monotonically along executions. -/
theorem exec_chi_mono (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) :
    forall A, LMem A (E.cfgAt t1).chi -> LMem A (E.cfgAt t2).chi :=
  exec_step_lift E (fun c1 c2 => forall A, LMem A c1.chi -> LMem A c2.chi)
    (fun _ _ h => h) (fun _ _ _ h1 h2 A hA => h2 A (h1 A hA)) (fun _ _ _ hs A hA => by
      cases hs with | inMsg => exact List.mem_append.2 (Or.inr hA) | _ => exact hA) h12 h2

/-- Exposed receptionist set `rho` grows monotonically along executions. -/
theorem exec_rho_mono (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) :
    forall A, LMem A (E.cfgAt t1).rho -> LMem A (E.cfgAt t2).rho :=
  exec_step_lift E (fun c1 c2 => forall A, LMem A c1.rho -> LMem A c2.rho)
    (fun _ _ h => h) (fun _ _ _ h1 h2 A hA => h2 A (h1 A hA)) (fun _ _ _ hs A hA => by
      cases hs with | outMsg => exact List.mem_append.2 (Or.inr hA) | _ => exact hA) h12 h2

/-- `usedActors` grows monotonically along executions. -/
theorem exec_usedActors_mono (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) :
    forall A, LMem A (E.cfgAt t1).usedActors -> LMem A (E.cfgAt t2).usedActors :=
  exec_step_lift E (fun c1 c2 => forall A, LMem A c1.usedActors -> LMem A c2.usedActors)
    (fun _ _ h => h) (fun _ _ _ h1 h2 A hA => h2 A (h1 A hA)) (fun _ _ _ hs A hA => by
      cases hs with
      | spawn => exact List.Mem.tail _ hA
      | inMsg => exact List.mem_append.2 (Or.inr hA)
      | _ => exact hA) h12 h2

/-- Once allocated as an internal actor, `A` remains allocated in `actors`. -/
theorem exec_actors_some_mono (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) :
    forall A, ((E.cfgAt t1).actors A).isSome = true -> ((E.cfgAt t2).actors A).isSome = true :=
  exec_step_lift E (fun c1 c2 => forall A, (c1.actors A).isSome = true -> (c2.actors A).isSome = true)
    (fun _ _ h => h) (fun _ _ _ h1 h2 A hA => h2 A (h1 A hA)) (fun _ _ _ hs A hA => by
      cases hs with
      | spawn hact =>
        dsimp only [spawnCfg]
        exact (isSome_fnUpdate_same ..).2 (Or.inr ((isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ A).2 hA))
      | send hact => exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ A).2 hA
      | receive hact => exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ A).2 hA
      | idle hact => exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ A).2 hA
      | sendInfo hact => exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ A).2 hA
      | info hact => exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ A).2 hA
      | sendRelease hact => exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ A).2 hA
      | release hact => exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ A).2 hA
      | compaction hact => exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ A).2 hA
      | _ => exact hA) h12 h2

/-- An allocated internal actor never appears in `chi`, and an external actor never becomes internal. -/
theorem exec_actors_not_chi (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len)
    {A : ActorId} (hA : ((E.cfgAt t1).actors A).isSome = true) : Not (LMem A (E.cfgAt t2).chi) :=
  (exec_cfgInv E h2).disjoint_chi A (exec_actors_some_mono E h12 h2 A hA)

/-- Cumulative send counter grows monotonically along executions. -/
theorem exec_sentCnt_mono (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) :
    forall w, (E.cfgAt t1).sentCnt w <= (E.cfgAt t2).sentCnt w :=
  exec_step_lift E (fun c1 c2 => forall w, c1.sentCnt w <= c2.sentCnt w)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ h1 h2 w => Nat.le_trans (h1 w) (h2 w))
    (fun _ _ _ hs w => by
      cases hs with
      | send => dsimp only [sendCfg, msAdd]; split <;> omega
      | sendInfo => dsimp only [sendInfoCfg, msAdd]; split <;> omega
      | _ => exact Nat.le_refl _) h12 h2

/-- Cumulative receive counter grows monotonically along executions. -/
theorem exec_recvCnt_mono (E : Exec) {t1 t2 : Nat} (h12 : t1 <= t2) (h2 : t2 <= E.len) :
    forall w, (E.cfgAt t1).recvCnt w <= (E.cfgAt t2).recvCnt w :=
  exec_step_lift E (fun c1 c2 => forall w, c1.recvCnt w <= c2.recvCnt w)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ h1 h2 w => Nat.le_trans (h1 w) (h2 w))
    (fun _ _ _ hs w => by
      cases hs with
      | receive =>
        rename_i _ src _ _ _ _ _; cases src with
        | none => exact Nat.le_refl _
        | some x => dsimp only [receiveCfg, msAdd]; by_cases h : w = x <;> simp [h]
      | info => dsimp only [infoCfg, msAdd]; split <;> omega
      | _ => exact Nat.le_refl _) h12 h2

end FullPreservation

/-! ## Section 3: Trace Message Counters and DRL Structural Lemmas (Lemmas 4.1-4.3) -/

section StructuralLemmas

/-- Single-step increment to the cumulative sends along `x`. -/
def stepSentDelta (x : Refob) : Event -> Nat
  | .send y _ _ _ _ _ => if x == y then 1 else 0
  | .sendInfo y _ _ _ _ => if x == y then 1 else 0
  | _ => 0

/-- Single-step increment to the cumulative receives along `x`. -/
def stepRecvDelta (x : Refob) : Event -> Nat
  | .receive (some y) _ _ => if x == y then 1 else 0
  | .info y _ _ _ => if x == y then 1 else 0
  | _ => 0

/-- Total messages sent along `x` up to time `t` in execution `E`. -/
def sentAlong (E : Exec) : Nat -> Refob -> Nat
  | 0, _ => 0
  | t + 1, x => sentAlong E t x + stepSentDelta x (E.evAt t)

/-- Total messages received along `x` up to time `t` in execution `E`. -/
def recvAlong (E : Exec) : Nat -> Refob -> Nat
  | 0, _ => 0
  | t + 1, x => recvAlong E t x + stepRecvDelta x (E.evAt t)

/-- Single-step update equation for `sentCnt`. -/
theorem step_sentCnt_eq {cfg cfg' : Config} {ev : Event} (hs : Step cfg ev cfg') (x : Refob) :
    cfg'.sentCnt x = cfg.sentCnt x + stepSentDelta x ev := by
  cases hs with
  | send => dsimp only [sendCfg, msAdd, stepSentDelta]; split <;> rename_i h <;> simp [h]
  | sendInfo => dsimp only [sendInfoCfg, msAdd, stepSentDelta]; split <;> rename_i h <;> simp [h]
  | _ => rfl

/-- Single-step update equation for `recvCnt`. -/
theorem step_recvCnt_eq {cfg cfg' : Config} {ev : Event} (hs : Step cfg ev cfg') (x : Refob) :
    cfg'.recvCnt x = cfg.recvCnt x + stepRecvDelta x ev := by
  cases hs with
  | @receive src _ _ _ _ _ =>
    cases src with
    | none => rfl
    | some y => dsimp only [receiveCfg, msAdd, stepRecvDelta]; by_cases h : x = y <;> simp [h]
  | info => dsimp only [infoCfg, msAdd, stepRecvDelta]; split <;> rename_i h <;> simp [h]
  | _ => rfl

/-- Configuration `sentCnt` equals the execution prefix sum `sentAlong`. -/
theorem exec_sentCnt_eq_sentAlong (E : Exec) {t : Nat} (ht : t <= E.len) (x : Refob) :
    (E.cfgAt t).sentCnt x = sentAlong E t x := by
  induction t with
  | zero =>
    cases E.init_ok with | intro _ h1 =>
    cases h1 with | intro _ h2 =>
    cases h2 with | intro _ h3 =>
    cases h3 with | intro _ h4 =>
    cases h4 with | intro _ h5 =>
    rw [h5.2]; rfl
  | succ k ih =>
    rw [step_sentCnt_eq (E.step_ok k ht) x, ih (Nat.le_of_lt ht), sentAlong]

/-- Configuration `recvCnt` equals the execution prefix sum `recvAlong`. -/
theorem exec_recvCnt_eq_recvAlong (E : Exec) {t : Nat} (ht : t <= E.len) (x : Refob) :
    (E.cfgAt t).recvCnt x = recvAlong E t x := by
  induction t with
  | zero =>
    cases E.init_ok with | intro _ h1 =>
    cases h1 with | intro _ h2 =>
    cases h2 with | intro _ h3 =>
    cases h3 with | intro _ h4 =>
    cases h4 with | intro _ h5 =>
    rw [h5.2]; rfl
  | succ k ih =>
    rw [step_recvCnt_eq (E.step_ok k ht) x, ih (Nat.le_of_lt ht), recvAlong]

/-- Lemma 4.1: any in-flight `app`, `info`, or `release` message along `x` has `x` created and unreleased. -/
theorem lemma4_1_msg_unreleased_or_null {cfg : Config} (hreach : Reachable cfg) (B : ActorId) (m : Msg)
    (hm : LMem m (cfg.msgs B)) :
    match m with
    | .app (some x) _ => LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) /\ x.target = B
    | .app none _ => LMem B cfg.rho
    | .info y _ => LMem y cfg.createdRefs /\ Not (LMem y cfg.releasedRefs) /\ y.target = B
    | .release x _ => LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) /\ x.target = B := by
  have hinv := reachable_cfgInv hreach
  cases m with
  | app s rs =>
    cases s with
    | none => exact (hinv.msgs_app B none rs hm).2.1
    | some x => exact (hinv.msgs_app B (some x) rs hm).2.1
  | info y z =>
    have hi := hinv.msgs_info B y z hm
    exact And.intro hi.2.1 (And.intro hi.2.2.2.2.2 hi.2.2.2.1)
  | release x n =>
    have hr := hinv.msgs_release B x n hm
    exact And.intro hr.2.1 (And.intro hr.2.2.2.2.1 hr.2.2.1)

/-- Lemma 4.1 (count form): `0 < countAlong x (cfg.msgs B)` forces `x` created and unreleased. -/
theorem lemma4_1_unreleased_of_along {cfg : Config} (hreach : Reachable cfg) {B : ActorId} {x : Refob}
    (hpos : 0 < countAlong x (cfg.msgs B)) :
    LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) /\ x.target = B := by
  have hinv := reachable_cfgInv hreach
  unfold countAlong at hpos
  cases hf : (cfg.msgs B).filter (isAppOrInfoAlongB x) with
  | nil => rw [hf] at hpos; cases hpos
  | cons m _ =>
    have hmem : LMem m ((cfg.msgs B).filter (isAppOrInfoAlongB x)) := by rw [hf]; exact List.Mem.head _
    rw [LMem, List.mem_filter] at hmem
    cases m with
    | app s rs =>
      cases s with
      | none => simp [isAppOrInfoAlongB] at hmem
      | some w =>
        have hw : w = x := beq_iff_eq.1 hmem.2; subst hw
        exact (hinv.msgs_app B (some w) rs hmem.1).2.1
    | info y z =>
      have hy : y = x := beq_iff_eq.1 hmem.2; subst hy
      have hi := hinv.msgs_info B y z hmem.1
      exact And.intro hi.2.1 (And.intro hi.2.2.2.2.2 hi.2.2.2.1)
    | release _ _ => simp [isAppOrInfoAlongB] at hmem

/-- Single-step preservation of stored `Created` + `releasedRefs` implying stored `Released`. -/
private theorem created_released_has_fact_step {cfg cfg' : Config} {ev : Event}
    (hfull : FullCfgInv cfg) (hstep : Step cfg ev cfg')
    (ih : forall x st, cfg.actors x.target = some st ->
      LMem (Fact.created x) st.ks -> LMem x cfg.releasedRefs -> LMem (Fact.released x) st.ks) :
    forall x st', cfg'.actors x.target = some st' ->
      LMem (Fact.created x) st'.ks -> LMem x cfg'.releasedRefs -> LMem (Fact.released x) st'.ks := by
  intro x st' ht' hc' hrel
  have hinv := hfull.cfgInv
  cases hstep with
  | @spawn _ _ parent child Phi hact hc _ _ _ =>
    dsimp only [spawnCfg] at ht' hrel
    have hcre : LMem x cfg.createdRefs := hinv.deact_subset x (hinv.rel_subset_deact x hrel)
    have hne_c : Not (x.target = child) := fun heq => by
      apply hc
      cases (hinv.refs_endpoints x hcre).2 with
      | inl his =>
        cases h0 : cfg.actors x.target with
        | none => rw [h0] at his; cases his
        | some st0 => rw [<- heq]; exact hinv.actors_used x.target st0 h0
      | inr hchi => rw [<- heq]; exact hinv.chi_used x.target hchi
    rw [fnUpdate_ne _ hne_c] at ht'
    by_cases hp : x.target = parent
    . rw [hp, fnUpdate_same, Option.some.injEq] at ht'; subst st'
      cases hc' with
      | tail _ hcPhi => exact List.Mem.tail _ (ih x _ (by rw [hp]; exact hact) hcPhi hrel)
    . rw [fnUpdate_ne _ hp] at ht'; exact ih x st' ht' hc' hrel
  | @send x0 ys zToks sender target cs Phi hact _ _ _ _ _ _ _ _ =>
    dsimp only [sendCfg] at ht' hrel
    by_cases hs : x.target = sender
    . rw [hs, fnUpdate_same, Option.some.injEq] at ht'; subst st'
      simp only [LMem, List.mem_append, List.mem_map] at hc'
      have hcPhi : LMem (Fact.created x) Phi := by
        cases hc' with
        | inl hl => cases hl with | intro _ h => cases h.2
        | inr hr =>
          exact ((mem_incSent_iff (hinv.func_sent sender _ hact)).1 hr).2 (fun _ h => by cases h)
      have hrPhi := ih x _ (by rw [hs]; exact hact) hcPhi hrel
      exact List.mem_append.2 (Or.inr
        ((mem_incSent_iff (hinv.func_sent sender _ hact)).2
          (And.intro (fun _ h => by cases h) (fun _ => hrPhi))))
    . rw [fnUpdate_ne _ hs] at ht'; exact ih x st' ht' hc' hrel
  | @receive src actor refs Phi hact _ =>
    dsimp only [receiveCfg] at ht' hrel
    by_cases ha : x.target = actor
    . rw [ha, fnUpdate_same, Option.some.injEq] at ht'; subst st'
      simp only [LMem, List.mem_append, List.mem_map] at hc'
      have hcPhi : LMem (Fact.created x) Phi := by
        cases hc' with
        | inl hl => cases hl with | intro _ h => cases h.2
        | inr hr =>
          cases src with
          | none => exact hr
          | some y => exact ((mem_incRecv_iff (hinv.func_recv actor _ hact)).1 hr).2 (fun _ h => by cases h)
      have hrPhi := ih x _ (by rw [ha]; exact hact) hcPhi hrel
      cases src with
      | none => exact List.mem_append.2 (Or.inr hrPhi)
      | some y =>
        exact List.mem_append.2 (Or.inr
          ((mem_incRecv_iff (hinv.func_recv actor _ hact)).2
            (And.intro (fun _ h => by cases h) (fun _ => hrPhi))))
    . rw [fnUpdate_ne _ ha] at ht'; exact ih x st' ht' hc' hrel
  | @idle actor Phi hact =>
    dsimp only [idleCfg] at ht' hrel
    by_cases ha : x.target = actor
    . rw [ha, fnUpdate_same, Option.some.injEq] at ht'; subst st'
      exact ih x (ActorState.mk ActorMode.busy Phi) (by rw [ha]; exact hact) hc' hrel
    . rw [fnUpdate_ne _ ha] at ht'; exact ih x st' ht' hc' hrel
  | @sendInfo y z sender _ _ Phi hact _ _ _ _ _ =>
    dsimp only [sendInfoCfg] at ht' hrel
    by_cases hs : x.target = sender
    . rw [hs, fnUpdate_same, Option.some.injEq] at ht'; subst st'
      have hf0 := hinv.func_sent sender _ hact
      have hf : FunctionalSent (stripCreatedUsing y z Phi) :=
        fun w n1 n2 h1 h2 => hf0 w n1 n2 (mem_stripCreatedUsing_iff.1 h1).1 (mem_stripCreatedUsing_iff.1 h2).1
      have hcPhi : LMem (Fact.created x) Phi := by
        have h1 := ((mem_incSent_iff hf).1 hc').2 (fun _ h => by cases h)
        exact (mem_stripCreatedUsing_iff.1 h1).1
      have hrPhi := ih x _ (by rw [hs]; exact hact) hcPhi hrel
      exact (mem_incSent_iff hf).2 (And.intro (fun _ h => by cases h)
        (fun _ => mem_stripCreatedUsing_iff.2 (And.intro hrPhi (fun h => by cases h))))
    . rw [fnUpdate_ne _ hs] at ht'; exact ih x st' ht' hc' hrel
  | @info y z _ target Phi hact _ _ hzt hm =>
    dsimp only [infoCfg] at ht' hrel
    by_cases htgt : x.target = target
    . rw [htgt, fnUpdate_same, Option.some.injEq] at ht'; subst st'
      have hf := hinv.func_recv target _ hact
      cases hc' with
      | head =>
        exact List.Mem.tail _ ((mem_incRecv_iff hf).2 (And.intro (fun _ h => by cases h)
          (fun _ => (hfull.info_lifecycle target y x hm).2.2.1 _ (by rw [hzt]; exact hact) hrel)))
      | tail _ hcInc =>
        have hcPhi : LMem (Fact.created x) Phi :=
          ((mem_incRecv_iff hf).1 hcInc).2 (fun _ h => by cases h)
        exact List.Mem.tail _ ((mem_incRecv_iff hf).2 (And.intro (fun _ h => by cases h)
          (fun _ => ih x _ (by rw [htgt]; exact hact) hcPhi hrel)))
    . rw [fnUpdate_ne _ htgt] at ht'; exact ih x st' ht' hc' hrel
  | @sendRelease x0 sender _ _ Phi hact _ _ _ _ _ =>
    dsimp only [sendReleaseCfg] at ht' hrel
    by_cases hs : x.target = sender
    . rw [hs, fnUpdate_same, Option.some.injEq] at ht'; subst st'
      have hcPhi := (mem_stripActiveAndSent_iff.1 hc').1
      have hrPhi := ih x _ (by rw [hs]; exact hact) hcPhi hrel
      exact mem_stripActiveAndSent_iff.2
        (And.intro hrPhi (And.intro (fun h => by cases h) (fun _ h => by cases h)))
    . rw [fnUpdate_ne _ hs] at ht'; exact ih x st' ht' hc' hrel
  | @release x0 _ target _ Phi hact _ hxt _ _ =>
    dsimp only [releaseCfg] at ht' hrel
    by_cases hxeq : x = x0
    . subst hxeq; rw [hxt, fnUpdate_same, Option.some.injEq] at ht'; subst st'
      exact List.Mem.head _
    . have hrel0 : LMem x cfg.releasedRefs := by
        cases hrel with
        | head => exact absurd rfl hxeq
        | tail _ hr => exact hr
      by_cases htgt : x.target = target
      . rw [htgt, fnUpdate_same, Option.some.injEq] at ht'; subst st'
        cases hc' with
        | tail _ hcPhi => exact List.Mem.tail _ (ih x _ (by rw [htgt]; exact hact) hcPhi hrel0)
      . rw [fnUpdate_ne _ htgt] at ht'; exact ih x st' ht' hc' hrel0
  | @compaction x0 _ target Phi hact _ _ _ _ =>
    dsimp only [compactionCfg] at ht' hrel
    by_cases htgt : x.target = target
    . rw [htgt, fnUpdate_same, Option.some.injEq] at ht'; subst st'
      have hm := mem_stripCompacted_iff.1 hc'
      have hne : Not (x = x0) := fun heq => hm.2.1 (by rw [heq])
      have hrPhi := ih x _ (by rw [htgt]; exact hact) hm.1 hrel
      exact mem_stripCompacted_iff.2 (And.intro hrPhi (And.intro (fun h => by cases h)
        (And.intro (fun h => hne (Fact.released.inj h)) (fun _ h => by cases h))))
    . rw [fnUpdate_ne _ htgt] at ht'; exact ih x st' ht' hc' hrel
  | snapshot _ => exact ih x st' ht' hc' hrel
  | inMsg _ _ _ _ _ _ => exact ih x st' ht' hc' hrel
  | outMsg _ _ => exact ih x st' ht' hc' hrel
  | releaseOut _ _ => exact ih x st' ht' hc' hrel
  | infoOut _ _ => exact ih x st' ht' hc' hrel

/-- In any reachable configuration, stored `Created(x)` plus `x in releasedRefs` implies stored `Released(x)`. -/
theorem created_released_has_fact {cfg : Config} (hreach : Reachable cfg) {x : Refob} {st : ActorState}
    (htgt : cfg.actors x.target = some st) (hc : LMem (Fact.created x) st.ks)
    (hrel : LMem x cfg.releasedRefs) : LMem (Fact.released x) st.ks := by
  cases hreach with | intro cfg0 h =>
  have hin : forall {c}, StepStar cfg0 c ->
      forall x st, c.actors x.target = some st ->
        LMem (Fact.created x) st.ks -> LMem x c.releasedRefs -> LMem (Fact.released x) st.ks := by
    intro c hstar
    induction hstar with
    | refl =>
      intro y st0 _ _ hrel0
      cases h.1 with | intro r hr =>
      cases hr with | intro e he =>
      cases he with | intro xt hxt =>
      cases hxt with | intro yt hyt =>
      rw [hyt.2.2] at hrel0; cases hrel0
    | @tail c1 c2 c3 hs0 hstep ih =>
      exact created_released_has_fact_step
        (reachable_fullCfgInv (Exists.intro cfg0 (And.intro h.1 hs0)))
        hstep ih
  exact hin h.2 x st htgt hc hrel

/-- Lemma 4.2 (`CreatedUsing`): stored `CreatedUsing(y, z)` at `A` gives ownership, targets, and `Active(y)`. -/
theorem lemma4_2_createdUsing {cfg : Config} (hreach : Reachable cfg) {A : ActorId} {st : ActorState}
    {y z : Refob} (hA : cfg.actors A = some st) (hyz : LMem (Fact.createdUsing y z) st.ks) :
    y.owner = A /\ y.target = z.target /\ LMem y cfg.createdRefs /\
      LMem z cfg.createdRefs /\ LMem (Fact.active y) st.ks := by
  have h := (reachable_cfgInv hreach).facts_createdUsing A st y z hA hyz
  exact And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.1 (And.intro h.2.1 h.2.2.2.2)))

/-- Lemma 4.2 (`Created`, stored): stored `Fact.created x` at `A` gives `x.target = A` and `LMem x createdRefs`. -/
theorem lemma4_2_created_mem {cfg : Config} (hreach : Reachable cfg) {A : ActorId} {st : ActorState}
    {x : Refob} (hA : cfg.actors A = some st) (hx : LMem (Fact.created x) st.ks) :
    LMem x cfg.createdRefs /\ x.target = A :=
  (reachable_cfgInv hreach).facts_created A st x hA hx

/-- Lemma 4.2 (`Created`, derived): derived `Created(x)` at `A` gives `LMem x createdRefs` and either
    `x.target = A` or a witness `CreatedUsing(y, x)` stored at `A`. -/
theorem lemma4_2_derives_created {cfg : Config} (hreach : Reachable cfg) {A : ActorId} {st : ActorState}
    {x : Refob} (hA : cfg.actors A = some st) (hx : Derives st.ks (Fact.created x)) :
    LMem x cfg.createdRefs /\
      (x.target = A \/ Exists fun y => y.owner = A /\ y.target = x.target /\
        LMem (Fact.createdUsing y x) st.ks) := by
  cases hx with
  | inl hc =>
    have h := lemma4_2_created_mem hreach hA hc
    exact And.intro h.1 (Or.inl h.2)
  | inr hcu =>
    cases hcu with | intro y hy =>
    have h := lemma4_2_createdUsing hreach hA hy
    exact And.intro h.2.2.2.1 (Or.inr (Exists.intro y (And.intro h.1 (And.intro h.2.1 hy))))

/-- Lemma 4.2 (`Released`): stored `Fact.released x` at `A` gives `x.target = A` and `LMem x releasedRefs`. -/
theorem lemma4_2_released {cfg : Config} (hreach : Reachable cfg) {A : ActorId} {st : ActorState}
    {x : Refob} (hA : cfg.actors A = some st) (hx : LMem (Fact.released x) st.ks) :
    LMem x cfg.releasedRefs /\ x.target = A :=
  (reachable_cfgInv hreach).facts_released A st x hA hx

/-- Lemma 4.2 (`Unreleased`, stored): stored `Created(x)` without `Released(x)` at `A` gives
    `LMem x createdRefs`, `Not (LMem x releasedRefs)`, and `x.target = A`. -/
theorem lemma4_2_stored_unreleased {cfg : Config} (hreach : Reachable cfg) {A : ActorId} {st : ActorState}
    {x : Refob} (hA : cfg.actors A = some st)
    (hc : LMem (Fact.created x) st.ks) (hnr : Not (LMem (Fact.released x) st.ks)) :
    LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) /\ x.target = A := by
  have hcm := lemma4_2_created_mem hreach hA hc
  exact And.intro hcm.1 (And.intro (fun hrel =>
    hnr (created_released_has_fact hreach (by rw [hcm.2]; exact hA) hc hrel)) hcm.2)

/-- Lemma 4.2 (`Unreleased`, derived at target): `Derives st.ks (Fact.unreleased x)` at `x.target = A`
    implies `x` is created and not yet released. -/
theorem lemma4_2_derives_unreleased {cfg : Config} (hreach : Reachable cfg) {A : ActorId} {st : ActorState}
    {x : Refob} (hA : cfg.actors A = some st) (hxt : x.target = A)
    (hx : Derives st.ks (Fact.unreleased x)) :
    LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) := by
  have hdc := lemma4_2_derives_created hreach hA hx.1
  refine And.intro hdc.1 (fun hrel => hx.2 ?_)
  cases hx.1 with
  | inl hc => exact created_released_has_fact hreach (by rw [hxt]; exact hA) hc hrel
  | inr hcu =>
    cases hcu with | intro y hy =>
    exact ((reachable_fullCfgInv hreach).createdUsing_lifecycle A st y x hA hy).2.2.1 st
      (by rw [hxt]; exact hA) hrel

/-- Single-step knowledge relation for idle actor `A` without `info` or `release` deliveries. -/
private theorem step_idle_compactionStep {cfg cfg' : Config} {ev : Event} {A : ActorId}
    {Phi1 Phi2 : KnowledgeSet} (hinv : CfgInv cfg) (hstep : Step cfg ev cfg')
    (hno1 : forall y z o, Not (ev = Event.info y z o A))
    (hno2 : forall x o n, Not (ev = Event.release x o A n))
    (hA1 : cfg.actors A = some (ActorState.mk ActorMode.idle Phi1))
    (hA2 : cfg'.actors A = some (ActorState.mk ActorMode.idle Phi2)) :
    Phi2 = Phi1 \/ CompactionStep Phi1 Phi2 := by
  cases hstep with
  | @spawn _ _ parent child _ hact hc _ _ _ =>
    dsimp only [spawnCfg] at hA2
    have hnc : Not (A = child) := fun h => by
      subst h; exact absurd (hinv.actors_used _ _ hA1) hc
    have hnp : Not (A = parent) := fun h => by rw [h, hact] at hA1; cases hA1
    rw [fnUpdate_ne _ hnc, fnUpdate_ne _ hnp, hA1] at hA2
    exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | @send _ _ _ sender _ _ _ hact _ _ _ _ _ _ _ _ =>
    dsimp only [sendCfg] at hA2
    have hnp : Not (A = sender) := fun h => by rw [h, hact] at hA1; cases hA1
    rw [fnUpdate_ne _ hnp, hA1] at hA2
    exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | @receive _ actor _ _ _ _ =>
    dsimp only [receiveCfg] at hA2
    by_cases ha : A = actor
    . rw [ha, fnUpdate_same] at hA2; cases hA2
    . rw [fnUpdate_ne _ ha, hA1] at hA2
      exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | @idle actor _ hact =>
    dsimp only [idleCfg] at hA2
    have hnp : Not (A = actor) := fun h => by rw [h, hact] at hA1; cases hA1
    rw [fnUpdate_ne _ hnp, hA1] at hA2
    exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | @sendInfo _ _ sender _ _ _ hact _ _ _ _ _ =>
    dsimp only [sendInfoCfg] at hA2
    have hnp : Not (A = sender) := fun h => by rw [h, hact] at hA1; cases hA1
    rw [fnUpdate_ne _ hnp, hA1] at hA2
    exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | @info y z owner tgt _ _ _ _ _ _ =>
    by_cases hat : A = tgt
    . have hc := hno1 y z owner; rw [hat] at hc; exact absurd rfl hc
    . dsimp only [infoCfg] at hA2; rw [fnUpdate_ne _ hat, hA1] at hA2
      exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | @sendRelease _ sender _ _ _ hact _ _ _ _ _ =>
    dsimp only [sendReleaseCfg] at hA2
    have hnp : Not (A = sender) := fun h => by rw [h, hact] at hA1; cases hA1
    rw [fnUpdate_ne _ hnp, hA1] at hA2
    exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | @release x owner tgt n _ _ _ _ _ _ =>
    by_cases hat : A = tgt
    . have hc := hno2 x owner n; rw [hat] at hc; exact absurd rfl hc
    . dsimp only [releaseCfg] at hA2; rw [fnUpdate_ne _ hat, hA1] at hA2
      exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | @compaction x _ tgt _ hact _ _ hcre hrel =>
    by_cases hat : A = tgt
    . rw [hat] at hA1; dsimp only [compactionCfg] at hA2; rw [hat, fnUpdate_same] at hA2
      rw [hA1] at hact; cases Option.some.inj hact; cases Option.some.inj hA2
      exact Or.inr (CompactionStep.compact x Phi1 hcre hrel)
    . dsimp only [compactionCfg] at hA2; rw [fnUpdate_ne _ hat, hA1] at hA2
      exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | snapshot _ => rw [hA1] at hA2; exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | inMsg _ _ _ _ _ _ =>
    dsimp only [inMsgCfg] at hA2; rw [hA1] at hA2
    exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | outMsg _ _ =>
    dsimp only [outMsgCfg] at hA2; rw [hA1] at hA2
    exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | releaseOut _ _ =>
    change cfg.actors A = some (ActorState.mk ActorMode.idle Phi2) at hA2
    rw [hA1] at hA2; exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm
  | infoOut _ _ =>
    change cfg.actors A = some (ActorState.mk ActorMode.idle Phi2) at hA2
    rw [hA1] at hA2; exact Or.inl (congrArg ActorState.ks (Option.some.inj hA2)).symm

/-- Across idle steps without `info` or `release` targeting `A`, knowledge evolves by `CompactionStar`. -/
theorem compactionStar_between_idle_steps (E : Exec) {A : ActorId} {t1 t2 : Nat}
    (h12 : t1 <= t2) (h2 : t2 <= E.len)
    (hidle : forall u, t1 <= u -> u <= t2 -> Exists fun Phi =>
      (E.cfgAt u).actors A = some (ActorState.mk ActorMode.idle Phi))
    (hno : forall u, t1 <= u -> u < t2 ->
      (forall y z o, Not (E.evAt u = Event.info y z o A)) /\
      (forall x o n, Not (E.evAt u = Event.release x o A n)))
    {Phi1 Phi2 : KnowledgeSet}
    (hA1 : (E.cfgAt t1).actors A = some (ActorState.mk ActorMode.idle Phi1))
    (hA2 : (E.cfgAt t2).actors A = some (ActorState.mk ActorMode.idle Phi2)) :
    CompactionStar Phi1 Phi2 := by
  induction t2 generalizing Phi2 with
  | zero =>
    cases Nat.eq_zero_of_le_zero h12
    rw [hA1] at hA2
    cases Option.some.inj hA2; exact CompactionStar.refl Phi1
  | succ k ih =>
    cases Nat.lt_or_eq_of_le h12 with
    | inr heq =>
      subst heq; rw [hA1] at hA2
      cases Option.some.inj hA2; exact CompactionStar.refl Phi1
    | inl hlt =>
      have h1k : t1 <= k := Nat.lt_succ_iff.1 hlt
      cases hidle k h1k (Nat.le_succ k) with | intro PhiK hAK =>
      have hcomp := ih h1k (Nat.le_of_lt h2)
        (fun u hu1 hu2 => hidle u hu1 (Nat.le_trans hu2 (Nat.le_succ k)))
        (fun u hu1 hu2 => hno u hu1 (Nat.lt_trans hu2 (Nat.lt_succ_self k))) hAK
      have hno_k := hno k h1k (Nat.lt_succ_self k)
      cases step_idle_compactionStep (exec_cfgInv E (Nat.le_of_lt h2)) (E.step_ok k h2)
          hno_k.1 hno_k.2 hAK hA2 with
      | inl heq => rw [heq]; exact hcomp
      | inr hcs => exact CompactionStar.tail hcomp hcs

/-- Lemma 4.3: in-transit message count along `x` equals cumulative sent minus received count. -/
theorem lemma4_3_msg_count_diff {cfg : Config} (hreach : Reachable cfg) {x : Refob}
    (hx : LMem x cfg.createdRefs) (ho : (cfg.actors x.owner).isSome = true)
    (ht : (cfg.actors x.target).isSome = true) :
    countAlong x (cfg.msgs x.target) + cfg.recvCnt x = cfg.sentCnt x /\
      countAlong x (cfg.msgs x.target) = cfg.sentCnt x - cfg.recvCnt x := by
  have h := (reachable_cfgInv hreach).count_balance x hx ho ht
  exact And.intro h (by omega)

/-- Lemma 4.3 along execution `E`: in-transit count equals `sentAlong - recvAlong`. -/
theorem exec_lemma4_3_msg_count_diff (E : Exec) {t : Nat} (ht : t <= E.len) {x : Refob}
    (hx : LMem x (E.cfgAt t).createdRefs) (ho : ((E.cfgAt t).actors x.owner).isSome = true)
    (htgt : ((E.cfgAt t).actors x.target).isSome = true) :
    countAlong x ((E.cfgAt t).msgs x.target) + recvAlong E t x = sentAlong E t x /\
      countAlong x ((E.cfgAt t).msgs x.target) = sentAlong E t x - recvAlong E t x := by
  have h := lemma4_3_msg_count_diff (exec_cfgAt_reachable E ht) hx ho htgt
  rw [exec_sentCnt_eq_sentAlong E ht x, exec_recvCnt_eq_recvAlong E ht x] at h
  exact h

end StructuralLemmas

/-! ## Section 4: Operational Termination, Chain Lemma, and Simple Garbage (Sections 4.7 and 5) -/

section OperationalTermination

/-- Potential acquaintance relation: `A` potentially knows `B` via an unreleased refob `x : A -> B`. -/
def PotentialAcq (cfg : Config) (A B : ActorId) : Prop :=
  Exists fun x => UnreleasedInCfg cfg x /\ x.owner = A /\ x.target = B

/-- Reflexive-transitive closure of `PotentialAcq` (potential reachability in `cfg`). -/
inductive PotReachable (cfg : Config) : ActorId -> ActorId -> Prop where
  | refl (A : ActorId) : PotReachable cfg A A
  | tail {A B C : ActorId} : PotReachable cfg A B -> PotentialAcq cfg B C -> PotReachable cfg A C

/-- Blocked actor predicate: idle, not an exposed receptionist, and empty mailbox (Section 4.7). -/
def Blocked (cfg : Config) (A : ActorId) : Prop :=
  (Exists fun Phi => cfg.actors A = some (ActorState.mk ActorMode.idle Phi)) /\
    Not (LMem A cfg.rho) /\ cfg.msgs A = []

/-- Operational termination: `A` is idle and cannot receive a message in any reachable future. -/
def OperTerminated (cfg : Config) (A : ActorId) : Prop :=
  (Exists fun Phi => cfg.actors A = some (ActorState.mk ActorMode.idle Phi)) /\
    forall cfg', StepStar cfg cfg' -> cfg'.msgs A = []

/-- A set `S` is closed under potential inverse acquaintances when every unreleased `x` targeting `S`
    also has its owner in `S`. -/
def ClosedSet (cfg : Config) (S : List ActorId) : Prop :=
  forall B x, LMem B S -> UnreleasedInCfg cfg x -> x.target = B -> LMem x.owner S

/-- Combined closed-and-blocked invariant on an actor list `S`. -/
def ClosedBlocked (cfg : Config) (S : List ActorId) : Prop :=
  (forall B, LMem B S -> Blocked cfg B) /\ ClosedSet cfg S

/-- Match a freshly created `send` target refob `z` to its creating pair `(y, c)` and `CreatedUsing(y, z)`. -/
private theorem send_ref_createdUsing_spec {ys : List Refob} {zToks : List Token}
    {cs : List ActorId} {target : ActorId}
    (h1 : ys.length = zToks.length) (h2 : zToks.length = cs.length) {z : Refob}
    (hz : LMem z ((zToks.zip cs).map (fun tc => Refob.mk tc.1 target tc.2))) :
    Exists fun y => Exists fun c =>
      LMem (y, c) (ys.zip cs) /\ z.owner = target /\ z.target = c /\
        LMem (Fact.createdUsing y z)
          ((ys.zip ((zToks.zip cs).map (fun tc => Refob.mk tc.1 target tc.2))).map
            (fun yz => Fact.createdUsing yz.1 yz.2)) := by
  induction ys generalizing zToks cs with
  | nil =>
    cases zToks with
    | nil => cases cs with | nil => cases hz | cons _ _ => cases h2
    | cons _ _ => cases h1
  | cons y ys' ih =>
    cases zToks with
    | nil => cases h1
    | cons t ts =>
      cases cs with
      | nil => cases h2
      | cons c cs' =>
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hz
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons]
        cases hz with
        | inl heq =>
          subst heq
          exact Exists.intro y (Exists.intro c
            (And.intro (Or.inl rfl) (And.intro rfl (And.intro rfl (Or.inl rfl)))))
        | inr htail =>
          cases ih (Nat.succ.inj h1) (Nat.succ.inj h2) htail with
          | intro y0 hy0 =>
            cases hy0 with | intro c0 hc0 =>
            exact Exists.intro y0 (Exists.intro c0
              (And.intro (Or.inr hc0.1) (And.intro hc0.2.1
                (And.intro hc0.2.2.1 (Or.inr hc0.2.2.2)))))

/-- Helper: an actor `A` in a `ClosedBlocked` set `S` is idle with no messages and not in `rho` or `chi`. -/
theorem closedBlocked_actor_props {cfg : Config} (hinv : CfgInv cfg) {S : List ActorId}
    (hcb : ClosedBlocked cfg S) {A : ActorId} (hA : LMem A S) :
    (Exists fun Phi => cfg.actors A = some (ActorState.mk ActorMode.idle Phi)) /\
      Not (LMem A cfg.rho) /\ cfg.msgs A = [] /\ Not (LMem A cfg.chi) := by
  have hb := hcb.1 A hA
  have his : (cfg.actors A).isSome = true := by
    cases hb.1 with | intro Phi hPhi => rw [hPhi]; rfl
  exact And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2 (hinv.disjoint_chi A his)))

/-- Every single DRL transition preserves `ClosedBlocked cfg S`. -/
theorem closedBlocked_step {cfg cfg' : Config} {ev : Event} (hinv : CfgInv cfg)
    (hstep : Step cfg ev cfg') {S : List ActorId} (hcb : ClosedBlocked cfg S) :
    ClosedBlocked cfg' S := by
  have idle_ne : forall A, LMem A S -> forall Phi,
      Not (cfg.actors A = some (ActorState.mk ActorMode.busy Phi)) := by
    intro A hA Phi hbusy
    cases (hcb.1 A hA).1 with | intro Phi0 h0 => rw [h0] at hbusy; cases hbusy
  have msg_ne : forall A m, LMem m (cfg.msgs A) -> Not (LMem A S) := by
    intro A m hm hA
    have h0 := (hcb.1 A hA).2.2; rw [h0] at hm; cases hm
  have unrel_owner_not_S : forall x, UnreleasedInCfg cfg x -> Not (LMem x.owner S) ->
      Not (LMem x.target S) :=
    fun x hux hno hB => hno (hcb.2 x.target x hB hux rfl)
  cases hstep with
  | @spawn _ _ parent child Phi hact hc _ _ _ =>
    have hnp : Not (LMem parent S) := fun h => idle_ne parent h Phi hact
    have hnc : Not (LMem child S) := fun h => by
      cases (hcb.1 child h).1 with | intro _ h0 => exact hc (hinv.actors_used child _ h0)
    refine And.intro (fun B hB => ?_) (fun B x hB hux hxt => ?_)
    . have hb := hcb.1 B hB
      have hne_c : Not (B = child) := fun heq => hnc (by rw [<- heq]; exact hB)
      have hne_p : Not (B = parent) := fun heq => hnp (by rw [<- heq]; exact hB)
      dsimp only [Blocked, spawnCfg]; rw [fnUpdate_ne _ hne_c, fnUpdate_ne _ hne_p]
      exact hb
    . have hux0 : UnreleasedInCfg cfg x := by
        cases hux.1 with
        | head => exfalso; dsimp only at hxt; exact hnc (by rw [hxt]; exact hB)
        | tail _ h1 =>
          cases h1 with
          | head => exfalso; dsimp only at hxt; exact hnc (by rw [hxt]; exact hB)
          | tail _ h2 => exact And.intro h2 hux.2
      exact hcb.2 B x hB hux0 hxt
  | @send x0 ys zToks sender target cs Phi hact hxo hxt hxact hlen1 hlen2 _ _ hzip =>
    have hns : Not (LMem sender S) := fun h => idle_ne sender h Phi hact
    have hxun : UnreleasedInCfg cfg x0 :=
      have ha := hinv.facts_active sender _ x0 hact hxact
      And.intro ha.1 (fun h => ha.2.1 (hinv.rel_subset_deact x0 h))
    have hnt : Not (LMem target S) := by
      rw [<- hxt]; apply unrel_owner_not_S x0 hxun; rw [hxo]; exact hns
    refine And.intro (fun B hB => ?_) (fun B x hB hux hxtB => ?_)
    . have hb := hcb.1 B hB
      have hne_s : Not (B = sender) := fun heq => hns (by rw [<- heq]; exact hB)
      have hne_t : Not (B = target) := fun heq => hnt (by rw [<- heq]; exact hB)
      dsimp only [Blocked, sendCfg]
      exact And.intro (by rw [fnUpdate_ne _ hne_s]; exact hb.1)
        (And.intro hb.2.1 (by rw [fnUpdate_ne _ hne_t]; exact hb.2.2))
    . dsimp only [sendCfg, UnreleasedInCfg] at hux
      simp only [LMem, List.mem_append] at hux
      cases hux.1 with
      | inl hzs =>
        exfalso
        cases send_ref_createdUsing_spec hlen1 hlen2 hzs with
        | intro y hy =>
          cases hy with | intro c hc =>
          have hyz := hzip (y, c) hc.1
          dsimp only at hyz
          have ha := hinv.facts_active sender _ y hact hyz.2.2
          have hyun : UnreleasedInCfg cfg y := And.intro ha.1 (fun h => ha.2.1 (hinv.rel_subset_deact y h))
          have hntc : Not (LMem c S) := by
            rw [<- hyz.2.1]; apply unrel_owner_not_S y hyun; rw [hyz.1]; exact hns
          apply hntc; rw [<- hc.2.2.1, hxtB]; exact hB
      | inr hcre => exact hcb.2 B x hB (And.intro hcre hux.2) hxtB
  | @receive _ actor _ _ _ hm =>
    have hna : Not (LMem actor S) := msg_ne actor _ hm
    refine And.intro (fun B hB => ?_) hcb.2
    have hb := hcb.1 B hB
    have hne : Not (B = actor) := fun heq => hna (by rw [<- heq]; exact hB)
    dsimp only [Blocked, receiveCfg]
    exact And.intro (by rw [fnUpdate_ne _ hne]; exact hb.1)
      (And.intro hb.2.1 (by rw [fnUpdate_ne _ hne]; exact hb.2.2))
  | @idle actor Phi hact =>
    have hna : Not (LMem actor S) := fun h => idle_ne actor h Phi hact
    refine And.intro (fun B hB => ?_) hcb.2
    have hb := hcb.1 B hB
    have hne : Not (B = actor) := fun heq => hna (by rw [<- heq]; exact hB)
    dsimp only [Blocked, idleCfg]
    exact And.intro (by rw [fnUpdate_ne _ hne]; exact hb.1) hb.2
  | @sendInfo y z sender _ target Phi hact _ hyt _ hzt hcu =>
    have hns : Not (LMem sender S) := fun h => idle_ne sender h Phi hact
    have hfc := hinv.facts_createdUsing sender _ y z hact hcu
    have ha := hinv.facts_active sender _ y hact hfc.2.2.2.2
    have hyun : UnreleasedInCfg cfg y := And.intro ha.1 (fun h => ha.2.1 (hinv.rel_subset_deact y h))
    have hnt : Not (LMem target S) := by
      rw [<- hyt]; apply unrel_owner_not_S y hyun; rw [hfc.2.2.1]; exact hns
    refine And.intro (fun B hB => ?_) hcb.2
    have hb := hcb.1 B hB
    have hne_s : Not (B = sender) := fun heq => hns (by rw [<- heq]; exact hB)
    have hne_t : Not (B = target) := fun heq => hnt (by rw [<- heq]; exact hB)
    dsimp only [Blocked, sendInfoCfg]
    exact And.intro (by rw [fnUpdate_ne _ hne_s]; exact hb.1)
      (And.intro hb.2.1 (by rw [fnUpdate_ne _ hne_t]; exact hb.2.2))
  | @info _ _ _ target _ _ _ _ _ hm =>
    have hnt : Not (LMem target S) := msg_ne target _ hm
    refine And.intro (fun B hB => ?_) hcb.2
    have hb := hcb.1 B hB
    have hne : Not (B = target) := fun heq => hnt (by rw [<- heq]; exact hB)
    dsimp only [Blocked, infoCfg]
    exact And.intro (by rw [fnUpdate_ne _ hne]; exact hb.1)
      (And.intro hb.2.1 (by rw [fnUpdate_ne _ hne]; exact hb.2.2))
  | @sendRelease x0 sender target _ Phi hact hxo hxt hxact _ _ =>
    have hns : Not (LMem sender S) := fun h => idle_ne sender h Phi hact
    have hxun : UnreleasedInCfg cfg x0 :=
      have ha := hinv.facts_active sender _ x0 hact hxact
      And.intro ha.1 (fun h => ha.2.1 (hinv.rel_subset_deact x0 h))
    have hnt : Not (LMem target S) := by
      rw [<- hxt]; apply unrel_owner_not_S x0 hxun; rw [hxo]; exact hns
    refine And.intro (fun B hB => ?_) hcb.2
    have hb := hcb.1 B hB
    have hne_s : Not (B = sender) := fun heq => hns (by rw [<- heq]; exact hB)
    have hne_t : Not (B = target) := fun heq => hnt (by rw [<- heq]; exact hB)
    dsimp only [Blocked, sendReleaseCfg]
    exact And.intro (by rw [fnUpdate_ne _ hne_s]; exact hb.1)
      (And.intro hb.2.1 (by rw [fnUpdate_ne _ hne_t]; exact hb.2.2))
  | @release _ _ target _ _ _ _ _ hm _ =>
    have hnt : Not (LMem target S) := msg_ne target _ hm
    refine And.intro (fun B hB => ?_) (fun B x hB hux hxt => ?_)
    . have hb := hcb.1 B hB
      have hne : Not (B = target) := fun heq => hnt (by rw [<- heq]; exact hB)
      dsimp only [Blocked, releaseCfg]
      exact And.intro (by rw [fnUpdate_ne _ hne]; exact hb.1)
        (And.intro hb.2.1 (by rw [fnUpdate_ne _ hne]; exact hb.2.2))
    . exact hcb.2 B x hB (And.intro hux.1 (fun h => hux.2 (List.Mem.tail _ h))) hxt
  | @compaction x0 _ target Phi hact _ _ _ _ =>
    refine And.intro (fun B hB => ?_) hcb.2
    have hb := hcb.1 B hB
    by_cases hbt : B = target
    . dsimp only [Blocked, compactionCfg]; rw [hbt, fnUpdate_same]
      refine And.intro (Exists.intro (stripCompacted x0 Phi) rfl) ?_
      rw [<- hbt]; exact hb.2
    . dsimp only [Blocked, compactionCfg]; rw [fnUpdate_ne _ hbt]; exact hb
  | snapshot _ => exact hcb
  | @inMsg _ tgt zToks bs hrho _ _ _ _ hbs =>
    have hnt : Not (LMem tgt S) := fun h => (hcb.1 tgt h).2.1 hrho
    refine And.intro (fun B hB => ?_) (fun B x hB hux hxt => ?_)
    . have hb := hcb.1 B hB
      have hne : Not (B = tgt) := fun heq => hnt (by rw [<- heq]; exact hB)
      dsimp only [Blocked, inMsgCfg]
      exact And.intro hb.1 (And.intro hb.2.1 (by rw [fnUpdate_ne _ hne]; exact hb.2.2))
    . dsimp only [inMsgCfg, UnreleasedInCfg] at hux
      simp only [LMem, List.mem_append, List.mem_map] at hux
      cases hux.1 with
      | inl href =>
        exfalso
        cases href with | intro tb htb =>
        have hb : LMem tb.2 bs := (List.of_mem_zip htb.1).2
        have htb2 : tb.2 = B := by rw [<- htb.2] at hxt; exact hxt
        rw [htb2] at hb
        have his : (cfg.actors B).isSome = true := by
          cases (hcb.1 B hB).1 with | intro Phi0 h0 => rw [h0]; rfl
        exact (hcb.1 B hB).2.1 (hbs B hb his)
      | inr hcre => exact hcb.2 B x hB (And.intro hcre hux.2) hxt
  | @outMsg _ ext refs hext hm =>
    have hne_ext : Not (LMem ext S) := fun h => (closedBlocked_actor_props hinv hcb h).2.2.2 hext
    refine And.intro (fun B hB => ?_) hcb.2
    have hb := hcb.1 B hB
    have hne : Not (B = ext) := fun heq => hne_ext (by rw [<- heq]; exact hB)
    dsimp only [Blocked, outMsgCfg]
    refine And.intro hb.1 (And.intro ?_ (by rw [fnUpdate_ne _ hne]; exact hb.2.2))
    simp only [LMem, List.mem_append, List.mem_filter, List.mem_map]
    intro hrho
    cases hrho with
    | inl hnew =>
      cases hnew.1 with | intro z hz =>
      have hza := (hinv.msgs_app ext _ refs hm).2.2 z hz.1
      have hzun : UnreleasedInCfg cfg z := And.intro hza.1 (fun h => hza.2.2.1 (hinv.rel_subset_deact z h))
      exact hne_ext (by rw [<- hza.2.1]; exact hcb.2 B z hB hzun hz.2)
    | inr hold => exact hb.2.1 hold
  | @releaseOut _ ext _ hext _ =>
    have hne_ext : Not (LMem ext S) := fun h => (closedBlocked_actor_props hinv hcb h).2.2.2 hext
    refine And.intro (fun B hB => ?_) hcb.2
    have hb := hcb.1 B hB
    have hne : Not (B = ext) := fun heq => hne_ext (by rw [<- heq]; exact hB)
    dsimp only [Blocked]
    exact And.intro hb.1 (And.intro hb.2.1 (by rw [fnUpdate_ne _ hne]; exact hb.2.2))
  | @infoOut _ _ ext hext _ =>
    have hne_ext : Not (LMem ext S) := fun h => (closedBlocked_actor_props hinv hcb h).2.2.2 hext
    refine And.intro (fun B hB => ?_) hcb.2
    have hb := hcb.1 B hB
    have hne : Not (B = ext) := fun heq => hne_ext (by rw [<- heq]; exact hB)
    dsimp only [Blocked]
    exact And.intro hb.1 (And.intro hb.2.1 (by rw [fnUpdate_ne _ hne]; exact hb.2.2))

/-- A `ClosedBlocked` set remains `ClosedBlocked` along every `StepStar` suffix from a reachable state. -/
theorem closedBlocked_stepStar {cfg cfg' : Config} (hreach : Reachable cfg)
    (hstar : StepStar cfg cfg') {S : List ActorId} (hcb : ClosedBlocked cfg S) :
    ClosedBlocked cfg' S /\ Reachable cfg' := by
  induction hstar with
  | refl => exact And.intro hcb hreach
  | tail hs0 hstep ih =>
    have hcb' := closedBlocked_step (reachable_cfgInv ih.2) hstep ih.1
    cases ih.2 with | intro cfg0 h =>
    exact And.intro hcb' (Exists.intro cfg0 (And.intro h.1 (StepStar.tail h.2 hstep)))

/-- Every actor in a `ClosedBlocked` set at a reachable configuration is `OperTerminated`. -/
theorem closedBlocked_implies_operTerminated {cfg : Config} (hreach : Reachable cfg)
    {S : List ActorId} (hcb : ClosedBlocked cfg S) {A : ActorId} (hA : LMem A S) :
    OperTerminated cfg A := by
  refine And.intro (hcb.1 A hA).1 ?_
  intro cfg' hstar
  exact ((closedBlocked_stepStar hreach hstar hcb).1.1 A hA).2.2

end OperationalTermination

section ChainLemmaAndSimpleGarbage

/-- One step of a refob chain: `CreatedUsing(a, b)` stored at an actor or `info(a, b)` in transit. -/
def ChainStep (cfg : Config) (a b : Refob) : Prop :=
  (Exists fun A => Exists fun st => cfg.actors A = some st /\ LMem (Fact.createdUsing a b) st.ks) \/
    LMem (Msg.info a b) (cfg.msgs b.target)

/-- Under `CfgInv`, every `ChainStep cfg a b` preserves refob targets (`a.target = b.target`). -/
theorem chainStep_target_eq {cfg : Config} (hinv : CfgInv cfg) {a b : Refob}
    (h : ChainStep cfg a b) : a.target = b.target := by
  cases h with
  | inl hcu =>
    cases hcu with | intro A h1 =>
    cases h1 with | intro st h2 =>
    exact (hinv.facts_createdUsing A st a b h2.1 h2.2).2.2.2.1
  | inr hinfo => exact (hinv.msgs_info b.target a b hinfo).2.2.2.1

/-- Inductive tail of unreleased refobs chained by `ChainStep`. -/
inductive ChainSteps (cfg : Config) : Refob -> List Refob -> Prop where
  | nil (x : Refob) : ChainSteps cfg x []
  | cons {x y : Refob} {ys : List Refob} :
      UnreleasedInCfg cfg y -> ChainStep cfg x y -> ChainSteps cfg y ys -> ChainSteps cfg x (y :: ys)

/-- Final refob of a non-empty chain `x1 :: xs`. -/
def chainEnd (x1 : Refob) : List Refob -> Refob
  | [] => x1
  | y :: ys => chainEnd y ys

/-- Every `ChainSteps cfg x xs` preserves refob targets down to `chainEnd x xs`. -/
theorem chainSteps_target_eq {cfg : Config} (hinv : CfgInv cfg) {x1 : Refob} {xs : List Refob}
    (hcs : ChainSteps cfg x1 xs) : x1.target = (chainEnd x1 xs).target := by
  induction hcs with
  | nil _ => rfl
  | cons _ hxy _ ih => exact Eq.trans (chainStep_target_eq hinv hxy) ih

/-- Definition 5.1: valid refob chain in `cfg`, beginning at stored `Created(x1)` at `x1.target`. -/
def ChainInCfg (cfg : Config) : List Refob -> Prop
  | [] => False
  | x1 :: xs =>
      UnreleasedInCfg cfg x1 /\
        (Exists fun st => cfg.actors x1.target = some st /\ LMem (Fact.created x1) st.ks) /\
        ChainSteps cfg x1 xs

/-- Existence of a valid `ChainInCfg` terminating at `z`. -/
def ChainTo (cfg : Config) (z : Refob) : Prop :=
  Exists fun x1 => Exists fun xs => ChainInCfg cfg (x1 :: xs) /\ chainEnd x1 xs = z

/-- Singleton chain `[x]` from stored `Created(x)` and `UnreleasedInCfg cfg x`. -/
theorem chainTo_singleton {cfg : Config} {x : Refob} (hux : UnreleasedInCfg cfg x)
    {st : ActorState} (hact : cfg.actors x.target = some st) (hc : LMem (Fact.created x) st.ks) :
    ChainTo cfg x :=
  Exists.intro x (Exists.intro [] (And.intro (And.intro hux (And.intro (Exists.intro st (And.intro hact hc))
    (ChainSteps.nil x))) rfl))

private theorem chainSteps_append_one {cfg : Config} {x z : Refob} {xs : List Refob}
    (hcs : ChainSteps cfg x xs) (hzu : UnreleasedInCfg cfg z)
    (hstep : ChainStep cfg (chainEnd x xs) z) : ChainSteps cfg x (xs ++ [z]) := by
  induction xs generalizing x with
  | nil => exact ChainSteps.cons hzu hstep (ChainSteps.nil z)
  | cons y ys ih =>
    cases hcs with | cons hyu hxy hys =>
    exact ChainSteps.cons hyu hxy (ih hys hstep)

private theorem chainEnd_append_one (x z : Refob) (xs : List Refob) :
    chainEnd x (xs ++ [z]) = z := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

/-- Extend an existing `ChainTo cfg y` along a valid `ChainStep cfg y z` to an unreleased `z`. -/
theorem chainTo_extend {cfg : Config} {y z : Refob} (hy : ChainTo cfg y)
    (hzu : UnreleasedInCfg cfg z) (hstep : ChainStep cfg y z) : ChainTo cfg z := by
  cases hy with | intro x1 h1 =>
  cases h1 with | intro xs h2 =>
  refine Exists.intro x1 (Exists.intro (xs ++ [z]) (And.intro ?_ (chainEnd_append_one x1 z xs)))
  have hst' : ChainStep cfg (chainEnd x1 xs) z := by rw [h2.2]; exact hstep
  exact And.intro h2.1.1 (And.intro h2.1.2.1 (chainSteps_append_one h2.1.2.2 hzu hst'))

/-- An actor `B` is in the root set iff `B in cfg.rho` or an external mailbox holds an `app` targeting `B`
    (Section 5). -/
def RootSet (cfg : Config) (B : ActorId) : Prop :=
  LMem B cfg.rho \/
    Exists fun E => Exists fun src => Exists fun refs =>
      LMem E cfg.chi /\ LMem (Msg.app src refs) (cfg.msgs E) /\ Exists fun z => LMem z refs /\ z.target = B

/-- Lemma 5.2 (local step): a deactivated refob `x` with `countAlong x (cfg.msgs x.target) = 0`
    has no outgoing `ChainStep`. -/
theorem lemma5_2_no_chainStep_of_deact_zero {cfg : Config} (hinv : CfgInv cfg) {x : Refob}
    (hd : LMem x cfg.deactivatedRefs) (hzero : countAlong x (cfg.msgs x.target) = 0) :
    forall y, Not (ChainStep cfg x y) := by
  intro y hcs
  cases hcs with
  | inl hcu =>
    cases hcu with | intro A h1 =>
    cases h1 with | intro st h2 =>
    have hfa := hinv.facts_active A st x h2.1 (hinv.facts_createdUsing A st x y h2.1 h2.2).2.2.2.2
    exact hfa.2.1 hd
  | inr hinfo =>
    have hyt := (hinv.msgs_info y.target x y hinfo).2.2.2.1
    have hm : LMem (Msg.info x y) (cfg.msgs x.target) := by rw [hyt]; exact hinfo
    have hpos := countAlong_pos_of_mem (x := x) hm (by simp [isAppOrInfoAlongB])
    rw [hzero] at hpos; cases hpos

/-- Generic target-scoped lifting of `ChainTo` between configurations. -/
private theorem chainTo_lift {cfg cfg' : Config} (hinv : CfgInv cfg) {B : ActorId}
    (hun : forall u, UnreleasedInCfg cfg u -> u.target = B -> UnreleasedInCfg cfg' u)
    (hfc : forall u, UnreleasedInCfg cfg u -> u.target = B ->
      (Exists fun st => cfg.actors B = some st /\ LMem (Fact.created u) st.ks) ->
      Exists fun st' => cfg'.actors B = some st' /\ LMem (Fact.created u) st'.ks)
    (hcs : forall a b, UnreleasedInCfg cfg a -> UnreleasedInCfg cfg b ->
      a.target = B -> b.target = B -> ChainStep cfg a b -> ChainStep cfg' a b)
    {w : Refob} (hwt : w.target = B) (hw : ChainTo cfg w) : ChainTo cfg' w := by
  cases hw with | intro x1 h1 =>
  cases h1 with | intro xs h2 =>
  have hsteps_lift : forall a as, UnreleasedInCfg cfg a -> (chainEnd a as).target = B ->
      ChainSteps cfg a as -> UnreleasedInCfg cfg' a /\ ChainSteps cfg' a as /\ a.target = B := by
    intro a as hau hat hst
    induction hst with
    | nil a0 => exact And.intro (hun a0 hau hat) (And.intro (ChainSteps.nil a0) hat)
    | cons hbu hab hbs ih =>
      rename_i a0 b0 bs0
      have ih0 := ih hbu hat
      have ha0t : a0.target = B := Eq.trans (chainStep_target_eq hinv hab) ih0.2.2
      exact And.intro (hun a0 hau ha0t)
        (And.intro (ChainSteps.cons ih0.1 (hcs a0 b0 hau hbu ha0t ih0.2.2 hab) ih0.2.1) ha0t)
  have hwt' : (chainEnd x1 xs).target = B := by rw [h2.2]; exact hwt
  have hs0 := hsteps_lift x1 xs h2.1.1 hwt' h2.1.2.2
  have hx1fc := hfc x1 h2.1.1 hs0.2.2 (by rw [<- hs0.2.2]; exact h2.1.2.1)
  refine Exists.intro x1 (Exists.intro xs (And.intro (And.intro hs0.1 (And.intro ?_ hs0.2.1)) h2.2))
  rw [hs0.2.2]; exact hx1fc

/-- Chain-invariant predicate for Lemma 5.2 covering non-root and root internal actors. -/
def UnrelHasChain (cfg : Config) : Prop :=
  forall B, (cfg.actors B).isSome = true ->
    (Not (RootSet cfg B) -> forall z, UnreleasedInCfg cfg z -> z.target = B -> ChainTo cfg z) /\
    (RootSet cfg B -> Exists fun w => UnreleasedInCfg cfg w /\ w.target = B /\
      LMem w.owner cfg.chi /\ ChainTo cfg w)

/-- Lifting chains across `Info(y, z)`: either suffix from `z` starts a new chain or entire chain lifts. -/
private theorem chain_info_lift {cfg : Config} (hinv : CfgInv cfg)
    {y z : Refob} {target : ActorId} {Phi : KnowledgeSet}
    (hact : cfg.actors target = some (ActorState.mk ActorMode.idle Phi)) (hzt : z.target = target)
    {w : Refob} (hw : ChainTo cfg w) : ChainTo (infoCfg cfg y z target Phi) w := by
  let cfg' := infoCfg cfg y z target Phi
  have hfc_lift : forall u, (Exists fun st => cfg.actors u.target = some st /\ LMem (Fact.created u) st.ks) ->
      Exists fun st' => cfg'.actors u.target = some st' /\ LMem (Fact.created u) st'.ks := by
    intro u hu
    cases hu with | intro st hst =>
    by_cases hut : u.target = target
    . rw [hut] at hst; rw [hst.1] at hact; cases hact
      have hf := hinv.func_recv target _ hst.1
      refine Exists.intro _ (And.intro (by dsimp only [cfg', infoCfg]; rw [hut, fnUpdate_same]) ?_)
      exact List.Mem.tail _ ((mem_incRecv_iff hf).2
        (And.intro (fun _ h => by cases h) (fun _ => hst.2)))
    . exact Exists.intro st (And.intro (by dsimp only [cfg', infoCfg]; rw [fnUpdate_ne _ hut]; exact hst.1) hst.2)
  have hstep_lift : forall a b, Not (a = y /\ b = z) -> ChainStep cfg a b -> ChainStep cfg' a b := by
    intro a b hne hab
    cases hab with
    | inl hcu =>
      cases hcu with | intro A h1 =>
      cases h1 with | intro st h2 =>
      refine Or.inl (Exists.intro A ?_)
      by_cases hat : A = target
      . rw [hat] at h2; rw [h2.1] at hact; cases hact
        have hf := hinv.func_recv target _ h2.1
        refine Exists.intro _ (And.intro (by dsimp only [cfg', infoCfg]; rw [hat, fnUpdate_same]) ?_)
        exact List.Mem.tail _ ((mem_incRecv_iff hf).2
          (And.intro (fun _ h => by cases h) (fun _ => h2.2)))
      . exact Exists.intro st (And.intro (by dsimp only [cfg', infoCfg]; rw [fnUpdate_ne _ hat]; exact h2.1) h2.2)
    | inr hinfo =>
      refine Or.inr ?_
      by_cases hbt : b.target = target
      . have hne_msg : Not (Msg.info a b = Msg.info y z) := fun h =>
          hne (And.intro (Msg.info.inj h).1 (Msg.info.inj h).2)
        dsimp only [cfg', infoCfg]; rw [hbt, fnUpdate_same]
        exact mem_erase_of_ne (by rw [<- hbt]; exact hinfo) hne_msg
      . dsimp only [cfg', infoCfg]; rw [fnUpdate_ne _ hbt]; exact hinfo
  have haux : forall xs x1, UnreleasedInCfg cfg x1 -> ChainSteps cfg x1 xs ->
      ChainSteps cfg' x1 xs \/ ChainTo cfg' (chainEnd x1 xs) := by
    intro xs
    induction xs with
    | nil => intro x1 _ _; exact Or.inl (ChainSteps.nil x1)
    | cons x2 xs' ih =>
      intro x1 _ hcs
      cases hcs with | cons hx2 h12 hrest =>
      cases ih x2 hx2 hrest with
      | inr hto => exact Or.inr hto
      | inl hsteps' =>
        by_cases heq : x1 = y /\ x2 = z
        . refine Or.inr (Exists.intro x2 (Exists.intro xs' (And.intro ?_ rfl)))
          refine And.intro hx2 (And.intro ?_ hsteps')
          rw [heq.2]; exact Exists.intro _ (And.intro (by dsimp only [cfg', infoCfg]; rw [hzt, fnUpdate_same])
            (List.Mem.head _))
        . exact Or.inl (ChainSteps.cons hx2 (hstep_lift x1 x2 heq h12) hsteps')
  cases hw with | intro x1 h1 =>
  cases h1 with | intro xs h2 =>
  cases haux xs x1 h2.1.1 h2.1.2.2 with
  | inr hto => rw [<- h2.2]; exact hto
  | inl hsteps' =>
    exact Exists.intro x1 (Exists.intro xs (And.intro (And.intro h2.1.1
      (And.intro (hfc_lift x1 h2.1.2.1) hsteps')) h2.2))

/-- Lifting chains to `w != x0` across `Release(x0, owner, target, n)`. -/
private theorem chain_release_lift {cfg : Config} (hinv : CfgInv cfg)
    {x0 : Refob} {target : ActorId} {n : Nat} {Phi : KnowledgeSet}
    (hact : cfg.actors target = some (ActorState.mk ActorMode.idle Phi))
    (hm : LMem (Msg.release x0 n) (cfg.msgs target)) (hder : Derives Phi (Fact.received x0 n))
    {w : Refob} (hwne : Not (w = x0)) (hw : ChainTo cfg w) :
    ChainTo (releaseCfg cfg x0 target n Phi) w := by
  let cfg' := releaseCfg cfg x0 target n Phi
  have hr := hinv.msgs_release target x0 n hm
  have hrc : n = cfg.recvCnt x0 := (hinv.recv_eq_cnt target _ x0 hact hr.2.1 hr.2.2.1 hr.2.2.2.2.1 n).1 hder
  have hbal := hinv.count_balance x0 hr.2.1 hr.2.2.2.2.2.1 (by rw [hr.2.2.1, hact]; rfl)
  have hzero : countAlong x0 (cfg.msgs x0.target) = 0 := by
    have hsc := hr.2.2.2.2.2.2
    rw [hr.2.2.1] at hbal; rw [hr.2.2.1]; omega
  have hdead := lemma5_2_no_chainStep_of_deact_zero hinv hr.2.2.2.1 hzero
  have hun : forall u, UnreleasedInCfg cfg u -> Not (u = x0) -> UnreleasedInCfg cfg' u := by
    intro u hu hne
    refine And.intro hu.1 ?_
    dsimp only [cfg', releaseCfg]; intro hmem
    cases hmem with
    | head => exact hne rfl
    | tail _ htail => exact hu.2 htail
  have hcs : forall a b, ChainStep cfg a b -> ChainStep cfg' a b := by
    intro a b hab
    cases hab with
    | inl hcu =>
      cases hcu with | intro A h1 =>
      cases h1 with | intro st h2 =>
      refine Or.inl (Exists.intro A ?_)
      by_cases hat : A = target
      . rw [hat] at h2
        refine Exists.intro _ (And.intro (by dsimp only [cfg', releaseCfg]; rw [hat, fnUpdate_same]) ?_)
        rw [h2.1] at hact; cases hact; exact List.Mem.tail _ h2.2
      . exact Exists.intro st (And.intro (by dsimp only [cfg', releaseCfg]; rw [fnUpdate_ne _ hat]; exact h2.1) h2.2)
    | inr hinfo =>
      refine Or.inr ?_
      by_cases hbt : b.target = target
      . dsimp only [cfg', releaseCfg]; rw [hbt, fnUpdate_same]
        exact mem_erase_of_ne (by rw [<- hbt]; exact hinfo) (fun h => by cases h)
      . dsimp only [cfg', releaseCfg]; rw [fnUpdate_ne _ hbt]; exact hinfo
  have haux : forall a as, ChainSteps cfg a as -> Not (chainEnd a as = x0) ->
      Not (a = x0) /\ ChainSteps cfg' a as := by
    intro a as hst hne
    induction hst with
    | nil a0 => exact And.intro hne (ChainSteps.nil a0)
    | cons hbu hab hbs ih =>
      rename_i a0 b0 bs0
      have ih0 := ih hne
      have ha0 : Not (a0 = x0) := fun heq => hdead b0 (by rw [<- heq]; exact hab)
      exact And.intro ha0 (ChainSteps.cons (hun b0 hbu ih0.1) (hcs a0 b0 hab) ih0.2)
  cases hw with | intro x1 h1 =>
  cases h1 with | intro xs h2 =>
  have hax := haux x1 xs h2.1.2.2 (by rw [h2.2]; exact hwne)
  refine Exists.intro x1 (Exists.intro xs (And.intro (And.intro (hun x1 h2.1.1 hax.1)
    (And.intro ?_ hax.2)) h2.2))
  cases h2.1.2.1 with | intro st hst =>
  by_cases hxt : x1.target = target
  . rw [hxt] at hst; rw [hst.1] at hact; cases hact
    exact Exists.intro _ (And.intro (by dsimp only [cfg', releaseCfg]; rw [hxt, fnUpdate_same])
      (List.Mem.tail _ hst.2))
  . exact Exists.intro st (And.intro (by dsimp only [cfg', releaseCfg]; rw [fnUpdate_ne _ hxt]; exact hst.1) hst.2)

/-- Prepending a non-`app` message preserves `RootSet`. -/
private theorem rootSet_iff_of_cons_nonapp {cfg cfg' : Config} {tgt : ActorId} {m0 : Msg}
    (hrho : cfg'.rho = cfg.rho) (hchi : cfg'.chi = cfg.chi)
    (hmsgs : cfg'.msgs = fnUpdate cfg.msgs tgt (m0 :: cfg.msgs tgt))
    (hnapp : forall src refs, Not (m0 = Msg.app src refs)) (B : ActorId) :
    RootSet cfg' B <-> RootSet cfg B := by
  constructor
  . intro h; cases h with
    | inl hr => exact Or.inl (by rw [hrho] at hr; exact hr)
    | inr ha =>
      cases ha with | intro E h1 => cases h1 with | intro src h2 => cases h2 with | intro refs h3 =>
      refine Or.inr (Exists.intro E (Exists.intro src (Exists.intro refs ?_)))
      rw [hchi] at h3; rw [hmsgs] at h3
      by_cases hEt : E = tgt
      . have hm := h3.2.1; rw [hEt, fnUpdate_same] at hm
        cases hm with
        | head => exact absurd rfl (hnapp src refs)
        | tail _ hm0 => exact And.intro h3.1 (And.intro (by rw [hEt]; exact hm0) h3.2.2)
      . have hm := h3.2.1; rw [fnUpdate_ne _ hEt] at hm
        exact And.intro h3.1 (And.intro hm h3.2.2)
  . intro h; cases h with
    | inl hr => exact Or.inl (by rw [hrho]; exact hr)
    | inr ha =>
      cases ha with | intro E h1 => cases h1 with | intro src h2 => cases h2 with | intro refs h3 =>
      refine Or.inr (Exists.intro E (Exists.intro src (Exists.intro refs ?_)))
      rw [hchi, hmsgs]
      by_cases hEt : E = tgt
      . refine And.intro h3.1 (And.intro ?_ h3.2.2)
        rw [hEt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hEt]; exact h3.2.1)
      . refine And.intro h3.1 (And.intro ?_ h3.2.2)
        rw [fnUpdate_ne _ hEt]; exact h3.2.1

/-- Erasing a non-`app` message preserves `RootSet`. -/
private theorem rootSet_iff_of_erase_nonapp {cfg cfg' : Config} {tgt : ActorId} {m0 : Msg}
    (hrho : cfg'.rho = cfg.rho) (hchi : cfg'.chi = cfg.chi)
    (hmsgs : cfg'.msgs = fnUpdate cfg.msgs tgt ((cfg.msgs tgt).erase m0))
    (hnapp : forall src refs, Not (m0 = Msg.app src refs)) (B : ActorId) :
    RootSet cfg' B <-> RootSet cfg B := by
  constructor
  . intro h; cases h with
    | inl hr => exact Or.inl (by rw [hrho] at hr; exact hr)
    | inr ha =>
      cases ha with | intro E h1 => cases h1 with | intro src h2 => cases h2 with | intro refs h3 =>
      refine Or.inr (Exists.intro E (Exists.intro src (Exists.intro refs ?_)))
      rw [hchi] at h3; rw [hmsgs] at h3
      by_cases hEt : E = tgt
      . have hm := h3.2.1; rw [hEt, fnUpdate_same] at hm
        exact And.intro h3.1 (And.intro (by rw [hEt]; exact List.mem_of_mem_erase hm) h3.2.2)
      . have hm := h3.2.1; rw [fnUpdate_ne _ hEt] at hm
        exact And.intro h3.1 (And.intro hm h3.2.2)
  . intro h; cases h with
    | inl hr => exact Or.inl (by rw [hrho]; exact hr)
    | inr ha =>
      cases ha with | intro E h1 => cases h1 with | intro src h2 => cases h2 with | intro refs h3 =>
      refine Or.inr (Exists.intro E (Exists.intro src (Exists.intro refs ?_)))
      rw [hchi, hmsgs]
      by_cases hEt : E = tgt
      . refine And.intro h3.1 (And.intro ?_ h3.2.2)
        rw [hEt, fnUpdate_same]
        exact mem_erase_of_ne (by rw [<- hEt]; exact h3.2.1) (fun heq => hnapp src refs heq.symm)
      . refine And.intro h3.1 (And.intro ?_ h3.2.2)
        rw [fnUpdate_ne _ hEt]; exact h3.2.1

/-- Transfer `UnrelHasChain` when actor domain, `RootSet`, unreleased refs, and `ChainTo` lift. -/
private theorem unrelHasChain_of_lift {cfg cfg' : Config} (huh : UnrelHasChain cfg)
    (hdom : forall B, (cfg'.actors B).isSome = true -> (cfg.actors B).isSome = true)
    (hroot : forall B, (cfg.actors B).isSome = true -> (RootSet cfg' B <-> RootSet cfg B))
    (hun : forall u, UnreleasedInCfg cfg' u -> UnreleasedInCfg cfg u)
    (hun_fwd : forall u, UnreleasedInCfg cfg u -> UnreleasedInCfg cfg' u)
    (hchi : forall A, LMem A cfg.chi -> LMem A cfg'.chi)
    (hlift : forall B w, (cfg.actors B).isSome = true -> w.target = B -> ChainTo cfg w -> ChainTo cfg' w) :
    UnrelHasChain cfg' := by
  intro B hB
  have hB0 := hdom B hB
  refine And.intro (fun hnroot z hz hzt => ?_) (fun hrt => ?_)
  . exact hlift B z hB0 hzt ((huh B hB0).1 (fun h => hnroot ((hroot B hB0).2 h)) z (hun z hz) hzt)
  . cases (huh B hB0).2 ((hroot B hB0).1 hrt) with | intro w hw =>
    exact Exists.intro w (And.intro (hun_fwd w hw.1) (And.intro hw.2.1
      (And.intro (hchi w.owner hw.2.2.1) (hlift B w hB0 hw.2.1 hw.2.2.2))))

/-- Initial configurations satisfy `UnrelHasChain`. -/
private theorem init_unrelHasChain {cfg0 : Config} (hinit : IsInitConfig cfg0) :
    UnrelHasChain cfg0 := by
  cases hinit with | intro root h1 =>
  cases h1 with | intro ext h2 =>
  cases h2 with | intro xTok h3 =>
  cases h3 with | intro yTok h4 =>
  have hne := h4.1
  have heq := h4.2.2
  subst heq
  intro B hB
  have hbr : B = root := by
    by_cases h : B = root
    . exact h
    . simp only [initConfig] at hB; rw [fnUpdate_ne _ h] at hB; cases hB
  subst hbr
  refine And.intro ?_ (fun hroot => ?_)
  . intro _ z hz hzt
    have hz0 : UnreleasedInCfg (initConfig B ext xTok yTok) z := hz
    simp only [initConfig, UnreleasedInCfg, List.mem_cons, List.not_mem_nil, or_false] at hz
    cases hz.1 with
    | inl hx0 => rw [hx0] at hzt; exact absurd hzt.symm hne
    | inr hy0 =>
      rw [hy0]
      exact chainTo_singleton (by rw [<- hy0]; exact hz0)
        (by dsimp only [initConfig]; rw [fnUpdate_same])
        (List.Mem.tail _ (List.Mem.head _))
  . exfalso
    cases hroot with
    | inl hrho => cases hrho
    | inr happ =>
      cases happ with | intro E h5 =>
      cases h5 with | intro src h6 =>
      cases h6 with | intro refs h7 => cases h7.2.1

/-- Every single DRL transition preserves `UnrelHasChain`. -/
private theorem step_unrelHasChain {cfg cfg' : Config} {ev : Event} (hinv : CfgInv cfg)
    (hstep : Step cfg ev cfg') (huh : UnrelHasChain cfg) : UnrelHasChain cfg' := by
  cases hstep with
  | @spawn xTok yTok parent child Phi hact hc _ _ _ =>
    intro B hB
    by_cases hbc : B = child
    . subst hbc
      have hnroot : Not (RootSet (spawnCfg cfg xTok yTok parent B Phi) B) := by
        intro hroot
        cases hroot with
        | inl hrho =>
          cases h0 : cfg.actors B with
          | none => have h1 := hinv.rho_internal B hrho; rw [h0] at h1; cases h1
          | some st => exact hc (hinv.actors_used B st h0)
        | inr happ =>
          cases happ with | intro E h1 =>
          cases h1 with | intro src h2 =>
          cases h2 with | intro refs h3 =>
          cases h3.2.2 with | intro z hz =>
          have hcre := ((hinv.msgs_app E src refs h3.2.1).2.2 z hz.1).1
          apply hc
          cases (hinv.refs_endpoints z hcre).2 with
          | inl his =>
            cases h0 : cfg.actors z.target with
            | none => rw [h0] at his; cases his
            | some st => rw [<- hz.2]; exact hinv.actors_used _ st h0
          | inr hchi => rw [<- hz.2]; exact hinv.chi_used _ hchi
      refine And.intro (fun _ z hz hzt => ?_) (fun hroot => absurd hroot hnroot)
      have hsub : forall u, LMem u cfg.createdRefs -> Not (u.target = B) := by
        intro u hu hut
        apply hc
        cases (hinv.refs_endpoints u hu).2 with
        | inl his =>
          cases h0 : cfg.actors u.target with
          | none => rw [h0] at his; cases his
          | some st => rw [<- hut]; exact hinv.actors_used _ st h0
        | inr hchi => rw [<- hut]; exact hinv.chi_used _ hchi
      cases hz.1 with
      | head =>
        exact chainTo_singleton hz (by dsimp only [spawnCfg]; rw [fnUpdate_same]) (List.Mem.head _)
      | tail _ h1 =>
        cases h1 with
        | head =>
          exact chainTo_singleton hz (by dsimp only [spawnCfg]; rw [fnUpdate_same])
            (List.Mem.tail _ (List.Mem.head _))
        | tail _ h2 => exact absurd hzt (hsub z h2)
    . have hB0 : (cfg.actors B).isSome = true := by
        dsimp only [spawnCfg] at hB
        rw [fnUpdate_ne _ hbc] at hB
        exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ B).1 hB
      have hlift : forall w, w.target = B -> ChainTo cfg w -> ChainTo (spawnCfg cfg xTok yTok parent child Phi) w := by
        intro w hwt hw
        refine chainTo_lift hinv
          (fun u hu _ => by
            dsimp only [UnreleasedInCfg, spawnCfg]
            exact And.intro (List.Mem.tail _ (List.Mem.tail _ hu.1)) hu.2)
          (fun u _ _ hfc => ?_)
          (fun a b _ _ _ _ hab => ?_) hwt hw
        . cases hfc with | intro st hst =>
          dsimp only [spawnCfg]
          by_cases hbp : B = parent
          . rw [hbp] at hst; rw [hst.1] at hact; cases hact
            exact Exists.intro _ (And.intro (by rw [fnUpdate_ne _ hbc, hbp, fnUpdate_same])
              (List.Mem.tail _ hst.2))
          . exact Exists.intro st (And.intro (by rw [fnUpdate_ne _ hbc, fnUpdate_ne _ hbp]; exact hst.1) hst.2)
        . cases hab with
          | inl hcu =>
            cases hcu with | intro A h1 =>
            cases h1 with | intro st h2 =>
            refine Or.inl (Exists.intro A ?_)
            have hAc : Not (A = child) := fun heq => hc (by rw [<- heq]; exact hinv.actors_used A st h2.1)
            dsimp only [spawnCfg]
            by_cases hAp : A = parent
            . rw [hAp] at h2; rw [h2.1] at hact; cases hact
              exact Exists.intro _ (And.intro (by rw [fnUpdate_ne _ hAc, hAp, fnUpdate_same])
                (List.Mem.tail _ h2.2))
            . exact Exists.intro st (And.intro (by rw [fnUpdate_ne _ hAc, fnUpdate_ne _ hAp]; exact h2.1) h2.2)
          | inr hinfo => exact Or.inr hinfo
      refine And.intro (fun hnroot z hz hzt => ?_) (fun hroot => ?_)
      . have hz0 : UnreleasedInCfg cfg z := by
          cases hz.1 with
          | head => dsimp only at hzt; exact absurd hzt.symm hbc
          | tail _ h1 =>
            cases h1 with
            | head => dsimp only at hzt; exact absurd hzt.symm hbc
            | tail _ h2 => exact And.intro h2 hz.2
        exact hlift z hzt ((huh B hB0).1 hnroot z hz0 hzt)
      . cases (huh B hB0).2 hroot with | intro w hw =>
        exact Exists.intro w (And.intro (And.intro (List.Mem.tail _ (List.Mem.tail _ hw.1.1)) hw.1.2)
          (And.intro hw.2.1 (And.intro hw.2.2.1 (hlift w hw.2.1 hw.2.2.2))))
  | @send x0 ys zToks sender target cs Phi hact _ _ _ hlen1 hlen2 _ hft hzip =>
    let cfg' := sendCfg cfg x0 ys zToks sender target cs Phi
    let zs := (zToks.zip cs).map (fun tc => Refob.mk tc.1 target tc.2)
    have hlift : forall B w, w.target = B -> ChainTo cfg w -> ChainTo cfg' w := by
      intro B w hwt hw
      refine chainTo_lift hinv
        (fun u hu _ => by
          dsimp only [UnreleasedInCfg, cfg', sendCfg]
          exact And.intro (List.mem_append.2 (Or.inr hu.1)) hu.2)
        (fun u _ _ hfc => ?_)
        (fun a b _ _ _ _ hab => ?_) hwt hw
      . cases hfc with | intro st hst =>
        dsimp only [cfg', sendCfg]
        by_cases hbs : B = sender
        . rw [hbs] at hst; rw [hst.1] at hact; cases hact
          have hf := hinv.func_sent sender _ hst.1
          refine Exists.intro _ (And.intro (by rw [hbs, fnUpdate_same]) ?_)
          exact List.mem_append.2 (Or.inr ((mem_incSent_iff hf).2
            (And.intro (fun _ h => by cases h) (fun _ => hst.2))))
        . exact Exists.intro st (And.intro (by rw [fnUpdate_ne _ hbs]; exact hst.1) hst.2)
      . cases hab with
        | inl hcu =>
          cases hcu with | intro A h1 =>
          cases h1 with | intro st h2 =>
          refine Or.inl (Exists.intro A ?_)
          dsimp only [cfg', sendCfg]
          by_cases hAs : A = sender
          . rw [hAs] at h2; rw [h2.1] at hact; cases hact
            have hf := hinv.func_sent sender _ h2.1
            refine Exists.intro _ (And.intro (by rw [hAs, fnUpdate_same]) ?_)
            exact List.mem_append.2 (Or.inr ((mem_incSent_iff hf).2
              (And.intro (fun _ h => by cases h) (fun _ => h2.2))))
          . exact Exists.intro st (And.intro (by rw [fnUpdate_ne _ hAs]; exact h2.1) h2.2)
        | inr hinfo =>
          refine Or.inr ?_
          by_cases hbt : b.target = target
          . dsimp only [cfg', sendCfg]; rw [hbt, fnUpdate_same]
            exact List.Mem.tail _ (by rw [<- hbt]; exact hinfo)
          . dsimp only [cfg', sendCfg]; rw [fnUpdate_ne _ hbt]; exact hinfo
    have hz_chain : forall B z, (cfg.actors B).isSome = true -> Not (RootSet cfg B) ->
        LMem z zs -> z.target = B -> UnreleasedInCfg cfg' z /\ ChainTo cfg' z /\ z.owner = target := by
      intro B z hB0 hnroot hz hzt
      cases send_ref_createdUsing_spec hlen1 hlen2 hz with | intro y hy =>
      cases hy with | intro c hc =>
      have hyz := hzip (y, c) hc.1; dsimp only at hyz
      have ha := hinv.facts_active sender _ y hact hyz.2.2
      have hyun : UnreleasedInCfg cfg y := And.intro ha.1 (fun h => ha.2.1 (hinv.rel_subset_deact y h))
      have hytB : y.target = B := by rw [hyz.2.1, <- hc.2.2.1]; exact hzt
      have hy_ch := hlift B y hytB ((huh B hB0).1 hnroot y hyun hytB)
      have hnr : Not (LMem z cfg.releasedRefs) := fun hrel =>
        hft z.tok (zip_refob_mem_toks hlen2 hz).1
          (List.mem_map.2 (Exists.intro z (And.intro (hinv.deact_subset z (hinv.rel_subset_deact z hrel)) rfl)))
      have hzun : UnreleasedInCfg cfg' z := And.intro (List.mem_append.2 (Or.inl hz)) hnr
      have hcu : ChainStep cfg' y z := Or.inl (Exists.intro sender (Exists.intro _ (And.intro
        (by dsimp only [cfg', sendCfg]; rw [fnUpdate_same])
        (List.mem_append.2 (Or.inl hc.2.2.2)))))
      exact And.intro hzun (And.intro (chainTo_extend hy_ch hzun hcu) hc.2.1)
    intro B hB
    have hB0 : (cfg.actors B).isSome = true := by
      dsimp only [cfg', sendCfg] at hB
      exact (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ B).1 hB
    have hroot_mono : RootSet cfg B -> RootSet cfg' B := by
      intro hr
      cases hr with
      | inl hrho => exact Or.inl hrho
      | inr happ =>
        cases happ with | intro E h1 =>
        cases h1 with | intro src h2 =>
        cases h2 with | intro refs h3 =>
        refine Or.inr (Exists.intro E (Exists.intro src (Exists.intro refs (And.intro h3.1 (And.intro ?_ h3.2.2)))))
        by_cases hEt : E = target
        . dsimp only [cfg', sendCfg]; rw [hEt, fnUpdate_same]
          exact List.Mem.tail _ (by rw [<- hEt]; exact h3.2.1)
        . dsimp only [cfg', sendCfg]; rw [fnUpdate_ne _ hEt]; exact h3.2.1
    refine And.intro (fun hnroot z hz hzt => ?_) (fun hroot => ?_)
    . have hnroot0 : Not (RootSet cfg B) := fun h => hnroot (hroot_mono h)
      dsimp only [cfg', sendCfg, UnreleasedInCfg] at hz
      rw [LMem, List.mem_append] at hz
      cases hz.1 with
      | inl hzs => exact (hz_chain B z hB0 hnroot0 hzs hzt).2.1
      | inr hcre => exact hlift B z hzt ((huh B hB0).1 hnroot0 z (And.intro hcre hz.2) hzt)
    . by_cases hroot0 : RootSet cfg B
      . cases (huh B hB0).2 hroot0 with | intro w hw =>
        exact Exists.intro w (And.intro (And.intro (List.mem_append.2 (Or.inr hw.1.1)) hw.1.2)
          (And.intro hw.2.1 (And.intro hw.2.2.1 (hlift B w hw.2.1 hw.2.2.2))))
      . have htz : LMem target cfg.chi /\ Exists fun z => LMem z zs /\ z.target = B := by
          cases hroot with
          | inl hrho => exact absurd (Or.inl hrho) hroot0
          | inr happ =>
            cases happ with | intro E h1 =>
            cases h1 with | intro src h2 =>
            cases h2 with | intro refs h3 =>
            by_cases hEt : E = target
            . have hm0' := h3.2.1; dsimp only [cfg', sendCfg] at hm0'; rw [hEt, fnUpdate_same] at hm0'
              cases hm0' with
              | head => exact And.intro (by rw [<- hEt]; exact h3.1) h3.2.2
              | tail _ hm0 =>
                exact absurd (Or.inr (Exists.intro E (Exists.intro src (Exists.intro refs
                  (And.intro h3.1 (And.intro (by rw [hEt]; exact hm0) h3.2.2)))))) hroot0
            . dsimp only [cfg', sendCfg] at h3; rw [fnUpdate_ne _ hEt] at h3
              exact absurd (Or.inr (Exists.intro E (Exists.intro src (Exists.intro refs h3)))) hroot0
        cases htz.2 with | intro z hz =>
        have hzc := hz_chain B z hB0 hroot0 hz.1 hz.2
        exact Exists.intro z (And.intro hzc.1 (And.intro hz.2
          (And.intro (by rw [hzc.2.2]; exact htz.1) hzc.2.1)))
  | @receive src actor refs Phi hact _ =>
    let cfg' := receiveCfg cfg src actor refs Phi
    have hna : Not (LMem actor cfg.chi) := hinv.disjoint_chi actor (by rw [hact]; rfl)
    refine unrelHasChain_of_lift huh
      (fun B hB => (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ B).1 hB)
      (fun B _ => ?_) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun B w _ hwt hw => ?_)
    . constructor
      . intro h; cases h with
        | inl hr => exact Or.inl hr
        | inr ha =>
          cases ha with | intro E h1 => cases h1 with | intro src' h2 => cases h2 with | intro refs' h3 =>
          have hEa : Not (E = actor) := fun heq => hna (by rw [<- heq]; exact h3.1)
          dsimp only [cfg', receiveCfg] at h3; rw [fnUpdate_ne _ hEa] at h3
          exact Or.inr (Exists.intro E (Exists.intro src' (Exists.intro refs' h3)))
      . intro h; cases h with
        | inl hr => exact Or.inl hr
        | inr ha =>
          cases ha with | intro E h1 => cases h1 with | intro src' h2 => cases h2 with | intro refs' h3 =>
          have hEa : Not (E = actor) := fun heq => hna (by rw [<- heq]; exact h3.1)
          refine Or.inr (Exists.intro E (Exists.intro src' (Exists.intro refs'
            (And.intro h3.1 (And.intro ?_ h3.2.2)))))
          dsimp only [cfg', receiveCfg]; rw [fnUpdate_ne _ hEa]; exact h3.2.1
    . refine chainTo_lift (cfg' := cfg') hinv (fun _ hu _ => hu) (fun u _ _ hfc => ?_)
        (fun a b _ _ _ _ hab => ?_) hwt hw
      . cases hfc with | intro st hst =>
        by_cases hBa : B = actor
        . rw [hBa] at hst; rw [hst.1] at hact; cases hact
          refine Exists.intro _ (And.intro (by dsimp only [cfg', receiveCfg]; rw [hBa, fnUpdate_same]) ?_)
          dsimp only; apply List.mem_append.2; apply Or.inr
          cases src with
          | none => exact hst.2
          | some x =>
            exact (mem_incRecv_iff (hinv.func_recv actor _ hst.1)).2
              (And.intro (fun _ h => by cases h) (fun _ => hst.2))
        . exact Exists.intro st
            (And.intro (by dsimp only [cfg', receiveCfg]; rw [fnUpdate_ne _ hBa]; exact hst.1) hst.2)
      . cases hab with
        | inl hcu =>
          cases hcu with | intro A h1 => cases h1 with | intro st h2 =>
          refine Or.inl (Exists.intro A ?_)
          by_cases hAa : A = actor
          . rw [hAa] at h2; rw [h2.1] at hact; cases hact
            refine Exists.intro _ (And.intro (by dsimp only [cfg', receiveCfg]; rw [hAa, fnUpdate_same]) ?_)
            dsimp only; apply List.mem_append.2; apply Or.inr
            cases src with
            | none => exact h2.2
            | some x =>
              exact (mem_incRecv_iff (hinv.func_recv actor _ h2.1)).2
                (And.intro (fun _ h => by cases h) (fun _ => h2.2))
          . exact Exists.intro st
              (And.intro (by dsimp only [cfg', receiveCfg]; rw [fnUpdate_ne _ hAa]; exact h2.1) h2.2)
        | inr hinfo =>
          refine Or.inr ?_
          by_cases hbt : b.target = actor
          . dsimp only [cfg', receiveCfg]; rw [hbt, fnUpdate_same]
            exact mem_erase_of_ne (by rw [<- hbt]; exact hinfo) (fun h => by cases h)
          . dsimp only [cfg', receiveCfg]; rw [fnUpdate_ne _ hbt]; exact hinfo
  | @idle actor Phi hact =>
    refine unrelHasChain_of_lift huh
      (fun B hB => (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ B).1 hB)
      (fun _ _ => Iff.rfl) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun B w _ hwt hw => ?_)
    refine chainTo_lift (cfg' := idleCfg cfg actor Phi) hinv (fun _ hu _ => hu) (fun u _ _ hfc => ?_)
      (fun a b _ _ _ _ hab => ?_) hwt hw
    . cases hfc with | intro st hst =>
      by_cases hBa : B = actor
      . rw [hBa] at hst; rw [hst.1] at hact; cases hact
        exact Exists.intro (ActorState.mk ActorMode.idle Phi)
          (And.intro (by dsimp only [idleCfg]; rw [hBa, fnUpdate_same]) hst.2)
      . exact Exists.intro st (And.intro (by dsimp only [idleCfg]; rw [fnUpdate_ne _ hBa]; exact hst.1) hst.2)
    . cases hab with
      | inl hcu =>
        cases hcu with | intro A h1 => cases h1 with | intro st h2 =>
        refine Or.inl (Exists.intro A ?_)
        by_cases hAa : A = actor
        . rw [hAa] at h2; rw [h2.1] at hact; cases hact
          exact Exists.intro (ActorState.mk ActorMode.idle Phi)
            (And.intro (by dsimp only [idleCfg]; rw [hAa, fnUpdate_same]) h2.2)
        . exact Exists.intro st (And.intro (by dsimp only [idleCfg]; rw [fnUpdate_ne _ hAa]; exact h2.1) h2.2)
      | inr hinfo => exact Or.inr hinfo
  | @sendInfo y z sender _ target Phi hact _ _ _ hzt _ =>
    let cfg' := sendInfoCfg cfg y z sender target Phi
    refine unrelHasChain_of_lift huh
      (fun B hB => (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ B).1 hB)
      (fun B _ => rootSet_iff_of_cons_nonapp (cfg := cfg) (cfg' := cfg') (m0 := Msg.info y z)
        rfl rfl rfl (fun _ _ h => by cases h) B)
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun B w _ hwt hw => ?_)
    refine chainTo_lift (cfg' := cfg') hinv (fun _ hu _ => hu) (fun u _ _ hfc => ?_)
      (fun a b _ _ _ _ hab => ?_) hwt hw
    . cases hfc with | intro st hst =>
      by_cases hBs : B = sender
      . rw [hBs] at hst; rw [hst.1] at hact; cases hact
        have hf0 := hinv.func_sent sender _ hst.1
        have hf : FunctionalSent (stripCreatedUsing y z Phi) :=
          fun w n1 n2 h1 h2 => hf0 w n1 n2 (mem_stripCreatedUsing_iff.1 h1).1 (mem_stripCreatedUsing_iff.1 h2).1
        refine Exists.intro _ (And.intro (by dsimp only [cfg', sendInfoCfg]; rw [hBs, fnUpdate_same]) ?_)
        exact (mem_incSent_iff hf).2 (And.intro (fun _ h => by cases h)
          (fun _ => mem_stripCreatedUsing_iff.2 (And.intro hst.2 (fun h => by cases h))))
      . exact Exists.intro st (And.intro (by dsimp only [cfg', sendInfoCfg]; rw [fnUpdate_ne _ hBs]; exact hst.1) hst.2)
    . cases hab with
      | inl hcu =>
        cases hcu with | intro A h1 => cases h1 with | intro st h2 =>
        by_cases hcut : A = sender /\ a = y /\ b = z
        . rw [hcut.2.1, hcut.2.2]; refine Or.inr ?_
          dsimp only [cfg', sendInfoCfg]; rw [hzt, fnUpdate_same]; exact List.Mem.head _
        . refine Or.inl (Exists.intro A ?_)
          by_cases hAs : A = sender
          . rw [hAs] at h2; rw [h2.1] at hact; cases hact
            have hf0 := hinv.func_sent sender _ h2.1
            have hf : FunctionalSent (stripCreatedUsing y z Phi) :=
              fun w n1 n2 h1 h2 => hf0 w n1 n2 (mem_stripCreatedUsing_iff.1 h1).1 (mem_stripCreatedUsing_iff.1 h2).1
            have hne : Not (Fact.createdUsing a b = Fact.createdUsing y z) := fun heq =>
              hcut (And.intro hAs (And.intro (Fact.createdUsing.inj heq).1 (Fact.createdUsing.inj heq).2))
            refine Exists.intro _ (And.intro (by dsimp only [cfg', sendInfoCfg]; rw [hAs, fnUpdate_same]) ?_)
            exact (mem_incSent_iff hf).2 (And.intro (fun _ h => by cases h)
              (fun _ => mem_stripCreatedUsing_iff.2 (And.intro h2.2 hne)))
          . exact Exists.intro st
              (And.intro (by dsimp only [cfg', sendInfoCfg]; rw [fnUpdate_ne _ hAs]; exact h2.1) h2.2)
      | inr hinfo =>
        refine Or.inr ?_
        by_cases hbt : b.target = target
        . dsimp only [cfg', sendInfoCfg]; rw [hbt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hbt]; exact hinfo)
        . dsimp only [cfg', sendInfoCfg]; rw [fnUpdate_ne _ hbt]; exact hinfo
  | @info y z _ target Phi hact _ _ hzt _ =>
    refine unrelHasChain_of_lift huh
      (fun B hB => (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ B).1 hB)
      (fun B _ => rootSet_iff_of_erase_nonapp (cfg := cfg) (cfg' := infoCfg cfg y z target Phi)
        (m0 := Msg.info y z) rfl rfl rfl (fun _ _ h => by cases h) B)
      (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ _ _ _ hw => chain_info_lift hinv hact hzt hw)
  | @sendRelease x0 sender tgt n Phi hact _ _ _ _ _ =>
    refine unrelHasChain_of_lift huh
      (fun B hB => (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ B).1 hB)
      (fun B _ => rootSet_iff_of_cons_nonapp (cfg := cfg) (cfg' := sendReleaseCfg cfg x0 sender tgt n Phi)
        (m0 := Msg.release x0 n) rfl rfl rfl (fun _ _ h => by cases h) B)
      (fun u hu => And.intro hu.1 hu.2) (fun u hu => And.intro hu.1 hu.2) (fun _ h => h)
      (fun B w _ hwt hw => ?_)
    refine chainTo_lift (cfg' := sendReleaseCfg cfg x0 sender tgt n Phi) hinv
      (fun _ hu _ => hu) (fun u _ _ hfc => ?_) (fun a b _ _ _ _ hab => ?_) hwt hw
    . cases hfc with | intro st hst =>
      by_cases hBs : B = sender
      . rw [hBs] at hst; rw [hst.1] at hact; cases hact
        refine Exists.intro _ (And.intro (by dsimp only [sendReleaseCfg]; rw [hBs, fnUpdate_same]) ?_)
        exact mem_stripActiveAndSent_iff.2 (And.intro hst.2 (And.intro (fun h => by cases h) (fun _ h => by cases h)))
      . exact Exists.intro st (And.intro (by dsimp only [sendReleaseCfg]; rw [fnUpdate_ne _ hBs]; exact hst.1) hst.2)
    . cases hab with
      | inl hcu =>
        cases hcu with | intro A h1 => cases h1 with | intro st h2 =>
        refine Or.inl (Exists.intro A ?_)
        by_cases hAs : A = sender
        . rw [hAs] at h2; rw [h2.1] at hact; cases hact
          refine Exists.intro _ (And.intro (by dsimp only [sendReleaseCfg]; rw [hAs, fnUpdate_same]) ?_)
          exact mem_stripActiveAndSent_iff.2 (And.intro h2.2 (And.intro (fun h => by cases h) (fun _ h => by cases h)))
        . exact Exists.intro st (And.intro (by dsimp only [sendReleaseCfg]; rw [fnUpdate_ne _ hAs]; exact h2.1) h2.2)
      | inr hinfo =>
        refine Or.inr ?_
        by_cases hbt : b.target = tgt
        . dsimp only [sendReleaseCfg]; rw [hbt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hbt]; exact hinfo)
        . dsimp only [sendReleaseCfg]; rw [fnUpdate_ne _ hbt]; exact hinfo
  | @release x0 _ target n Phi hact _ _ hm hder =>
    intro B hB
    have hB0 : (cfg.actors B).isSome = true :=
      (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ B).1 hB
    have hroot := rootSet_iff_of_erase_nonapp (cfg := cfg) (cfg' := releaseCfg cfg x0 target n Phi)
      (m0 := Msg.release x0 n) rfl rfl rfl (fun _ _ h => by cases h) B
    refine And.intro (fun hnroot z hz hzt => ?_) (fun hrt => ?_)
    . have hzne : Not (z = x0) := fun heq => hz.2 (by rw [heq]; exact List.Mem.head _)
      have hz0 : UnreleasedInCfg cfg z := And.intro hz.1 (fun h => hz.2 (List.Mem.tail _ h))
      exact chain_release_lift hinv hact hm hder hzne ((huh B hB0).1 (fun h => hnroot (hroot.2 h)) z hz0 hzt)
    . cases (huh B hB0).2 (hroot.1 hrt) with | intro w hw =>
      have hwne : Not (w = x0) := fun heq => by
        have hown := (hinv.msgs_release target x0 n hm).2.2.2.2.2.1
        rw [<- heq] at hown; exact hinv.disjoint_chi w.owner hown hw.2.2.1
      exact Exists.intro w (And.intro (And.intro hw.1.1 (fun hmem => by
        cases hmem with | head => exact hwne rfl | tail _ htail => exact hw.1.2 htail))
        (And.intro hw.2.1 (And.intro hw.2.2.1 (chain_release_lift hinv hact hm hder hwne hw.2.2.2))))
  | @compaction x0 _ target Phi hact _ _ _ hrelPhi =>
    have hxrel : LMem x0 cfg.releasedRefs := (hinv.facts_released target _ x0 hact hrelPhi).1
    refine unrelHasChain_of_lift huh
      (fun B hB => (isSome_fnUpdate_of_isSome _ (by rw [hact]; rfl) _ B).1 hB)
      (fun _ _ => Iff.rfl) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun B w _ hwt hw => ?_)
    refine chainTo_lift hinv
      (fun _ hu _ => by dsimp only [UnreleasedInCfg, compactionCfg]; exact hu)
      (fun u hu _ hfc => ?_) (fun a b _ _ _ _ hab => ?_) hwt hw
    . cases hfc with | intro st hst =>
      by_cases hBt : B = target
      . rw [hBt] at hst; rw [hst.1] at hact; cases hact
        have hne : Not (u = x0) := fun heq => hu.2 (by rw [heq]; exact hxrel)
        refine Exists.intro _ (And.intro (by dsimp only [compactionCfg]; rw [hBt, fnUpdate_same]) ?_)
        exact mem_stripCompacted_iff.2 (And.intro hst.2 (And.intro (fun heq => hne (Fact.created.inj heq))
          (And.intro (fun h => by cases h) (fun _ h => by cases h))))
      . exact Exists.intro st (And.intro (by dsimp only [compactionCfg]; rw [fnUpdate_ne _ hBt]; exact hst.1) hst.2)
    . cases hab with
      | inl hcu =>
        cases hcu with | intro A h1 => cases h1 with | intro st h2 =>
        refine Or.inl (Exists.intro A ?_)
        by_cases hAt : A = target
        . rw [hAt] at h2; rw [h2.1] at hact; cases hact
          refine Exists.intro _ (And.intro (by dsimp only [compactionCfg]; rw [hAt, fnUpdate_same]) ?_)
          exact mem_stripCompacted_iff.2 (And.intro h2.2 (And.intro (fun h => by cases h)
            (And.intro (fun h => by cases h) (fun _ h => by cases h))))
        . exact Exists.intro st (And.intro (by dsimp only [compactionCfg]; rw [fnUpdate_ne _ hAt]; exact h2.1) h2.2)
      | inr hinfo => exact Or.inr hinfo
  | snapshot _ => exact huh
  | @inMsg src tgt zToks bs hrho _ _ _ _ hbs =>
    let cfg' := inMsgCfg cfg src tgt zToks bs
    let refs := (zToks.zip bs).map (fun tb => Refob.mk tb.1 tgt tb.2)
    have htgt_some : (cfg.actors tgt).isSome = true := hinv.rho_internal tgt hrho
    have hroot : forall B, RootSet cfg' B <-> RootSet cfg B := by
      intro B
      constructor
      . intro h; cases h with
        | inl hr => exact Or.inl hr
        | inr ha =>
          cases ha with | intro E h1 => cases h1 with | intro src' h2 => cases h2 with | intro refs' h3 =>
          dsimp only [cfg', inMsgCfg] at h3
          have hEt : Not (E = tgt) := fun heq => by
            rw [heq] at h3
            simp only [LMem, List.mem_append, List.mem_filter] at h3
            cases h3.1 with
            | inl hf => simp [htgt_some] at hf
            | inr hc0 => exact hinv.disjoint_chi tgt htgt_some hc0
          rw [fnUpdate_ne _ hEt] at h3
          have hEc : LMem E cfg.chi := by
            simp only [LMem, List.mem_append, List.mem_filter] at h3
            cases h3.1 with
            | inr hc0 => exact hc0
            | inl hf =>
              exfalso
              have hnot : (cfg.actors E).isSome = false /\ Not (LMem E cfg.chi) := by
                cases ha0 : (cfg.actors E).isSome <;> simp [ha0] at hf
                exact And.intro rfl (fun hc0 => by simp [hc0] at hf)
              cases (hinv.msgs_app E src' refs' h3.2.1).1 with
              | inl his => rw [his] at hnot; cases hnot.1
              | inr hc0 => exact hnot.2 hc0
          exact Or.inr (Exists.intro E (Exists.intro src' (Exists.intro refs'
            (And.intro hEc (And.intro h3.2.1 h3.2.2)))))
      . intro h; cases h with
        | inl hr => exact Or.inl hr
        | inr ha =>
          cases ha with | intro E h1 => cases h1 with | intro src' h2 => cases h2 with | intro refs' h3 =>
          have hEt : Not (E = tgt) := fun heq => hinv.disjoint_chi tgt htgt_some (by rw [<- heq]; exact h3.1)
          refine Or.inr (Exists.intro E (Exists.intro src' (Exists.intro refs' ?_)))
          dsimp only [cfg', inMsgCfg]
          exact And.intro (List.mem_append.2 (Or.inr h3.1))
            (And.intro (by rw [fnUpdate_ne _ hEt]; exact h3.2.1) h3.2.2)
    have hlift : forall B w, w.target = B -> ChainTo cfg w -> ChainTo cfg' w := by
      intro B w hwt hw
      refine chainTo_lift (cfg' := cfg') hinv
        (fun u hu _ => by
          dsimp only [UnreleasedInCfg, cfg', inMsgCfg]
          exact And.intro (List.mem_append.2 (Or.inr hu.1)) hu.2)
        (fun _ _ _ hfc => hfc)
        (fun a b _ _ _ _ hab => ?_) hwt hw
      cases hab with
      | inl hcu => exact Or.inl hcu
      | inr hinfo =>
        refine Or.inr ?_
        by_cases hbt : b.target = tgt
        . dsimp only [cfg', inMsgCfg]; rw [hbt, fnUpdate_same]; exact List.Mem.tail _ (by rw [<- hbt]; exact hinfo)
        . dsimp only [cfg', inMsgCfg]; rw [fnUpdate_ne _ hbt]; exact hinfo
    intro B hB
    refine And.intro (fun hnroot z hz hzt => ?_) (fun hrt => ?_)
    . dsimp only [cfg', inMsgCfg, UnreleasedInCfg] at hz
      rw [LMem, List.mem_append] at hz
      cases hz.1 with
      | inl hrefs =>
        exfalso
        rw [List.mem_map] at hrefs
        cases hrefs with | intro tb htb =>
        have hb : LMem tb.2 bs := (List.of_mem_zip htb.1).2
        have htb2 : tb.2 = B := by rw [<- htb.2] at hzt; exact hzt
        rw [htb2] at hb
        exact hnroot (Or.inl (hbs B hb hB))
      | inr hcre =>
        exact hlift B z hzt ((huh B hB).1 (fun h => hnroot ((hroot B).2 h)) z (And.intro hcre hz.2) hzt)
    . cases (huh B hB).2 ((hroot B).1 hrt) with | intro w hw =>
      exact Exists.intro w (And.intro (And.intro (List.mem_append.2 (Or.inr hw.1.1)) hw.1.2)
        (And.intro hw.2.1 (And.intro (List.mem_append.2 (Or.inr hw.2.2.1))
          (hlift B w hw.2.1 hw.2.2.2))))
  | @outMsg src ext refs hext hm =>
    let cfg' := outMsgCfg cfg src ext refs
    have hroot : forall B, (cfg.actors B).isSome = true -> (RootSet cfg' B <-> RootSet cfg B) := by
      intro B hB
      constructor
      . intro h; cases h with
        | inl hrho =>
          simp only [cfg', outMsgCfg, LMem, List.mem_append, List.mem_filter, List.mem_map] at hrho
          cases hrho with
          | inl hnew =>
            cases hnew.1 with | intro z hz =>
            exact Or.inr (Exists.intro ext (Exists.intro src (Exists.intro refs
              (And.intro hext (And.intro hm (Exists.intro z hz))))))
          | inr hold => exact Or.inl hold
        | inr happ =>
          cases happ with | intro E h1 => cases h1 with | intro src' h2 => cases h2 with | intro refs' h3 =>
          refine Or.inr (Exists.intro E (Exists.intro src' (Exists.intro refs' (And.intro h3.1 (And.intro ?_ h3.2.2)))))
          dsimp only [cfg', outMsgCfg] at h3
          by_cases hEe : E = ext
          . have hm0 := h3.2.1; rw [hEe, fnUpdate_same] at hm0; rw [hEe]; exact List.mem_of_mem_erase hm0
          . rw [fnUpdate_ne _ hEe] at h3; exact h3.2.1
      . intro h; cases h with
        | inl hrho => exact Or.inl (List.mem_append.2 (Or.inr hrho))
        | inr happ =>
          by_cases hrhoB : LMem B cfg.rho
          . exact Or.inl (List.mem_append.2 (Or.inr hrhoB))
          . cases happ with | intro E h1 => cases h1 with | intro src' h2 => cases h2 with | intro refs' h3 =>
            by_cases hEe : E = ext
            . by_cases heq : Msg.app src' refs' = Msg.app src refs
              . cases heq
                cases h3.2.2 with | intro z hz =>
                refine Or.inl (List.mem_append.2 (Or.inl ?_))
                simp only [List.mem_filter, List.mem_map]
                refine And.intro (Exists.intro z (And.intro hz.1 hz.2)) ?_
                simp [hB, hrhoB]
              . refine Or.inr (Exists.intro E (Exists.intro src' (Exists.intro refs'
                  (And.intro h3.1 (And.intro ?_ h3.2.2)))))
                dsimp only [cfg', outMsgCfg]; rw [hEe, fnUpdate_same]
                exact mem_erase_of_ne (by rw [<- hEe]; exact h3.2.1) heq
            . refine Or.inr (Exists.intro E (Exists.intro src' (Exists.intro refs'
                (And.intro h3.1 (And.intro ?_ h3.2.2)))))
              dsimp only [cfg', outMsgCfg]; rw [fnUpdate_ne _ hEe]; exact h3.2.1
    refine unrelHasChain_of_lift huh (fun _ h => h) hroot (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun B w hB hwt hw => ?_)
    refine chainTo_lift (cfg' := cfg') hinv
      (fun _ hu _ => by dsimp only [UnreleasedInCfg, cfg', outMsgCfg]; exact hu)
      (fun _ _ _ hfc => hfc) (fun a b _ _ _ hbt hab => ?_) hwt hw
    cases hab with
    | inl hcu => exact Or.inl hcu
    | inr hinfo =>
      have hbe : Not (b.target = ext) := fun heq => hinv.disjoint_chi B hB (by rw [<- hbt, heq]; exact hext)
      refine Or.inr ?_; dsimp only [cfg', outMsgCfg]; rw [fnUpdate_ne _ hbe]; exact hinfo
  | @releaseOut x0 ext n _ _ =>
    refine unrelHasChain_of_lift huh (fun _ h => h)
      (fun B _ => rootSet_iff_of_erase_nonapp (cfg := cfg)
        (cfg' := { cfg with msgs := fnUpdate cfg.msgs ext ((cfg.msgs ext).erase (Msg.release x0 n)) })
        (m0 := Msg.release x0 n) rfl rfl rfl (fun _ _ h => by cases h) B)
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun B w _ hwt hw => ?_)
    refine chainTo_lift (cfg' := { cfg with msgs := fnUpdate cfg.msgs ext ((cfg.msgs ext).erase (Msg.release x0 n)) })
      hinv (fun _ hu _ => hu) (fun _ _ _ hfc => hfc) (fun a b _ _ _ _ hab => ?_) hwt hw
    cases hab with
    | inl hcu => exact Or.inl hcu
    | inr hinfo =>
      refine Or.inr ?_
      by_cases hbt : b.target = ext
      . dsimp only; rw [hbt, fnUpdate_same]; exact mem_erase_of_ne (by rw [<- hbt]; exact hinfo) (fun h => by cases h)
      . dsimp only; rw [fnUpdate_ne _ hbt]; exact hinfo
  | @infoOut y z ext hext _ =>
    refine unrelHasChain_of_lift huh (fun _ h => h)
      (fun B _ => rootSet_iff_of_erase_nonapp (cfg := cfg)
        (cfg' := { cfg with msgs := fnUpdate cfg.msgs ext ((cfg.msgs ext).erase (Msg.info y z)) })
        (m0 := Msg.info y z) rfl rfl rfl (fun _ _ h => by cases h) B)
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun B w hB hwt hw => ?_)
    refine chainTo_lift (cfg' := { cfg with msgs := fnUpdate cfg.msgs ext ((cfg.msgs ext).erase (Msg.info y z)) })
      hinv (fun _ hu _ => hu) (fun _ _ _ hfc => hfc) (fun a b _ _ _ hbt hab => ?_) hwt hw
    cases hab with
    | inl hcu => exact Or.inl hcu
    | inr hinfo =>
      have hbe : Not (b.target = ext) := fun heq => hinv.disjoint_chi B hB (by rw [<- hbt, heq]; exact hext)
      refine Or.inr ?_; dsimp only; rw [fnUpdate_ne _ hbe]; exact hinfo

/-- Lemma 5.2 (Chain Lemma): every reachable internal actor outside `RootSet` has a chain to every
    unreleased refob targeting it; every internal actor in `RootSet` has a chain to an external-owned
    unreleased refob targeting it. -/
theorem lemma5_2_chain_lemma {cfg : Config} (hreach : Reachable cfg) : UnrelHasChain cfg := by
  cases hreach with | intro cfg0 h =>
  have hin : forall {c}, StepStar cfg0 c -> UnrelHasChain c := by
    intro c hstar
    induction hstar with
    | refl => exact init_unrelHasChain h.1
    | @tail c1 c2 c3 hs0 hstep ih =>
      exact step_unrelHasChain
        (reachable_cfgInv (Exists.intro cfg0 (And.intro h.1 hs0))) hstep ih
  exact hin h.2

/-- Repaired simple-garbage predicate (Theorem 5.3 with `Active` and no `CreatedUsing` guards). -/
def SimpleGarbage (cfg : Config) (B : ActorId) (Phi : KnowledgeSet) : Prop :=
  cfg.actors B = some (ActorState.mk ActorMode.idle Phi) /\
  Not (LMem B cfg.rho) /\
  (forall x, LMem (Fact.created x) Phi ->
    x.owner = B /\ LMem (Fact.active x) Phi /\
    Exists fun n => Derives Phi (Fact.sent x n) /\ Derives Phi (Fact.received x n)) /\
  (forall x y, Not (LMem (Fact.createdUsing x y) Phi))

/-- Theorem 5.3 (repaired simple garbage): an actor satisfying `SimpleGarbage` forms a singleton
    `ClosedBlocked` set and is `OperTerminated`. -/
theorem theorem5_3_simple_garbage {cfg : Config} (hreach : Reachable cfg) {B : ActorId}
    {Phi : KnowledgeSet} (hsg : SimpleGarbage cfg B Phi) :
    ClosedBlocked cfg [B] /\ OperTerminated cfg B := by
  have hinv := reachable_cfgInv hreach
  have hB : cfg.actors B = some (ActorState.mk ActorMode.idle Phi) := hsg.1
  have hB_some : (cfg.actors B).isSome = true := by rw [hB]; rfl
  have hcreated_props : forall x, LMem (Fact.created x) Phi ->
      x.owner = B /\ LMem (Fact.active x) Phi /\ Not (LMem x cfg.deactivatedRefs) /\
        countAlong x (cfg.msgs B) = 0 /\ forall y, Not (ChainStep cfg x y) := by
    intro x hcx
    have hp := hsg.2.2.1 x hcx
    have hfa := hinv.facts_active B _ x hB hp.2.1
    have hfc := hinv.facts_created B _ x hB hcx
    have hnd : Not (LMem x cfg.deactivatedRefs) := hfa.2.1
    have hnr : Not (LMem x cfg.releasedRefs) := fun h => hnd (hinv.rel_subset_deact x h)
    cases hp.2.2 with | intro n hn =>
    have hsc := (hinv.sent_eq_cnt B _ x hB hfa.1 hp.1 hnd n).1 hn.1
    have hrc := (hinv.recv_eq_cnt B _ x hB hfc.1 hfc.2 hnr n).1 hn.2
    have hbal := hinv.count_balance x hfc.1 (by rw [hp.1, hB]; rfl) (by rw [hfc.2, hB]; rfl)
    have hzero : countAlong x (cfg.msgs B) = 0 := by rw [<- hfc.2]; omega
    refine And.intro hp.1 (And.intro hp.2.1 (And.intro hnd (And.intro hzero (fun y hcs => ?_))))
    cases hcs with
    | inl hcu =>
      cases hcu with | intro A h1 => cases h1 with | intro st h2 =>
      have hfu := hinv.facts_createdUsing A st x y h2.1 h2.2
      have hAB : A = B := by rw [<- hfu.2.2.1, hp.1]
      rw [hAB, hB] at h2; cases h2.1; exact hsg.2.2.2 x y h2.2
    | inr hinfo =>
      have hyt := (hinv.msgs_info y.target x y hinfo).2.2.2.1
      have hpos : 0 < countAlong x (cfg.msgs B) :=
        countAlong_pos_of_mem (x := x) (by rw [<- hyt, hfc.2] at hinfo; exact hinfo) (by simp [isAppOrInfoAlongB])
      omega
  have hchain_props : forall w, w.target = B -> ChainTo cfg w ->
      w.owner = B /\ Not (LMem w cfg.deactivatedRefs) /\ countAlong w (cfg.msgs B) = 0 := by
    intro w hwt hch
    cases hch with | intro x1 h1 => cases h1 with | intro xs h2 =>
    have hx1t : x1.target = B := by rw [chainSteps_target_eq hinv h2.1.2.2, h2.2, hwt]
    cases h2.1.2.1 with | intro st hst =>
    rw [hx1t, hB] at hst; cases hst.1
    have hcp := hcreated_props x1 hst.2
    have hxs : xs = [] := by
      cases h2.1.2.2 with
      | nil => rfl
      | cons _ hstep _ => exact absurd hstep (hcp.2.2.2.2 _)
    have hwx : w = x1 := by rw [<- h2.2, hxs]; rfl
    rw [hwx]
    exact And.intro hcp.1 (And.intro hcp.2.2.1 hcp.2.2.2.1)
  have hch := lemma5_2_chain_lemma hreach B hB_some
  have hnroot : Not (RootSet cfg B) := fun hroot => by
    cases hch.2 hroot with | intro w hw =>
    have hwp := hchain_props w hw.2.1 hw.2.2.2
    exact hinv.disjoint_chi B hB_some (by rw [<- hwp.1]; exact hw.2.2.1)
  have hclosed : ClosedSet cfg [B] := by
    intro B' x hB' hux hxt
    simp only [LMem, List.mem_cons, List.not_mem_nil, or_false] at hB'
    simp only [LMem, List.mem_cons, List.not_mem_nil, or_false]
    rw [hB'] at hxt
    exact (hchain_props x hxt (hch.1 hnroot x hux hxt)).1
  have hmsgs : cfg.msgs B = [] := by
    cases hm0 : cfg.msgs B with
    | nil => rfl
    | cons m ms =>
      exfalso
      have hm : LMem m (cfg.msgs B) := by rw [hm0]; exact List.Mem.head _
      have hl4 := lemma4_1_msg_unreleased_or_null hreach B m hm
      cases m with
      | app s rs =>
        cases s with
        | none => exact hsg.2.1 hl4
        | some x =>
          have hcp := hchain_props x hl4.2.2 (hch.1 hnroot x (And.intro hl4.1 hl4.2.1) hl4.2.2)
          have hpos := countAlong_pos_of_mem (x := x) hm (by simp [isAppOrInfoAlongB])
          omega
      | info y z =>
        have hcp := hchain_props y hl4.2.2 (hch.1 hnroot y (And.intro hl4.1 hl4.2.1) hl4.2.2)
        have hpos := countAlong_pos_of_mem (x := y) hm (by simp [isAppOrInfoAlongB])
        omega
      | release x n =>
        have hr := hinv.msgs_release B x n hm
        have hcp := hchain_props x hr.2.2.1 (hch.1 hnroot x (And.intro hr.2.1 hr.2.2.2.2.1) hr.2.2.1)
        exact hcp.2.1 hr.2.2.2.1
  have hcb : ClosedBlocked cfg [B] := And.intro (fun B' hB' => by
    simp only [LMem, List.mem_cons, List.not_mem_nil, or_false] at hB'
    rw [hB']; exact And.intro (Exists.intro Phi hB) (And.intro hsg.2.1 hmsgs)) hclosed
  exact And.intro hcb (closedBlocked_implies_operTerminated hreach hcb (List.Mem.head _))

end ChainLemmaAndSimpleGarbage
