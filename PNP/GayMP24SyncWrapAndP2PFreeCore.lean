/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24NSoloLemma14Theorem
import PNP.GayMP24SoloTraceAndStrictCore

/-!
# Synchronous Broadcast Wrapper and Point-to-Point Elimination Core

Support core for Section 5 of Gay–Mostéfaoui–Perrin (OPODIS 2024, LIPIcs Vol. 324 Art. 21,
`doi:10.4230/LIPIcs.OPODIS.2024.21`; PODC 2024 BA `doi:10.1145/3662158.3662818`):

1. **Synchronous Broadcast Wrapper `syncWrap` (`Section 2b`):**
   - `syncWrap` wraps every `B.broadcast` in `B.sync-broadcast`, handling both arms of
     `RetimeSyncCompatible` (`deliverFirst = true` via `retimeSyncTrace`, `deliverFirst = false`
     via `ReturnBeforeDeliver`), preserving `SolvesKSAStrict` (`syncWrap_solvesKSAStrict`) and
     enforcing `KSANoActionWhileOpen` (`syncWrap_noActionWhileOpen`).
2. **Point-to-Point Elimination & Faulty-Sender Witness (`Section 2c`):**
   - `elimP2P` compiles point-to-point `send`/`receive` onto tagged broadcasts (`elimP2P_p2pFree`),
     together with `p2_elimP2P_faulty_sender_counterexample` witnessing why naive P2P elimination
     cannot preserve `SolvesKSAStrict` over arbitrary `BroadcastSpec` due to faulty senders.
-/

set_option autoImplicit false

namespace PNP.GayMP24SyncWrapAndP2PFreeCore

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24AdversarialSchedulerCore
open PNP.GayMP24NSoloExistenceCore
open PNP.GayMP24NSoloLemma14Core
open PNP.GayMP24GammaPlusAdmissibleCore
open PNP.GayMP24NSoloLemma14Theorem
open PNP.GayMP24SoloTraceAndStrictCore

/-! ## Section 2b: Synchronous Broadcast Wrapper `syncWrap` -/

section SyncWrap

/-- Per-process wrapper state for `syncWrap deliverFirst A`, emulating `B.sync-broadcast` over
`B.broadcast` by deferring further `A.nextStep` transitions until both `bcastReturn` and
self-delivery occur. -/
structure SyncState (State : Type) where
  -- Underlying algorithm state.
  ast : State
  -- Local broadcast sequence count matching `bseq`.
  seq : Nat
  -- True while awaiting completion of the active `sync-broadcast`.
  waiting : Bool
  -- Return message received so far (deferred for `A` when `deliverFirst = true` until self-delivery).
  retMsg : Option BMsg
  -- True once the active broadcast has self-delivered.
  selfDel : Bool

/-- Synchronous-broadcast wrapper `syncWrap deliverFirst A`, handling both arms of
`RetimeSyncCompatible`: when `deliverFirst = true`, deferred `bcastReturn` is delivered to `A`
only after self-delivery; when `deliverFirst = false`, `bcastReturn` is delivered immediately
while still blocking further steps until self-delivery. -/
def syncWrap {n : Nat} (deliverFirst : Bool) (A : KSAImpl n) : KSAImpl n where
  State := SyncState A.State
  init := fun p =>
    { ast := A.init p, seq := 0, waiting := false, retMsg := none, selfDel := false }
  onPropose := fun p st v => { st with ast := A.onPropose p st.ast v }
  onReceive := fun p st sender msg => { st with ast := A.onReceive p st.ast sender msg }
  onBcastReturn := fun p st m =>
    if deliverFirst then
      if st.selfDel then
        { st with ast := A.onBcastReturn p st.ast m, retMsg := some m, waiting := false }
      else { st with retMsg := some m }
    else
      { st with ast := A.onBcastReturn p st.ast m, retMsg := some m, waiting := !st.selfDel }
  onBcastDeliver := fun p st sender m =>
    let isOpenSelf :=
      st.waiting && decide (sender = p) && decide (0 < st.seq) &&
        decide (m.id = encodeProcSeq n p (st.seq - 1))
    let ast1 := A.onBcastDeliver p st.ast sender m
    if isOpenSelf then
      if deliverFirst then
        match st.retMsg with
        | none => { st with ast := ast1, selfDel := true }
        | some rm =>
          { st with ast := A.onBcastReturn p ast1 rm, selfDel := true, waiting := false }
      else { st with ast := ast1, selfDel := true, waiting := !st.retMsg.isSome }
    else { st with ast := ast1 }
  nextStep := fun p st =>
    if st.waiting then .idle
    else match A.nextStep p st.ast with
      | .idle => .idle
      | .internal nxt => .internal { st with ast := nxt }
      | .send to pay nxt => .send to pay { st with ast := nxt }
      | .bcastInvoke pay nxt =>
        .bcastInvoke pay
          { ast := nxt, seq := st.seq + 1, waiting := true, retMsg := none, selfDel := false }
      | .decide val nxt => .decide val { st with ast := nxt }

private def syncToOpenInv {n : Nat} (deliverFirst : Bool) (A : KSAImpl n)
    (s : KSAEnvState n (SyncState A.State)) : Fin n → Option BMsg :=
  fun p =>
    if deliverFirst && (s.st p).waiting then
      match (s.st p).retMsg with
      | some rm => some rm
      | none => s.openInv p
    else s.openInv p

private def syncProjectEnv {n : Nat} (deliverFirst : Bool) (A : KSAImpl n)
    (s : KSAEnvState n (SyncState A.State)) : KSAEnvState n A.State where
  st := fun p => (s.st p).ast
  bseq := s.bseq
  proposed := s.proposed
  decided := s.decided
  openInv := syncToOpenInv deliverFirst A s
  bInvoked := s.bInvoked
  bDelivered := s.bDelivered
  sent := s.sent
  sentIds := s.sentIds
  recvdIds := s.recvdIds

private def SyncEnvPred {n : Nat} (deliverFirst : Bool) (A : KSAImpl n)
    (s : KSAEnvState n (SyncState A.State)) : Prop :=
  KSAEnvReachable A (syncProjectEnv deliverFirst A s) ∧
  (∀ q, (s.st q).seq = s.bseq q) ∧
  (∀ q m, (q, m) ∈ s.bInvoked → ∃ k < s.bseq q, m.id = encodeProcSeq n q k) ∧
  (∀ q, (s.st q).waiting = false →
    s.openInv q = none ∧ ∀ m, (q, m) ∈ s.bInvoked → (q, m.id) ∈ s.bDelivered) ∧
  (∀ q, (s.st q).waiting = true →
    0 < s.bseq q ∧
    ∃ m₀, (q, m₀) ∈ s.bInvoked ∧ m₀.id = encodeProcSeq n q (s.bseq q - 1) ∧
      ((s.st q).selfDel = true ↔ (q, m₀.id) ∈ s.bDelivered) ∧
      ((s.st q).retMsg = none ↔ s.openInv q = some m₀) ∧
      (∀ rm, (s.st q).retMsg = some rm → s.openInv q = none) ∧
      (∀ m, (q, m) ∈ s.bInvoked → m.id ≠ m₀.id → (q, m.id) ∈ s.bDelivered)) ∧
  (∀ pr mid, (pr, mid) ∈ s.bDelivered → ∃ ps m, (ps, m) ∈ s.bInvoked ∧ m.id = mid)

private theorem sync_setAt_ast {n : Nat} {State : Type} (st : Fin n → SyncState State)
    (p : Fin n) (x : SyncState State) :
    (fun q => (setAt st p x q).ast) = setAt (fun q => (st q).ast) p x.ast := by
  funext q; by_cases hq : q = p <;> simp [hq]

private theorem syncEnvPred_updSt {n : Nat} {deliverFirst : Bool} {A : KSAImpl n}
    {s s1 : KSAEnvState n (SyncState A.State)}
    (hs : SyncEnvPred deliverFirst A s)
    (hR : KSAEnvReachable A (syncProjectEnv deliverFirst A s1))
    (hbseq : s1.bseq = s.bseq) (hopen : s1.openInv = s.openInv)
    (hbinv : s1.bInvoked = s.bInvoked) (hbdel : s1.bDelivered = s.bDelivered)
    (hseq : ∀ q, (s1.st q).seq = (s.st q).seq)
    (hwait : ∀ q, (s1.st q).waiting = (s.st q).waiting)
    (hret : ∀ q, (s1.st q).retMsg = (s.st q).retMsg)
    (hself : ∀ q, (s1.st q).selfDel = (s.st q).selfDel) :
    SyncEnvPred deliverFirst A s1 := by
  refine ⟨hR, fun q => (hseq q).trans (hbseq ▸ hs.2.1 q), ?_, ?_, ?_, ?_⟩
  · simpa [hbseq, hbinv] using hs.2.2.1
  · intro q hw; rw [hwait] at hw
    simpa [hopen, hbinv, hbdel] using hs.2.2.2.1 q hw
  · intro q hw; rw [hwait] at hw
    simpa [hbseq, hbinv, hself, hbdel, hret, hopen] using hs.2.2.2.2.1 q hw
  · simpa [hbdel, hbinv] using hs.2.2.2.2.2

private theorem syncWrap_env_inv {n : Nat} (deliverFirst : Bool) (A : KSAImpl n)
    {s : KSAEnvState n (SyncState A.State)}
    (hr : KSAEnvReachable (syncWrap deliverFirst A) s) :
    SyncEnvPred deliverFirst A s :=
  match hr with
  | .init => by
    refine ⟨?_, (fun _ => rfl), (fun _ _ h => by cases h),
      (fun _ _ => ⟨rfl, fun _ h => by cases h⟩), (fun _ h => by cases h),
      (fun _ _ h => by cases h)⟩
    refine Eq.mpr (congrArg (KSAEnvReachable A) ?_) (@KSAEnvReachable.init n A)
    dsimp only [syncProjectEnv, syncWrap]
    congr 1; funext q; simp [syncToOpenInv]
  | @KSAEnvReachable.envPropose _ _ s' p val hr' hfresh => by
    have ih := syncWrap_env_inv deliverFirst A hr'
    have hR := KSAEnvReachable.envPropose p val ih.1 hfresh
    have hproj : syncProjectEnv deliverFirst A
        { st := setAt s'.st p ((syncWrap deliverFirst A).onPropose p (s'.st p) val),
          bseq := s'.bseq, proposed := setAt s'.proposed p true, decided := s'.decided,
          openInv := s'.openInv, bInvoked := s'.bInvoked, bDelivered := s'.bDelivered,
          sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
        { st := setAt (syncProjectEnv deliverFirst A s').st p
            (A.onPropose p ((syncProjectEnv deliverFirst A s').st p) val),
          bseq := s'.bseq, proposed := setAt s'.proposed p true, decided := s'.decided,
          openInv := syncToOpenInv deliverFirst A s',
          bInvoked := s'.bInvoked, bDelivered := s'.bDelivered,
          sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } := by
      simp only [syncProjectEnv, syncWrap, sync_setAt_ast]
      congr 1; funext q; by_cases hq : q = p <;> simp [syncToOpenInv, hq]
    exact syncEnvPred_updSt ih (hproj ▸ hR) rfl rfl rfl rfl
      (fun q => by by_cases hq : q = p <;> simp [hq, syncWrap])
      (fun q => by by_cases hq : q = p <;> simp [hq, syncWrap])
      (fun q => by by_cases hq : q = p <;> simp [hq, syncWrap])
      (fun q => by by_cases hq : q = p <;> simp [hq, syncWrap])
  | @KSAEnvReachable.envReceive _ _ s' ps pr msg hr' hsent hfresh => by
    have ih := syncWrap_env_inv deliverFirst A hr'
    have hR := KSAEnvReachable.envReceive ps pr msg ih.1 hsent hfresh
    have hproj : syncProjectEnv deliverFirst A
        { st := setAt s'.st pr ((syncWrap deliverFirst A).onReceive pr (s'.st pr) ps msg),
          bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
          openInv := s'.openInv, bInvoked := s'.bInvoked, bDelivered := s'.bDelivered,
          sent := s'.sent, sentIds := s'.sentIds, recvdIds := msg.id :: s'.recvdIds } =
        { st := setAt (syncProjectEnv deliverFirst A s').st pr
            (A.onReceive pr ((syncProjectEnv deliverFirst A s').st pr) ps msg),
          bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
          openInv := syncToOpenInv deliverFirst A s',
          bInvoked := s'.bInvoked, bDelivered := s'.bDelivered,
          sent := s'.sent, sentIds := s'.sentIds, recvdIds := msg.id :: s'.recvdIds } := by
      simp only [syncProjectEnv, syncWrap, sync_setAt_ast]
      congr 1; funext q; by_cases hq : q = pr <;> simp [syncToOpenInv, hq]
    exact syncEnvPred_updSt ih (hproj ▸ hR) rfl rfl rfl rfl
      (fun q => by by_cases hq : q = pr <;> simp [hq, syncWrap])
      (fun q => by by_cases hq : q = pr <;> simp [hq, syncWrap])
      (fun q => by by_cases hq : q = pr <;> simp [hq, syncWrap])
      (fun q => by by_cases hq : q = pr <;> simp [hq, syncWrap])
  | @KSAEnvReachable.algInternal _ _ s' p nxt hr' hstep => by
    have ih := syncWrap_env_inv deliverFirst A hr'
    dsimp only [syncWrap] at hstep
    by_cases hw : (s'.st p).waiting = true
    · simp [hw] at hstep
    · have hwF : (s'.st p).waiting = false := Bool.eq_false_iff.2 hw
      rw [hwF] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      cases ha : A.nextStep p (s'.st p).ast with
      | internal nxtA =>
        rw [ha] at hstep; injection hstep with hnxt; subst hnxt
        have hR := KSAEnvReachable.algInternal p nxtA ih.1 ha
        have hproj : syncProjectEnv deliverFirst A
            { st := setAt s'.st p ({
                ast := nxtA, seq := (s'.st p).seq, waiting := false,
                retMsg := (s'.st p).retMsg, selfDel := (s'.st p).selfDel }),
              bseq := s'.bseq, proposed := s'.proposed,
              decided := s'.decided, openInv := s'.openInv, bInvoked := s'.bInvoked,
              bDelivered := s'.bDelivered, sent := s'.sent,
              sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
            { st := setAt (syncProjectEnv deliverFirst A s').st p nxtA,
              bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
              openInv := syncToOpenInv deliverFirst A s',
              bInvoked := s'.bInvoked, bDelivered := s'.bDelivered,
              sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } := by
          simp only [syncProjectEnv]
          congr 1
          · funext q; by_cases hq : q = p <;> simp [setAt, hq]
          · funext q; by_cases hq : q = p <;> simp [syncToOpenInv, setAt, hq, hwF]
        exact syncEnvPred_updSt ih (hproj ▸ hR) rfl rfl rfl rfl
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq])
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq, hwF])
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq])
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq])
      | idle | send _ _ _ | bcastInvoke _ _ | decide _ _ => rw [ha] at hstep; cases hstep
  | @KSAEnvReachable.algSend _ _ s' p to pay id nxt hr' hstep hid => by
    have ih := syncWrap_env_inv deliverFirst A hr'
    dsimp only [syncWrap] at hstep
    by_cases hw : (s'.st p).waiting = true
    · simp [hw] at hstep
    · have hwF : (s'.st p).waiting = false := Bool.eq_false_iff.2 hw
      rw [hwF] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      cases ha : A.nextStep p (s'.st p).ast with
      | send to' pay' nxtA =>
        rw [ha] at hstep; injection hstep with ht hp hnxt; subst ht hp hnxt
        have hR := KSAEnvReachable.algSend p to' pay' id nxtA ih.1 ha hid
        have hproj : syncProjectEnv deliverFirst A
            { st := setAt s'.st p ({
                ast := nxtA, seq := (s'.st p).seq, waiting := false,
                retMsg := (s'.st p).retMsg, selfDel := (s'.st p).selfDel }),
              bseq := s'.bseq, proposed := s'.proposed,
              decided := s'.decided, openInv := s'.openInv, bInvoked := s'.bInvoked,
              bDelivered := s'.bDelivered,
              sent := (p, to', { id := id, payload := pay' }) :: s'.sent,
              sentIds := id :: s'.sentIds, recvdIds := s'.recvdIds } =
            { st := setAt (syncProjectEnv deliverFirst A s').st p nxtA,
              bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
              openInv := syncToOpenInv deliverFirst A s',
              bInvoked := s'.bInvoked, bDelivered := s'.bDelivered,
              sent := (p, to', { id := id, payload := pay' }) :: s'.sent,
              sentIds := id :: s'.sentIds, recvdIds := s'.recvdIds } := by
          simp only [syncProjectEnv]
          congr 1
          · funext q; by_cases hq : q = p <;> simp [setAt, hq]
          · funext q; by_cases hq : q = p <;> simp [syncToOpenInv, setAt, hq, hwF]
        exact syncEnvPred_updSt ih (hproj ▸ hR) rfl rfl rfl rfl
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq])
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq, hwF])
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq])
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq])
      | idle | internal _ | bcastInvoke _ _ | decide _ _ => rw [ha] at hstep; cases hstep
  | @KSAEnvReachable.algDecide _ _ s' p val nxt hr' hstep hprop hnd => by
    have ih := syncWrap_env_inv deliverFirst A hr'
    dsimp only [syncWrap] at hstep
    by_cases hw : (s'.st p).waiting = true
    · simp [hw] at hstep
    · have hwF : (s'.st p).waiting = false := Bool.eq_false_iff.2 hw
      rw [hwF] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      cases ha : A.nextStep p (s'.st p).ast with
      | decide val' nxtA =>
        rw [ha] at hstep; injection hstep with hv hnxt; subst hv hnxt
        have hR := KSAEnvReachable.algDecide p val' nxtA ih.1 ha hprop hnd
        have hproj : syncProjectEnv deliverFirst A
            { st := setAt s'.st p ({
                ast := nxtA, seq := (s'.st p).seq, waiting := false,
                retMsg := (s'.st p).retMsg, selfDel := (s'.st p).selfDel }),
              bseq := s'.bseq, proposed := s'.proposed,
              decided := setAt s'.decided p true, openInv := s'.openInv,
              bInvoked := s'.bInvoked, bDelivered := s'.bDelivered, sent := s'.sent,
              sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
            { st := setAt (syncProjectEnv deliverFirst A s').st p nxtA,
              bseq := s'.bseq, proposed := s'.proposed,
              decided := setAt s'.decided p true,
              openInv := syncToOpenInv deliverFirst A s',
              bInvoked := s'.bInvoked, bDelivered := s'.bDelivered,
              sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } := by
          simp only [syncProjectEnv]
          congr 1
          · funext q; by_cases hq : q = p <;> simp [setAt, hq]
          · funext q; by_cases hq : q = p <;> simp [syncToOpenInv, setAt, hq, hwF]
        exact syncEnvPred_updSt ih (hproj ▸ hR) rfl rfl rfl rfl
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq])
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq, hwF])
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq])
          (fun q => by by_cases hq : q = p <;> simp [setAt, hq])
      | idle | internal _ | send _ _ _ | bcastInvoke _ _ => rw [ha] at hstep; cases hstep
  | @KSAEnvReachable.algBcastInvoke _ _ s' p pay nxt hr' hstep hopen => by
    have ih := syncWrap_env_inv deliverFirst A hr'
    dsimp only [syncWrap] at hstep
    by_cases hw : (s'.st p).waiting = true
    · simp [hw] at hstep
    · have hwF : (s'.st p).waiting = false := Bool.eq_false_iff.2 hw
      rw [hwF] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      cases ha : A.nextStep p (s'.st p).ast with
      | bcastInvoke pay' nxtA =>
        rw [ha] at hstep; injection hstep with hp hnxt; subst hp hnxt
        have hopenA : (syncProjectEnv deliverFirst A s').openInv p = none := by
          simpa [syncProjectEnv, syncToOpenInv, hwF] using hopen
        have hR := KSAEnvReachable.algBcastInvoke p pay' nxtA ih.1 ha hopenA
        let m₀ : BMsg := ⟨encodeProcSeq n p (s'.bseq p), pay'⟩
        have hproj : syncProjectEnv deliverFirst A
            { st := setAt s'.st p ({
                ast := nxtA, seq := (s'.st p).seq + 1, waiting := true,
                retMsg := none, selfDel := false }),
              bseq := setAt s'.bseq p (s'.bseq p + 1),
              proposed := s'.proposed, decided := s'.decided,
              openInv := setAt s'.openInv p (some m₀),
              bInvoked := (p, m₀) :: s'.bInvoked, bDelivered := s'.bDelivered,
              sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
            { st := setAt (syncProjectEnv deliverFirst A s').st p nxtA,
              bseq := setAt s'.bseq p (s'.bseq p + 1),
              proposed := s'.proposed, decided := s'.decided,
              openInv := setAt (syncToOpenInv deliverFirst A s') p (some m₀),
              bInvoked := (p, m₀) :: s'.bInvoked, bDelivered := s'.bDelivered,
              sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } := by
          simp only [syncProjectEnv]
          congr 1
          · funext q; by_cases hq : q = p <;> simp [setAt, hq]
          · funext q; by_cases hq : q = p <;> simp [syncToOpenInv, setAt, hq]
        refine ⟨hproj ▸ hR, fun q => ?_, fun q m hm => ?_, fun q hwf => ?_,
          fun q hwt => ?_, fun pr mid hdel => ?_⟩
        · by_cases hq : q = p
          · subst hq; simp [setAt, ih.2.1 _]
          · simp [setAt, hq, ih.2.1 q]
        · simp only [List.mem_cons] at hm
          rcases hm with hEq | hTail
          · obtain ⟨hq, rfl⟩ := Prod.mk.inj hEq
            subst hq; exact ⟨s'.bseq _, by simp [setAt], rfl⟩
          · obtain ⟨k, hk, hid⟩ := ih.2.2.1 q m hTail
            by_cases hq : q = p
            · subst hq; exact ⟨k, by simp [setAt]; omega, hid⟩
            · exact ⟨k, by simp [setAt, hq, hk], hid⟩
        · by_cases hq : q = p
          · subst hq; simp [setAt] at hwf
          · simpa [setAt, hq] using ih.2.2.2.1 q (by simpa [setAt, hq] using hwf)
        · by_cases hq : q = p
          · subst hq
            refine ⟨by simp [setAt], m₀, by simp [m₀], by simp [setAt, m₀],
              ⟨(fun h => by simp [setAt] at h), (fun h => by
                obtain ⟨ps, m', hm', hid⟩ := ih.2.2.2.2.2 _ m₀.id h
                obtain ⟨k, hk, hmid⟩ := ih.2.2.1 ps m' hm'
                obtain ⟨rfl, hkEq⟩ := encodeProcSeq_inj (hmid.symm.trans hid)
                exact absurd (hkEq ▸ hk) (by omega))⟩,
              ⟨(fun _ => by simp [setAt, m₀]), (fun _ => by simp [setAt])⟩,
              (fun rm hrm => by simp [setAt] at hrm),
              fun m hm hne => by
                rcases List.mem_cons.1 hm with hEq | hTail
                · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq; exact absurd rfl hne
                · exact (ih.2.2.2.1 _ hwF).2 m hTail⟩
          · simpa [setAt, hq] using ih.2.2.2.2.1 q (by simpa [setAt, hq] using hwt)
        · obtain ⟨ps, m, hm, hid⟩ := ih.2.2.2.2.2 pr mid hdel
          exact ⟨ps, m, List.mem_cons_of_mem _ hm, hid⟩
      | idle | internal _ | send _ _ _ | decide _ _ => rw [ha] at hstep; cases hstep
  | @KSAEnvReachable.envBcastReturn _ _ s' p m hr' hopen => by
    have ih := syncWrap_env_inv deliverFirst A hr'
    have hwaitT : (s'.st p).waiting = true := by
      cases hw : (s'.st p).waiting with
      | true => rfl
      | false => have := (ih.2.2.2.1 p hw).1; rw [hopen] at this; cases this
    obtain ⟨hbpos, m₀, hm0Inv, hm0Id, hselfIff, hretNone, hretSome, hprevDel⟩ :=
      ih.2.2.2.2.1 p hwaitT
    have hretN : (s'.st p).retMsg = none := by
      cases hrm : (s'.st p).retMsg with
      | none => rfl
      | some rm => exact absurd hopen (by simp [hretSome rm hrm])
    have hmEq : m = m₀ := by
      have h1 := hretNone.1 hretN; rw [hopen] at h1; injection h1
    subst hmEq
    cases hdf : deliverFirst with
    | false =>
      have hopenA : (syncProjectEnv false A s').openInv p = some m := by
        simp [syncProjectEnv, syncToOpenInv, hopen]
      have hR := KSAEnvReachable.envBcastReturn p m (hdf ▸ ih.1) hopenA
      have hproj : syncProjectEnv false A
          { st := setAt s'.st p ((syncWrap false A).onBcastReturn p (s'.st p) m),
            bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
            openInv := setAt s'.openInv p none, bInvoked := s'.bInvoked,
            bDelivered := s'.bDelivered, sent := s'.sent,
            sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
          { st := setAt (syncProjectEnv false A s').st p
              (A.onBcastReturn p ((syncProjectEnv false A s').st p) m),
            bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
            openInv := setAt (syncProjectEnv false A s').openInv p none,
            bInvoked := s'.bInvoked, bDelivered := s'.bDelivered, sent := s'.sent,
            sentIds := s'.sentIds, recvdIds := s'.recvdIds } := by
        simp only [syncProjectEnv]
        congr 1; funext q; by_cases hq : q = p <;> simp [setAt, hq, syncWrap]
      refine ⟨hproj ▸ hR, (fun q => by
          by_cases hq : q = p
          · subst hq; simp [setAt, syncWrap, ih.2.1 _]
          · simp [setAt, hq, ih.2.1 q]),
        ih.2.2.1, fun q hwf => ?_, fun q hwt => ?_, ih.2.2.2.2.2⟩
      · by_cases hq : q = p
        · subst hq
          have hsdT : (s'.st q).selfDel = true := by simpa [setAt, syncWrap] using hwf
          refine ⟨by simp, fun m' hm' => ?_⟩
          by_cases hmId : m'.id = m.id
          · rw [hmId]; exact hselfIff.1 hsdT
          · exact hprevDel m' hm' hmId
        · simpa [hq] using ih.2.2.2.1 q (by simpa [hq] using hwf)
      · by_cases hq : q = p
        · subst hq
          refine ⟨hbpos, m, hm0Inv, hm0Id, ?_,
            ⟨(fun h => by simp [setAt, syncWrap] at h), (fun h => by simp [setAt] at h)⟩,
            (fun _ _ => by simp [setAt]), hprevDel⟩
          simpa [setAt, syncWrap] using hselfIff
        · simpa [hq] using ih.2.2.2.2.1 q (by simpa [hq] using hwt)
    | true =>
      by_cases hsd : (s'.st p).selfDel = true
      · have hopenA : (syncProjectEnv true A s').openInv p = some m := by
          simp [syncProjectEnv, syncToOpenInv, hwaitT, hretN, hopen]
        have hR := KSAEnvReachable.envBcastReturn p m (hdf ▸ ih.1) hopenA
        have hproj : syncProjectEnv true A
            { st := setAt s'.st p ((syncWrap true A).onBcastReturn p (s'.st p) m),
              bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
              openInv := setAt s'.openInv p none, bInvoked := s'.bInvoked,
              bDelivered := s'.bDelivered, sent := s'.sent,
              sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
            { st := setAt (syncProjectEnv true A s').st p
                (A.onBcastReturn p ((syncProjectEnv true A s').st p) m),
              bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
              openInv := setAt (syncProjectEnv true A s').openInv p none,
              bInvoked := s'.bInvoked, bDelivered := s'.bDelivered, sent := s'.sent,
              sentIds := s'.sentIds, recvdIds := s'.recvdIds } := by
          simp only [syncProjectEnv, syncWrap, sync_setAt_ast, hsd]
          congr 1; funext q
          by_cases hq : q = p <;> simp [syncToOpenInv, hq]
        refine ⟨hproj ▸ hR, (fun q => by
            by_cases hq : q = p
            · subst hq; simp [setAt, syncWrap, hsd, ih.2.1 _]
            · simp [setAt, hq, ih.2.1 q]),
          ih.2.2.1, fun q hwf => ?_, fun q hwt => ?_, ih.2.2.2.2.2⟩
        · by_cases hq : q = p
          · subst hq; refine ⟨by simp, fun m' hm' => ?_⟩
            by_cases hmId : m'.id = m.id
            · rw [hmId]; exact hselfIff.1 hsd
            · exact hprevDel m' hm' hmId
          · simpa [hq] using ih.2.2.2.1 q (by simpa [hq] using hwf)
        · by_cases hq : q = p
          · subst hq; simp [syncWrap, hsd] at hwt
          · simpa [hq] using ih.2.2.2.2.1 q (by simpa [hq] using hwt)
      · have hsdF : (s'.st p).selfDel = false := Bool.eq_false_iff.2 hsd
        have hproj : syncProjectEnv true A
            { st := setAt s'.st p ((syncWrap true A).onBcastReturn p (s'.st p) m),
              bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
              openInv := setAt s'.openInv p none, bInvoked := s'.bInvoked,
              bDelivered := s'.bDelivered, sent := s'.sent,
              sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
            syncProjectEnv true A s' := by
          simp only [syncProjectEnv]
          congr 1
          · funext q; by_cases hq : q = p <;> simp [hq, syncWrap, hsdF]
          · funext q; by_cases hq : q = p <;> simp [syncToOpenInv, hq, syncWrap, hwaitT, hsdF, hretN, hopen]
        refine ⟨hproj ▸ (hdf ▸ ih.1), (fun q => by
            by_cases hq : q = p
            · subst hq; simp [setAt, syncWrap, hsdF, ih.2.1 _]
            · simp [setAt, hq, ih.2.1 q]),
          ih.2.2.1, fun q hwf => ?_, fun q hwt => ?_, ih.2.2.2.2.2⟩
        · by_cases hq : q = p
          · subst hq; simp [syncWrap, hsdF, hwaitT] at hwf
          · simpa [hq] using ih.2.2.2.1 q (by simpa [hq] using hwf)
        · by_cases hq : q = p
          · subst hq
            refine ⟨hbpos, m, hm0Inv, hm0Id, ?_,
              ⟨(fun h => by simp [setAt, syncWrap, hsdF] at h), (fun h => by simp [setAt] at h)⟩,
              (fun _ _ => by simp [setAt]), hprevDel⟩
            simpa [syncWrap, hsdF] using hselfIff
          · simpa [hq] using ih.2.2.2.2.1 q (by simpa [hq] using hwt)
  | @KSAEnvReachable.envBcastDeliver _ _ s' ps pr m hr' hinv hfresh => by
    have ih := syncWrap_env_inv deliverFirst A hr'
    by_cases hos : ((s'.st pr).waiting && decide (ps = pr) && decide (0 < (s'.st pr).seq) &&
        decide (m.id = encodeProcSeq n pr ((s'.st pr).seq - 1))) = true
    · have htmp := hos
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htmp
      rcases htmp with ⟨⟨⟨hwaitT, rfl⟩, hseqPos⟩, hmIdEnc⟩
      obtain ⟨hbpos, m₀, hm0Inv, hm0Id, hselfIff, hretNone, hretSome, hprevDel⟩ :=
        ih.2.2.2.2.1 ps hwaitT
      have hmId0 : m.id = m₀.id := by rw [hmIdEnc, hm0Id, ih.2.1 ps]
      have hsdF : (s'.st ps).selfDel = false :=
        Bool.eq_false_iff.2 fun hs => hfresh (hmId0 ▸ hselfIff.1 hs)
      cases hdf : deliverFirst
      · have hR := @KSAEnvReachable.envBcastDeliver n A
            (syncProjectEnv false A s') ps ps m (hdf ▸ ih.1) hinv hfresh
        have honbd : (syncWrap false A).onBcastDeliver ps (s'.st ps) ps m =
            { ast := A.onBcastDeliver ps (s'.st ps).ast ps m,
              seq := (s'.st ps).seq, waiting := !(s'.st ps).retMsg.isSome,
              retMsg := (s'.st ps).retMsg, selfDel := true } := by
          dsimp only [syncWrap]; rw [hos]; rfl
        have hproj : syncProjectEnv false A
            { st := setAt s'.st ps ((syncWrap false A).onBcastDeliver ps (s'.st ps) ps m),
              bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
              openInv := s'.openInv, bInvoked := s'.bInvoked,
              bDelivered := (ps, m.id) :: s'.bDelivered,
              sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
            { st := setAt (syncProjectEnv false A s').st ps
                (A.onBcastDeliver ps ((syncProjectEnv false A s').st ps) ps m),
              bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
              openInv := syncToOpenInv false A s', bInvoked := s'.bInvoked,
              bDelivered := (ps, m.id) :: s'.bDelivered,
              sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } := by
          simp only [syncProjectEnv, honbd]
          congr 1; funext q; by_cases hq : q = ps <;> simp [setAt, hq]
        refine ⟨hproj ▸ hR, (fun q => by
            by_cases hq : q = ps
            · subst hq; simp [setAt, honbd, ih.2.1 _]
            · simp [setAt, hq, ih.2.1 q]),
          ih.2.2.1, fun q hwf => ?_, fun q hwt => ?_, fun pr' mid hdel => ?_⟩
        · by_cases hq : q = ps
          · subst hq
            simp only [setAt, ↓reduceIte, honbd] at hwf
            cases hrm : (s'.st q).retMsg with
            | none => simp [hrm] at hwf
            | some rm =>
              refine ⟨hretSome rm hrm, fun m' hm' => ?_⟩
              by_cases hid : m'.id = m₀.id
              · rw [hid, ← hmId0]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hprevDel m' hm' hid)
          · obtain ⟨ho, hd⟩ := ih.2.2.2.1 q (by simpa [setAt, hq] using hwf)
            exact ⟨ho, fun m' hm' => List.mem_cons_of_mem _ (hd m' hm')⟩
        · by_cases hq : q = ps
          · subst hq
            have hrmN : (s'.st q).retMsg = none := by
              cases hrm : (s'.st q).retMsg with
              | none => rfl
              | some _ => simp [setAt, honbd, hrm] at hwt
            refine ⟨hbpos, m₀, hm0Inv, hm0Id,
              ⟨(fun _ => hmId0 ▸ List.mem_cons_self),
               (fun _ => by simp [setAt, honbd])⟩,
              ⟨(fun _ => by simp [hretNone.1 hrmN]),
               (fun _ => by simp [setAt, honbd, hrmN])⟩,
              (fun rm hrm => by simp [setAt, honbd, hrmN] at hrm),
              fun m' hm' hne => List.mem_cons_of_mem _ (hprevDel m' hm' hne)⟩
          · obtain ⟨hp', m₁, h1, h2, h3, h4, h5, h6⟩ :=
              ih.2.2.2.2.1 q (by simpa [setAt, hq] using hwt)
            refine ⟨hp', m₁, h1, h2,
              ⟨(fun hs => List.mem_cons_of_mem _ (h3.1 (by simpa [setAt, hq] using hs))), fun hm => ?_⟩,
              (by simpa [setAt, hq] using h4), (by simpa [setAt, hq] using h5),
              fun m' hm' hne => List.mem_cons_of_mem _ (h6 m' hm' hne)⟩
            rcases List.mem_cons.1 hm with hEq | hTail
            · exact absurd (Prod.mk.inj hEq).1 hq
            · simpa [setAt, hq] using h3.2 hTail
        · rcases List.mem_cons.1 hdel with hEq | hTail
          · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq; exact ⟨ps, m, hinv, rfl⟩
          · exact ih.2.2.2.2.2 pr' mid hTail
      · cases hrm : (s'.st ps).retMsg with
        | none =>
          have hR := @KSAEnvReachable.envBcastDeliver n A
              (syncProjectEnv true A s') ps ps m (hdf ▸ ih.1) hinv hfresh
          have honbd : (syncWrap true A).onBcastDeliver ps (s'.st ps) ps m =
              { ast := A.onBcastDeliver ps (s'.st ps).ast ps m,
                seq := (s'.st ps).seq, waiting := (s'.st ps).waiting,
                retMsg := none, selfDel := true } := by
            dsimp only [syncWrap]; rw [hos]; simp [hrm]
          have hproj : syncProjectEnv true A
              { st := setAt s'.st ps ((syncWrap true A).onBcastDeliver ps (s'.st ps) ps m),
                bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
                openInv := s'.openInv, bInvoked := s'.bInvoked,
                bDelivered := (ps, m.id) :: s'.bDelivered,
                sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
              { st := setAt (syncProjectEnv true A s').st ps
                  (A.onBcastDeliver ps ((syncProjectEnv true A s').st ps) ps m),
                bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
                openInv := syncToOpenInv true A s', bInvoked := s'.bInvoked,
                bDelivered := (ps, m.id) :: s'.bDelivered,
                sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } := by
            simp only [syncProjectEnv, honbd]
            congr 1
            · funext q; by_cases hq : q = ps <;> simp [setAt, hq]
            · funext q; by_cases hq : q = ps <;> simp [syncToOpenInv, setAt, hq, hwaitT, hrm]
          refine ⟨hproj ▸ hR, (fun q => by
              by_cases hq : q = ps
              · subst hq; simp [setAt, honbd, ih.2.1 _]
              · simp [setAt, hq, ih.2.1 q]),
            ih.2.2.1, fun q hwf => ?_, fun q hwt => ?_, fun pr' mid hdel => ?_⟩
          · by_cases hq : q = ps
            · subst hq; simp [setAt, honbd, hwaitT] at hwf
            · obtain ⟨ho, hd⟩ := ih.2.2.2.1 q (by simpa [setAt, hq] using hwf)
              exact ⟨ho, fun m' hm' => List.mem_cons_of_mem _ (hd m' hm')⟩
          · by_cases hq : q = ps
            · subst hq
              refine ⟨hbpos, m₀, hm0Inv, hm0Id,
                ⟨(fun _ => hmId0 ▸ List.mem_cons_self),
                 (fun _ => by simp [setAt, honbd])⟩,
                ⟨(fun _ => by simp [hretNone.1 hrm]),
                 (fun _ => by simp [setAt, honbd])⟩,
                (fun rm hrm' => by simp [setAt, honbd] at hrm'),
                fun m' hm' hne => List.mem_cons_of_mem _ (hprevDel m' hm' hne)⟩
            · obtain ⟨hp', m₁, h1, h2, h3, h4, h5, h6⟩ :=
                ih.2.2.2.2.1 q (by simpa [setAt, hq] using hwt)
              refine ⟨hp', m₁, h1, h2,
                ⟨(fun hs => List.mem_cons_of_mem _ (h3.1 (by simpa [setAt, hq] using hs))), fun hm => ?_⟩,
                (by simpa [setAt, hq] using h4), (by simpa [setAt, hq] using h5),
                fun m' hm' hne => List.mem_cons_of_mem _ (h6 m' hm' hne)⟩
              rcases List.mem_cons.1 hm with hEq | hTail
              · exact absurd (Prod.mk.inj hEq).1 hq
              · simpa [setAt, hq] using h3.2 hTail
          · rcases List.mem_cons.1 hdel with hEq | hTail
            · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq; exact ⟨ps, m, hinv, rfl⟩
            · exact ih.2.2.2.2.2 pr' mid hTail
        | some rm =>
          have hR1 := @KSAEnvReachable.envBcastDeliver n A
              (syncProjectEnv true A s') ps ps m (hdf ▸ ih.1) hinv hfresh
          let astDel := A.onBcastDeliver ps ((syncProjectEnv true A s').st ps) ps m
          let sA1 : KSAEnvState n A.State :=
            { st := setAt (syncProjectEnv true A s').st ps astDel,
              bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
              openInv := syncToOpenInv true A s', bInvoked := s'.bInvoked,
              bDelivered := (ps, m.id) :: s'.bDelivered,
              sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds }
          have hopenA : sA1.openInv ps = some rm := by
            simp [sA1, syncToOpenInv, hwaitT, hrm]
          have hR2 := @KSAEnvReachable.envBcastReturn n A sA1 ps rm hR1 hopenA
          have hopenN : s'.openInv ps = none := hretSome rm hrm
          have honbd : (syncWrap true A).onBcastDeliver ps (s'.st ps) ps m =
              { ast := A.onBcastReturn ps (A.onBcastDeliver ps (s'.st ps).ast ps m) rm,
                seq := (s'.st ps).seq, waiting := false,
                retMsg := some rm, selfDel := true } := by
            dsimp only [syncWrap]; rw [hos]; simp [hrm]
          have hproj : syncProjectEnv true A
              { st := setAt s'.st ps ((syncWrap true A).onBcastDeliver ps (s'.st ps) ps m),
                bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
                openInv := s'.openInv, bInvoked := s'.bInvoked,
                bDelivered := (ps, m.id) :: s'.bDelivered,
                sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
              { st := setAt sA1.st ps (A.onBcastReturn ps (sA1.st ps) rm),
                bseq := sA1.bseq, proposed := sA1.proposed, decided := sA1.decided,
                openInv := setAt sA1.openInv ps none, bInvoked := sA1.bInvoked,
                bDelivered := sA1.bDelivered, sent := sA1.sent,
                sentIds := sA1.sentIds, recvdIds := sA1.recvdIds } := by
            simp only [syncProjectEnv, honbd, sA1, astDel]
            congr 1
            · funext q; by_cases hq : q = ps <;> simp [setAt, hq]
            · funext q; by_cases hq : q = ps <;> simp [syncToOpenInv, setAt, hq, hopenN]
          refine ⟨hproj ▸ hR2, (fun q => by
              by_cases hq : q = ps
              · subst hq; simp [setAt, honbd, ih.2.1 _]
              · simp [setAt, hq, ih.2.1 q]),
            ih.2.2.1, fun q hwf => ?_, fun q hwt => ?_, fun pr' mid hdel => ?_⟩
          · by_cases hq : q = ps
            · subst hq
              refine ⟨hopenN, fun m' hm' => ?_⟩
              by_cases hid : m'.id = m₀.id
              · rw [hid, ← hmId0]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hprevDel m' hm' hid)
            · obtain ⟨ho, hd⟩ := ih.2.2.2.1 q (by simpa [setAt, hq] using hwf)
              exact ⟨ho, fun m' hm' => List.mem_cons_of_mem _ (hd m' hm')⟩
          · by_cases hq : q = ps
            · subst hq; simp [setAt, honbd] at hwt
            · obtain ⟨hp', m₁, h1, h2, h3, h4, h5, h6⟩ :=
                ih.2.2.2.2.1 q (by simpa [setAt, hq] using hwt)
              refine ⟨hp', m₁, h1, h2,
                ⟨(fun hs => List.mem_cons_of_mem _ (h3.1 (by simpa [setAt, hq] using hs))), fun hm => ?_⟩,
                (by simpa [setAt, hq] using h4), (by simpa [setAt, hq] using h5),
                fun m' hm' hne => List.mem_cons_of_mem _ (h6 m' hm' hne)⟩
              rcases List.mem_cons.1 hm with hEq | hTail
              · exact absurd (Prod.mk.inj hEq).1 hq
              · simpa [setAt, hq] using h3.2 hTail
          · rcases List.mem_cons.1 hdel with hEq | hTail
            · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq; exact ⟨ps, m, hinv, rfl⟩
            · exact ih.2.2.2.2.2 pr' mid hTail
    · have hosF : ((s'.st pr).waiting && decide (ps = pr) && decide (0 < (s'.st pr).seq) &&
          decide (m.id = encodeProcSeq n pr ((s'.st pr).seq - 1))) = false :=
        Bool.eq_false_iff.2 hos
      have hR := @KSAEnvReachable.envBcastDeliver n A
          (syncProjectEnv deliverFirst A s') ps pr m ih.1 hinv hfresh
      have honbd : (syncWrap deliverFirst A).onBcastDeliver pr (s'.st pr) ps m =
          { s'.st pr with ast := A.onBcastDeliver pr (s'.st pr).ast ps m } := by
        dsimp only [syncWrap]; rw [hosF]; rfl
      have hproj : syncProjectEnv deliverFirst A
          { st := setAt s'.st pr ((syncWrap deliverFirst A).onBcastDeliver pr (s'.st pr) ps m),
            bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
            openInv := s'.openInv, bInvoked := s'.bInvoked,
            bDelivered := (pr, m.id) :: s'.bDelivered,
            sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } =
          { st := setAt (syncProjectEnv deliverFirst A s').st pr
              (A.onBcastDeliver pr ((syncProjectEnv deliverFirst A s').st pr) ps m),
            bseq := s'.bseq, proposed := s'.proposed, decided := s'.decided,
            openInv := syncToOpenInv deliverFirst A s', bInvoked := s'.bInvoked,
            bDelivered := (pr, m.id) :: s'.bDelivered,
            sent := s'.sent, sentIds := s'.sentIds, recvdIds := s'.recvdIds } := by
        simp only [syncProjectEnv, honbd]
        congr 1
        · funext q; by_cases hq : q = pr <;> simp [setAt, hq]
        · funext q; by_cases hq : q = pr <;> simp [syncToOpenInv, setAt, hq]
      refine ⟨hproj ▸ hR, (fun q => by
          by_cases hq : q = pr
          · subst hq; simp [setAt, honbd, ih.2.1 _]
          · simp [setAt, hq, ih.2.1 q]),
        ih.2.2.1, fun q hwf => ?_, fun q hwt => ?_, fun pr' mid hdel => ?_⟩
      · have hwf' : (s'.st q).waiting = false := by
          by_cases hq : q = pr <;> simpa [setAt, hq, honbd] using hwf
        obtain ⟨ho, hd⟩ := ih.2.2.2.1 q hwf'
        exact ⟨ho, fun m' hm' => List.mem_cons_of_mem _ (hd m' hm')⟩
      · have hwt' : (s'.st q).waiting = true := by
          by_cases hq : q = pr <;> simpa [setAt, hq, honbd] using hwt
        obtain ⟨hp', m₁, h1, h2, h3, h4, h5, h6⟩ := ih.2.2.2.2.1 q hwt'
        have hselfQ : (((setAt s'.st pr ((syncWrap deliverFirst A).onBcastDeliver pr (s'.st pr) ps m)) q).selfDel) =
            (s'.st q).selfDel := by
          by_cases hq : q = pr <;> simp [setAt, hq, honbd]
        refine ⟨hp', m₁, h1, h2,
          ⟨(fun hs => List.mem_cons_of_mem _ (h3.1 (hselfQ ▸ hs))), fun hm => ?_⟩,
          (by by_cases hq : q = pr <;> simpa [setAt, hq, honbd] using h4),
          (by by_cases hq : q = pr <;> simpa [setAt, hq, honbd] using h5),
          fun m' hm' hne => List.mem_cons_of_mem _ (h6 m' hm' hne)⟩
        rcases List.mem_cons.1 hm with hEq | hTail
        · obtain ⟨hqpr, hid⟩ := Prod.mk.inj hEq
          subst hqpr
          obtain ⟨k, _, hmid⟩ := ih.2.2.1 ps m hinv
          obtain ⟨hpsq, _⟩ := encodeProcSeq_inj (hmid.symm.trans (hid ▸ h2))
          have hContra : ((s'.st q).waiting && decide (ps = q) && decide (0 < (s'.st q).seq) &&
              decide (m.id = encodeProcSeq n q ((s'.st q).seq - 1))) = true := by
            simp [hwt', hpsq, ih.2.1 q, hp', ← hid, h2]
          exact absurd hContra hos
        · exact hselfQ ▸ h3.2 hTail
      · rcases List.mem_cons.1 hdel with hEq | hTail
        · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq; exact ⟨ps, m, hinv, rfl⟩
        · exact ih.2.2.2.2.2 pr' mid hTail

/-- `syncWrap deliverFirst A` satisfies `KSANoActionWhileOpen` in all reachable environment states. -/
theorem syncWrap_noActionWhileOpen {n : Nat} (deliverFirst : Bool) (A : KSAImpl n) :
    KSANoActionWhileOpen (syncWrap deliverFirst A) := by
  intro s hr p hopen
  have hinv := syncWrap_env_inv deliverFirst A hr
  cases hw : (s.st p).waiting with
  | true => simp [syncWrap, hw]
  | false => exact absurd (hinv.2.2.2.1 p hw).1 hopen

/-- `syncWrap deliverFirst A` preserves `KSAQuiescentOnDecide`. -/
theorem syncWrap_quiescent {n : Nat} (deliverFirst : Bool) {A : KSAImpl n}
    (hq : KSAQuiescentOnDecide A) : KSAQuiescentOnDecide (syncWrap deliverFirst A) := by
  intro s hr p hdec
  have hinv := syncWrap_env_inv deliverFirst A hr
  have hdecA : (syncProjectEnv deliverFirst A s).decided p = true := hdec
  have ha := hq (syncProjectEnv deliverFirst A s) hinv.1 p hdecA
  dsimp only [syncProjectEnv] at ha
  dsimp only [syncWrap]
  by_cases hw : (s.st p).waiting = true
  · simp [hw]
  · have hwF : (s.st p).waiting = false := Bool.eq_false_iff.2 hw
    simp [hwF, ha]

private def SyncTracePred {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n)
    (st : Nat → Fin n → SyncState A.State) (bseq : Nat → Fin n → Nat)
    (t : Nat) (p : Fin n) : Prop :=
  (st t p).seq = bseq t p ∧
  ((st t p).waiting = false →
    (∀ t_inv < t, ∀ m, ρ t_inv = some ⟨p, .bcastInvoke m⟩ →
      ∃ tr < t, t_inv < tr ∧ ρ tr = some ⟨p, .bcastReturn m⟩) ∧
    (∀ t_inv < t, ∀ m, ρ t_inv = some ⟨p, .bcastInvoke m⟩ →
      ∃ td < t, t_inv < td ∧ ρ td = some ⟨p, .bcastDeliver p m⟩)) ∧
  ((st t p).waiting = true →
    0 < bseq t p ∧
    ∃ t_inv < t, ∃ m₀,
      ρ t_inv = some ⟨p, .bcastInvoke m₀⟩ ∧
      bseq t p = bseq t_inv p + 1 ∧
      m₀.id = encodeProcSeq n p (bseq t p - 1) ∧
      (∀ t_other < t, ∀ m', ρ t_other = some ⟨p, .bcastInvoke m'⟩ → t_other ≤ t_inv) ∧
      ((st t p).selfDel = true ↔ ∃ td < t, ρ td = some ⟨p, .bcastDeliver p m₀⟩) ∧
      ((st t p).retMsg = none ↔ ∀ tr < t, ρ tr ≠ some ⟨p, .bcastReturn m₀⟩) ∧
      (∀ rm, (st t p).retMsg = some rm →
        rm = m₀ ∧ ∃ tr < t, t_inv < tr ∧ ρ tr = some ⟨p, .bcastReturn m₀⟩) ∧
      (∀ t' < t_inv, ∀ m', ρ t' = some ⟨p, .bcastInvoke m'⟩ →
        (∃ tr < t, t' < tr ∧ ρ tr = some ⟨p, .bcastReturn m'⟩) ∧
        (∃ td < t, t' < td ∧ ρ td = some ⟨p, .bcastDeliver p m'⟩)) ∧
      ((st t p).selfDel = false ∨ (st t p).retMsg = none))

private theorem ksa_bseq_mono {n : Nat} {A : KSAImpl n} {ρ : CAMPTrace n}
    {st : Nat → Fin n → A.State} {bseq : Nat → Fin n → Nat}
    (hevol : KSAImplStrictEvol A ρ st bseq) (p : Fin n) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    bseq t₁ p ≤ bseq t₂ p := by
  induction t₂ with
  | zero => rw [show t₁ = 0 from by omega]; exact Nat.le_refl _
  | succ t ih =>
    by_cases hlt : t₁ ≤ t
    · have hs := hevol t
      have hstep : bseq t p ≤ bseq (t + 1) p := by
        cases hρ : ρ t with
        | none => rw [hρ] at hs; rw [hs.2]; exact Nat.le_refl _
        | some s =>
          rw [hρ] at hs; rcases s with ⟨q, act⟩; dsimp only at hs
          by_cases hqp : q = p
          · subst hqp
            cases act with
            | ksaPropose _ _ => rw [hs.2.2.2]; exact Nat.le_refl _
            | receive _ _ | bcastReturn _ | bcastDeliver _ _ =>
              rw [hs.2.2]; exact Nat.le_refl _
            | localStep => rw [hs.2.1]; exact Nat.le_refl _
            | send _ _ => rw [hs.2.1]; exact Nat.le_refl _
            | bcastInvoke _ => rw [hs.2.2.1]; omega
            | ksaDecide _ _ => rw [hs.2.2.1]; exact Nat.le_refl _
          · rw [(hs.1 p (Ne.symm hqp)).2]; exact Nat.le_refl _
      exact Nat.le_trans (ih hlt) hstep
    · rw [show t₁ = t + 1 from by omega]; exact Nat.le_refl _

private theorem syncWrap_trace_inv {n : Nat} (deliverFirst : Bool) (A : KSAImpl n)
    {ρ : CAMPTrace n} {st : Nat → Fin n → SyncState A.State} {bseq : Nat → Fin n → Nat}
    (hst0 : st 0 = (syncWrap deliverFirst A).init) (hbseq0 : bseq 0 = fun _ => 0)
    (hevol : KSAImplStrictEvol (syncWrap deliverFirst A) ρ st bseq)
    (hbcVal : BCValidity (extractBTrace ρ)) (hbcNoDup : BCNoDuplication (extractBTrace ρ))
    (hbwf : BWellFormed (extractBTrace ρ)) :
    ∀ t p, SyncTracePred A ρ st bseq t p := by
  have toBInv : ∀ {t p m}, ρ t = some ⟨p, .bcastInvoke m⟩ →
      (extractBTrace ρ).steps t = some ⟨p, .invoke m⟩ := fun h => by
    simp [extractBTrace, h, CAMPStep.toBStep, CAMPAction.toBAction]
  have toBRet : ∀ {t p m}, ρ t = some ⟨p, .bcastReturn m⟩ →
      (extractBTrace ρ).steps t = some ⟨p, .ret m⟩ := fun h => by
    simp [extractBTrace, h, CAMPStep.toBStep, CAMPAction.toBAction]
  have toBDel : ∀ {t pr ps m}, ρ t = some ⟨pr, .bcastDeliver ps m⟩ →
      (extractBTrace ρ).steps t = some ⟨pr, .deliver ps m⟩ := fun h => by
    simp [extractBTrace, h, CAMPStep.toBStep, CAMPAction.toBAction]
  have ofBInv : ∀ {t p m}, (extractBTrace ρ).steps t = some ⟨p, .invoke m⟩ →
      ρ t = some ⟨p, .bcastInvoke m⟩ := by
    intro t p m h
    simp only [extractBTrace, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, a⟩, hq, hs⟩ := h
    cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
    obtain ⟨rfl, rfl⟩ := hs; exact hq
  have ofBRet : ∀ {t p m}, (extractBTrace ρ).steps t = some ⟨p, .ret m⟩ →
      ρ t = some ⟨p, .bcastReturn m⟩ := by
    intro t p m h
    simp only [extractBTrace, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, a⟩, hq, hs⟩ := h
    cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
    obtain ⟨rfl, rfl⟩ := hs; exact hq
  intro t
  induction t with
  | zero =>
    intro p
    have h0 : st 0 p = SyncState.mk (A.init p) 0 false none false := by rw [hst0]; rfl
    refine ⟨by rw [h0, hbseq0], fun _ => ⟨fun _ h => by omega, fun _ h => by omega⟩,
      fun hw => by rw [h0] at hw; cases hw⟩
  | succ t ih =>
    intro p
    have itp := ih p
    have hs := hevol t
    have hstay : (st (t + 1) p).seq = (st t p).seq → (st (t + 1) p).waiting = (st t p).waiting →
        (st (t + 1) p).retMsg = (st t p).retMsg → (st (t + 1) p).selfDel = (st t p).selfDel →
        bseq (t + 1) p = bseq t p → (∀ m, ρ t ≠ some ⟨p, .bcastInvoke m⟩) →
        (∀ m, ρ t ≠ some ⟨p, .bcastReturn m⟩) →
        ((st t p).waiting = true → ∀ m₀, m₀.id = encodeProcSeq n p (bseq t p - 1) →
          ρ t ≠ some ⟨p, .bcastDeliver p m₀⟩) →
        SyncTracePred A ρ st bseq (t + 1) p := by
      intro hSeq hWait hRet hSelf hBq hNoInv hNoRet hNoSelf
      refine ⟨hSeq.trans (itp.1.trans hBq.symm), fun hwf => ?_, fun hwt => ?_⟩
      · rw [hWait] at hwf
        obtain ⟨hr0, hd0⟩ := itp.2.1 hwf
        refine ⟨fun ti hti m hi => ?_, fun ti hti m hi => ?_⟩
        · have hne : ti ≠ t := fun heq => hNoInv m (heq ▸ hi)
          obtain ⟨tr, h1, h2, htr⟩ := hr0 ti (by omega) m hi
          exact ⟨tr, by omega, h2, htr⟩
        · have hne : ti ≠ t := fun heq => hNoInv m (heq ▸ hi)
          obtain ⟨td, h1, h2, htd⟩ := hd0 ti (by omega) m hi
          exact ⟨td, by omega, h2, htd⟩
      · rw [hWait] at hwt
        obtain ⟨hbpos, t_inv, hlt, m₀, hm0, hbqEq, hm0Id, hmax, hsdIff, hrn, hrs, hprev, hdisj⟩ :=
          itp.2.2 hwt
        refine ⟨hBq ▸ hbpos, t_inv, by omega, m₀, hm0, hBq ▸ hbqEq, hBq ▸ hm0Id,
          fun to hto m' ho => ?_, ?_, ?_, ?_, fun t' ht' m' hm' => ?_, ?_⟩
        · have hne : to ≠ t := fun heq => hNoInv m' (heq ▸ ho)
          exact hmax to (by omega) m' ho
        · rw [hSelf]; constructor
          · intro hs1; obtain ⟨td, h1, h2⟩ := hsdIff.1 hs1; exact ⟨td, by omega, h2⟩
          · rintro ⟨td, h1, h2⟩
            cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h1) with
            | inl h1' => exact hsdIff.2 ⟨td, h1', h2⟩
            | inr heq => exact absurd (heq ▸ h2) (hNoSelf hwt m₀ hm0Id)
        · rw [hRet]; constructor
          · intro hnr tr htr hEq
            cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 htr) with
            | inl htr' => exact hrn.1 hnr tr htr' hEq
            | inr heq => exact hNoRet m₀ (heq ▸ hEq)
          · intro hno; exact hrn.2 (fun tr htr => hno tr (by omega))
        · intro rm hrm; rw [hRet] at hrm
          obtain ⟨rfl, tr, htr, hlt', htrEq⟩ := hrs rm hrm
          exact ⟨rfl, tr, by omega, hlt', htrEq⟩
        · obtain ⟨⟨tr, h1, h2, htr⟩, ⟨td, h3, h4, htd⟩⟩ := hprev t' ht' m' hm'
          exact ⟨⟨tr, by omega, h2, htr⟩, ⟨td, by omega, h4, htd⟩⟩
        · rw [hSelf, hRet]; exact hdisj
    cases hρ : ρ t with
    | none =>
      rw [hρ] at hs
      have hst : st (t + 1) p = st t p := congrFun hs.1 p
      have hbq : bseq (t + 1) p = bseq t p := congrFun hs.2 p
      exact hstay (congrArg SyncState.seq hst) (congrArg SyncState.waiting hst)
        (congrArg SyncState.retMsg hst) (congrArg SyncState.selfDel hst) hbq
        (fun m h => by rw [hρ] at h; cases h) (fun m h => by rw [hρ] at h; cases h)
        (fun _ _ _ h => by rw [hρ] at h; cases h)
    | some step =>
      rw [hρ] at hs
      rcases step with ⟨q, act⟩
      dsimp only at hs
      by_cases hqp : q = p
      · subst hqp
        cases act with
        | ksaPropose _ val =>
          obtain ⟨_, hst1, hbq1⟩ := hs.2
          have hseq : (st (t + 1) q).seq = (st t q).seq := by rw [hst1]; rfl
          have hwt : (st (t + 1) q).waiting = (st t q).waiting := by rw [hst1]; rfl
          have hrm : (st (t + 1) q).retMsg = (st t q).retMsg := by rw [hst1]; rfl
          have hsd : (st (t + 1) q).selfDel = (st t q).selfDel := by rw [hst1]; rfl
          exact hstay hseq hwt hrm hsd hbq1
            (fun m h => by rw [hρ] at h; cases h) (fun m h => by rw [hρ] at h; cases h)
            (fun _ _ _ h => by rw [hρ] at h; cases h)
        | receive sender msg =>
          obtain ⟨hst1, hbq1⟩ := hs.2
          have hseq : (st (t + 1) q).seq = (st t q).seq := by rw [hst1]; rfl
          have hwt : (st (t + 1) q).waiting = (st t q).waiting := by rw [hst1]; rfl
          have hrm : (st (t + 1) q).retMsg = (st t q).retMsg := by rw [hst1]; rfl
          have hsd : (st (t + 1) q).selfDel = (st t q).selfDel := by rw [hst1]; rfl
          exact hstay hseq hwt hrm hsd hbq1
            (fun m h => by rw [hρ] at h; cases h) (fun m h => by rw [hρ] at h; cases h)
            (fun _ _ _ h => by rw [hρ] at h; cases h)
        | ksaDecide _ _ =>
          obtain ⟨_, hbq1, _, hns, hst1⟩ := hs.2
          dsimp only [syncWrap] at hns
          by_cases hw : (st t q).waiting = true
          · simp [hw] at hns
          · have hwF : (st t q).waiting = false := Bool.eq_false_iff.2 hw
            rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
            cases ha : A.nextStep q (st t q).ast with
            | decide _ nxtA =>
              rw [ha] at hns; injection hns with _ hnxt
              have hst1' : st (t + 1) q = { st t q with ast := nxtA } := by
                rw [hst1, ← hnxt]; simp [hwF]
              exact hstay (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) hbq1
                (fun m h => by rw [hρ] at h; cases h) (fun m h => by rw [hρ] at h; cases h)
                (fun _ _ _ h => by rw [hρ] at h; cases h)
            | idle | internal _ | send _ _ _ | bcastInvoke _ _ => rw [ha] at hns; cases hns
        | localStep =>
          obtain ⟨hbq1, hloc⟩ := hs.2
          have hst1 : (st (t + 1) q).seq = (st t q).seq ∧
              (st (t + 1) q).waiting = (st t q).waiting ∧
              (st (t + 1) q).retMsg = (st t q).retMsg ∧
              (st (t + 1) q).selfDel = (st t q).selfDel := by
            dsimp only [syncWrap] at hloc
            by_cases hw : (st t q).waiting = true
            · simp [hw] at hloc; rw [hloc]; exact ⟨rfl, rfl, rfl, rfl⟩
            · have hwF : (st t q).waiting = false := Bool.eq_false_iff.2 hw
              rw [hwF] at hloc; simp only [Bool.false_eq_true, ↓reduceIte] at hloc
              cases ha : A.nextStep q (st t q).ast with
              | internal nxtA => rw [ha] at hloc; rw [hloc, hwF]; exact ⟨rfl, rfl, rfl, rfl⟩
              | idle | send _ _ _ | bcastInvoke _ _ | decide _ _ =>
                rw [ha] at hloc; rw [hloc]; exact ⟨rfl, rfl, rfl, rfl⟩
          exact hstay hst1.1 hst1.2.1 hst1.2.2.1 hst1.2.2.2 hbq1
            (fun m h => by rw [hρ] at h; cases h) (fun m h => by rw [hρ] at h; cases h)
            (fun _ _ _ h => by rw [hρ] at h; cases h)
        | send _ _ =>
          obtain ⟨hbq1, _, hns, hst1⟩ := hs.2
          dsimp only [syncWrap] at hns
          by_cases hw : (st t q).waiting = true
          · simp [hw] at hns
          · have hwF : (st t q).waiting = false := Bool.eq_false_iff.2 hw
            rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
            cases ha : A.nextStep q (st t q).ast with
            | send _ _ nxtA =>
              rw [ha] at hns; injection hns with _ _ hnxt
              have hst1' : st (t + 1) q = { st t q with ast := nxtA } := by
                rw [hst1, ← hnxt]; simp [hwF]
              exact hstay (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) hbq1
                (fun m h => by rw [hρ] at h; cases h) (fun m h => by rw [hρ] at h; cases h)
                (fun _ _ _ h => by rw [hρ] at h; cases h)
            | idle | internal _ | bcastInvoke _ _ | decide _ _ => rw [ha] at hns; cases hns
        | bcastInvoke msg =>
          obtain ⟨hid, hbq1, _, hns, hst1⟩ := hs.2
          dsimp only [syncWrap] at hns
          by_cases hw : (st t q).waiting = true
          · simp [hw] at hns
          · have hwF : (st t q).waiting = false := Bool.eq_false_iff.2 hw
            rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
            cases ha : A.nextStep q (st t q).ast with
            | bcastInvoke _ nxtA =>
              rw [ha] at hns; injection hns with _ hnxt
              have hst1' : st (t + 1) q =
                  { ast := nxtA, seq := (st t q).seq + 1, waiting := true,
                    retMsg := none, selfDel := false } := by rw [hst1, ← hnxt]
              obtain ⟨hr0, hd0⟩ := itp.2.1 hwF
              dsimp only [SyncTracePred]
              refine ⟨by simp [hst1', hbq1, itp.1], ?_, ?_⟩
              · intro hwf; rw [hst1'] at hwf; cases hwf
              · intro _
                refine ⟨by rw [hbq1]; omega, t, Nat.lt_succ_self t, msg, hρ, by rw [hbq1],
                  by rw [hbq1, hid]; simp, fun to hto _ _ => by omega, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hst1']; dsimp only; constructor
                  · intro h; cases h
                  · rintro ⟨td, htd, hdel⟩
                    obtain ⟨ti, _, hinv⟩ := hbcVal td q q msg (toBDel hdel)
                    have hti := hbwf.1 ti t q q msg hinv (toBInv hρ)
                    omega
                · rw [hst1']; dsimp only; constructor
                  · intro _ tr htr hret
                    obtain ⟨ti, _, hinv⟩ := hbwf.2.2.1 tr q msg (toBRet hret)
                    have hti := hbwf.1 ti t q q msg hinv (toBInv hρ)
                    omega
                  · intro _; rfl
                · intro rm hrm; rw [hst1'] at hrm; cases hrm
                · intro t' ht' m' hm'
                  obtain ⟨tr, h1, h2, htr⟩ := hr0 t' ht' m' hm'
                  obtain ⟨td, h3, h4, htd⟩ := hd0 t' ht' m' hm'
                  exact ⟨⟨tr, by omega, h2, htr⟩, ⟨td, by omega, h4, htd⟩⟩
                · rw [hst1']; exact Or.inl rfl
            | idle | internal _ | send _ _ _ | decide _ _ => rw [ha] at hns; cases hns
        | bcastReturn m =>
          obtain ⟨hst1, hbq1⟩ := hs.2
          have hwaitT : (st t q).waiting = true := by
            cases hw : (st t q).waiting with
            | true => rfl
            | false =>
              obtain ⟨ti, hti, hinv⟩ := hbwf.2.2.1 t q m (toBRet hρ)
              obtain ⟨tr, _, _, htr⟩ := (itp.2.1 hw).1 ti hti m (ofBInv hinv)
              have hteq := hbwf.2.1 tr t q m (toBRet htr) (toBRet hρ)
              omega
          obtain ⟨hbpos, t_inv, hlt, m₀, hm0, hbqEq, hm0Id, hmax, hsdIff, hrn, hrs, hprev, _⟩ :=
            itp.2.2 hwaitT
          have hmEq : m = m₀ := by
            obtain ⟨ti, hti, hinv⟩ := hbwf.2.2.1 t q m (toBRet hρ)
            have hle := hmax ti hti m (ofBInv hinv)
            cases Nat.lt_or_eq_of_le hle with
            | inl hlti =>
              obtain ⟨tr, _, _, htr⟩ := (hprev ti hlti m (ofBInv hinv)).1
              have hteq := hbwf.2.1 tr t q m (toBRet htr) (toBRet hρ)
              omega
            | inr heq =>
              subst heq
              have hStep := (ofBInv hinv).symm.trans hm0
              injection hStep with hsEq; injection (congrArg CAMPStep.act hsEq)
          subst m
          have hretN : (st t q).retMsg = none := by
            cases hrm : (st t q).retMsg with
            | none => rfl
            | some rm =>
              obtain ⟨hrmEq, tr, htr, _, htrEq⟩ := hrs rm hrm
              have hteq := hbwf.2.1 tr t q m₀ (toBRet htrEq) (toBRet hρ)
              omega
          have hretCase : ∀ waiting' : Bool,
              (waiting' = true ↔ (st t q).selfDel = false) →
              (st (t + 1) q).seq = (st t q).seq →
              (st (t + 1) q).waiting = waiting' →
              (st (t + 1) q).retMsg = some m₀ →
              (st (t + 1) q).selfDel = (st t q).selfDel →
              SyncTracePred A ρ st bseq (t + 1) q := by
            intro waiting' hwfIff hSeq hWait hRet hSelf
            dsimp only [SyncTracePred]
            refine ⟨hSeq.trans (itp.1.trans (hbq1 ▸ rfl)), fun hwf => ?_, fun hwt => ?_⟩
            · have hwtF : waiting' = false := hWait ▸ hwf
              have hsdT : (st t q).selfDel = true := by
                cases hsd : (st t q).selfDel with
                | true => rfl
                | false => exact absurd (hwfIff.2 hsd) (by rw [hwtF]; decide)
              obtain ⟨td0, htd0, hdel0⟩ := hsdIff.1 hsdT
              refine ⟨fun ti hti m' hi => ?_, fun ti hti m' hi => ?_⟩
              · have hne : ti ≠ t := fun heq => by rw [heq, hρ] at hi; cases hi
                have hle := hmax ti (by omega) m' hi
                cases Nat.lt_or_eq_of_le hle with
                | inl hlt' =>
                  obtain ⟨tr, h1, h2, htr⟩ := (hprev ti hlt' m' hi).1
                  exact ⟨tr, by omega, h2, htr⟩
                | inr heq =>
                  have hStep := (heq ▸ hi).symm.trans hm0
                  injection hStep with hsEq
                  have hm' := congrArg CAMPStep.act hsEq; injection hm' with hmEq'
                  rw [hmEq']; exact ⟨t, Nat.lt_succ_self t, by omega, hρ⟩
              · have hne : ti ≠ t := fun heq => by rw [heq, hρ] at hi; cases hi
                have hle := hmax ti (by omega) m' hi
                cases Nat.lt_or_eq_of_le hle with
                | inl hlt' =>
                  obtain ⟨td, h1, h2, htd⟩ := (hprev ti hlt' m' hi).2
                  exact ⟨td, by omega, h2, htd⟩
                | inr heq =>
                  have hStep := (heq ▸ hi).symm.trans hm0
                  injection hStep with hsEq
                  have hm' := congrArg CAMPStep.act hsEq; injection hm' with hmEq'
                  rw [hmEq']
                  have hti_lt : t_inv < td0 := by
                    obtain ⟨ti', hti', hi'⟩ := hbcVal td0 q q m₀ (toBDel hdel0)
                    have hteq := hbwf.1 ti' t_inv q q m₀ hi' (toBInv hm0)
                    omega
                  exact ⟨td0, by omega, heq ▸ hti_lt, hdel0⟩
            · have hwtT : waiting' = true := hWait ▸ hwt
              have hsdF : (st t q).selfDel = false := hwfIff.1 hwtT
              refine ⟨hbq1 ▸ hbpos, t_inv, by omega, m₀, hm0, hbq1 ▸ hbqEq, hbq1 ▸ hm0Id,
                fun to hto m' ho => ?_, ?_, ?_, ?_, fun t' ht' m' hm' => ?_, ?_⟩
              · have hne : to ≠ t := fun heq => by rw [heq, hρ] at ho; cases ho
                exact hmax to (by omega) m' ho
              · rw [hSelf, hsdF]; constructor
                · intro h; cases h
                · rintro ⟨td, htd, hdel⟩
                  cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 htd) with
                  | inl htd' =>
                    have hsdT := hsdIff.2 ⟨td, htd', hdel⟩
                    rw [hsdF] at hsdT; cases hsdT
                  | inr heq => rw [heq, hρ] at hdel; cases hdel
              · rw [hRet]; constructor
                · intro h; cases h
                · intro hno; exact absurd hρ (hno t (Nat.lt_succ_self t))
              · intro rm hrm; rw [hRet] at hrm; injection hrm with hrmEq
                exact ⟨hrmEq.symm, t, Nat.lt_succ_self t, hlt, hρ⟩
              · obtain ⟨⟨tr, h1, h2, htr⟩, ⟨td, h3, h4, htd⟩⟩ := hprev t' ht' m' hm'
                exact ⟨⟨tr, by omega, h2, htr⟩, ⟨td, by omega, h4, htd⟩⟩
              · rw [hSelf]; exact Or.inl hsdF
          cases hdf : deliverFirst
          · have hst1' : st (t + 1) q =
                { st t q with
                  ast := A.onBcastReturn q (st t q).ast m₀
                  retMsg := some m₀
                  waiting := !(st t q).selfDel } := by
              rw [hst1]; simp [syncWrap, hdf]
            apply hretCase (!(st t q).selfDel)
              (by cases (st t q).selfDel <;> simp)
              (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) (by rw [hst1'])
          · by_cases hsd : (st t q).selfDel = true
            · have hst1' : st (t + 1) q =
                  { st t q with
                    ast := A.onBcastReturn q (st t q).ast m₀
                    retMsg := some m₀
                    waiting := false } := by
                rw [hst1]; simp [syncWrap, hdf, hsd]
              apply hretCase false (by simp [hsd])
                (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) (by rw [hst1'])
            · have hsdF : (st t q).selfDel = false := Bool.eq_false_iff.2 hsd
              have hst1' : st (t + 1) q = { st t q with retMsg := some m₀ } := by
                rw [hst1]; simp [syncWrap, hdf, hsdF]
              apply hretCase true (by simp [hsdF])
                (by rw [hst1']) (by rw [hst1', hwaitT]) (by rw [hst1']) (by rw [hst1'])
        | bcastDeliver sender m =>
          obtain ⟨hst1, hbq1⟩ := hs.2
          by_cases hos : ((st t q).waiting && decide (sender = q) && decide (0 < (st t q).seq) &&
              decide (m.id = encodeProcSeq n q ((st t q).seq - 1))) = true
          · have htmp := hos
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htmp
            rcases htmp with ⟨⟨⟨hwaitT, hsnd⟩, _⟩, hmIdEnc⟩
            subst sender
            obtain ⟨hbpos, t_inv, hlt, m₀, hm0, hbqEq, hm0Id, hmax, hsdIff, hrn, hrs, hprev, _⟩ :=
              itp.2.2 hwaitT
            have hmId0 : m.id = m₀.id := by rw [hmIdEnc, itp.1, hm0Id]
            have hmEq : m = m₀ := by
              obtain ⟨ti, hti, hinv⟩ := hbcVal t q q m (toBDel hρ)
              have hle := hmax ti hti m (ofBInv hinv)
              cases Nat.lt_or_eq_of_le hle with
              | inl hlti =>
                have hsm := hevol ti; rw [ofBInv hinv] at hsm; dsimp only at hsm
                have hmon := ksa_bseq_mono hevol q (by omega : ti + 1 ≤ t_inv)
                have hltbq : bseq ti q < bseq t_inv q := by rw [hsm.2.2.1] at hmon; omega
                have hid1 : m.id = encodeProcSeq n q (bseq ti q) := hsm.2.1
                have hid2 : m₀.id = encodeProcSeq n q (bseq t_inv q) := by
                  rw [hm0Id, hbqEq]; simp
                have heq := encodeProcSeq_inj (hid1.symm.trans (hmId0.trans hid2))
                omega
              | inr heq =>
                have hStep := hm0.symm.trans (heq ▸ ofBInv hinv)
                injection hStep with hsEq
                have ha := congrArg CAMPStep.act hsEq
                exact (CAMPAction.bcastInvoke.inj ha).symm
            subst m
            have hsdF : (st t q).selfDel = false := by
              cases hsd : (st t q).selfDel with
              | false => rfl
              | true =>
                obtain ⟨td, htd, hdel⟩ := hsdIff.1 hsd
                have hteq := hbcNoDup td t q q q m₀ (toBDel hdel) (toBDel hρ)
                omega
            have hdelCase : ∀ (waiting' : Bool) (retMsg' : Option BMsg),
                (waiting' = true ↔ (st t q).retMsg = none) →
                (retMsg' = (st t q).retMsg) →
                (st (t + 1) q).seq = (st t q).seq →
                (st (t + 1) q).waiting = waiting' →
                (st (t + 1) q).retMsg = retMsg' →
                (st (t + 1) q).selfDel = true →
                SyncTracePred A ρ st bseq (t + 1) q := by
              intro waiting' retMsg' hwfIff hrmEq hSeq hWait hRet hSelf
              dsimp only [SyncTracePred]
              refine ⟨hSeq.trans (itp.1.trans (hbq1 ▸ rfl)), fun hwf => ?_, fun hwt => ?_⟩
              · have hwtF : waiting' = false := hWait ▸ hwf
                cases hrm : (st t q).retMsg with
                | none => exact absurd (hwfIff.2 hrm) (by rw [hwtF]; decide)
                | some rm =>
                  obtain ⟨rfl, tr0, htr0, hlt0, hret0⟩ := hrs rm hrm
                  refine ⟨fun ti hti m' hi => ?_, fun ti hti m' hi => ?_⟩
                  · have hne : ti ≠ t := fun heq => by rw [heq, hρ] at hi; cases hi
                    have hle := hmax ti (by omega) m' hi
                    cases Nat.lt_or_eq_of_le hle with
                    | inl hlt' =>
                      obtain ⟨tr, h1, h2, htr⟩ := (hprev ti hlt' m' hi).1
                      exact ⟨tr, by omega, h2, htr⟩
                    | inr heq =>
                      have hStep := (heq ▸ hi).symm.trans hm0
                      injection hStep with hsEq
                      have hm' := congrArg CAMPStep.act hsEq; injection hm' with hmEq'
                      rw [hmEq']; exact ⟨tr0, by omega, heq ▸ hlt0, hret0⟩
                  · have hne : ti ≠ t := fun heq => by rw [heq, hρ] at hi; cases hi
                    have hle := hmax ti (by omega) m' hi
                    cases Nat.lt_or_eq_of_le hle with
                    | inl hlt' =>
                      obtain ⟨td, h1, h2, htd⟩ := (hprev ti hlt' m' hi).2
                      exact ⟨td, by omega, h2, htd⟩
                    | inr heq =>
                      have hStep := (heq ▸ hi).symm.trans hm0
                      injection hStep with hsEq
                      have hm' := congrArg CAMPStep.act hsEq; injection hm' with hmEq'
                      rw [hmEq']; exact ⟨t, Nat.lt_succ_self t, heq ▸ hlt, hρ⟩
              · have hwtT : waiting' = true := hWait ▸ hwt
                have hrmN : (st t q).retMsg = none := hwfIff.1 hwtT
                refine ⟨hbq1 ▸ hbpos, t_inv, by omega, m₀, hm0, hbq1 ▸ hbqEq, hbq1 ▸ hm0Id,
                  fun to hto m' ho => ?_, ?_, ?_, ?_, fun t' ht' m' hm' => ?_, ?_⟩
                · have hne : to ≠ t := fun heq => by rw [heq, hρ] at ho; cases ho
                  exact hmax to (by omega) m' ho
                · rw [hSelf]; refine ⟨fun _ => ⟨t, Nat.lt_succ_self t, hρ⟩, fun _ => rfl⟩
                · rw [hRet, hrmEq, hrmN]; constructor
                  · intro _ tr htr hret
                    cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 htr) with
                    | inl htr' => exact hrn.1 hrmN tr htr' hret
                    | inr heq => rw [heq, hρ] at hret; cases hret
                  · intro _; rfl
                · intro rm hrm; rw [hRet, hrmEq, hrmN] at hrm; cases hrm
                · obtain ⟨⟨tr, h1, h2, htr⟩, ⟨td, h3, h4, htd⟩⟩ := hprev t' ht' m' hm'
                  exact ⟨⟨tr, by omega, h2, htr⟩, ⟨td, by omega, h4, htd⟩⟩
                · rw [hRet, hrmEq, hrmN]; exact Or.inr rfl
            cases hdf : deliverFirst
            · have hst1' : st (t + 1) q =
                  { st t q with
                    ast := A.onBcastDeliver q (st t q).ast q m₀
                    selfDel := true
                    waiting := !(st t q).retMsg.isSome } := by
                rw [hst1]; dsimp only [syncWrap]; rw [hos]; simp [hdf]
              apply hdelCase (!(st t q).retMsg.isSome) (st t q).retMsg
                (by cases (st t q).retMsg <;> simp) rfl
                (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) (by rw [hst1'])
            · cases hrm : (st t q).retMsg with
              | none =>
                have hst1' : st (t + 1) q =
                    { st t q with
                      ast := A.onBcastDeliver q (st t q).ast q m₀
                      selfDel := true } := by
                  rw [hst1]; dsimp only [syncWrap]; rw [hos]; simp [hdf, hrm]
                apply hdelCase (st t q).waiting (st t q).retMsg
                  (by simp [hwaitT, hrm]) rfl
                  (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) (by rw [hst1'])
              | some rm =>
                have hst1' : st (t + 1) q =
                    { st t q with
                      ast := A.onBcastReturn q (A.onBcastDeliver q (st t q).ast q m₀) rm
                      waiting := false
                      selfDel := true } := by
                  rw [hst1]; dsimp only [syncWrap]; rw [hos]; simp [hdf, hrm]
                apply hdelCase false (st t q).retMsg
                  (by simp [hrm]) rfl
                  (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) (by rw [hst1'])
          · have hosF : ((st t q).waiting && decide (sender = q) && decide (0 < (st t q).seq) &&
                decide (m.id = encodeProcSeq n q ((st t q).seq - 1))) = false :=
              Bool.eq_false_iff.2 hos
            have hst1' : st (t + 1) q = { st t q with ast := A.onBcastDeliver q (st t q).ast sender m } := by
              rw [hst1]; dsimp only [syncWrap]; rw [hosF]; rfl
            apply hstay (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) (by rw [hst1']) hbq1
              (fun m' h => by rw [hρ] at h; cases h) (fun m' h => by rw [hρ] at h; cases h)
            intro hwt m₀ hm₀Id hdel0
            rw [hρ] at hdel0; injection hdel0 with hsEq
            obtain ⟨hsnd, hmEq⟩ := CAMPAction.bcastDeliver.inj (congrArg CAMPStep.act hsEq)
            have hpos := (itp.2.2 hwt).1
            have hContra : ((st t q).waiting && decide (sender = q) && decide (0 < (st t q).seq) &&
                decide (m.id = encodeProcSeq n q ((st t q).seq - 1))) = true := by
              simp [hwt, hsnd, itp.1, hpos, hmEq, hm₀Id]
            exact hos hContra
      · have hst := (hs.1 p (Ne.symm hqp)).1
        have hbq := (hs.1 p (Ne.symm hqp)).2
        exact hstay (congrArg SyncState.seq hst) (congrArg SyncState.waiting hst)
          (congrArg SyncState.retMsg hst) (congrArg SyncState.selfDel hst) hbq
          (fun m h => by rw [hρ] at h; injection h with hsEq; exact hqp (congrArg CAMPStep.proc hsEq))
          (fun m h => by rw [hρ] at h; injection h with hsEq; exact hqp (congrArg CAMPStep.proc hsEq))
          (fun _ _ _ h => by rw [hρ] at h; injection h with hsEq; exact hqp (congrArg CAMPStep.proc hsEq))

/-- Any strict trajectory of `syncWrap deliverFirst A` satisfies `LockstepSelfDelivered`. -/
theorem syncWrap_lockstepSelfDelivered {n : Nat} (deliverFirst : Bool) (A : KSAImpl n)
    {ρ : CAMPTrace n} {st : Nat → Fin n → SyncState A.State} {bseq : Nat → Fin n → Nat}
    (hst0 : st 0 = (syncWrap deliverFirst A).init) (hbseq0 : bseq 0 = fun _ => 0)
    (hevol : KSAImplStrictEvol (syncWrap deliverFirst A) ρ st bseq)
    (hbcVal : BCValidity (extractBTrace ρ)) (hbcNoDup : BCNoDuplication (extractBTrace ρ))
    (hbwf : BWellFormed (extractBTrace ρ)) :
    LockstepSelfDelivered (extractBTrace ρ) := by
  have hinv := syncWrap_trace_inv deliverFirst A hst0 hbseq0 hevol hbcVal hbcNoDup hbwf
  intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
  have ofBInv : ∀ {t p m}, (extractBTrace ρ).steps t = some ⟨p, .invoke m⟩ →
      ρ t = some ⟨p, .bcastInvoke m⟩ := by
    intro t p m h
    simp only [extractBTrace, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, a⟩, hq, hs⟩ := h
    cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
    obtain ⟨rfl, rfl⟩ := hs; exact hq
  have hi₁ := ofBInv h₁
  have hi₂ := ofBInv h₂
  have hs₂ := hevol t₂; rw [hi₂] at hs₂; dsimp only at hs₂
  obtain ⟨_, _, _, hns, _⟩ := hs₂.2
  have hwF : (st t₂ p).waiting = false := by
    cases hw : (st t₂ p).waiting with
    | false => rfl
    | true => simp [syncWrap, hw] at hns
  obtain ⟨td, htd, hlt1, hdel⟩ := ((hinv t₂ p).2.1 hwF).2 t₁ hlt m₁ hi₁
  exact ⟨td, hlt1, htd, by simp [extractBTrace, hdel, CAMPStep.toBStep, CAMPAction.toBAction]⟩

private theorem syncWrap_waiting_clears {n : Nat} {Spec : BroadcastSpec n BMsg}
    (deliverFirst : Bool) (A : KSAImpl n) {ρ : CAMPTrace n}
    {st : Nat → Fin n → SyncState A.State} {bseq : Nat → Fin n → Nat}
    (hst0 : st 0 = (syncWrap deliverFirst A).init) (hbseq0 : bseq 0 = fun _ => 0)
    (hevol : KSAImplStrictEvol (syncWrap deliverFirst A) ρ st bseq)
    (hspec : Spec.Admissible (extractBTrace ρ)) {t : Nat} {p : Fin n}
    (hnf : NonFaulty ρ p) (hwt : (st t p).waiting = true) :
    ∃ t_clr > t, (st t_clr p).waiting = false ∧
      ∀ u, t ≤ u → u < t_clr → (∀ m, ρ u ≠ some ⟨p, .bcastInvoke m⟩) := by
  have hinv := syncWrap_trace_inv deliverFirst A hst0 hbseq0 hevol
    (Spec.bc_validity _ hspec) (Spec.bc_no_duplication _ hspec) (Spec.well_formed _ hspec)
  obtain ⟨_, t_inv, _, m₀, hm0, _, _, hmax, hsdIff, hrn, hrs, _⟩ := (hinv t p).2.2 hwt
  have hinvB : (extractBTrace ρ).steps t_inv = some ⟨p, .invoke m₀⟩ := by
    simp [extractBTrace, hm0, CAMPStep.toBStep, CAMPAction.toBAction]
  obtain ⟨tr, htrLt, hretB⟩ := Spec.bc_local_termination _ hspec t_inv p m₀ hnf hinvB
  obtain ⟨td, htdLt, hdelB⟩ := Spec.bc_global_cs_termination _ hspec t_inv p p m₀ hnf hnf hinvB
  have hret : ρ tr = some ⟨p, .bcastReturn m₀⟩ := by
    simp only [extractBTrace, Option.bind_eq_some_iff] at hretB
    obtain ⟨⟨q, a⟩, hq, hs⟩ := hretB
    cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
    obtain ⟨rfl, rfl⟩ := hs; exact hq
  have hdel : ρ td = some ⟨p, .bcastDeliver p m₀⟩ := by
    simp only [extractBTrace, Option.bind_eq_some_iff] at hdelB
    obtain ⟨⟨q, a⟩, hq, hs⟩ := hdelB
    cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs; exact hq
  have hnoInvUntil : ∀ u, (∀ v, t ≤ v → v < u → (st v p).waiting = true) →
      ∀ v, t ≤ v → v < u → ∀ m, ρ v ≠ some ⟨p, .bcastInvoke m⟩ := by
    intro u hwait v hv1 hv2 m hvi
    have hsv := hevol v; rw [hvi] at hsv; obtain ⟨_, _, _, hns, _⟩ := hsv.2
    have hwv := hwait v hv1 hv2
    simp [syncWrap, hwv] at hns
  have hexFalse : ∃ u > t, (st u p).waiting = false := by
    apply Classical.byContradiction; intro hneg
    have hwaitAll : ∀ u ≥ t, (st u p).waiting = true := fun u hu => by
      cases Nat.eq_or_lt_of_le hu with
      | inl heq => rw [← heq]; exact hwt
      | inr hgt =>
        cases hw : (st u p).waiting with
        | true => rfl
        | false => exact absurd ⟨u, hgt, hw⟩ hneg
    let t_clr := max t (max tr td) + 1
    have htdC : td < t_clr := by dsimp [t_clr]; omega
    have htrC : tr < t_clr := by dsimp [t_clr]; omega
    have htC : t ≤ t_clr := by dsimp [t_clr]; omega
    obtain ⟨_, ti', _, m₁, hm₁, _, _, hmax', hsd', hrn', _, _, hdisj'⟩ :=
      (hinv t_clr p).2.2 (hwaitAll t_clr htC)
    have hno := hnoInvUntil t_clr (fun v hv1 _ => hwaitAll v hv1)
    have htiLt : ti' < t := by
      apply Classical.byContradiction; intro hge
      exact hno ti' (by omega) (by omega) m₁ hm₁
    have ht_inv_eq : ti' = t_inv := by
      have h1 := hmax ti' htiLt m₁ hm₁
      have h2 := hmax' t_inv (by omega) m₀ hm0
      omega
    subst ht_inv_eq
    have hm1Eq : m₁ = m₀ := by
      have hsEq := hm₁.symm.trans hm0
      injection hsEq with hse; exact (CAMPAction.bcastInvoke.inj (congrArg CAMPStep.act hse))
    rw [hm1Eq] at hsd' hrn'
    have hsdT : (st t_clr p).selfDel = true := hsd'.2 ⟨td, htdC, hdel⟩
    rcases hdisj' with hsdF | hrmN
    · rw [hsdT] at hsdF; cases hsdF
    · exact absurd hret (hrn'.1 hrmN tr htrC)
  have hmin : ∀ u, t < u → (st u p).waiting = false →
      ∃ t_clr > t, (st t_clr p).waiting = false ∧
        ∀ v, t < v → v < t_clr → (st v p).waiting = true := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
      intro htu hwf
      by_cases hex : ∃ v, t < v ∧ v < u ∧ (st v p).waiting = false
      · obtain ⟨v, hv1, hv2, hvw⟩ := hex
        exact ih v hv2 hv1 hvw
      · refine ⟨u, htu, hwf, fun v hv1 hv2 => ?_⟩
        cases hvw : (st v p).waiting with
        | true => rfl
        | false => exact absurd ⟨v, hv1, hv2, hvw⟩ hex
  obtain ⟨u, hu, huwf⟩ := hexFalse
  obtain ⟨t_clr, htcGt, htcWf, htcAll⟩ := hmin u hu huwf
  refine ⟨t_clr, htcGt, htcWf, hnoInvUntil t_clr (fun v hv1 hv2 => ?_)⟩
  cases Nat.eq_or_lt_of_le hv1 with
  | inl heq => rw [← heq]; exact hwt
  | inr hgt => exact htcAll v hgt hv2

/-- Deterministic single-tick state and `bseq` transition for `A : KSAImpl n` along `ρ`. -/
def ksaTraceStep {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n)
    (sb : (Fin n → A.State) × (Fin n → Nat)) (t : Nat) :
    (Fin n → A.State) × (Fin n → Nat) :=
  match ρ t with
  | none => sb
  | some s =>
    let p := s.proc
    match s.act with
    | .ksaPropose _ val => (setAt sb.1 p (A.onPropose p (sb.1 p) val), sb.2)
    | .receive sender msg => (setAt sb.1 p (A.onReceive p (sb.1 p) sender msg), sb.2)
    | .bcastReturn m => (setAt sb.1 p (A.onBcastReturn p (sb.1 p) m), sb.2)
    | .bcastDeliver sender m => (setAt sb.1 p (A.onBcastDeliver p (sb.1 p) sender m), sb.2)
    | .localStep =>
      match A.nextStep p (sb.1 p) with
      | .internal nxt => (setAt sb.1 p nxt, sb.2)
      | _ => sb
    | .send _ _ =>
      match A.nextStep p (sb.1 p) with
      | .send _ _ nxt => (setAt sb.1 p nxt, sb.2)
      | _ => sb
    | .bcastInvoke _ =>
      match A.nextStep p (sb.1 p) with
      | .bcastInvoke _ nxt => (setAt sb.1 p nxt, setAt sb.2 p (sb.2 p + 1))
      | _ => sb
    | .ksaDecide _ _ =>
      match A.nextStep p (sb.1 p) with
      | .decide _ nxt => (setAt sb.1 p nxt, sb.2)
      | _ => sb

/-- Recursive `(st, bseq)` trajectory generated by `ksaTraceStep`. -/
def ksaTraceState {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n) :
    Nat → (Fin n → A.State) × (Fin n → Nat)
  | 0 => (A.init, fun _ => 0)
  | t + 1 => ksaTraceStep A ρ (ksaTraceState A ρ t) t

private theorem ksaTraceState_strictEvol {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n)
    (hProp : ∀ t p ksa val, ρ t = some ⟨p, .ksaPropose ksa val⟩ → ksa = 0)
    (hSend : ∀ t p to msg, ρ t = some ⟨p, .send to msg⟩ →
      ∃ nxt, A.nextStep p ((ksaTraceState A ρ t).1 p) = .send to msg.payload nxt)
    (hInv : ∀ t p msg, ρ t = some ⟨p, .bcastInvoke msg⟩ →
      msg.id = encodeProcSeq n p ((ksaTraceState A ρ t).2 p) ∧
      ∃ nxt, A.nextStep p ((ksaTraceState A ρ t).1 p) = .bcastInvoke msg.payload nxt)
    (hDec : ∀ t p ksa val, ρ t = some ⟨p, .ksaDecide ksa val⟩ →
      ksa = 0 ∧ ∃ nxt, A.nextStep p ((ksaTraceState A ρ t).1 p) = .decide val nxt) :
    KSAImplStrictEvol A ρ (fun t => (ksaTraceState A ρ t).1) (fun t => (ksaTraceState A ρ t).2) := by
  intro t
  dsimp only [KSAImplStrictEvol]
  cases hρ : ρ t with
  | none => dsimp only [ksaTraceState]; rw [ksaTraceStep, hρ]; exact ⟨rfl, rfl⟩
  | some s =>
    rcases s with ⟨p, act⟩
    dsimp only [ksaTraceState]; rw [ksaTraceStep, hρ]; dsimp only
    cases act with
    | ksaPropose ksa val =>
      have hk := hProp t p ksa val hρ
      exact ⟨fun q hq => ⟨setAt_ne _ _ hq, rfl⟩, hk, setAt_self _ _ _, rfl⟩
    | receive _ _ | bcastReturn _ | bcastDeliver _ _ =>
      exact ⟨fun q hq => ⟨setAt_ne _ _ hq, rfl⟩, setAt_self _ _ _, rfl⟩
    | localStep =>
      cases hns : A.nextStep p ((ksaTraceState A ρ t).1 p) with
      | internal nxt =>
        exact ⟨fun q hq => ⟨setAt_ne _ _ hq, rfl⟩, rfl, setAt_self _ _ _⟩
      | idle | send _ _ _ | bcastInvoke _ _ | decide _ _ =>
        exact ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩
    | send to msg =>
      obtain ⟨nxt, hns⟩ := hSend t p to msg hρ
      rw [hns]; exact ⟨fun q hq => ⟨setAt_ne _ _ hq, rfl⟩, rfl, nxt, rfl, setAt_self _ _ _⟩
    | bcastInvoke msg =>
      obtain ⟨hid, nxt, hns⟩ := hInv t p msg hρ
      rw [hns]; exact ⟨fun q hq => ⟨setAt_ne _ _ hq, setAt_ne _ _ hq⟩, hid, setAt_self _ _ _,
        nxt, rfl, setAt_self _ _ _⟩
    | ksaDecide ksa val =>
      obtain ⟨rfl, nxt, hns⟩ := hDec t p ksa val hρ
      rw [hns]; exact ⟨fun q hq => ⟨setAt_ne _ _ hq, rfl⟩, rfl, rfl, nxt, rfl, setAt_self _ _ _⟩

private theorem camp_embed_transfer {n k : Nat} {ρ ρA : CAMPTrace n} {f : Nat → Nat}
    (hfMono : ∀ {a b}, a < b → f a < f b) (hnf : ∀ p, NonFaulty ρA p ↔ NonFaulty ρ p)
    (hPres : ∀ a : CAMPAction n, a.toBAction = none → a ≠ .localStep →
      (∀ t p, ρA (f t) = some ⟨p, a⟩ ↔ ρ t = some ⟨p, a⟩) ∧
      (∀ u p, ρA u = some ⟨p, a⟩ → ∃ t, u = f t)) :
    SRAdmissible ρ → UniqueSendIds ρ → KSAOneShot ρ →
    SRAdmissible ρA ∧ UniqueSendIds ρA ∧ KSAOneShot ρA ∧
    ((KSAValidity ρA ∧ KSAAgreement ρA k ∧ KSATermination ρA) →
      KSAValidity ρ ∧ KSAAgreement ρ k ∧ KSATermination ρ) := by
  intro hsr huniq hone
  have hfInj : ∀ {a b}, f a = f b → a = b := fun {a b} h => by
    rcases Nat.lt_trichotomy a b with h1 | rfl | h2
    · exact absurd h (Nat.ne_of_lt (hfMono h1))
    · rfl
    · exact absurd h.symm (Nat.ne_of_lt (hfMono h2))
  have hS := fun to m => hPres (.send to m) rfl (by simp)
  have hR := fun ps m => hPres (.receive ps m) rfl (by simp)
  have hP := fun ksa v => hPres (.ksaPropose ksa v) rfl (by simp)
  have hD := fun ksa w => hPres (.ksaDecide ksa w) rfl (by simp)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, fun ⟨hva, haga, hta⟩ => ⟨?_, ?_, ?_⟩⟩
  · intro u pr ps m hr
    obtain ⟨t, rfl⟩ := (hR ps m).2 u pr hr
    obtain ⟨t', ht', hs⟩ := hsr.1 t pr ps m ((hR ps m).1 t pr |>.1 hr)
    exact ⟨f t', hfMono ht', ((hS pr m).1 t' ps).2 hs⟩
  · intro u₁ u₂ pr ps₁ ps₂ m h₁ h₂
    obtain ⟨t₁, rfl⟩ := (hR ps₁ m).2 u₁ pr h₁
    obtain ⟨t₂, rfl⟩ := (hR ps₂ m).2 u₂ pr h₂
    rw [hsr.2.1 t₁ t₂ pr ps₁ ps₂ m (((hR ps₁ m).1 t₁ pr).1 h₁) (((hR ps₂ m).1 t₂ pr).1 h₂)]
  · intro u ps pr m hnfA hs
    obtain ⟨t, rfl⟩ := (hS pr m).2 u ps hs
    obtain ⟨t', ht', hr⟩ := hsr.2.2 t ps pr m ((hnf pr).1 hnfA) (((hS pr m).1 t ps).1 hs)
    exact ⟨f t', hfMono ht', ((hR ps m).1 t' pr).2 hr⟩
  · intro u₁ u₂ p₁ p₂ to₁ to₂ m h₁ h₂
    obtain ⟨t₁, rfl⟩ := (hS to₁ m).2 u₁ p₁ h₁
    obtain ⟨t₂, rfl⟩ := (hS to₂ m).2 u₂ p₂ h₂
    rw [huniq t₁ t₂ p₁ p₂ to₁ to₂ m (((hS to₁ m).1 t₁ p₁).1 h₁) (((hS to₂ m).1 t₂ p₂).1 h₂)]
  · intro u₁ u₂ p ksa v₁ v₂ h₁ h₂
    obtain ⟨t₁, rfl⟩ := (hP ksa v₁).2 u₁ p h₁
    obtain ⟨t₂, rfl⟩ := (hP ksa v₂).2 u₂ p h₂
    rw [hone.1 t₁ t₂ p ksa v₁ v₂ (((hP ksa v₁).1 t₁ p).1 h₁) (((hP ksa v₂).1 t₂ p).1 h₂)]
  · intro u₁ u₂ p ksa w₁ w₂ h₁ h₂
    obtain ⟨t₁, rfl⟩ := (hD ksa w₁).2 u₁ p h₁
    obtain ⟨t₂, rfl⟩ := (hD ksa w₂).2 u₂ p h₂
    rw [hone.2.1 t₁ t₂ p ksa w₁ w₂ (((hD ksa w₁).1 t₁ p).1 h₁) (((hD ksa w₂).1 t₂ p).1 h₂)]
  · intro u p ksa w hd
    obtain ⟨t, rfl⟩ := (hD ksa w).2 u p hd
    obtain ⟨t', ht', v, hp⟩ := hone.2.2 t p ksa w (((hD ksa w).1 t p).1 hd)
    exact ⟨f t', hfMono ht', v, ((hP ksa v).1 t' p).2 hp⟩
  · intro t p ksa w hd
    obtain ⟨u', hu', q, hp⟩ := hva (f t) p ksa w (((hD ksa w).1 t p).2 hd)
    obtain ⟨t', rfl⟩ := (hP ksa w).2 u' q hp
    have hlt : t' < t := by
      rcases Nat.lt_or_ge t' t with h | h
      · exact h
      · cases Nat.eq_or_lt_of_le h with
        | inl he => rw [he] at hu'; exact False.elim (Nat.lt_irrefl _ hu')
        | inr hg => have := hfMono hg; omega
    exact ⟨t', hlt, q, ((hP ksa w).1 t' q).1 hp⟩
  · intro ksa l hnd hl
    apply haga ksa l hnd
    intro w hw; obtain ⟨t, p, hd⟩ := hl w hw
    exact ⟨f t, p, ((hD ksa w).1 t p).2 hd⟩
  · intro t p ksa v hnfP hp
    obtain ⟨u', hu', w, hd⟩ := hta (f t) p ksa v ((hnf p).2 hnfP) (((hP ksa v).1 t p).2 hp)
    obtain ⟨t', rfl⟩ := (hD ksa w).2 u' p hd
    have hlt : t < t' := by
      rcases Nat.lt_or_ge t t' with h | h
      · exact h
      · cases Nat.eq_or_lt_of_le h with
        | inl he => rw [he] at hu'; exact False.elim (Nat.lt_irrefl _ hu')
        | inr hg => have := hfMono hg; omega
    exact ⟨t', hlt, w, ((hD ksa w).1 t' p).1 hd⟩

private noncomputable def syncRetimeCAMP {n : Nat} {State : Type} (ρ : CAMPTrace n)
    (st : Nat → Fin n → SyncState State) : CAMPTrace n := fun u =>
  if u % 2 = 0 then
    let t := u / 2
    match ρ t with
    | none => none
    | some ⟨p, .localStep⟩ => if (st t p).waiting then none else some ⟨p, .localStep⟩
    | some ⟨p, .bcastReturn m⟩ =>
      letI := Classical.propDecidable
      if ∃ td, t < td ∧ ρ td = some ⟨p, .bcastDeliver p m⟩ then none
      else some ⟨p, .bcastReturn m⟩
    | some s => some s
  else
    let td := u / 2
    match ρ td with
    | some ⟨p, .bcastDeliver q m⟩ =>
      letI := Classical.propDecidable
      if q = p ∧ ∃ tr, tr < td ∧ ρ tr = some ⟨p, .bcastReturn m⟩ then
        some ⟨p, .bcastReturn m⟩
      else none
    | _ => none

private theorem syncRetimeCAMP_even {n : Nat} {State : Type} (ρ : CAMPTrace n)
    (st : Nat → Fin n → SyncState State) (t : Nat) :
    syncRetimeCAMP ρ st (2 * t) =
      match ρ t with
      | none => none
      | some ⟨p, .localStep⟩ => if (st t p).waiting then none else some ⟨p, .localStep⟩
      | some ⟨p, .bcastReturn m⟩ =>
        letI := Classical.propDecidable
        if ∃ td, t < td ∧ ρ td = some ⟨p, .bcastDeliver p m⟩ then none
        else some ⟨p, .bcastReturn m⟩
      | some s => some s := by
  dsimp only [syncRetimeCAMP]
  have hd : (2 * t) / 2 = t := by omega
  split
  · rw [hd]
  · omega

private theorem syncRetimeCAMP_odd {n : Nat} {State : Type} (ρ : CAMPTrace n)
    (st : Nat → Fin n → SyncState State) (t : Nat) :
    syncRetimeCAMP ρ st (2 * t + 1) =
      match ρ t with
      | some ⟨p, .bcastDeliver q m⟩ =>
        letI := Classical.propDecidable
        if q = p ∧ ∃ tr, tr < t ∧ ρ tr = some ⟨p, .bcastReturn m⟩ then
          some ⟨p, .bcastReturn m⟩
        else none
      | _ => none := by
  dsimp only [syncRetimeCAMP]
  have hd : (2 * t + 1) / 2 = t := by omega
  split
  · omega
  · rw [hd]

/-- `syncWrap deliverFirst A` preserves `SolvesKSAStrict` whenever `deliverFirst = false` or `Spec`
supports retiming `retimeSyncTrace` on `LockstepSelfDelivered` executions (`RetimeSyncCompatible`). -/
theorem syncWrap_solvesKSAStrict {n k : Nat} {Spec : BroadcastSpec n BMsg} {A : KSAImpl n}
    (deliverFirst : Bool)
    (hsync : deliverFirst = true →
      ∀ β, Spec.Admissible β → LockstepSelfDelivered β → Spec.Admissible (retimeSyncTrace β))
    (hA : SolvesKSAStrict (k := k) Spec A) :
    SolvesKSAStrict (k := k) Spec (syncWrap deliverFirst A) := by
  constructor
  · intro s hr p
    have hinv := syncWrap_env_inv deliverFirst A hr
    have hsafeA := hA.1 (syncProjectEnv deliverFirst A s) hinv.1 p
    refine ⟨fun pay nxt hstep => ?_, fun val nxt hstep => ?_⟩
    · dsimp only [syncWrap] at hstep
      cases hw : (s.st p).waiting with
      | true => simp [hw] at hstep
      | false => exact (hinv.2.2.2.1 p hw).1
    · dsimp only [syncWrap] at hstep
      cases hw : (s.st p).waiting with
      | true => simp [hw] at hstep
      | false =>
        rw [hw] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        cases ha : A.nextStep p (s.st p).ast with
        | decide val' nxtA =>
          rw [ha] at hstep; injection hstep with hv _
          simpa [syncProjectEnv] using hsafeA.2 val' nxtA ha
        | idle | internal _ | send _ _ _ | bcastInvoke _ _ => rw [ha] at hstep; cases hstep
  · intro ρ ⟨hsr, hspec, ⟨st, bseq, hst0, hbseq0, hevol, hfair, hone⟩, huniq⟩
    have hbcVal := Spec.bc_validity _ hspec
    have hbcNoDup := Spec.bc_no_duplication _ hspec
    have hbwf := Spec.well_formed _ hspec
    have hinv := syncWrap_trace_inv deliverFirst A hst0 hbseq0 hevol hbcVal hbcNoDup hbwf
    have ofBInv : ∀ {t p m}, (extractBTrace ρ).steps t = some ⟨p, .invoke m⟩ →
        ρ t = some ⟨p, .bcastInvoke m⟩ := by
      intro t' p' m' h; simp only [extractBTrace, Option.bind_eq_some_iff] at h
      obtain ⟨⟨q', a'⟩, hq', hs'⟩ := h
      cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
      obtain ⟨rfl, rfl⟩ := hs'; exact hq'
    have hNoRetWhenReady : ∀ t p m, (st t p).waiting = false → ρ t ≠ some ⟨p, .bcastReturn m⟩ := by
      intro t p m hwf hret
      obtain ⟨ti, hti, hi⟩ := hbwf.2.2.1 t p m
        (by simp [extractBTrace, hret, CAMPStep.toBStep, CAMPAction.toBAction])
      obtain ⟨tr, _, _, htr⟩ := (hinv t p).2.1 hwf |>.1 ti hti m (ofBInv hi)
      have hteq := hbwf.2.1 tr t p m
        (by simp [extractBTrace, htr, CAMPStep.toBStep, CAMPAction.toBAction])
        (by simp [extractBTrace, hret, CAMPStep.toBStep, CAMPAction.toBAction])
      omega
    have hclear : ∀ p, NonFaulty ρ p → ∀ t,
        (∃ t₁ ≥ t, ∃ m, ρ t₁ = some ⟨p, .bcastInvoke m⟩) ∨
        ∃ t₁ ≥ t, ∀ u ≥ t₁, (st u p).waiting = false := by
      intro p hnf t
      by_cases hex : ∃ t₁ ≥ t, ∃ m, ρ t₁ = some ⟨p, .bcastInvoke m⟩
      · exact Or.inl hex
      · right
        have hno : ∀ u ≥ t, ∀ m, ρ u ≠ some ⟨p, .bcastInvoke m⟩ := fun u hu m h => hex ⟨u, hu, m, h⟩
        have hstayF : ∀ t₁ ≥ t, (st t₁ p).waiting = false → ∀ u ≥ t₁, (st u p).waiting = false := by
          intro t₁ ht₁ hw₁ u hu
          induction u with
          | zero => rw [show t₁ = 0 from by omega] at hw₁; exact hw₁
          | succ u ih =>
            by_cases hle : t₁ ≤ u
            · have hs := hevol u; have hwu := ih hle
              cases hρ : ρ u with
              | none => rw [hρ] at hs; rw [congrFun hs.1 p]; exact hwu
              | some s =>
                rw [hρ] at hs; rcases s with ⟨q, act⟩; dsimp only at hs
                by_cases hqp : q = p
                · subst hqp
                  cases act with
                  | ksaPropose _ _ => rw [hs.2.2.1]; simp [syncWrap, hwu]
                  | receive _ _ => rw [hs.2.1]; simp [syncWrap, hwu]
                  | localStep =>
                    have hl := hs.2.2; dsimp only [syncWrap] at hl
                    rw [hwu] at hl; simp only [Bool.false_eq_true, ↓reduceIte] at hl
                    cases ha : A.nextStep q (st u q).ast <;> simp [ha] at hl <;> rw [hl] <;> exact hwu
                  | send _ _ =>
                    obtain ⟨_, _, hns, hst1⟩ := hs.2
                    dsimp only [syncWrap] at hns; rw [hwu] at hns
                    simp only [Bool.false_eq_true, ↓reduceIte] at hns
                    cases ha : A.nextStep q (st u q).ast <;> simp [ha] at hns
                    obtain ⟨_, _, rfl⟩ := hns; simp [hst1]
                  | bcastInvoke m => exact absurd hρ (hno u (by omega) m)
                  | ksaDecide _ _ =>
                    obtain ⟨_, _, _, hns, hst1⟩ := hs.2
                    dsimp only [syncWrap] at hns; rw [hwu] at hns
                    simp only [Bool.false_eq_true, ↓reduceIte] at hns
                    cases ha : A.nextStep q (st u q).ast <;> simp [ha] at hns
                    obtain ⟨_, rfl⟩ := hns; simp [hst1]
                  | bcastReturn m => exact absurd hρ (hNoRetWhenReady u q m hwu)
                  | bcastDeliver sender m =>
                    rw [hs.2.1]; dsimp only [syncWrap]; simp [hwu]
                · rw [(hs.1 p (Ne.symm hqp)).1]; exact hwu
            · rw [show t₁ = u + 1 from by omega] at hw₁; exact hw₁
        cases hwt : (st t p).waiting with
        | false => exact ⟨t, Nat.le_refl t, hstayF t (Nat.le_refl t) hwt⟩
        | true =>
          obtain ⟨tc, htcGt, htcWf, _⟩ :=
            syncWrap_waiting_clears deliverFirst A hst0 hbseq0 hevol hspec hnf hwt
          exact ⟨tc, by omega, hstayF tc (by omega) htcWf⟩
    cases hdf : deliverFirst
    · subst hdf
      let ρA : CAMPTrace n := fun t => match ρ t with
        | some ⟨p, .localStep⟩ => if (st t p).waiting then none else some ⟨p, .localStep⟩
        | s? => s?
      have hnfA : ∀ p, NonFaulty ρA p ↔ NonFaulty ρ p := by
        intro p; constructor
        · intro h t; obtain ⟨t', ht', s, hs, hp⟩ := h t
          dsimp only [ρA] at hs
          cases hρ : ρ t' with
          | none => rw [hρ] at hs; cases hs
          | some s' =>
            rw [hρ] at hs; rcases s' with ⟨q, act⟩
            cases act with
            | localStep =>
              dsimp only at hs
              by_cases hw : (st t' q).waiting = true <;> simp [hw] at hs
              exact ⟨t', ht', _, hρ, hs ▸ hp⟩
            | _ => exact ⟨t', ht', _, hρ, by dsimp only at hs; exact Option.some.inj hs ▸ hp⟩
        · intro h t
          rcases hclear p h t with ⟨t₁, ht₁, m, hm⟩ | ⟨t₁, ht₁, hwf⟩
          · exact ⟨t₁, ht₁, ⟨p, .bcastInvoke m⟩, by simp [ρA, hm], rfl⟩
          · obtain ⟨t', ht', s, hs, hp⟩ := h t₁
            refine ⟨t', by omega, s, ?_, hp⟩
            dsimp only [ρA]; rw [hs]
            rcases s with ⟨q, act⟩; dsimp only at hp; subst hp
            cases act <;> simp [hwf t' ht']
      have hexB : extractBTrace ρA = extractBTrace ρ := by
        simp only [extractBTrace]; congr 1
        · funext t; dsimp only [ρA]
          cases hρ : ρ t with
          | none => rfl
          | some s =>
            rcases s with ⟨p, act⟩
            cases act <;> simp [CAMPStep.toBStep, CAMPAction.toBAction]
            all_goals try (split <;> rfl)
        · funext p; exact propext (hnfA p)
      let stA : Nat → Fin n → A.State := fun t p => (st t p).ast
      have hevolA : KSAImplStrictEvol A ρA stA bseq := by
        intro t; have hs := hevol t; dsimp only [ρA, stA]
        cases hρ : ρ t with
        | none => rw [hρ] at hs; exact ⟨funext fun p => congrArg SyncState.ast (congrFun hs.1 p), hs.2⟩
        | some s =>
          rw [hρ] at hs; rcases s with ⟨p, act⟩; dsimp only at hs
          cases act with
          | ksaPropose ksa val =>
            obtain ⟨rfl, hst1, hbq1⟩ := hs.2
            exact ⟨fun q hq => ⟨congrArg SyncState.ast (hs.1 q hq).1, (hs.1 q hq).2⟩,
              rfl, by rw [hst1]; rfl, hbq1⟩
          | receive sender msg =>
            obtain ⟨hst1, hbq1⟩ := hs.2
            exact ⟨fun q hq => ⟨congrArg SyncState.ast (hs.1 q hq).1, (hs.1 q hq).2⟩,
              by rw [hst1]; rfl, hbq1⟩
          | bcastReturn m =>
            obtain ⟨hst1, hbq1⟩ := hs.2
            exact ⟨fun q hq => ⟨congrArg SyncState.ast (hs.1 q hq).1, (hs.1 q hq).2⟩,
              by rw [hst1]; rfl, hbq1⟩
          | bcastDeliver sender m =>
            obtain ⟨hst1, hbq1⟩ := hs.2
            refine ⟨fun q hq => ⟨congrArg SyncState.ast (hs.1 q hq).1, (hs.1 q hq).2⟩, ?_, hbq1⟩
            rw [hst1]; dsimp only [syncWrap]; split <;> rfl
          | localStep =>
            obtain ⟨hbq1, hloc⟩ := hs.2
            by_cases hw : (st t p).waiting = true
            · simp only [hw, ↓reduceIte]; dsimp only [syncWrap] at hloc; simp [hw] at hloc
              exact ⟨funext fun q => by
                by_cases hqp : q = p
                · subst hqp; rw [hloc]
                · exact congrArg SyncState.ast (hs.1 q hqp).1,
                funext fun q => by
                  by_cases hqp : q = p
                  · subst hqp; rw [hbq1]
                  · exact (hs.1 q hqp).2⟩
            · have hwF : (st t p).waiting = false := Bool.eq_false_iff.2 hw
              simp only [hwF, Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun q hq => ⟨congrArg SyncState.ast (hs.1 q hq).1, (hs.1 q hq).2⟩, hbq1, ?_⟩
              dsimp only [syncWrap] at hloc; rw [hwF] at hloc
              simp only [Bool.false_eq_true, ↓reduceIte] at hloc
              cases ha : A.nextStep p (st t p).ast <;> simp [ha] at hloc ⊢ <;> rw [hloc]
          | send to msg =>
            obtain ⟨hbq1, nxt, hns, hst1⟩ := hs.2
            dsimp only [syncWrap] at hns
            by_cases hw : (st t p).waiting = true
            · simp [hw] at hns
            · have hwF : (st t p).waiting = false := Bool.eq_false_iff.2 hw
              rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
              cases ha : A.nextStep p (st t p).ast <;> simp [ha] at hns
              obtain ⟨rfl, rfl, rfl⟩ := hns
              exact ⟨fun q hq => ⟨congrArg SyncState.ast (hs.1 q hq).1, (hs.1 q hq).2⟩,
                hbq1, _, ha, by rw [hst1]⟩
          | bcastInvoke msg =>
            obtain ⟨hid, hbq1, nxt, hns, hst1⟩ := hs.2
            dsimp only [syncWrap] at hns
            by_cases hw : (st t p).waiting = true
            · simp [hw] at hns
            · have hwF : (st t p).waiting = false := Bool.eq_false_iff.2 hw
              rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
              cases ha : A.nextStep p (st t p).ast <;> simp [ha] at hns
              obtain ⟨rfl, rfl⟩ := hns
              exact ⟨fun q hq => ⟨congrArg SyncState.ast (hs.1 q hq).1, (hs.1 q hq).2⟩,
                hid, hbq1, _, ha, by rw [hst1]⟩
          | ksaDecide ksa val =>
            obtain ⟨rfl, hbq1, nxt, hns, hst1⟩ := hs.2
            dsimp only [syncWrap] at hns
            by_cases hw : (st t p).waiting = true
            · simp [hw] at hns
            · have hwF : (st t p).waiting = false := Bool.eq_false_iff.2 hw
              rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
              cases ha : A.nextStep p (st t p).ast <;> simp [ha] at hns
              obtain ⟨rfl, rfl⟩ := hns
              exact ⟨fun q hq => ⟨congrArg SyncState.ast (hs.1 q hq).1, (hs.1 q hq).2⟩,
                rfl, hbq1, _, ha, by rw [hst1]⟩
      have hfairA : KSAImplFair A ρA stA := by
        intro t p hnfP hni
        rcases hclear p ((hnfA p).1 hnfP) t with ⟨t₁, ht₁, m, hm⟩ | ⟨t₁, ht₁, hwf⟩
        · exact ⟨t₁, ht₁, ⟨p, .bcastInvoke m⟩, by simp [ρA, hm], rfl, trivial⟩
        · obtain ⟨t', ht', s, hs, hp, hact⟩ := hfair t₁ p ((hnfA p).1 hnfP) fun t₀ ht₀ => by
            have h0 := hni t₀ (by omega)
            dsimp only [syncWrap]; rw [hwf t₀ ht₀]
            cases ha : A.nextStep p (st t₀ p).ast <;> simp_all [stA]
          refine ⟨t', by omega, s, ?_, hp, ?_⟩
          · dsimp only [ρA]; rw [hs]; rcases s with ⟨q, act⟩; dsimp only at hp; subst hp
            cases act <;> simp [hwf t' ht']
          · rcases s with ⟨q, act⟩; dsimp only at hp; subst hp
            cases act <;> simp at hact ⊢
            dsimp only [syncWrap] at hact; rw [hwf t' ht'] at hact
            cases ha : A.nextStep q (st t' q).ast <;> simp_all [stA]
      have htrans := camp_embed_transfer (k := k) (f := id) (fun h => h) hnfA (fun a _ hnl =>
        ⟨fun t p => by
          dsimp only [ρA, id]; cases hρ : ρ t with
          | none => simp
          | some s =>
            rcases s with ⟨q, b⟩; cases b
            all_goals try exact Iff.rfl
            by_cases hw : (st t q).waiting = true <;> simp [hw]
            intro _ h; exact absurd h.symm hnl,
         fun u p hu => ⟨u, rfl⟩⟩) hsr huniq hone
      have hadmA : AdmissibleKSAImplStrictRun Spec A ρA :=
        ⟨htrans.1, hexB ▸ hspec, ⟨stA, bseq, by simp [stA, hst0, syncWrap], hbseq0,
          hevolA, hfairA, htrans.2.2.1⟩, htrans.2.1⟩
      exact htrans.2.2.2 (hA.2 ρA hadmA)
    · subst hdf
      let ρA : CAMPTrace n := syncRetimeCAMP ρ st
      have hev : ∀ t, (2 * t) % 2 = 0 ∧ (2 * t) / 2 = t := fun t => by omega
      have hod : ∀ t, (2 * t + 1) % 2 = 1 ∧ (2 * t + 1) / 2 = t := fun t => by omega
      have hnfA : ∀ p, NonFaulty ρA p ↔ NonFaulty ρ p := by
        intro p; constructor
        · intro h t; obtain ⟨u, hu, s, hs, hp⟩ := h (2 * t)
          refine ⟨u / 2, by omega, ?_⟩; dsimp only [ρA, syncRetimeCAMP] at hs
          by_cases heq : u % 2 = 0 <;> simp only [heq, ↓reduceIte] at hs
          · cases hρ : ρ (u / 2) with
            | none => rw [hρ] at hs; cases hs
            | some s' =>
              rcases s' with ⟨q, act⟩; rw [hρ] at hs
              cases act with
              | localStep =>
                by_cases hw : (st (u / 2) q).waiting = true
                · simp [hw] at hs
                · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hs
                  cases Option.some.inj hs; exact ⟨_, rfl, hp⟩
              | bcastReturn m =>
                by_cases hd : ∃ td, u / 2 < td ∧ ρ td = some ⟨q, .bcastDeliver q m⟩
                · simp [hd] at hs
                · simp only [hd, ↓reduceIte] at hs
                  cases Option.some.inj hs; exact ⟨_, rfl, hp⟩
              | _ => cases Option.some.inj hs; exact ⟨_, rfl, hp⟩
          · cases hρ : ρ (u / 2) with
            | none => rw [hρ] at hs; cases hs
            | some s' =>
              rcases s' with ⟨q, act⟩; rw [hρ] at hs
              cases act with
              | bcastDeliver pr m =>
                by_cases hcond : pr = q ∧ ∃ tr, tr < u / 2 ∧ ρ tr = some ⟨q, .bcastReturn m⟩
                · simp [hcond] at hs; cases hs; exact ⟨_, rfl, hp⟩
                · simp [hcond] at hs
              | _ => cases hs
        · intro h u
          rcases hclear p h u with ⟨t₁, ht₁, m, hm⟩ | ⟨t₁, ht₁, hwf⟩
          · exact ⟨2 * t₁, by omega, ⟨p, .bcastInvoke m⟩,
              by simp [ρA, syncRetimeCAMP, (hev t₁).1, (hev t₁).2, hm], rfl⟩
          · obtain ⟨t', ht', s, hs, hp⟩ := h t₁
            rcases s with ⟨q, act⟩; dsimp only at hp; subst hp
            cases act with
            | bcastReturn m =>
              by_cases hd : ∃ td, t' < td ∧ ρ td = some ⟨q, .bcastDeliver q m⟩
              · obtain ⟨td, htd, hdel⟩ := hd
                exact ⟨2 * td + 1, by omega, ⟨q, .bcastReturn m⟩,
                  by simp [ρA, syncRetimeCAMP, (hod td).1, (hod td).2, hdel]; exact ⟨t', htd, hs⟩, rfl⟩
              · exact ⟨2 * t', by omega, ⟨q, .bcastReturn m⟩,
                  by simp [ρA, syncRetimeCAMP, (hev t').1, (hev t').2, hs, hd], rfl⟩
            | localStep =>
              exact ⟨2 * t', by omega, ⟨q, .localStep⟩,
                by simp [ρA, syncRetimeCAMP, (hev t').1, (hev t').2, hs, hwf t' ht'], rfl⟩
            | ksaPropose _ _ | receive _ _ | send _ _ | bcastInvoke _ | ksaDecide _ _
            | bcastDeliver _ _ =>
              exact ⟨2 * t', by omega, ⟨q, _⟩,
                by simp [ρA, syncRetimeCAMP, (hev t').1, (hev t').2, hs]; rfl, rfl⟩
      have hexB : extractBTrace ρA = retimeSyncTrace (extractBTrace ρ) := by
        simp only [extractBTrace, retimeSyncTrace]; congr 1
        · funext u; dsimp only [ρA, syncRetimeCAMP]
          have hdelIff : ∀ td q m, ρ td = some ⟨q, .bcastDeliver q m⟩ ↔
              (ρ td).bind CAMPStep.toBStep = some ⟨q, .deliver q m⟩ := by
            intro td q m; constructor
            · intro h; simp [h, CAMPStep.toBStep, CAMPAction.toBAction]
            · intro h; simp only [Option.bind_eq_some_iff] at h
              obtain ⟨⟨q', a'⟩, hq', hs'⟩ := h
              cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
              obtain ⟨rfl, rfl, rfl⟩ := hs'; exact hq'
          have hretIff : ∀ tr q m, ρ tr = some ⟨q, .bcastReturn m⟩ ↔
              (ρ tr).bind CAMPStep.toBStep = some ⟨q, .ret m⟩ := by
            intro tr q m; constructor
            · intro h; simp [h, CAMPStep.toBStep, CAMPAction.toBAction]
            · intro h; simp only [Option.bind_eq_some_iff] at h
              obtain ⟨⟨q', a'⟩, hq', hs'⟩ := h
              cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
              obtain ⟨rfl, rfl⟩ := hs'; exact hq'
          by_cases heq : u % 2 = 0 <;> simp only [heq, ↓reduceIte]
          · cases hρ : ρ (u / 2) with
            | none => simp
            | some s =>
              rcases s with ⟨q, act⟩
              cases act <;> simp [CAMPStep.toBStep, CAMPAction.toBAction]
              rename_i m
              have heqv : (∃ td, u / 2 < td ∧ ρ td = some ⟨q, .bcastDeliver q m⟩) ↔
                  (∃ td, u / 2 < td ∧ (ρ td).bind CAMPStep.toBStep = some ⟨q, .deliver q m⟩) :=
                ⟨fun ⟨td, ht, hd⟩ => ⟨td, ht, (hdelIff td q m).1 hd⟩,
                 fun ⟨td, ht, hd⟩ => ⟨td, ht, (hdelIff td q m).2 hd⟩⟩
              by_cases h1 : ∃ td, u / 2 < td ∧ ρ td = some ⟨q, .bcastDeliver q m⟩
              · simp [h1, heqv.1 h1]
              · simp [h1, mt heqv.2 h1, CAMPStep.toBStep, CAMPAction.toBAction]
          · cases hρ : ρ (u / 2) with
            | none => simp
            | some s =>
              rcases s with ⟨q, act⟩
              cases act <;> simp [CAMPStep.toBStep, CAMPAction.toBAction]
              rename_i pr m
              have heqv : (pr = q ∧ ∃ tr, tr < u / 2 ∧ ρ tr = some ⟨q, .bcastReturn m⟩) ↔
                  (pr = q ∧ ∃ tr, tr < u / 2 ∧ (ρ tr).bind CAMPStep.toBStep = some ⟨q, .ret m⟩) :=
                ⟨fun ⟨h1, tr, h2, h3⟩ => ⟨h1, tr, h2, (hretIff tr q m).1 h3⟩,
                 fun ⟨h1, tr, h2, h3⟩ => ⟨h1, tr, h2, (hretIff tr q m).2 h3⟩⟩
              by_cases h1 : pr = q ∧ ∃ tr, tr < u / 2 ∧ ρ tr = some ⟨q, .bcastReturn m⟩
              · simp [h1, heqv.1 h1, CAMPStep.toBStep, CAMPAction.toBAction]
              · simp [h1, mt heqv.2 h1]
        · funext p; exact propext (hnfA p)
      have hlsd : LockstepSelfDelivered (extractBTrace ρ) :=
        syncWrap_lockstepSelfDelivered true A hst0 hbseq0 hevol hbcVal hbcNoDup hbwf
      have hspecA : Spec.Admissible (extractBTrace ρA) := hexB ▸ hsync rfl _ hspec hlsd
      let OrphanRet : Nat → Fin n → Prop := fun t p =>
        (st t p).waiting = true ∧ ∃ rm, (st t p).retMsg = some rm ∧
          ¬ ∃ td, t ≤ td ∧ ρ td = some ⟨p, .bcastDeliver p rm⟩
      have hsim : ∀ t p, (ksaTraceState A ρA (2 * t)).2 p = bseq t p ∧
          (¬ OrphanRet t p → (ksaTraceState A ρA (2 * t)).1 p = (st t p).ast) := by
        intro t
        induction t with
        | zero =>
          intro p; refine ⟨by rw [hbseq0]; rfl, fun _ => ?_⟩
          have h0 : st 0 p = SyncState.mk (A.init p) 0 false none false := by rw [hst0]; rfl
          rw [h0]; rfl
        | succ t ih =>
          have hs := hevol t
          have hρE : ∀ p, (ksaTraceState A ρA (2 * (t + 1))).1 p =
              (ksaTraceStep A ρA (ksaTraceStep A ρA (ksaTraceState A ρA (2 * t)) (2 * t))
                (2 * t + 1)).1 p ∧
              (ksaTraceState A ρA (2 * (t + 1))).2 p =
              (ksaTraceStep A ρA (ksaTraceStep A ρA (ksaTraceState A ρA (2 * t)) (2 * t))
                (2 * t + 1)).2 p := fun _ => ⟨rfl, rfl⟩
          intro p
          have h01 : ρA (2 * t) = _ := syncRetimeCAMP_even ρ st t
          have h02 : ρA (2 * t + 1) = _ := syncRetimeCAMP_odd ρ st t
          cases hρ : ρ t with
          | none =>
            rw [hρ] at hs h01 h02
            have hs1 := congrArg (fun fn => fn p) hs.1; have hs2 := congrArg (fun fn => fn p) hs.2
            refine ⟨?_, fun hno => ?_⟩
            · rw [(hρE p).2]; simp [ksaTraceStep, h01, h02, (ih p).1, hs2]
            · rw [(hρE p).1]; simp only [ksaTraceStep, h01, h02]
              rw [hs1]; apply (ih p).2
              rintro ⟨hw, rm, hrm, hnd⟩
              refine hno ⟨hs1 ▸ hw, rm, hs1 ▸ hrm, ?_⟩
              rintro ⟨td, htd, hdel⟩; exact hnd ⟨td, by omega, hdel⟩
          | some s =>
            rcases s with ⟨q, act⟩
            rw [hρ] at hs; dsimp only at hs
            by_cases hqp : q = p
            · subst hqp
              cases act with
              | ksaPropose ksa val =>
                obtain ⟨_, hst1, hbq1⟩ := hs.2
                have hst1' : st (t + 1) q = _ := hst1
                refine ⟨?_, fun hno => ?_⟩
                · rw [(hρE q).2]; simp [ksaTraceStep, h01, h02, hρ, (ih q).1, hbq1]
                · rw [(hρE q).1]; simp only [ksaTraceStep, h01, h02, hρ, setAt_self]
                  rw [hst1']; dsimp only [syncWrap]
                  congr 1; apply (ih q).2
                  rintro ⟨hw, rm, hrm, hnd⟩
                  refine hno ⟨?_, rm, ?_, ?_⟩
                  · rw [hst1']; exact hw
                  · rw [hst1']; exact hrm
                  · rintro ⟨td, htd, hdel⟩; exact hnd ⟨td, by omega, hdel⟩
              | receive sender msg =>
                obtain ⟨hst1, hbq1⟩ := hs.2
                refine ⟨?_, fun hno => ?_⟩
                · rw [(hρE q).2]; simp [ksaTraceStep, h01, h02, hρ, (ih q).1, hbq1]
                · rw [(hρE q).1]; simp only [ksaTraceStep, h01, h02, hρ, setAt_self]
                  rw [hst1]; dsimp only [syncWrap]
                  congr 1; apply (ih q).2
                  rintro ⟨hw, rm, hrm, hnd⟩
                  refine hno ⟨?_, rm, ?_, ?_⟩
                  · rw [hst1]; exact hw
                  · rw [hst1]; exact hrm
                  · rintro ⟨td, htd, hdel⟩; exact hnd ⟨td, by omega, hdel⟩
              | localStep =>
                obtain ⟨hbq1, hloc⟩ := hs.2
                dsimp only [syncWrap] at hloc
                by_cases hw : (st t q).waiting = true
                · simp [hw] at hloc
                  refine ⟨?_, fun hno => ?_⟩
                  · rw [(hρE q).2]; simp [ksaTraceStep, h01, h02, hρ, hw, (ih q).1, hbq1]
                  · rw [(hρE q).1]; simp only [ksaTraceStep, h01, h02, hρ, hw, ↓reduceIte]
                    rw [hloc]; apply (ih q).2
                    rintro ⟨_, rm, hrm, hnd⟩
                    refine hno ⟨hloc ▸ hw, rm, hloc ▸ hrm, ?_⟩
                    rintro ⟨td, htd, hdel⟩; exact hnd ⟨td, by omega, hdel⟩
                · have hwF : (st t q).waiting = false := Bool.eq_false_iff.2 hw
                  rw [hwF] at hloc; simp only [Bool.false_eq_true, ↓reduceIte] at hloc
                  have hnoO : ¬ OrphanRet t q := fun ⟨hwt, _⟩ => by rw [hwF] at hwt; cases hwt
                  have hast := (ih q).2 hnoO
                  refine ⟨?_, fun _ => ?_⟩
                  · rw [(hρE q).2]; simp only [ksaTraceStep, h01, h02, hρ, hwF, Bool.false_eq_true, ↓reduceIte]
                    cases A.nextStep q ((ksaTraceState A ρA (2 * t)).1 q) <;> simp [(ih q).1, hbq1]
                  · rw [(hρE q).1]; simp only [ksaTraceStep, h01, h02, hρ, hwF, Bool.false_eq_true, ↓reduceIte]
                    rw [hast]
                    cases ha : A.nextStep q (st t q).ast with
                    | internal nxt => simp [ha] at hloc ⊢; rw [hloc]
                    | idle | send _ _ _ | bcastInvoke _ _ | decide _ _ =>
                      simp [ha] at hloc ⊢; rw [hloc, ← hast]
              | send to msg =>
                obtain ⟨hbq1, nxt, hns, hst1⟩ := hs.2
                dsimp only [syncWrap] at hns
                have hwF : (st t q).waiting = false := by
                  cases hw : (st t q).waiting with | false => rfl | true => simp [hw] at hns
                rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
                have hast := (ih q).2 (fun ⟨hwt, _⟩ => by rw [hwF] at hwt; cases hwt)
                cases ha : A.nextStep q (st t q).ast with
                | send to' pay' nxt' =>
                  simp [ha] at hns; obtain ⟨rfl, rfl, rfl⟩ := hns
                  refine ⟨?_, fun _ => ?_⟩
                  · rw [(hρE q).2]; simp [ksaTraceStep, h01, h02, hρ, hast, ha, (ih q).1, hbq1]
                  · rw [(hρE q).1]; simp [ksaTraceStep, h01, h02, hρ, hast, ha, setAt_self, hst1]
                | idle | internal _ | bcastInvoke _ _ | decide _ _ => simp [ha] at hns
              | bcastInvoke msg =>
                obtain ⟨_, hbq1, nxt, hns, hst1⟩ := hs.2
                dsimp only [syncWrap] at hns
                have hwF : (st t q).waiting = false := by
                  cases hw : (st t q).waiting with | false => rfl | true => simp [hw] at hns
                rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
                have hast := (ih q).2 (fun ⟨hwt, _⟩ => by rw [hwF] at hwt; cases hwt)
                cases ha : A.nextStep q (st t q).ast with
                | bcastInvoke pay' nxt' =>
                  simp [ha] at hns; obtain ⟨rfl, rfl⟩ := hns
                  refine ⟨?_, fun _ => ?_⟩
                  · rw [(hρE q).2]; simp [ksaTraceStep, h01, h02, hρ, hast, ha, setAt_self, (ih q).1, hbq1]
                  · rw [(hρE q).1]; simp [ksaTraceStep, h01, h02, hρ, hast, ha, setAt_self, hst1]
                | idle | internal _ | send _ _ _ | decide _ _ => simp [ha] at hns
              | ksaDecide ksa val =>
                obtain ⟨_, hbq1, nxt, hns, hst1⟩ := hs.2
                dsimp only [syncWrap] at hns
                have hwF : (st t q).waiting = false := by
                  cases hw : (st t q).waiting with | false => rfl | true => simp [hw] at hns
                rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
                have hast := (ih q).2 (fun ⟨hwt, _⟩ => by rw [hwF] at hwt; cases hwt)
                cases ha : A.nextStep q (st t q).ast with
                | decide val' nxt' =>
                  simp [ha] at hns; obtain ⟨rfl, rfl⟩ := hns
                  refine ⟨?_, fun _ => ?_⟩
                  · rw [(hρE q).2]; simp [ksaTraceStep, h01, h02, hρ, hast, ha, (ih q).1, hbq1]
                  · rw [(hρE q).1]; simp [ksaTraceStep, h01, h02, hρ, hast, ha, setAt_self, hst1]
                | idle | internal _ | send _ _ _ | bcastInvoke _ _ => simp [ha] at hns
              | bcastReturn m =>
                obtain ⟨hst1, hbq1⟩ := hs.2
                have hwt : (st t q).waiting = true := by
                  cases hw : (st t q).waiting with
                  | true => rfl | false => exact absurd hρ (hNoRetWhenReady t q m hw)
                obtain ⟨_, t_inv, hlt_inv, m₀, hm0, _, _, hmax, hsdIff, hrn, hrs, hprev, hdisj⟩ :=
                  (hinv t q).2.2 hwt
                have hmEq : m = m₀ := by
                  obtain ⟨ti, hti, hi⟩ := hbwf.2.2.1 t q m
                    (by simp [extractBTrace, hρ, CAMPStep.toBStep, CAMPAction.toBAction])
                  have hle := hmax ti hti m (ofBInv hi)
                  have htiEq : ti = t_inv := by
                    cases Nat.eq_or_lt_of_le hle with
                    | inl he => exact he
                    | inr hlt =>
                      obtain ⟨tr, _, _, htr⟩ := (hprev ti hlt m (ofBInv hi)).1
                      have := hbwf.2.1 tr t q m
                        (by simp [extractBTrace, htr, CAMPStep.toBStep, CAMPAction.toBAction])
                        (by simp [extractBTrace, hρ, CAMPStep.toBStep, CAMPAction.toBAction])
                      omega
                  subst htiEq; have h := hm0.symm.trans (ofBInv hi)
                  injection h with hs'
                  exact (CAMPAction.bcastInvoke.inj (congrArg CAMPStep.act hs')).symm
                subst hmEq
                constructor
                · rw [(hρE q).2]; dsimp only [ksaTraceStep]; rw [h01, h02, hρ]
                  by_cases hd : ∃ td, t < td ∧ ρ td = some ⟨q, .bcastDeliver q m⟩ <;>
                    simp [hd, (ih q).1, hbq1]
                · intro hno; rw [(hρE q).1]; dsimp only [ksaTraceStep]; rw [h01, h02, hρ]
                  cases hsd : (st t q).selfDel with
                  | true =>
                    obtain ⟨td, htdLt, hdel⟩ := hsdIff.1 hsd
                    have hnoLater : ¬ ∃ td', t < td' ∧ ρ td' = some ⟨q, .bcastDeliver q m⟩ := by
                      rintro ⟨td', htd', hdel'⟩
                      have heq := hbcNoDup td td' q q q m
                        (by simp [extractBTrace, hdel, CAMPStep.toBStep, CAMPAction.toBAction])
                        (by simp [extractBTrace, hdel', CAMPStep.toBStep, CAMPAction.toBAction])
                      omega
                    have hrmN : (st t q).retMsg = none := by
                      rcases hdisj with hf | hn
                      · rw [hsd] at hf; cases hf
                      · exact hn
                    have hast := (ih q).2 (fun ⟨_, rm, hrm, _⟩ => by rw [hrmN] at hrm; cases hrm)
                    simp only [hnoLater, ↓reduceIte, setAt_self]
                    rw [hst1]; dsimp only [syncWrap]; simp [hsd, hast]
                  | false =>
                    have hd : ∃ td', t < td' ∧ ρ td' = some ⟨q, .bcastDeliver q m⟩ := by
                      apply Classical.byContradiction; intro hnl
                      apply hno
                      refine ⟨?_, m, ?_, ?_⟩
                      · rw [hst1]; dsimp only [syncWrap]; simp [hsd, hwt]
                      · rw [hst1]; dsimp only [syncWrap]; simp [hsd]
                      · rintro ⟨td', htd', hdel'⟩; exact hnl ⟨td', htd', hdel'⟩
                    obtain ⟨td', htd', hdel'⟩ := hd
                    have hnoT : ¬ OrphanRet t q := fun ⟨_, rm, hrm, hnd⟩ => by
                      obtain ⟨rfl, _⟩ := hrs rm hrm; exact hnd ⟨td', by omega, hdel'⟩
                    have hdEx : ∃ td', t < td' ∧ ρ td' = some ⟨q, .bcastDeliver q m⟩ :=
                      ⟨td', htd', hdel'⟩
                    simp only [hdEx, ↓reduceIte]
                    rw [hst1]; dsimp only [syncWrap]; simp [hsd, (ih q).2 hnoT]
              | bcastDeliver sender m =>
                obtain ⟨hst1, hbq1⟩ := hs.2
                have hbq : (ksaTraceState A ρA (2 * (t + 1))).2 q = bseq (t + 1) q := by
                  rw [(hρE q).2]; dsimp only [ksaTraceStep]; rw [h01, h02, hρ]; dsimp only
                  by_cases hc : sender = q ∧ ∃ tr, tr < t ∧ ρ tr = some ⟨q, .bcastReturn m⟩ <;>
                    simp [hc, (ih q).1, hbq1]
                refine ⟨hbq, fun hno => ?_⟩
                rw [(hρE q).1]; dsimp only [ksaTraceStep]; rw [h01, h02, hρ]; dsimp only
                by_cases hos : ((st t q).waiting && decide (sender = q) && decide (0 < (st t q).seq) &&
                    decide (m.id = encodeProcSeq n q ((st t q).seq - 1))) = true
                · have hos1 : (st t q).waiting = true := by
                    revert hos; cases (st t q).waiting <;> simp
                  have hsq1 : sender = q := of_decide_eq_true (by
                    revert hos; cases (st t q).waiting <;> cases decide (sender = q) <;> simp)
                  subst sender
                  obtain ⟨_, t_inv, hlt_inv, m₀, hm0, _, _, hmax, hsdIff, hrn, hrs, hprev, _⟩ :=
                    (hinv t q).2.2 hos1
                  have hmEq : m = m₀ := by
                    obtain ⟨ti, hti, hi⟩ := hbcVal t q q m
                      (by simp [extractBTrace, hρ, CAMPStep.toBStep, CAMPAction.toBAction])
                    have hle := hmax ti hti m (ofBInv hi)
                    have htiEq : ti = t_inv := by
                      cases Nat.eq_or_lt_of_le hle with
                      | inl he => exact he
                      | inr hlt =>
                        obtain ⟨td, _, _, htd⟩ := (hprev ti hlt m (ofBInv hi)).2
                        have := hbcNoDup td t q q q m
                          (by simp [extractBTrace, htd, CAMPStep.toBStep, CAMPAction.toBAction])
                          (by simp [extractBTrace, hρ, CAMPStep.toBStep, CAMPAction.toBAction])
                        omega
                    subst htiEq; have h := hm0.symm.trans (ofBInv hi)
                    injection h with hs'
                    exact (CAMPAction.bcastInvoke.inj (congrArg CAMPStep.act hs')).symm
                  subst hmEq
                  have hnoT : ¬ OrphanRet t q := fun ⟨_, rm, hrm, hnd⟩ => by
                    obtain ⟨rfl, _⟩ := hrs rm hrm; exact hnd ⟨t, Nat.le_refl t, hρ⟩
                  have hast := (ih q).2 hnoT
                  cases hretM : (st t q).retMsg with
                  | none =>
                    have hnoRet : ¬ ∃ tr, tr < t ∧ ρ tr = some ⟨q, .bcastReturn m⟩ :=
                      fun ⟨tr, htr, hret⟩ => absurd hret (hrn.1 hretM tr htr)
                    simp only [true_and, hnoRet, ↓reduceIte, setAt_self]
                    rw [hst1]; dsimp only [syncWrap]; rw [hos]; simp only [↓reduceIte, hretM, hast]
                  | some rm =>
                    obtain ⟨hrmEq, tr, htr, _, hret⟩ := hrs rm hretM
                    have hhasRet : ∃ tr, tr < t ∧ ρ tr = some ⟨q, .bcastReturn m⟩ := ⟨tr, htr, hret⟩
                    simp only [true_and, hhasRet, ↓reduceIte, setAt_self]
                    rw [hst1]; dsimp only [syncWrap]; rw [hos]
                    simp only [↓reduceIte, hretM, hrmEq, hast]
                · have hosF : ((st t q).waiting && decide (sender = q) && decide (0 < (st t q).seq) &&
                      decide (m.id = encodeProcSeq n q ((st t q).seq - 1))) = false :=
                    Bool.eq_false_iff.2 hos
                  have hnoRet : ¬ (sender = q ∧ ∃ tr, tr < t ∧ ρ tr = some ⟨q, .bcastReturn m⟩) := by
                    rintro ⟨hsq, tr, htr, hret⟩
                    rw [hsq] at hρ hosF
                    obtain ⟨ti, hti, hi⟩ := hbwf.2.2.1 tr q m
                      (by simp [extractBTrace, hret, CAMPStep.toBStep, CAMPAction.toBAction])
                    cases hw : (st t q).waiting with
                    | false =>
                      obtain ⟨td, _, _, htd⟩ := ((hinv t q).2.1 hw).2 ti (by omega) m (ofBInv hi)
                      have := hbcNoDup td t q q q m
                        (by simp [extractBTrace, htd, CAMPStep.toBStep, CAMPAction.toBAction])
                        (by simp [extractBTrace, hρ, CAMPStep.toBStep, CAMPAction.toBAction])
                      omega
                    | true =>
                      obtain ⟨hbpos, t_inv, _, m₀, hm0, _, hm0Id, hmax, _, _, _, hprev, _⟩ :=
                        (hinv t q).2.2 hw
                      have hle := hmax ti (by omega) m (ofBInv hi)
                      have htiEq : ti = t_inv := by
                        cases Nat.eq_or_lt_of_le hle with
                        | inl he => exact he
                        | inr hlt =>
                          obtain ⟨td, _, _, htd⟩ := (hprev ti hlt m (ofBInv hi)).2
                          have := hbcNoDup td t q q q m
                            (by simp [extractBTrace, htd, CAMPStep.toBStep, CAMPAction.toBAction])
                            (by simp [extractBTrace, hρ, CAMPStep.toBStep, CAMPAction.toBAction])
                          omega
                      subst htiEq; have h := hm0.symm.trans (ofBInv hi)
                      injection h with hs'
                      have hmEq : m = m₀ :=
                        (CAMPAction.bcastInvoke.inj (congrArg CAMPStep.act hs')).symm
                      have hseqEq := (hinv t q).1
                      rw [hmEq] at hosF
                      simp [hw, hm0Id, hseqEq, hbpos] at hosF
                  have hnoT : ¬ OrphanRet t q := fun ⟨hwt, rm, hrm, hnd⟩ => hno ⟨by
                    rw [hst1]; dsimp only [syncWrap]; rw [hosF]; exact hwt,
                    rm, by rw [hst1]; dsimp only [syncWrap]; rw [hosF]; exact hrm, by
                    rintro ⟨td, htd, hdel⟩; refine hnd ⟨td, by omega, hdel⟩⟩
                  simp only [hnoRet, ↓reduceIte, setAt_self]
                  rw [hst1]; dsimp only [syncWrap]; rw [hosF]
                  simp only [Bool.false_eq_true, ↓reduceIte, (ih q).2 hnoT]
            · have hq1 : ρA (2 * t) = none ∨ ∃ act', ρA (2 * t) = some ⟨q, act'⟩ := by
                rw [h01, hρ]
                cases act with
                | localStep => by_cases hw : (st t q).waiting = true <;> simp [hw]
                | bcastReturn m =>
                  by_cases hd : ∃ td, t < td ∧ ρ td = some ⟨q, .bcastDeliver q m⟩ <;> simp [hd]
                | _ => exact Or.inr ⟨_, rfl⟩
              have hq2 : ρA (2 * t + 1) = none ∨ ∃ act', ρA (2 * t + 1) = some ⟨q, act'⟩ := by
                rw [h02, hρ]
                cases act with
                | bcastDeliver pr m =>
                  by_cases hc : pr = q ∧ ∃ tr, tr < t ∧ ρ tr = some ⟨q, .bcastReturn m⟩ <;> simp [hc]
                | _ => exact Or.inl rfl
              have hstep1 : ∀ sb : (Fin n → A.State) × (Fin n → Nat),
                  ∀ u, (ρA u = none ∨ ∃ a', ρA u = some ⟨q, a'⟩) →
                  (ksaTraceStep A ρA sb u).1 p = sb.1 p ∧
                  (ksaTraceStep A ρA sb u).2 p = sb.2 p := by
                intro sb u hru; rcases hru with hn | ⟨a', ha'⟩
                · simp [ksaTraceStep, hn]
                · simp only [ksaTraceStep, ha']
                  cases a' with
                  | ksaPropose _ _ | receive _ _ | bcastReturn _ | bcastDeliver _ _ =>
                    exact ⟨setAt_ne _ _ (Ne.symm hqp), rfl⟩
                  | localStep =>
                    cases A.nextStep q (sb.1 q) with
                    | internal _ => exact ⟨setAt_ne _ _ (Ne.symm hqp), rfl⟩
                    | _ => exact ⟨rfl, rfl⟩
                  | send _ _ =>
                    cases A.nextStep q (sb.1 q) with
                    | send _ _ _ => exact ⟨setAt_ne _ _ (Ne.symm hqp), rfl⟩
                    | _ => exact ⟨rfl, rfl⟩
                  | bcastInvoke _ =>
                    cases A.nextStep q (sb.1 q) with
                    | bcastInvoke _ _ => exact ⟨setAt_ne _ _ (Ne.symm hqp), setAt_ne _ _ (Ne.symm hqp)⟩
                    | _ => exact ⟨rfl, rfl⟩
                  | ksaDecide _ _ =>
                    cases A.nextStep q (sb.1 q) with
                    | decide _ _ => exact ⟨setAt_ne _ _ (Ne.symm hqp), rfl⟩
                    | _ => exact ⟨rfl, rfl⟩
              have hs1 := (hs.1 p (Ne.symm hqp)).1; have hs2 := (hs.1 p (Ne.symm hqp)).2
              have h1 := hstep1 (ksaTraceState A ρA (2 * t)) (2 * t) hq1
              have h2 := hstep1 (ksaTraceStep A ρA (ksaTraceState A ρA (2 * t)) (2 * t)) (2 * t + 1) hq2
              refine ⟨?_, fun hno => ?_⟩
              · rw [(hρE p).2, h2.2, h1.2, (ih p).1, hs2]
              · rw [(hρE p).1, h2.1, h1.1, hs1]; apply (ih p).2
                rintro ⟨hw, rm, hrm, hnd⟩
                refine hno ⟨hs1 ▸ hw, rm, hs1 ▸ hrm, ?_⟩
                rintro ⟨td, htd, hdel⟩; exact hnd ⟨td, by omega, hdel⟩
      have hρA_nonRet : ∀ {u p} {a : CAMPAction n}, a ≠ .localStep → (∀ m, a ≠ .bcastReturn m) →
          ρA u = some ⟨p, a⟩ → u = 2 * (u / 2) ∧ ρ (u / 2) = some ⟨p, a⟩ := by
        intro u p a hnl hnr hu
        dsimp only [ρA, syncRetimeCAMP] at hu
        by_cases heq : u % 2 = 0 <;> simp only [heq, ↓reduceIte] at hu
        · refine ⟨by omega, ?_⟩
          cases hρ : ρ (u / 2) with
          | none => rw [hρ] at hu; cases hu
          | some s =>
            rcases s with ⟨q, b⟩; rw [hρ] at hu
            cases b with
            | localStep =>
              by_cases hw : (st (u / 2) q).waiting = true
              · simp [hw] at hu
              · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hu
                cases Option.some.inj hu; exact absurd rfl hnl
            | bcastReturn m =>
              by_cases hd : ∃ td, u / 2 < td ∧ ρ td = some ⟨q, .bcastDeliver q m⟩
              · simp [hd] at hu
              · simp only [hd, ↓reduceIte] at hu
                cases Option.some.inj hu; exact absurd rfl (hnr m)
            | _ => dsimp only at hu; cases Option.some.inj hu; rfl
        · cases hρ : ρ (u / 2) with
          | none => rw [hρ] at hu; cases hu
          | some s =>
            rcases s with ⟨q, b⟩; rw [hρ] at hu
            cases b with
            | bcastDeliver pr m =>
              by_cases hc : pr = q ∧ ∃ tr, tr < u / 2 ∧ ρ tr = some ⟨q, .bcastReturn m⟩
              · simp only [hc] at hu
                cases Option.some.inj hu; exact absurd rfl (hnr m)
              · simp [hc] at hu
            | _ => cases hu
      have hevolA : KSAImplStrictEvol A ρA (fun u => (ksaTraceState A ρA u).1)
          (fun u => (ksaTraceState A ρA u).2) := by
        apply ksaTraceState_strictEvol
        · intro u p ksa val hu
          obtain ⟨_, hρ⟩ := hρA_nonRet (by simp) (fun _ h => by cases h) hu
          have hs := hevol (u / 2); rw [hρ] at hs; exact hs.2.1
        · intro u p to msg hu
          obtain ⟨hu2, hρ⟩ := hρA_nonRet (by simp) (fun _ h => by cases h) hu
          have hs := hevol (u / 2); rw [hρ] at hs; obtain ⟨_, nxt, hns, _⟩ := hs.2
          dsimp only [syncWrap] at hns
          have hwF : (st (u / 2) p).waiting = false := by
            cases hw : (st (u / 2) p).waiting with | false => rfl | true => simp [hw] at hns
          rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
          cases ha : A.nextStep p (st (u / 2) p).ast <;> simp [ha] at hns
          obtain ⟨rfl, rfl, rfl⟩ := hns
          have hast := (hsim (u / 2) p).2 (fun ⟨hwt, _⟩ => by rw [hwF] at hwt; cases hwt)
          rw [hu2, hast]; exact ⟨_, ha⟩
        · intro u p msg hu
          obtain ⟨hu2, hρ⟩ := hρA_nonRet (by simp) (fun _ h => by cases h) hu
          have hs := hevol (u / 2); rw [hρ] at hs; obtain ⟨hid, _, nxt, hns, _⟩ := hs.2
          dsimp only [syncWrap] at hns
          have hwF : (st (u / 2) p).waiting = false := by
            cases hw : (st (u / 2) p).waiting with | false => rfl | true => simp [hw] at hns
          rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
          cases ha : A.nextStep p (st (u / 2) p).ast <;> simp [ha] at hns
          obtain ⟨rfl, rfl⟩ := hns
          have hast := (hsim (u / 2) p).2 (fun ⟨hwt, _⟩ => by rw [hwF] at hwt; cases hwt)
          rw [hu2, (hsim (u / 2) p).1, hast]; exact ⟨hid, _, ha⟩
        · intro u p ksa val hu
          obtain ⟨hu2, hρ⟩ := hρA_nonRet (by simp) (fun _ h => by cases h) hu
          have hs := hevol (u / 2); rw [hρ] at hs; obtain ⟨rfl, _, nxt, hns, _⟩ := hs.2
          dsimp only [syncWrap] at hns
          have hwF : (st (u / 2) p).waiting = false := by
            cases hw : (st (u / 2) p).waiting with | false => rfl | true => simp [hw] at hns
          rw [hwF] at hns; simp only [Bool.false_eq_true, ↓reduceIte] at hns
          cases ha : A.nextStep p (st (u / 2) p).ast <;> simp [ha] at hns
          obtain ⟨rfl, rfl⟩ := hns
          have hast := (hsim (u / 2) p).2 (fun ⟨hwt, _⟩ => by rw [hwF] at hwt; cases hwt)
          rw [hu2, hast]; exact ⟨rfl, _, ha⟩
      have hfairA : KSAImplFair A ρA (fun u => (ksaTraceState A ρA u).1) := by
        intro u p hnfP hni
        rcases hclear p ((hnfA p).1 hnfP) u with ⟨t₁, ht₁, m, hm⟩ | ⟨t₁, ht₁, hwf⟩
        · exact ⟨2 * t₁, by omega, ⟨p, .bcastInvoke m⟩,
            by simp [ρA, syncRetimeCAMP, (hev t₁).1, (hev t₁).2, hm], rfl, trivial⟩
        · obtain ⟨t', ht', s, hs, hp, hact⟩ := hfair t₁ p ((hnfA p).1 hnfP) fun t₀ ht₀ => by
            have h0 := hni (2 * t₀) (by omega)
            have hw0 := hwf t₀ ht₀
            have hast := (hsim t₀ p).2 (fun ⟨hwt, _⟩ => by rw [hw0] at hwt; cases hwt)
            dsimp only [syncWrap]; rw [hw0, ← hast]
            cases ha : A.nextStep p ((ksaTraceState A ρA (2 * t₀)).1 p) <;> simp_all
          refine ⟨2 * t', by omega, s, ?_, hp, ?_⟩
          · dsimp only [ρA, syncRetimeCAMP]; simp only [(hev t').1, (hev t').2, hs]
            rcases s with ⟨q, act⟩; dsimp only at hp; subst hp
            cases act with
            | localStep => simp [hwf t' ht']
            | bcastReturn m => exact absurd hs (hNoRetWhenReady t' q m (hwf t' ht'))
            | _ => rfl
          · rcases s with ⟨q, act⟩; dsimp only at hp; subst hp
            cases act <;> simp at hact ⊢
            dsimp only [syncWrap] at hact; rw [hwf t' ht'] at hact
            have hast := (hsim t' q).2 (fun ⟨hwt, _⟩ => by rw [hwf t' ht'] at hwt; cases hwt)
            rw [hast]
            cases ha : A.nextStep q (st t' q).ast <;> simp_all
      have htrans := camp_embed_transfer (k := k) (f := fun t => 2 * t)
        (fun h => by omega) hnfA (fun a ha hnl => by
        refine ⟨fun t p => ?_, fun u p hu => ?_⟩
        · dsimp only [ρA, syncRetimeCAMP]; simp only [(hev t).1, (hev t).2]
          cases hρ : ρ t with
          | none => simp
          | some s =>
            rcases s with ⟨q, b⟩
            cases b with
            | localStep =>
              by_cases hw : (st t q).waiting = true <;> simp [hw]
              intro _ h; exact absurd h.symm hnl
            | bcastReturn m =>
              by_cases hd : ∃ td, t < td ∧ ρ td = some ⟨q, .bcastDeliver q m⟩
              · simp [hd]; intro _ h; rw [← h] at ha; simp [CAMPAction.toBAction] at ha
              · simp [hd]
            | _ => exact Iff.rfl
        · refine ⟨u / 2, ?_⟩
          dsimp only [ρA, syncRetimeCAMP] at hu
          by_cases heq : u % 2 = 0
          · omega
          · simp only [heq, ↓reduceIte] at hu
            cases hρ : ρ (u / 2) with
            | none => rw [hρ] at hu; cases hu
            | some s =>
              rcases s with ⟨q, b⟩; rw [hρ] at hu
              cases b with
              | bcastDeliver pr m =>
                dsimp only at hu
                by_cases hc : pr = q ∧ ∃ tr, tr < u / 2 ∧ ρ tr = some ⟨q, .bcastReturn m⟩
                · simp only [hc] at hu
                  cases Option.some.inj hu; simp [CAMPAction.toBAction] at ha
                · simp [hc] at hu
              | _ => cases hu) hsr huniq hone
      have hadmA : AdmissibleKSAImplStrictRun Spec A ρA :=
        ⟨htrans.1, hspecA, ⟨_, _, rfl, rfl, hevolA, hfairA, htrans.2.2.1⟩, htrans.2.1⟩
      exact htrans.2.2.2 (hA.2 ρA hadmA)

end SyncWrap

/-! ## Section 2c: Point-to-Point Elimination (`elimP2P`) and Faulty-Sender Counterexample -/

section ElimP2PAndCounterexample

/-- Wrapper state for `elimP2P A`, tracking open broadcast invocations separating even-tagged
application broadcasts from odd-tagged encoded point-to-point messages. -/
structure ElimP2PState (State : Type) where
  -- Underlying state of `A`.
  ast : State
  -- True while a tagged application broadcast awaits `bcastReturn`.
  bcastOpen : Bool
  -- True while a broadcast-encoded P2P message awaits `bcastReturn`.
  p2pOpen : Bool

/-- Compiles `A : KSAImpl n` into a point-to-point-free implementation by tagging application
broadcasts (`2 * pay`) and broadcast-encoding P2P sends (`2 * pairNat to.val pay + 1`). -/
def elimP2P {n : Nat} (A : KSAImpl n) : KSAImpl n where
  State := ElimP2PState A.State
  init := fun p => { ast := A.init p, bcastOpen := false, p2pOpen := false }
  onPropose := fun p st v => { st with ast := A.onPropose p st.ast v }
  onReceive := fun p st sender msg => { st with ast := A.onReceive p st.ast sender msg }
  onBcastReturn := fun p st m =>
    if m.payload % 2 = 0 then
      { st with ast := A.onBcastReturn p st.ast ⟨m.id, m.payload / 2⟩, bcastOpen := false }
    else
      { st with p2pOpen := false }
  onBcastDeliver := fun p st sender m =>
    if m.payload % 2 = 0 then
      { st with ast := A.onBcastDeliver p st.ast sender ⟨m.id, m.payload / 2⟩ }
    else
      let dec := unpairNat (m.payload / 2)
      if dec.1 = p.val then
        { st with ast := A.onReceive p st.ast sender ⟨m.id, dec.2⟩ }
      else st
  nextStep := fun p st =>
    if st.bcastOpen || st.p2pOpen then .idle
    else match A.nextStep p st.ast with
      | .idle => .idle
      | .internal nxt => .internal { st with ast := nxt }
      | .send to pay nxt =>
        .bcastInvoke (2 * pairNat to.val pay + 1) { st with ast := nxt, p2pOpen := true }
      | .bcastInvoke pay nxt =>
        .bcastInvoke (2 * pay) { st with ast := nxt, bcastOpen := true }
      | .decide val nxt => .decide val { st with ast := nxt }

/-- `elimP2P A` never issues any point-to-point `.send` step. -/
theorem elimP2P_p2pFree {n : Nat} (A : KSAImpl n) : (elimP2P A).P2PFree := by
  intro p st to pay nxt h
  dsimp only [elimP2P] at h
  by_cases hb : (st.bcastOpen || st.p2pOpen) = true
  · simp [hb] at h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    cases ha : A.nextStep p st.ast <;> simp [ha] at h

/-- Local state for the `n = 2`, `k = 2` counterexample algorithm `p2pTestImpl`. -/
structure P2PTestState where
  -- Proposed value at this process, if any.
  prop : Option Nat
  -- Phase counter for process `0` (`0`: before P2P send, `1`: before broadcast, `2`: ready).
  step0 : Nat
  -- Whether process `1` has broadcast-delivered tag `222` from process `0`.
  gotA : Bool
  -- Whether process `1` has received point-to-point tag `111` from process `0`.
  gotB : Bool
  -- Whether this process has decided.
  decided : Bool

/-- Concrete `2`-process algorithm solving `2`-set agreement over `sendToAllSpec 2 BMsg`, yet
broken by naive `elimP2P` replacement when process `0` crashes between its encoded P2P broadcast
and its subsequent tagged broadcast. -/
def p2pTestImpl : KSAImpl 2 where
  State := P2PTestState
  init := fun _ => { prop := none, step0 := 0, gotA := false, gotB := false, decided := false }
  onPropose := fun _ st v => match st.prop with | none => { st with prop := some v } | some _ => st
  onReceive := fun p st _ msg => if p.val = 1 ∧ msg.payload = 111 then { st with gotB := true } else st
  onBcastReturn := fun _ st _ => st
  onBcastDeliver := fun p st sender msg =>
    if p.val = 1 ∧ sender.val = 0 ∧ msg.payload = 222 then { st with gotA := true } else st
  nextStep := fun p st =>
    if st.decided then .idle
    else match st.prop with
      | none => .idle
      | some v =>
        if p.val = 0 then
          if st.step0 = 0 then .send ⟨1, by decide⟩ 111 { st with step0 := 1 }
          else if st.step0 = 1 then .bcastInvoke 222 { st with step0 := 2 }
          else .decide v { st with decided := true }
        else
          if !st.gotA || st.gotB then .decide v { st with decided := true }
          else .idle

private theorem p2pTest_next_ne_internal (p : Fin 2) (st nxt : P2PTestState) :
    p2pTestImpl.nextStep p st ≠ .internal nxt := by
  dsimp only [p2pTestImpl]
  cases st.decided with
  | true => simp
  | false =>
    cases st.prop with
    | none => simp
    | some _ =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hp0 : p.val = 0
      · simp only [hp0, ↓reduceIte]
        by_cases hs0 : st.step0 = 0
        · simp only [hs0, ↓reduceIte]; simp
        · simp only [hs0, ↓reduceIte]; by_cases hs1 : st.step0 = 1 <;> simp [hs1]
      · simp only [hp0, ↓reduceIte]
        by_cases hgb : (!st.gotA || st.gotB) = true <;> (simp only [hgb, ↓reduceIte]; simp)

private theorem p2pTest_next_send {p to : Fin 2} {st nxt : P2PTestState} {pay : Nat}
    (h : p2pTestImpl.nextStep p st = .send to pay nxt) :
    p.val = 0 ∧ to = 1 ∧ pay = 111 ∧ st.decided = false ∧ st.step0 = 0 ∧
      nxt = { st with step0 := 1 } ∧ ∃ v, st.prop = some v := by
  dsimp only [p2pTestImpl] at h
  cases hdec : st.decided with
  | true => simp [hdec] at h
  | false =>
    cases hpr : st.prop with
    | none => simp [hdec, hpr] at h
    | some v =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hpr] at h
      by_cases hp0 : p.val = 0
      · simp only [hp0, ↓reduceIte] at h
        by_cases hs0 : st.step0 = 0
        · simp only [hs0, ↓reduceIte] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hp0, rfl, rfl, rfl, hs0, rfl, v, rfl⟩
        · simp only [hs0, ↓reduceIte] at h; by_cases hs1 : st.step0 = 1 <;> simp [hs1] at h
      · simp only [hp0, ↓reduceIte] at h
        by_cases hgb : (!st.gotA || st.gotB) = true <;> (simp only [hgb, ↓reduceIte] at h; cases h)

private theorem p2pTest_next_bcastInvoke {p : Fin 2} {st nxt : P2PTestState} {pay : Nat}
    (h : p2pTestImpl.nextStep p st = .bcastInvoke pay nxt) :
    p.val = 0 ∧ pay = 222 ∧ st.decided = false ∧ st.step0 = 1 ∧
      nxt = { st with step0 := 2 } ∧ ∃ v, st.prop = some v := by
  dsimp only [p2pTestImpl] at h
  cases hdec : st.decided with
  | true => simp [hdec] at h
  | false =>
    cases hpr : st.prop with
    | none => simp [hdec, hpr] at h
    | some v =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hpr] at h
      by_cases hp0 : p.val = 0
      · simp only [hp0, ↓reduceIte] at h
        by_cases hs0 : st.step0 = 0
        · simp only [hs0, ↓reduceIte] at h; cases h
        · simp only [hs0, ↓reduceIte] at h
          by_cases hs1 : st.step0 = 1
          · simp only [hs1, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hp0, rfl, rfl, hs1, rfl, v, rfl⟩
          · simp only [hs1, ↓reduceIte] at h; cases h
      · simp only [hp0, ↓reduceIte] at h
        by_cases hgb : (!st.gotA || st.gotB) = true <;> (simp only [hgb, ↓reduceIte] at h; cases h)

private theorem p2pTest_next_decide {p : Fin 2} {st nxt : P2PTestState} {val : Nat}
    (h : p2pTestImpl.nextStep p st = .decide val nxt) :
    st.decided = false ∧ st.prop = some val ∧ nxt = { st with decided := true } ∧
      (p.val = 0 → st.step0 ≠ 0 ∧ st.step0 ≠ 1) ∧ (p.val ≠ 0 → (!st.gotA || st.gotB) = true) := by
  dsimp only [p2pTestImpl] at h
  cases hdec : st.decided with
  | true => simp [hdec] at h
  | false =>
    cases hpr : st.prop with
    | none => simp [hdec, hpr] at h
    | some v =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hpr] at h
      by_cases hp0 : p.val = 0
      · simp only [hp0, ↓reduceIte] at h
        by_cases hs0 : st.step0 = 0
        · simp only [hs0, ↓reduceIte] at h; cases h
        · simp only [hs0, ↓reduceIte] at h
          by_cases hs1 : st.step0 = 1
          · simp only [hs1, ↓reduceIte] at h; cases h
          · simp only [hs1, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨rfl, rfl, rfl, fun _ => ⟨hs0, hs1⟩, fun hn => absurd hp0 hn⟩
      · simp only [hp0, ↓reduceIte] at h
        by_cases hgb : (!st.gotA || st.gotB) = true
        · simp only [hgb, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl, rfl, fun h0 => absurd h0 hp0, fun _ => hgb⟩
        · simp only [hgb] at h; cases h

private theorem p2pTestImpl_env_inv {s : KSAEnvState 2 P2PTestState}
    (hr : KSAEnvReachable p2pTestImpl s) (p : Fin 2) :
    s.proposed p = (s.st p).prop.isSome ∧ s.decided p = (s.st p).decided ∧
      (p.val = 0 → (s.openInv p).isSome → (s.st p).step0 = 2) :=
  match hr with
  | .init => ⟨rfl, rfl, fun _ h => by cases h⟩
  | @KSAEnvReachable.envPropose _ _ s' q val hr' hfresh => by
    have ih := p2pTestImpl_env_inv hr'
    by_cases hqp : q = p
    · subst hqp; obtain ⟨hp, hd, ho⟩ := ih q
      have hnone : (s'.st q).prop = none := by cases h : (s'.st q).prop <;> simp_all
      simp only [setAt_self, p2pTestImpl, hnone]; exact ⟨rfl, hd, ho⟩
    · obtain ⟨hp, hd, ho⟩ := ih p; simp only [setAt_ne _ _ (Ne.symm hqp)]; exact ⟨hp, hd, ho⟩
  | @KSAEnvReachable.envReceive _ _ s' ps pr msg hr' _ _ => by
    have ih := p2pTestImpl_env_inv hr'
    by_cases hqp : pr = p
    · subst hqp; obtain ⟨hp, hd, ho⟩ := ih pr; simp only [setAt_self, p2pTestImpl]
      by_cases hc : pr.val = 1 ∧ msg.payload = 111
      · simp only [hc]; exact ⟨hp, hd, fun h0 _ => by have := hc.1; omega⟩
      · simp only [hc]; exact ⟨hp, hd, ho⟩
    · obtain ⟨hp, hd, ho⟩ := ih p; simp only [setAt_ne _ _ (Ne.symm hqp)]; exact ⟨hp, hd, ho⟩
  | @KSAEnvReachable.envBcastReturn _ _ s' q m hr' _ => by
    have ih := p2pTestImpl_env_inv hr'
    by_cases hqp : q = p
    · subst hqp; obtain ⟨hp, hd, _⟩ := ih q
      simp only [setAt_self, p2pTestImpl]; exact ⟨hp, hd, fun _ h => by cases h⟩
    · obtain ⟨hp, hd, ho⟩ := ih p; simp only [setAt_ne _ _ (Ne.symm hqp)]; exact ⟨hp, hd, ho⟩
  | @KSAEnvReachable.envBcastDeliver _ _ s' ps pr m hr' _ _ => by
    have ih := p2pTestImpl_env_inv hr'
    by_cases hqp : pr = p
    · subst hqp; obtain ⟨hp, hd, ho⟩ := ih pr; simp only [setAt_self, p2pTestImpl]
      by_cases hc : pr.val = 1 ∧ ps.val = 0 ∧ m.payload = 222
      · simp only [hc]; exact ⟨hp, hd, fun h0 _ => by have := hc.1; omega⟩
      · simp only [hc]; exact ⟨hp, hd, ho⟩
    · obtain ⟨hp, hd, ho⟩ := ih p; simp only [setAt_ne _ _ (Ne.symm hqp)]; exact ⟨hp, hd, ho⟩
  | @KSAEnvReachable.algInternal _ _ s' q nxt _ hstep => absurd hstep (p2pTest_next_ne_internal q _ _)
  | @KSAEnvReachable.algSend _ _ s' q to pay id nxt hr' hstep _ => by
    have ih := p2pTestImpl_env_inv hr'
    obtain ⟨hq0, _, _, _, hs0, rfl, _⟩ := p2pTest_next_send hstep
    by_cases hqp : q = p
    · subst hqp; obtain ⟨hp, hd, ho⟩ := ih q; simp only [setAt]
      exact ⟨hp, hd, fun _ hinv => by have h2 := ho hq0 hinv; omega⟩
    · obtain ⟨hp, hd, ho⟩ := ih p; simp only [setAt, eq_false (Ne.symm hqp)]
      exact ⟨hp, hd, ho⟩
  | @KSAEnvReachable.algBcastInvoke _ _ s' q pay nxt hr' hstep _ => by
    have ih := p2pTestImpl_env_inv hr'
    obtain ⟨_, _, _, _, rfl, _⟩ := p2pTest_next_bcastInvoke hstep
    by_cases hqp : q = p
    · subst hqp; obtain ⟨hp, hd, _⟩ := ih q; simp only [setAt, ite_true]
      exact ⟨hp, hd, fun _ _ => rfl⟩
    · obtain ⟨hp, hd, ho⟩ := ih p; simp only [setAt, eq_false (Ne.symm hqp), ite_false]
      exact ⟨hp, hd, ho⟩
  | @KSAEnvReachable.algDecide _ _ s' q val nxt hr' hstep _ _ => by
    have ih := p2pTestImpl_env_inv hr'
    obtain ⟨_, _, rfl, _, _⟩ := p2pTest_next_decide hstep
    by_cases hqp : q = p
    · subst hqp; obtain ⟨hp, _, ho⟩ := ih q; simp only [setAt, ite_true]
      exact ⟨hp, rfl, ho⟩
    · obtain ⟨hp, hd, ho⟩ := ih p; simp only [setAt, eq_false (Ne.symm hqp), ite_false]
      exact ⟨hp, hd, ho⟩

/-- `p2pTestImpl` strictly solves `2`-set agreement over `sendToAllSpec 2 BMsg`. -/
theorem p2pTestImpl_solves :
    SolvesKSAStrict (k := 2) (sendToAllSpec 2 BMsg) p2pTestImpl := by
  constructor
  · intro s hr p
    have hinv := p2pTestImpl_env_inv hr p
    refine ⟨fun pay nxt hstep => ?_, fun val nxt hstep => ?_⟩
    · obtain ⟨hp0, _⟩ := p2pTest_next_bcastInvoke hstep
      cases ho : s.openInv p with
      | none => rfl
      | some m => have h2 := hinv.2.2 hp0 (by simp [ho]); omega
    · obtain ⟨hdec, hpr, _⟩ := p2pTest_next_decide hstep
      exact ⟨by simp [hinv.1, hpr], by simp [hinv.2.1, hdec]⟩
  · intro ρ ⟨hsr, hspec, ⟨st, bseq, hst0, _, hevol, hfair, hone⟩, _⟩
    have hbcVal := (sendToAllSpec 2 BMsg).bc_validity _ hspec
    have htrInv : ∀ t,
        (∀ p v, (st t p).prop = some v → ∃ tp < t, ρ tp = some ⟨p, .ksaPropose 0 v⟩) ∧
        (∀ p, ∀ tp < t, ∀ v, ρ tp = some ⟨p, .ksaPropose 0 v⟩ → (st t p).prop = some v) ∧
        (∀ p, (st t p).decided = true ↔ ∃ td < t, ∃ w, ρ td = some ⟨p, .ksaDecide 0 w⟩) ∧
        ((st t 0).step0 = 0 → ∀ ti < t, ∀ m, ρ ti ≠ some ⟨0, .bcastInvoke m⟩) ∧
        ((st t 0).step0 ≠ 0 → ∃ ts < t, ∃ m, ρ ts = some ⟨0, .send 1 m⟩ ∧ m.payload = 111) ∧
        ((st t 1).gotA = true → ∃ ti < t, ∃ m, ρ ti = some ⟨0, .bcastInvoke m⟩) ∧
        ((st t 1).gotB = true ↔ ∃ tr < t, ∃ m, ρ tr = some ⟨1, .receive 0 m⟩ ∧ m.payload = 111) := by
      intro t; induction t with
      | zero =>
        have h0 : ∀ p, st 0 p = { prop := none, step0 := 0, gotA := false, gotB := false, decided := false } :=
          fun p => by rw [hst0]; rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p v h; rw [h0] at h; cases h
        · intro _ _ hlt _ _; omega
        · intro p; exact ⟨(fun h => by rw [h0] at h; cases h), fun ⟨_, hlt, _⟩ => by omega⟩
        · intro _ _ hlt _ _; omega
        · intro h; rw [h0] at h; exact absurd rfl h
        · intro h; rw [h0] at h; cases h
        · exact ⟨(fun h => by rw [h0] at h; cases h), fun ⟨_, hlt, _⟩ => by omega⟩
      | succ t ih =>
        obtain ⟨ihProp, ihAfter, ihDec, ihS0, ihS1, ihA, ihB⟩ := ih
        have hs := hevol t
        cases hρ : ρ t with
        | none =>
          rw [hρ] at hs
          have hEq := fun p => congrFun hs.1 p
          refine ⟨fun p v hv => ?_, fun p tp htp v hp => ?_, fun p => ?_, ?_, ?_, ?_, ?_⟩
          · rw [hEq p] at hv; obtain ⟨tp, htp, hpr⟩ := ihProp p v hv; exact ⟨tp, by omega, hpr⟩
          · rw [hEq p]; refine ihAfter p tp ?_ v hp
            cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 htp) with
            | inl he => rw [he, hρ] at hp; cases hp
            | inr hlt => exact hlt
          · rw [hEq p, ihDec p]; constructor
            · rintro ⟨td, htd, w, hw⟩; exact ⟨td, by omega, w, hw⟩
            · rintro ⟨td, htd, w, hw⟩
              cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 htd) with
              | inl he => rw [he, hρ] at hw; cases hw
              | inr hlt => exact ⟨td, hlt, w, hw⟩
          · rw [hEq 0]; intro hs0 ti hti m hi
            cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hti) with
            | inl he => rw [he, hρ] at hi; cases hi
            | inr hlt => exact ihS0 hs0 ti hlt m hi
          · rw [hEq 0]; intro hs1; obtain ⟨ts, hts, m, hm, hp⟩ := ihS1 hs1
            exact ⟨ts, by omega, m, hm, hp⟩
          · rw [hEq 1]; intro ha; obtain ⟨ti, hti, m, hm⟩ := ihA ha; exact ⟨ti, by omega, m, hm⟩
          · rw [hEq 1, ihB]; constructor
            · rintro ⟨tr, htr, m, hm, hp⟩; exact ⟨tr, by omega, m, hm, hp⟩
            · rintro ⟨tr, htr, m, hm, hp⟩
              cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 htr) with
              | inl he => rw [he, hρ] at hm; cases hm
              | inr hlt => exact ⟨tr, hlt, m, hm, hp⟩
        | some s =>
          rw [hρ] at hs; rcases s with ⟨q, act⟩; dsimp only at hs
          have hOther : ∀ p, q ≠ p → st (t + 1) p = st t p := fun p hqp => (hs.1 p (Ne.symm hqp)).1
          have hstepFields :
              ((∃ v, (st t q).prop = some v) → (st (t + 1) q).prop = (st t q).prop) ∧
              (∀ v, (st (t + 1) q).prop = some v → (st t q).prop = some v ∨ act = .ksaPropose 0 v) ∧
              ((st t q).decided = true → (st (t + 1) q).decided = true) ∧
              ((st (t + 1) q).decided = true → (st t q).decided = true ∨ ∃ val, act = .ksaDecide 0 val) ∧
              ((st (t + 1) q).step0 = 0 → (st t q).step0 = 0 ∧ ∀ m, act ≠ .bcastInvoke m) ∧
              ((st (t + 1) q).step0 ≠ 0 → (st t q).step0 ≠ 0 ∨ ∃ m, act = .send 1 m ∧ m.payload = 111) ∧
              ((st (t + 1) q).gotA = true →
                (st t q).gotA = true ∨ (q.val = 1 ∧ ∃ m, act = .bcastDeliver 0 m ∧ m.payload = 222)) ∧
              ((st (t + 1) q).gotB = true ↔
                (st t q).gotB = true ∨ (q.val = 1 ∧ ∃ ps m, act = .receive ps m ∧ m.payload = 111)) := by
            have hSame : st (t + 1) q = st t q → (∀ m, act ≠ .bcastInvoke m) →
                (q.val = 1 → ∀ ps m, act = .receive ps m → m.payload ≠ 111) →
                ((∃ v, (st t q).prop = some v) → (st (t + 1) q).prop = (st t q).prop) ∧
                (∀ v, (st (t + 1) q).prop = some v → (st t q).prop = some v ∨ act = .ksaPropose 0 v) ∧
                ((st t q).decided = true → (st (t + 1) q).decided = true) ∧
                ((st (t + 1) q).decided = true → (st t q).decided = true ∨ ∃ val, act = .ksaDecide 0 val) ∧
                ((st (t + 1) q).step0 = 0 → (st t q).step0 = 0 ∧ ∀ m, act ≠ .bcastInvoke m) ∧
                ((st (t + 1) q).step0 ≠ 0 → (st t q).step0 ≠ 0 ∨ ∃ m, act = .send 1 m ∧ m.payload = 111) ∧
                ((st (t + 1) q).gotA = true →
                  (st t q).gotA = true ∨ (q.val = 1 ∧ ∃ m, act = .bcastDeliver 0 m ∧ m.payload = 222)) ∧
                ((st (t + 1) q).gotB = true ↔
                  (st t q).gotB = true ∨ (q.val = 1 ∧ ∃ ps m, act = .receive ps m ∧ m.payload = 111)) := by
              intro hEq hnb hnr; rw [hEq]
              refine ⟨fun _ => rfl, fun _ h => Or.inl h, id, Or.inl, fun h => ⟨h, hnb⟩, Or.inl, Or.inl,
                ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨hq1, ps, m, ha, hp⟩ => absurd hp (hnr hq1 ps m ha)⟩⟩
            have hOnRec : ∀ (st0 : P2PTestState) q sender msg,
                (q.val = 1 ∧ msg.payload = 111 →
                  p2pTestImpl.onReceive q st0 sender msg = { st0 with gotB := true }) ∧
                (¬(q.val = 1 ∧ msg.payload = 111) →
                  p2pTestImpl.onReceive q st0 sender msg = st0) := by
              intro st0 q sender msg; dsimp only [p2pTestImpl]
              constructor <;> intro h <;> split
              · rfl
              · exact absurd h ‹_›
              · exact absurd ‹_› h
              · rfl
            have hOnDel : ∀ (st0 : P2PTestState) q sender msg,
                (q.val = 1 ∧ sender.val = 0 ∧ msg.payload = 222 →
                  p2pTestImpl.onBcastDeliver q st0 sender msg = { st0 with gotA := true }) ∧
                (¬(q.val = 1 ∧ sender.val = 0 ∧ msg.payload = 222) →
                  p2pTestImpl.onBcastDeliver q st0 sender msg = st0) := by
              intro st0 q sender msg; dsimp only [p2pTestImpl]
              constructor <;> intro h <;> split
              · rfl
              · exact absurd h ‹_›
              · exact absurd ‹_› h
              · rfl
            cases act with
            | ksaPropose ksa val =>
              obtain ⟨rfl, hst1, _⟩ := hs.2
              cases hpr : (st t q).prop with
              | none =>
                have hEq : st (t + 1) q = { st t q with prop := some val } := by rw [hst1]; simp [p2pTestImpl, hpr]
                rw [hEq]
                refine ⟨(fun hex => by obtain ⟨_, h⟩ := hex; cases h),
                  (fun v hv => Or.inr (by cases hv; rfl)),
                  id, Or.inl, fun h => ⟨h, fun _ c => by cases c⟩, Or.inl, Or.inl,
                  ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨_, _, _, c, _⟩ => by cases c⟩⟩
              | some v0 =>
                have h := hSame (by rw [hst1]; simp [p2pTestImpl, hpr]; rfl)
                  (fun _ c => by cases c) (fun _ _ _ c => by cases c)
                rw [hpr] at h; exact h
            | receive sender msg =>
              by_cases hc : q.val = 1 ∧ msg.payload = 111
              · have hEq := hs.2.1.trans ((hOnRec (st t q) q sender msg).1 hc)
                rw [hEq]
                refine ⟨fun _ => rfl, fun _ h => Or.inl h, id, Or.inl, fun h => ⟨h, fun _ c => by cases c⟩,
                  Or.inl, Or.inl, ⟨fun _ => Or.inr ⟨hc.1, sender, msg, rfl, hc.2⟩, fun _ => rfl⟩⟩
              · exact hSame (hs.2.1.trans ((hOnRec (st t q) q sender msg).2 hc))
                  (fun _ c => by cases c) (fun hq1 _ _ ha => by cases ha; exact fun hp => hc ⟨hq1, hp⟩)
            | bcastReturn _ =>
              exact hSame hs.2.1 (fun _ c => by cases c) (fun _ _ _ c => by cases c)
            | bcastDeliver sender msg =>
              by_cases hc : q.val = 1 ∧ sender.val = 0 ∧ msg.payload = 222
              · have hs0 : sender = 0 := Fin.ext hc.2.1; subst hs0
                have hEq := hs.2.1.trans ((hOnDel (st t q) q 0 msg).1 hc)
                rw [hEq]
                refine ⟨fun _ => rfl, fun _ h => Or.inl h, id, Or.inl, fun h => ⟨h, fun _ c => by cases c⟩,
                  Or.inl, fun _ => Or.inr ⟨hc.1, msg, rfl, hc.2.2⟩,
                  ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨_, _, _, c, _⟩ => by cases c⟩⟩
              · exact hSame (hs.2.1.trans ((hOnDel (st t q) q sender msg).2 hc))
                  (fun _ c => by cases c) (fun _ _ _ c => by cases c)
            | localStep =>
              have hloc := hs.2.2
              cases hnxt : p2pTestImpl.nextStep q (st t q) with
              | internal _ => exact absurd hnxt (p2pTest_next_ne_internal q _ _)
              | idle | send _ _ _ | bcastInvoke _ _ | decide _ _ =>
                rw [hnxt] at hloc; dsimp only at hloc
                exact hSame hloc (fun _ c => by cases c) (fun _ _ _ c => by cases c)
            | send to msg =>
              obtain ⟨_, nxt, hns, hst1⟩ := hs.2
              obtain ⟨_, rfl, hpay, _, _, rfl, _⟩ := p2pTest_next_send hns
              rw [hst1]
              refine ⟨fun _ => rfl, fun _ h => Or.inl h, id, Or.inl, fun h => by simp at h,
                fun _ => Or.inr ⟨msg, rfl, hpay⟩, Or.inl,
                ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨_, _, _, c, _⟩ => by cases c⟩⟩
            | bcastInvoke msg =>
              obtain ⟨_, _, nxt, hns, hst1⟩ := hs.2
              obtain ⟨_, _, _, hs1, rfl, _⟩ := p2pTest_next_bcastInvoke hns
              rw [hst1]
              refine ⟨fun _ => rfl, fun _ h => Or.inl h, id, Or.inl, fun h => by simp at h,
                fun _ => Or.inl (by omega), Or.inl,
                ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨_, _, _, c, _⟩ => by cases c⟩⟩
            | ksaDecide ksa val =>
              obtain ⟨rfl, _, nxt, hns, hst1⟩ := hs.2
              obtain ⟨_, _, rfl, _, _⟩ := p2pTest_next_decide hns
              rw [hst1]
              refine ⟨fun _ => rfl, fun _ h => Or.inl h, fun _ => rfl, fun _ => Or.inr ⟨val, rfl⟩,
                fun h => ⟨h, fun _ c => by cases c⟩, Or.inl, Or.inl,
                ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨_, _, _, c, _⟩ => by cases c⟩⟩
          obtain ⟨hfPropKeep, hfPropNew, hfDecKeep, hfDecNew, hfS0, hfS1, hfA, hfB⟩ := hstepFields
          refine ⟨fun p v hv => ?_, fun p tp htp v hp => ?_, fun p => ?_, ?_, ?_, ?_, ?_⟩
          · by_cases hqp : q = p
            · subst hqp; cases hfPropNew v hv with
              | inl h => obtain ⟨tp, htp, hp⟩ := ihProp q v h; exact ⟨tp, by omega, hp⟩
              | inr h => subst h; exact ⟨t, Nat.lt_succ_self t, hρ⟩
            · rw [hOther p hqp] at hv; obtain ⟨tp, htp, hp⟩ := ihProp p v hv; exact ⟨tp, by omega, hp⟩
          · by_cases hqp : q = p
            · subst hqp; cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 htp) with
              | inl he =>
                subst he; have hpeq := hρ.symm.trans hp; injection hpeq with hsEq
                have hact : act = .ksaPropose 0 v := congrArg CAMPStep.act hsEq; subst hact
                obtain ⟨_, hst1, _⟩ := hs.2
                cases hpr : (st tp q).prop with
                | none => rw [hst1]; simp [p2pTestImpl, hpr]
                | some v0 =>
                  obtain ⟨tp0, hlt0, hpr0⟩ := ihProp q v0 hpr
                  have hteq := hone.1 tp0 tp q 0 v0 v hpr0 hp; omega
              | inr hlt => have hih := ihAfter q tp hlt v hp; rw [hfPropKeep ⟨v, hih⟩, hih]
            · rw [hOther p hqp]; refine ihAfter p tp ?_ v hp
              cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 htp) with
              | inl he => rw [he, hρ] at hp; injection hp with h; exact absurd (congrArg CAMPStep.proc h) hqp
              | inr hlt => exact hlt
          · constructor
            · intro hd; by_cases hqp : q = p
              · subst hqp; cases hfDecNew hd with
                | inl h => obtain ⟨td, htd, w, hw⟩ := (ihDec q).1 h; exact ⟨td, by omega, w, hw⟩
                | inr hex => obtain ⟨val, h⟩ := hex; subst h; exact ⟨t, Nat.lt_succ_self t, val, hρ⟩
              · rw [hOther p hqp] at hd; obtain ⟨td, htd, w, hw⟩ := (ihDec p).1 hd; exact ⟨td, by omega, w, hw⟩
            · rintro ⟨td, htd, w, hdw⟩
              cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 htd) with
              | inl he =>
                subst he; have hdeq := hρ.symm.trans hdw; injection hdeq with hsEq
                have hqp : q = p := congrArg CAMPStep.proc hsEq; subst hqp
                have hw : act = .ksaDecide 0 w := congrArg CAMPStep.act hsEq; subst hw
                obtain ⟨_, _, nxt, hns, hst1⟩ := hs.2
                obtain ⟨_, _, rfl, _, _⟩ := p2pTest_next_decide hns; rw [hst1]
              | inr hlt =>
                have hdt := (ihDec p).2 ⟨td, hlt, w, hdw⟩
                by_cases hqp : q = p
                · subst hqp; exact hfDecKeep hdt
                · rw [hOther p hqp]; exact hdt
          · intro hs0 ti hti m hi
            cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hti) with
            | inl he =>
              subst he; have hieq := hρ.symm.trans hi; injection hieq with hsEq
              have hq0 : q = 0 := congrArg CAMPStep.proc hsEq; subst hq0
              have ha : act = .bcastInvoke m := congrArg CAMPStep.act hsEq; subst ha
              exact (hfS0 hs0).2 m rfl
            | inr hlt =>
              by_cases hq0 : q = 0
              · subst hq0; exact ihS0 (hfS0 hs0).1 ti hlt m hi
              · rw [hOther 0 hq0] at hs0; exact ihS0 hs0 ti hlt m hi
          · intro hs1; by_cases hq0 : q = 0
            · subst hq0; cases hfS1 hs1 with
              | inl h => obtain ⟨ts, hts, m, hm, hp⟩ := ihS1 h; exact ⟨ts, by omega, m, hm, hp⟩
              | inr hex => obtain ⟨m, ha, hp⟩ := hex; subst ha; exact ⟨t, Nat.lt_succ_self t, m, hρ, hp⟩
            · rw [hOther 0 hq0] at hs1; obtain ⟨ts, hts, m, hm, hp⟩ := ihS1 hs1; exact ⟨ts, by omega, m, hm, hp⟩
          · intro ha; by_cases hq1 : q = 1
            · subst hq1; cases hfA ha with
              | inl h => obtain ⟨ti, hti, m, hi⟩ := ihA h; exact ⟨ti, by omega, m, hi⟩
              | inr hex =>
                obtain ⟨_, m, hact, _⟩ := hex; subst hact
                obtain ⟨ti, _, hi⟩ := hbcVal t 1 0 m
                  (by simp [extractBTrace, hρ, CAMPStep.toBStep, CAMPAction.toBAction])
                simp only [extractBTrace, Option.bind_eq_some_iff] at hi
                obtain ⟨⟨q', a'⟩, hq', hs'⟩ := hi
                cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
                obtain ⟨rfl, rfl⟩ := hs'; exact ⟨ti, by omega, _, hq'⟩
            · rw [hOther 1 hq1] at ha; obtain ⟨ti, hti, m, hi⟩ := ihA ha; exact ⟨ti, by omega, m, hi⟩
          · constructor
            · intro hb; by_cases hq1 : q = 1
              · subst hq1; cases hfB.1 hb with
                | inl h => obtain ⟨tr, htr, m, hm, hp⟩ := ihB.1 h; exact ⟨tr, by omega, m, hm, hp⟩
                | inr hex =>
                  obtain ⟨_, ps, m, ha, hpay⟩ := hex
                  subst ha; obtain ⟨ts, _, hsend⟩ := hsr.1 t 1 ps m hρ
                  have hs2 := hevol ts; rw [hsend] at hs2
                  obtain ⟨_, _, hns, _⟩ := hs2.2
                  obtain ⟨hs0, _⟩ := p2pTest_next_send hns
                  have hsEq : ps = 0 := Fin.ext hs0; subst hsEq
                  exact ⟨t, Nat.lt_succ_self t, m, hρ, hpay⟩
              · rw [hOther 1 hq1] at hb; obtain ⟨tr, htr, m, hm, hp⟩ := ihB.1 hb; exact ⟨tr, by omega, m, hm, hp⟩
            · rintro ⟨tr, htr, m, hrm, hpay⟩
              cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 htr) with
              | inl he =>
                subst he; have hmeq := hρ.symm.trans hrm; injection hmeq with hsEq
                have hq1 : q = 1 := congrArg CAMPStep.proc hsEq; subst hq1
                have ha : act = .receive 0 m := congrArg CAMPStep.act hsEq; subst ha
                exact hfB.2 (Or.inr ⟨rfl, 0, m, rfl, hpay⟩)
              | inr hlt =>
                have hbt := ihB.2 ⟨tr, hlt, m, hrm, hpay⟩
                by_cases hq1 : q = 1
                · subst hq1; exact hfB.2 (Or.inl hbt)
                · rw [hOther 1 hq1]; exact hbt
    refine ⟨?_, ?_, ?_⟩
    · intro t p ksa val hd
      have hsd := hevol t; rw [hd] at hsd; obtain ⟨rfl, _, nxt, hns, _⟩ := hsd.2
      obtain ⟨_, hpr, _⟩ := p2pTest_next_decide hns
      obtain ⟨tp, htp, hprop⟩ := (htrInv t).1 p val hpr
      exact ⟨tp, htp, p, hprop⟩
    · intro ksa l hnd hl
      have hex : ∀ w ∈ l, ∃ tp p, ρ tp = some ⟨p, .ksaDecide ksa w⟩ := fun w hw => hl w hw
      let f : Nat → Nat := fun w =>
        if hw : w ∈ l then (Classical.choose (Classical.choose_spec (hex w hw))).val else 0
      have hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
        intro a ha b hb hfab
        dsimp only [f] at hfab; simp only [ha, hb, ↓reduceDIte] at hfab
        have hpa := Classical.choose_spec (Classical.choose_spec (hex a ha))
        have hpb := Classical.choose_spec (Classical.choose_spec (hex b hb))
        have hpEq : Classical.choose (Classical.choose_spec (hex a ha)) =
            Classical.choose (Classical.choose_spec (hex b hb)) := Fin.ext hfab
        rw [hpEq] at hpa
        have hteq := hone.2.1 _ _ _ ksa a b hpa hpb
        rw [hteq] at hpa
        have heq := hpa.symm.trans hpb
        injection heq with hsEq; exact (CAMPAction.ksaDecide.inj (congrArg CAMPStep.act hsEq)).2
      have hmap : (l.map f).Nodup := nodup_map_on hnd hinj
      have hlt : ∀ x ∈ l.map f, x < 2 := by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx
        dsimp only [f]; simp only [hw, ↓reduceDIte]; exact Fin.isLt _
      simpa using nodup_nat_lt_length_le 2 (l.map f) hmap hlt
    · intro t p ksa v hnf hpr
      have hks : ksa = 0 := by
        have hs := hevol t; rw [hpr] at hs; exact hs.2.1
      subst hks
      apply Classical.byContradiction; intro hnoDec
      have hdecF : ∀ u, (st u p).decided = false := by
        intro u; cases hd : (st u p).decided with
        | false => rfl
        | true =>
          obtain ⟨td, _, w, hdw⟩ := (htrInv u).2.2.1 p |>.1 hd
          have hlt : t < td := by
            obtain ⟨t0, ht0, _, hp0⟩ := hone.2.2 td p 0 w hdw
            have heq := hone.1 t t0 p 0 v _ hpr hp0
            omega
          exact absurd ⟨td, hlt, w, hdw⟩ hnoDec
      have hprS : ∀ u > t, (st u p).prop = some v := fun u hu => (htrInv u).2.1 p t hu v hpr
      have hstepMono : ∀ u, (st u 0).step0 ≤ (st (u + 1) 0).step0 := by
        intro u; have hs := hevol u
        cases hρ : ρ u with
        | none => rw [hρ] at hs; rw [congrFun hs.1 0]; exact Nat.le_refl _
        | some s =>
          rw [hρ] at hs; rcases s with ⟨q, act⟩; dsimp only at hs
          by_cases hq0 : q = 0
          · subst hq0; cases act with
            | ksaPropose _ _ =>
              obtain ⟨_, hst1, _⟩ := hs.2; rw [hst1]; dsimp only [p2pTestImpl]
              cases (st u 0).prop <;> simp
            | receive _ _ | bcastReturn _ | bcastDeliver _ _ => rw [hs.2.1]; simp [p2pTestImpl]
            | localStep =>
              have hloc := hs.2.2
              cases hnxt : p2pTestImpl.nextStep 0 (st u 0) with
              | internal _ => exact absurd hnxt (p2pTest_next_ne_internal 0 _ _)
              | idle | send _ _ _ | bcastInvoke _ _ | decide _ _ =>
                rw [hnxt] at hloc; dsimp only at hloc; rw [hloc]; exact Nat.le_refl _
            | send _ _ =>
              obtain ⟨_, nxt, hns, hst1⟩ := hs.2
              obtain ⟨_, _, _, _, hs0, rfl, _⟩ := p2pTest_next_send hns; rw [hst1, hs0]; simp
            | bcastInvoke _ =>
              obtain ⟨_, _, nxt, hns, hst1⟩ := hs.2
              obtain ⟨_, _, _, hs1, rfl, _⟩ := p2pTest_next_bcastInvoke hns; rw [hst1, hs1]; simp
            | ksaDecide _ _ =>
              obtain ⟨_, _, nxt, hns, hst1⟩ := hs.2
              obtain ⟨_, _, rfl, _, _⟩ := p2pTest_next_decide hns; rw [hst1]; exact Nat.le_refl _
          · rw [(hs.1 0 (Ne.symm hq0)).1]; exact Nat.le_refl _
      have hstepLe : ∀ {a b}, a ≤ b → (st a 0).step0 ≤ (st b 0).step0 := fun {a b} hab => by
        induction b with
        | zero => rw [show a = 0 from by omega]; exact Nat.le_refl _
        | succ b ih =>
          cases Nat.eq_or_lt_of_le hab with
          | inl he => rw [he]; exact Nat.le_refl _
          | inr hlt => exact Nat.le_trans (ih (by omega)) (hstepMono b)
      by_cases hp0 : p.val = 0
      · have hpEq : p = 0 := Fin.ext hp0; subst hpEq
        have hstep1 : ∃ u₁ ≥ t + 1, 1 ≤ (st u₁ 0).step0 := by
          by_cases hex : ∃ u₁ ≥ t + 1, 1 ≤ (st u₁ 0).step0
          · exact hex
          · have hall : ∀ u₀ ≥ t + 1, (st u₀ 0).step0 = 0 := fun u₀ hu₀ =>
              Classical.byContradiction fun hne => hex ⟨u₀, hu₀, by omega⟩
            obtain ⟨u₁, hu₁, s, hs, hp, hact⟩ := hfair (t + 1) 0 hnf fun u₀ hu₀ => by
              simp [p2pTestImpl, hdecF u₀, hprS u₀ (by omega), hall u₀ hu₀]
            rcases s with ⟨q, act⟩; dsimp only at hp; subst hp
            cases act with
            | send _ _ =>
              have hsu := hevol u₁; rw [hs] at hsu; obtain ⟨_, nxt, hns, hst1⟩ := hsu.2
              obtain ⟨_, _, _, _, _, rfl, _⟩ := p2pTest_next_send hns; exact ⟨u₁ + 1, by omega, by rw [hst1]; simp⟩
            | localStep => simp [p2pTestImpl, hdecF u₁, hprS u₁ (by omega), hall u₁ hu₁] at hact
            | bcastInvoke _ =>
              have hsu := hevol u₁; rw [hs] at hsu; obtain ⟨_, _, _, hns, _⟩ := hsu.2
              obtain ⟨_, _, _, hs1, _⟩ := p2pTest_next_bcastInvoke hns
              dsimp only at hs1; have := hall u₁ hu₁; omega
            | ksaDecide _ _ =>
              have hsu := hevol u₁; rw [hs] at hsu; obtain ⟨_, _, _, hns, _⟩ := hsu.2
              obtain ⟨_, _, _, hne0, _⟩ := p2pTest_next_decide hns; exact absurd (hall u₁ hu₁) (hne0 rfl).1
            | _ => exact False.elim hact
        obtain ⟨u₁, hu₁, _⟩ := hstep1
        have hstep2 : ∃ u₂ ≥ u₁, 2 ≤ (st u₂ 0).step0 := by
          by_cases hex : ∃ u₂ ≥ u₁, 2 ≤ (st u₂ 0).step0
          · exact hex
          · have hall : ∀ u₀ ≥ u₁, (st u₀ 0).step0 = 1 := fun u₀ hu₀ => by
              have hle := hstepLe hu₀; have hlt : ¬ (2 ≤ (st u₀ 0).step0) := fun h => hex ⟨u₀, hu₀, h⟩; omega
            obtain ⟨u₂, hu₂, s, hs, hp, hact⟩ := hfair u₁ 0 hnf fun u₀ hu₀ => by
              simp [p2pTestImpl, hdecF u₀, hprS u₀ (by omega), hall u₀ hu₀]
            rcases s with ⟨q, act⟩; dsimp only at hp; subst hp
            cases act with
            | bcastInvoke _ =>
              have hsu := hevol u₂; rw [hs] at hsu; obtain ⟨_, _, nxt, hns, hst1⟩ := hsu.2
              obtain ⟨_, _, _, _, rfl, _⟩ := p2pTest_next_bcastInvoke hns; exact ⟨u₂ + 1, by omega, by rw [hst1]; simp⟩
            | localStep => simp [p2pTestImpl, hdecF u₂, hprS u₂ (by omega), hall u₂ hu₂] at hact
            | send _ _ =>
              have hsu := hevol u₂; rw [hs] at hsu; obtain ⟨_, _, hns, _⟩ := hsu.2
              obtain ⟨_, _, _, _, hs0, _⟩ := p2pTest_next_send hns
              dsimp only at hs0; have := hall u₂ hu₂; omega
            | ksaDecide _ _ =>
              have hsu := hevol u₂; rw [hs] at hsu; obtain ⟨_, _, _, hns, _⟩ := hsu.2
              obtain ⟨_, _, _, hne0, _⟩ := p2pTest_next_decide hns; exact absurd (hall u₂ hu₂) (hne0 rfl).2
            | _ => exact False.elim hact
        obtain ⟨u₂, hu₂, _⟩ := hstep2
        have hready : ∀ u₀ ≥ u₂, (st u₀ 0).step0 ≠ 0 ∧ (st u₀ 0).step0 ≠ 1 :=
          fun u₀ hu₀ => by have := hstepLe hu₀; omega
        obtain ⟨u₃, hu₃, s, hs, hp, hact⟩ := hfair u₂ 0 hnf fun u₀ hu₀ => by
          have hr := hready u₀ hu₀; simp [p2pTestImpl, hdecF u₀, hprS u₀ (by omega), hr.1, hr.2]
        rcases s with ⟨q, act⟩; dsimp only at hp; subst hp; have hr := hready u₃ hu₃
        cases act with
        | ksaDecide ksa val =>
          have hsu := hevol u₃; rw [hs] at hsu; obtain ⟨rfl, _⟩ := hsu.2; exact hnoDec ⟨u₃, by omega, val, hs⟩
        | localStep => simp [p2pTestImpl, hdecF u₃, hprS u₃ (by omega), hr.1, hr.2] at hact
        | send _ _ =>
          have hsu := hevol u₃; rw [hs] at hsu; obtain ⟨_, _, hns, _⟩ := hsu.2
          obtain ⟨_, _, _, _, hs0, _⟩ := p2pTest_next_send hns; exact absurd hs0 hr.1
        | bcastInvoke _ =>
          have hsu := hevol u₃; rw [hs] at hsu; obtain ⟨_, _, _, hns, _⟩ := hsu.2
          obtain ⟨_, _, _, hs1, _⟩ := p2pTest_next_bcastInvoke hns; exact absurd hs1 hr.2
        | _ => exact False.elim hact
      · have hp1 : p = 1 := Fin.ext (by omega); subst hp1
        have hBase : ∀ uStart ≥ t + 1, (∀ u₀ ≥ uStart, (!((st u₀ 1).gotA) || (st u₀ 1).gotB) = true) →
            False := fun uStart huSt hgb => by
          obtain ⟨u', hu', s, hs, hp, hact⟩ := hfair uStart 1 hnf fun u₀ hu₀ => by
            have hb := hgb u₀ hu₀; simp [p2pTestImpl, hdecF u₀, hprS u₀ (by omega), hb]
          rcases s with ⟨q, act⟩; dsimp only at hp; subst hp; have hb := hgb u' hu'
          cases act with
          | ksaDecide ksa val =>
            have hsu := hevol u'; rw [hs] at hsu; obtain ⟨rfl, _⟩ := hsu.2; exact hnoDec ⟨u', by omega, val, hs⟩
          | localStep => simp [p2pTestImpl, hdecF u', hprS u' (by omega), hb] at hact
          | send _ _ =>
            have hsu := hevol u'; rw [hs] at hsu; obtain ⟨_, _, hns, _⟩ := hsu.2
            obtain ⟨h0, _⟩ := p2pTest_next_send hns; simp at h0
          | bcastInvoke _ =>
            have hsu := hevol u'; rw [hs] at hsu; obtain ⟨_, _, _, hns, _⟩ := hsu.2
            obtain ⟨h0, _⟩ := p2pTest_next_bcastInvoke hns; simp at h0
          | _ => exact False.elim hact
        by_cases hbi : ∃ ti m, ρ ti = some ⟨0, .bcastInvoke m⟩
        · obtain ⟨ti, m, hinv0⟩ := hbi
          have hs0 : (st (ti + 1) 0).step0 ≠ 0 := fun hz =>
            (htrInv (ti + 1)).2.2.2.1 hz ti (Nat.lt_succ_self ti) m hinv0
          obtain ⟨ts, _, ms, hsend, hpay⟩ := (htrInv (ti + 1)).2.2.2.2.1 hs0
          obtain ⟨tr, _, hrec⟩ := hsr.2.2 ts 0 1 ms hnf hsend
          exact hBase (max (t + 1) (tr + 1)) (by omega) fun u₀ hu₀ => by
            have hbT : (st u₀ 1).gotB = true :=
              ((htrInv u₀).2.2.2.2.2.2).2 ⟨tr, by omega, ms, hrec, hpay⟩
            simp [hbT]
        · exact hBase (t + 1) (Nat.le_refl _) fun u₀ _ => by
            cases ha : (st u₀ 1).gotA with
            | false => rfl
            | true => obtain ⟨ti, _, m, hi⟩ := (htrInv u₀).2.2.2.2.2.1 ha; exact absurd ⟨ti, m, hi⟩ hbi

end ElimP2PAndCounterexample

end PNP.GayMP24SyncWrapAndP2PFreeCore
