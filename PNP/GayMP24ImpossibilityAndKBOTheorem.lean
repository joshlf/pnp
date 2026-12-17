/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24NSoloLemma14Theorem
import PNP.GayMP24SoloTraceAndStrictCore
import PNP.GayMP24SyncWrapAndP2PFreeCore
import PNP.GayMP24SoloLockstepReductionCore
import PNP.GayMP24SoloRunEnvCore
import PNP.GayMP24JoinedRunCore

/-!
# Impossibility of Symmetric Broadcast for `k`-Set-Agreement & `k`-BO Non-Characterization

Formalizes Sections 4.3–5 of Gay–Mostéfaoui–Perrin (OPODIS 2024, LIPIcs Vol. 324 Art. 21,
`doi:10.4230/LIPIcs.OPODIS.2024.21`; PODC 2024 Brief Announcement `doi:10.1145/3662158.3662818`):

1. **Point-to-Point Elimination Counterexample (`failElimTrace`,
   `p2_elimP2P_faulty_sender_counterexample`):**
   - Exhibits a deterministic `2`-process algorithm `p2pTestImpl` that strictly solves `2`-set
     agreement over `sendToAllSpec 2 BMsg`, yet fails `KSATermination` under naive `elimP2P`
     translation when a faulty sender crashes after emitting its broadcast-encoded P2P message.
2. **Solo Lockstep, `LockstepSelfDelivered`, and Truncated Witness Traces:**
   - Proves `admitsSoloLockstep_of_implementsBroadcast`, `betaPlus_lockstepSelfDelivered`,
     `alphaTruncTrace_admissible`, and `deltaTrunc` (compositionality + content-neutrality
     restriction and injective remapping).
3. **`Lemma 15` & `Theorem 16`:**
   - Combines the deterministic solo runs `soloATrace` (`GayMP24SoloRunEnvCore`) with the joined
     run of `GayMP24JoinedRunCore` (`joinedRun_contradiction`, `k + 1` distinct decisions) to
     establish **Lemma 15** (`lemma15_trunc_contradiction`) and **Theorem 16** (`1 < k < n`
     impossibility of any compositional, content-neutral broadcast abstraction computationally
     equivalent to `k`-set agreement in `CAMP_n`).
4. **Send-To-All Endpoints (`k = 1`, `k = n`):**
   - The round-robin lockstep trace `rrTrace` and Lemma 15 show that Send-To-All Broadcast
     strictly solves no `k`-set agreement with `k < n` (`no_sendToAll_solves_kSA`, including
     consensus, `no_sendToAll_solves_one_sa`), while it is strictly equivalent to `n`-set
     agreement (`sendToAll_characterizes_nSA_strict`).
5. **`Corollary 17` (`k`-BO Broadcast):**
   - `kboToKSAImpl` (broadcast the proposal, decide the first delivered payload) strictly solves
     `k`-SA in `CAMP_n[kboSpec n k BMsg]` (`kbo_solves_kSA_strict`), and Total Order Broadcast
     solves consensus (`totalOrder_solves_consensus`).
   - Hence for `1 < k < n`, `kboSpec` is not equivalent to `k`-SA
     (`corollary17_kbo_not_equivalent{_mixed}`) and is not implementable in `CAMP_n[k-SA]`
     (`kbo_no_bimpl`); `kboSpec_admitsSoloLockstep` records that `kboSpec` admits solo lockstep
     traces.
-/

set_option autoImplicit false

namespace PNP.GayMP24ImpossibilityAndKBOTheorem

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24AdversarialSchedulerCore
open PNP.GayMP24NSoloExistenceCore
open PNP.GayMP24NSoloLemma14Core
open PNP.GayMP24GammaPlusAdmissibleCore
open PNP.GayMP24NSoloLemma14Theorem
open PNP.GayMP24SoloTraceAndStrictCore
open PNP.GayMP24SyncWrapAndP2PFreeCore
open PNP.GayMP24SoloLockstepReductionCore
open PNP.GayMP24SoloRunEnvCore
open PNP.GayMP24JoinedRunCore

/-! ## Section 1: Point-to-Point Elimination Faulty-Sender Counterexample -/

section ElimP2PCounterexample

private def failMsg0 : BMsg := ⟨0, 2 * pairNat 1 111 + 1⟩
private def failMsg1 : BMsg := ⟨2, 444⟩

/-- Adversarial `2`-process trace on `elimP2P p2pTestImpl`: process `0` proposes `0`, invokes the
broadcast-encoded P2P send (`failMsg0`), returns without delivering `failMsg0` to process `1`,
invokes and delivers tagged broadcast `failMsg1` to process `1`, and crashes; process `1` then
proposes `0` and remains `.idle` forever waiting on `gotB`. -/
def failElimTrace : CAMPTrace 2
  | 0 => some ⟨0, .ksaPropose 0 0⟩
  | 1 => some ⟨0, .bcastInvoke failMsg0⟩
  | 2 => some ⟨0, .bcastReturn failMsg0⟩
  | 3 => some ⟨0, .bcastInvoke failMsg1⟩
  | 4 => some ⟨1, .bcastDeliver 0 failMsg1⟩
  | 5 => some ⟨1, .ksaPropose 0 0⟩
  | _ => some ⟨1, .localStep⟩

private def failElimSt0 (t : Nat) : ElimP2PState P2PTestState :=
  match t with
  | 0 => { ast := p2pTestImpl.init 0, bcastOpen := false, p2pOpen := false }
  | 1 => { ast := { prop := some 0, step0 := 0, gotA := false, gotB := false, decided := false },
           bcastOpen := false, p2pOpen := false }
  | 2 => { ast := { prop := some 0, step0 := 1, gotA := false, gotB := false, decided := false },
           bcastOpen := false, p2pOpen := true }
  | 3 => { ast := { prop := some 0, step0 := 1, gotA := false, gotB := false, decided := false },
           bcastOpen := false, p2pOpen := false }
  | _ => { ast := { prop := some 0, step0 := 2, gotA := false, gotB := false, decided := false },
           bcastOpen := true, p2pOpen := false }

private def failElimSt1 (t : Nat) : ElimP2PState P2PTestState :=
  match t with
  | 0 | 1 | 2 | 3 | 4 =>
    { ast := p2pTestImpl.init 1, bcastOpen := false, p2pOpen := false }
  | 5 =>
    { ast := { prop := none, step0 := 0, gotA := true, gotB := false, decided := false },
      bcastOpen := false, p2pOpen := false }
  | _ =>
    { ast := { prop := some 0, step0 := 0, gotA := true, gotB := false, decided := false },
      bcastOpen := false, p2pOpen := false }

private def failElimSt (t : Nat) (p : Fin 2) : ElimP2PState P2PTestState :=
  if p.val = 0 then failElimSt0 t else failElimSt1 t

private def failElimBSeq (t : Nat) (p : Fin 2) : Nat :=
  if p.val = 0 then
    match t with
    | 0 | 1 => 0
    | 2 | 3 => 1
    | _ => 2
  else 0

private theorem failElim_nonFaulty_iff (p : Fin 2) :
    NonFaulty failElimTrace p ↔ p = 1 := by
  constructor
  · intro hnf
    obtain ⟨t', ht', s, hs, hproc⟩ := hnf 6
    rcases t' with _ | _ | _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · simp only [failElimTrace, Option.some.injEq] at hs
      rw [← hs] at hproc; exact hproc.symm
  · rintro rfl t
    exact ⟨t + 6, by omega, ⟨1, .localStep⟩, by simp [failElimTrace], rfl⟩

private theorem failElim_bcast_invokes {t : Nat} {p : Fin 2} {m : BMsg}
    (h : (extractBTrace failElimTrace).steps t = some ⟨p, .invoke m⟩) :
    (t = 1 ∧ p = 0 ∧ m = failMsg0) ∨ (t = 3 ∧ p = 0 ∧ m = failMsg1) := by
  rcases t with _ | _ | _ | _ | _ | _ | k <;>
    simp [extractBTrace, failElimTrace, CAMPStep.toBStep, CAMPAction.toBAction] at h
  · exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
  · exact Or.inr ⟨rfl, h.1.symm, h.2.symm⟩

private theorem failElim_bcast_rets {t : Nat} {p : Fin 2} {m : BMsg}
    (h : (extractBTrace failElimTrace).steps t = some ⟨p, .ret m⟩) :
    t = 2 ∧ p = 0 ∧ m = failMsg0 := by
  rcases t with _ | _ | _ | _ | _ | _ | k <;>
    simp [extractBTrace, failElimTrace, CAMPStep.toBStep, CAMPAction.toBAction] at h
  exact ⟨rfl, h.1.symm, h.2.symm⟩

private theorem failElim_bcast_delivs {t : Nat} {pi pj : Fin 2} {m : BMsg}
    (h : (extractBTrace failElimTrace).steps t = some ⟨pi, .deliver pj m⟩) :
    t = 4 ∧ pi = 1 ∧ pj = 0 ∧ m = failMsg1 := by
  rcases t with _ | _ | _ | _ | _ | _ | k <;>
    simp [extractBTrace, failElimTrace, CAMPStep.toBStep, CAMPAction.toBAction] at h
  exact ⟨rfl, h.1.symm, h.2.1.symm, h.2.2.symm⟩

private theorem failElim_admissible :
    AdmissibleKSAImplStrictRun (sendToAllSpec 2 BMsg) (elimP2P p2pTestImpl) failElimTrace := by
  have hSR : SRAdmissible failElimTrace := by
    refine ⟨?_, ?_, ?_⟩
    · intro t pr ps m hrec
      rcases t with _ | _ | _ | _ | _ | _ | k <;> simp [failElimTrace] at hrec
    · intro t₁ t₂ pr ps₁ ps₂ m h₁ _
      rcases t₁ with _ | _ | _ | _ | _ | _ | k <;> simp [failElimTrace] at h₁
    · intro t ps pr m _ hsend
      rcases t with _ | _ | _ | _ | _ | _ | k <;> simp [failElimTrace] at hsend
  have hSendUniq : UniqueSendIds failElimTrace := by
    intro t₁ t₂ p₁ p₂ to₁ to₂ m h₁ _
    rcases t₁ with _ | _ | _ | _ | _ | _ | k <;> simp [failElimTrace] at h₁
  have hMsgNe : failMsg0 ≠ failMsg1 := by decide
  have hSpec : (sendToAllSpec 2 BMsg).Admissible (extractBTrace failElimTrace) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t pi pj m hd
      obtain ⟨rfl, _, rfl, rfl⟩ := failElim_bcast_delivs hd
      exact ⟨3, by omega, rfl⟩
    · intro t₁ t₂ pi pj₁ pj₂ m h₁ h₂
      obtain ⟨rfl, _⟩ := failElim_bcast_delivs h₁
      obtain ⟨rfl, _⟩ := failElim_bcast_delivs h₂
      rfl
    · intro t pi m hnf hi
      have hpi1 : pi = 1 := (failElim_nonFaulty_iff pi).1 hnf
      rcases failElim_bcast_invokes hi with ⟨_, hp0, _⟩ | ⟨_, hp0, _⟩ <;>
        exact absurd (hp0.symm.trans hpi1) (by decide)
    · intro t ps pr m hps _ hi
      have hps1 : ps = 1 := (failElim_nonFaulty_iff ps).1 hps
      rcases failElim_bcast_invokes hi with ⟨_, hp0, _⟩ | ⟨_, hp0, _⟩ <;>
        exact absurd (hp0.symm.trans hps1) (by decide)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro t₁ t₂ p₁ p₂ m h₁ h₂
        rcases failElim_bcast_invokes h₁ with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
          rcases failElim_bcast_invokes h₂ with ⟨rfl, _, hm⟩ | ⟨rfl, _, hm⟩
        · rfl
        · exact absurd hm hMsgNe
        · exact absurd hm.symm hMsgNe
        · rfl
      · intro t₁ t₂ p m h₁ h₂
        obtain ⟨rfl, _⟩ := failElim_bcast_rets h₁
        obtain ⟨rfl, _⟩ := failElim_bcast_rets h₂
        rfl
      · intro t p m hr
        obtain ⟨rfl, rfl, rfl⟩ := failElim_bcast_rets hr
        exact ⟨1, by omega, rfl⟩
      · intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
        rcases failElim_bcast_invokes h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, _⟩ <;>
          rcases failElim_bcast_invokes h₂ with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · omega
        · exact ⟨2, by omega, by omega, rfl⟩
        · omega
        · omega
  have hWF : WellFormedKSAImplStrict (elimP2P p2pTestImpl) failElimTrace := by
    refine ⟨failElimSt, failElimBSeq, ?_, ?_, ?_, ?_, ?_⟩
    · funext p; rcases p with ⟨_ | _ | p, hp⟩ <;> first | rfl | omega
    · funext p; rcases p with ⟨_ | _ | p, hp⟩ <;> first | rfl | omega
    · intro t
      have hOther1 : ∀ q : Fin 2, q ≠ 0 → q = 1 := fun q hq => by
        rcases q with ⟨_ | _ | q, hp⟩ <;> first | exact absurd rfl hq | rfl | omega
      have hOther0 : ∀ q : Fin 2, q ≠ 1 → q = 0 := fun q hq => by
        rcases q with ⟨_ | _ | q, hp⟩ <;> first | rfl | exact absurd rfl hq | omega
      rcases t with _ | _ | _ | _ | _ | _ | k
      · refine ⟨fun q hq => ?_, rfl, ?_, rfl⟩
        · rw [hOther1 q hq]; exact ⟨rfl, rfl⟩
        · simp [failElimSt, failElimSt0, elimP2P, p2pTestImpl]
      · refine ⟨fun q hq => ?_, ?_, rfl, ?_, ?_⟩
        · rw [hOther1 q hq]; exact ⟨rfl, rfl⟩
        · decide
        · exact { ast := { prop := some 0, step0 := 1, gotA := false, gotB := false, decided := false },
                  bcastOpen := false, p2pOpen := true }
        · refine ⟨?_, rfl⟩
          simp [failElimSt, failElimSt0, elimP2P, p2pTestImpl, failMsg0]
      · refine ⟨fun q hq => ?_, ?_, rfl⟩
        · rw [hOther1 q hq]; exact ⟨rfl, rfl⟩
        · have hmod : failMsg0.payload % 2 = 1 := by simp [failMsg0]
          dsimp only [failElimSt, failElimSt0, elimP2P]
          simp [hmod]; rfl
      · refine ⟨fun q hq => ?_, ?_, rfl, ?_, ?_⟩
        · rw [hOther1 q hq]; exact ⟨rfl, rfl⟩
        · simp [failMsg1, failElimBSeq, encodeProcSeq]
        · exact { ast := { prop := some 0, step0 := 2, gotA := false, gotB := false, decided := false },
                  bcastOpen := true, p2pOpen := false }
        · refine ⟨?_, rfl⟩
          simp [failElimSt, failElimSt0, elimP2P, p2pTestImpl, failMsg1]
      · refine ⟨fun q hq => ?_, ?_, rfl⟩
        · rw [hOther0 q hq]; exact ⟨rfl, rfl⟩
        · simp [failElimSt, failElimSt1, elimP2P, p2pTestImpl, failMsg1]
      · refine ⟨fun q hq => ?_, rfl, ?_, rfl⟩
        · rw [hOther0 q hq]; exact ⟨rfl, rfl⟩
        · simp [failElimSt, failElimSt1, elimP2P, p2pTestImpl]
      · refine ⟨fun q hq => ?_, rfl, ?_⟩
        · rw [hOther0 q hq]; exact ⟨rfl, rfl⟩
        · simp [failElimSt, failElimSt1, elimP2P, p2pTestImpl]
    · intro t p hnf hnoIdle
      have hp1 : p = 1 := (failElim_nonFaulty_iff p).1 hnf
      subst hp1
      have hni := hnoIdle (t + 6) (by omega)
      simp [failElimSt, failElimSt1, elimP2P, p2pTestImpl] at hni
    · refine ⟨?_, ?_, ?_⟩
      · intro t₁ t₂ p ksa v₁ v₂ h₁ h₂
        rcases t₁ with _ | _ | _ | _ | _ | _ | k1 <;>
          rcases t₂ with _ | _ | _ | _ | _ | _ | k2 <;>
          simp [failElimTrace] at h₁ h₂
        · rfl
        · exact absurd (h₁.1.trans h₂.1.symm) (by decide)
        · exact absurd (h₁.1.trans h₂.1.symm) (by decide)
        · rfl
      · intro t₁ t₂ p ksa w₁ w₂ h₁ _
        rcases t₁ with _ | _ | _ | _ | _ | _ | k1 <;> simp [failElimTrace] at h₁
      · intro t p ksa w hd
        rcases t with _ | _ | _ | _ | _ | _ | k1 <;> simp [failElimTrace] at hd
  exact ⟨hSR, hSpec, hWF, hSendUniq⟩

/-- Explicit counterexample separating `p2pTestImpl` from `elimP2P p2pTestImpl` over
`sendToAllSpec 2 BMsg`: `SRTermination` delivers point-to-point messages sent by faulty senders,
whereas `BCGlobalCSTermination` only guarantees delivery for broadcasts by non-faulty senders. -/
theorem p2_elimP2P_faulty_sender_counterexample :
    SolvesKSAStrict (k := 2) (sendToAllSpec 2 BMsg) p2pTestImpl ∧
    ¬ SolvesKSAStrict (k := 2) (sendToAllSpec 2 BMsg) (elimP2P p2pTestImpl) := by
  refine ⟨p2pTestImpl_solves, fun hsol => ?_⟩
  have hterm := (hsol.2 failElimTrace failElim_admissible).2.2
  obtain ⟨td, hgt, w, hdec⟩ := hterm 5 1 0 0 ((failElim_nonFaulty_iff 1).2 rfl) rfl
  rcases td with _ | _ | _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp [failElimTrace] at hdec

end ElimP2PCounterexample

/-! ## Section 2: Solo Lockstep, `LockstepSelfDelivered` on `β^+`, `alphaTruncTrace`, and `deltaTrunc` -/

section SoloLockstepAndTruncation

/-- `betaPlusTrace` satisfies `LockstepSelfDelivered`: every invocation `m₁` at `p` is
self-delivered at `p` strictly before any subsequent invocation `m₂` at `p`. -/
theorem betaPlus_lockstepSelfDelivered {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    LockstepSelfDelivered (betaPlusTrace hkn hk N B) := by
  have hsafe := himpl.1
  have hadm := alphaPlus_admissible hkn hk N Spec B himpl
  have hbcVal := Spec.bc_validity _ hadm.2
  intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
  have ofBInv : ∀ {t q m}, (betaPlusTrace hkn hk N B).steps t = some ⟨q, .invoke m⟩ →
      alphaPlusTrace hkn hk N B t = some ⟨q, .bcastInvoke m⟩ := by
    intro t q m h
    simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q', a'⟩, hq', hs'⟩ := h
    cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
    obtain ⟨rfl, rfl⟩ := hs'; exact hq'
  have ha₁ := ofBInv h₁
  have ha₂ := ofBInv h₂
  have ⟨i₂, hph₂, hp₂, hcsd₂⟩ : ∃ i₂ : Fin (k + 1),
      (runSchedState hkn hk N B t₂).phase = .loopStep i₂ ∧
      p = finInc hkn i₂ ∧
      (runSchedState hkn hk N B t₂).curSelfDel = true := by
    cases hph : (runSchedState hkn hk N B t₂).phase with
    | loopStep i =>
      dsimp only [alphaPlusTrace] at ha₂; simp only [schedStep, hph] at ha₂
      by_cases hc : (((runSchedState hkn hk N B t₂).openInv (finInc hkn i)).isNone &&
          (runSchedState hkn hk N B t₂).curSelfDel) = true
      · simp only [hc, ↓reduceIte] at ha₂
        by_cases hn : (runSchedState hkn hk N B t₂).localDel < (N : Int)
        · simp only [hn, ↓reduceIte, Option.some.injEq] at ha₂
          simp only [Bool.and_eq_true] at hc
          exact ⟨i, rfl, (congrArg CAMPStep.proc ha₂).symm, hc.2⟩
        · simp [hn] at ha₂
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ha₂
        cases hns : B.nextStep (finInc hkn i)
            ((runSchedState hkn hk N B t₂).bState (finInc hkn i)) <;>
          simp [hns] at ha₂
        split at ha₂ <;> simp at ha₂
    | selfRecv _ _ => simp [alphaPlusTrace, schedStep, hph] at ha₂
    | loopKSADecide i ksa val =>
      dsimp only [alphaPlusTrace] at ha₂; simp only [schedStep, hph] at ha₂
      rw [apply_ite Prod.snd] at ha₂
      simp at ha₂
    | drainL23 =>
      dsimp only [alphaPlusTrace] at ha₂; simp only [schedStep, hph] at ha₂
      split at ha₂ <;> cases ha₂
    | suffixStep slot =>
      dsimp only [alphaPlusTrace] at ha₂; simp only [schedStep, hph] at ha₂
      by_cases hmod : slot % 2 = 0
      · simp only [hmod, ↓reduceIte] at ha₂; split at ha₂ <;> cases ha₂
      · simp only [hmod, ↓reduceIte] at ha₂
        cases hns : B.nextStep (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
            ((runSchedState hkn hk N B t₂).bState
              (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)) <;>
          simp [hns] at ha₂
    | suffixKSADecide _ _ _ _ => simp [alphaPlusTrace, schedStep, hph] at ha₂
  subst hp₂
  have hinv := runSchedState_loopPostInv hkn hk N B hsafe hbcVal
    (Spec.bc_no_duplication _ hadm.2) t₂
  rcases hinv.invoked_selfDel_cover i₂ t₁ m₁ hlt ha₁ with ⟨_, hcsdF, _⟩ | ⟨td, htdLt, hdel⟩
  · rw [hcsd₂] at hcsdF; cases hcsdF
  · have hdelB : (betaPlusTrace hkn hk N B).steps td =
        some ⟨finInc hkn i₂, .deliver (finInc hkn i₂) m₁⟩ := by
      simp [betaPlusTrace, extractBTrace, hdel, CAMPStep.toBStep, CAMPAction.toBAction]
    obtain ⟨t_i', ht_i'Lt, hinv'⟩ := hbcVal td _ _ m₁ hdelB
    have hteq : t_i' = t₁ := alphaPlus_bcastInvoke_unique hkn hk N B hsafe (ofBInv hinv') ha₁
    exact ⟨td, by omega, htdLt, hdelB⟩

/-- Truncation of `alphaPlusTrace` strictly before `firstSuffixTick`, leaving all processes faulty
(`NonFaulty = fun _ => False`) so liveness obligations hold vacuously while safety and the
`(k + 1)`-prefix `N`-solo prefix remain intact. -/
noncomputable def alphaTruncTrace {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) : CAMPTrace n :=
  fun t => if t < firstSuffixTick hkn hk N Spec B himpl then alphaPlusTrace hkn hk N B t else none

/-- Every `NonFaulty` predicate is false on `alphaTruncTrace`. -/
theorem alphaTruncTrace_not_nonFaulty {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (p : Fin n) :
    ¬ NonFaulty (alphaTruncTrace hkn hk N Spec B himpl) p := by
  intro hnf
  obtain ⟨t', ht', s, hs, _⟩ := hnf (firstSuffixTick hkn hk N Spec B himpl)
  have hnlt : ¬ (t' < firstSuffixTick hkn hk N Spec B himpl) := by omega
  simp [alphaTruncTrace, hnlt] at hs

/-- `alphaTruncTrace` is an `AdmissibleBImplRun` of `B` in `CAMP_n[k-SA]`, so
`extractBTrace (alphaTruncTrace ...)` is admitted by `Spec`, has `.correct = fun _ => False`,
satisfies `LockstepSelfDelivered`, and satisfies `IsPrefixNSoloTrace _ (k + 1) N`. -/
theorem alphaTruncTrace_admissible {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    let αT := alphaTruncTrace hkn hk N Spec B himpl
    AdmissibleBImplRun (k := k) B αT ∧
    Spec.Admissible (extractBTrace αT) ∧
    (extractBTrace αT).correct = (fun _ => False) ∧
    LockstepSelfDelivered (extractBTrace αT) ∧
    IsPrefixNSoloTrace (extractBTrace αT) (k + 1) N := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let αT := alphaTruncTrace hkn hk N Spec B himpl
  have hsafe := himpl.1
  have hadmA := (alphaPlus_admissible hkn hk N Spec B himpl).1
  have hNnf : ∀ p, ¬ NonFaulty αT p := alphaTruncTrace_not_nonFaulty hkn hk N Spec B himpl
  have hlt_of_some : ∀ {t s}, αT t = some s → t < tS ∧ alphaPlusTrace hkn hk N B t = some s := by
    intro t s hs
    dsimp only [αT, alphaTruncTrace] at hs
    by_cases hlt : t < tS
    · exact ⟨hlt, by simpa [tS, hlt] using hs⟩
    · simp [tS, hlt] at hs
  have hsome_of_lt : ∀ {t s}, t < tS → alphaPlusTrace hkn hk N B t = some s → αT t = some s := by
    intro t s hlt hs
    dsimp only [αT, alphaTruncTrace]
    simp [tS, hlt, hs]
  have hSR : SRAdmissible αT := by
    refine ⟨?_, ?_, ?_⟩
    · intro t pr ps m hrec
      obtain ⟨hlt, ha⟩ := hlt_of_some hrec
      obtain ⟨t', ht', hs'⟩ := hadmA.1.1 t pr ps m ha
      exact ⟨t', ht', hsome_of_lt (by omega) hs'⟩
    · intro t₁ t₂ pr ps₁ ps₂ m h₁ h₂
      exact hadmA.1.2.1 t₁ t₂ pr ps₁ ps₂ m (hlt_of_some h₁).2 (hlt_of_some h₂).2
    · intro t ps pr m hnf _
      exact absurd hnf (hNnf pr)
  have hKSA : KSAAdmissible αT k := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t p ksa w hdec
      obtain ⟨hlt, ha⟩ := hlt_of_some hdec
      obtain ⟨t', ht', q, hq⟩ := hadmA.2.1.1 t p ksa w ha
      exact ⟨t', ht', q, hsome_of_lt (by omega) hq⟩
    · intro ksa l hnd hl
      exact hadmA.2.1.2.1 ksa l hnd fun w hw => by
        obtain ⟨t, p, hp⟩ := hl w hw
        exact ⟨t, p, (hlt_of_some hp).2⟩
    · intro t p ksa v hnf _
      exact absurd hnf (hNnf p)
    · refine ⟨?_, ?_, ?_⟩
      · intro t₁ t₂ p ksa v₁ v₂ h₁ h₂
        exact hadmA.2.1.2.2.2.1 t₁ t₂ p ksa v₁ v₂ (hlt_of_some h₁).2 (hlt_of_some h₂).2
      · intro t₁ t₂ p ksa w₁ w₂ h₁ h₂
        exact hadmA.2.1.2.2.2.2.1 t₁ t₂ p ksa w₁ w₂ (hlt_of_some h₁).2 (hlt_of_some h₂).2
      · intro t p ksa w hdec
        obtain ⟨hlt, ha⟩ := hlt_of_some hdec
        obtain ⟨t', ht', v, hp⟩ := hadmA.2.1.2.2.2.2.2 t p ksa w ha
        exact ⟨t', ht', v, hsome_of_lt (by omega) hp⟩
  have hSendUniq : ∀ t₁ t₂ p₁ p₂ to₁ to₂ m,
      αT t₁ = some ⟨p₁, .send to₁ m⟩ → αT t₂ = some ⟨p₂, .send to₂ m⟩ → t₁ = t₂ :=
    fun t₁ t₂ p₁ p₂ to₁ to₂ m h₁ h₂ =>
      hadmA.2.2.2 t₁ t₂ p₁ p₂ to₁ to₂ m (hlt_of_some h₁).2 (hlt_of_some h₂).2
  have hBWF : BWellFormed (extractBTrace αT) := by
    have hbwfA := alphaPlus_bWellFormed hkn hk N B hsafe
    have ofB : ∀ {t s}, (extractBTrace αT).steps t = some s →
        t < tS ∧ (betaPlusTrace hkn hk N B).steps t = some s := by
      intro t s hs
      simp only [extractBTrace, Option.bind_eq_some_iff] at hs
      obtain ⟨stp, hstp, hto⟩ := hs
      obtain ⟨hlt, ha⟩ := hlt_of_some hstp
      exact ⟨hlt, by simp [betaPlusTrace, extractBTrace, ha, hto]⟩
    have toB : ∀ {t s}, t < tS → (betaPlusTrace hkn hk N B).steps t = some s →
        (extractBTrace αT).steps t = some s := by
      intro t s hlt hs
      simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hs
      obtain ⟨stp, hstp, hto⟩ := hs
      simp [extractBTrace, hsome_of_lt hlt hstp, hto]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ p₁ p₂ m h₁ h₂
      exact hbwfA.1 t₁ t₂ p₁ p₂ m (ofB h₁).2 (ofB h₂).2
    · intro t₁ t₂ p m h₁ h₂
      exact hbwfA.2.1 t₁ t₂ p m (ofB h₁).2 (ofB h₂).2
    · intro t p m hr
      obtain ⟨hlt, ha⟩ := ofB hr
      obtain ⟨t', ht', hi⟩ := hbwfA.2.2.1 t p m ha
      exact ⟨t', ht', toB (by omega) hi⟩
    · intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
      obtain ⟨_, ha₁⟩ := ofB h₁
      obtain ⟨hlt₂, ha₂⟩ := ofB h₂
      obtain ⟨tr, h1, h2, hret⟩ := hbwfA.2.2.2 t₁ t₂ p m₁ m₂ hlt ha₁ ha₂
      exact ⟨tr, h1, h2, toB (by omega) hret⟩
  have hWF : WellFormedBImpl B αT := by
    have hEvol := alphaPlus_bState_evolution hkn hk N B hsafe
    let st : Nat → Fin n → B.State := fun t => (runSchedState hkn hk N B (min t tS)).bState
    refine ⟨st, by simp [st, hEvol.1], fun t => ?_, fun t p hnf _ => absurd hnf (hNnf p), hBWF⟩
    by_cases hlt : t < tS
    · have hm1 : min t tS = t := Nat.min_eq_left (Nat.le_of_lt hlt)
      have hm2 : min (t + 1) tS = t + 1 := Nat.min_eq_left hlt
      dsimp only [st]
      rw [hm1, hm2]
      have htr : αT t = alphaPlusTrace hkn hk N B t := by
        dsimp only [αT, alphaTruncTrace]; simp [tS, hlt]
      rw [htr]
      exact hEvol.2 t
    · have hm1 : min t tS = tS := Nat.min_eq_right (by omega)
      have hm2 : min (t + 1) tS = tS := Nat.min_eq_right (by omega)
      have htr : αT t = none := by dsimp only [αT, alphaTruncTrace]; simp [tS, hlt]
      rw [htr]
      dsimp only [st]
      rw [hm1, hm2]
  have hadmT : AdmissibleBImplRun (k := k) B αT := ⟨hSR, hKSA, hWF, hSendUniq⟩
  have hSpecT : Spec.Admissible (extractBTrace αT) := himpl.2 _ hadmT
  have hCorr : (extractBTrace αT).correct = (fun _ => False) :=
    funext fun p => propext ⟨fun h => absurd h (hNnf p), False.elim⟩
  have hLock : LockstepSelfDelivered (extractBTrace αT) := by
    intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
    have ofBInv : ∀ {t q m}, (extractBTrace αT).steps t = some ⟨q, .invoke m⟩ →
        t < tS ∧ (betaPlusTrace hkn hk N B).steps t = some ⟨q, .invoke m⟩ := by
      intro t q m h
      simp only [extractBTrace, Option.bind_eq_some_iff] at h
      obtain ⟨stp, hstp, hto⟩ := h
      obtain ⟨hlt', ha⟩ := hlt_of_some hstp
      exact ⟨hlt', by simp [betaPlusTrace, extractBTrace, ha, hto]⟩
    obtain ⟨_, hb₁⟩ := ofBInv h₁
    obtain ⟨hlt₂, hb₂⟩ := ofBInv h₂
    obtain ⟨td, hlt1, hlt2, hdel⟩ := betaPlus_lockstepSelfDelivered hkn hk N Spec B himpl
      t₁ t₂ p m₁ m₂ hlt hb₁ hb₂
    simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hdel
    obtain ⟨stp, hstp, hto⟩ := hdel
    exact ⟨td, hlt1, hlt2, by simp [extractBTrace, hsome_of_lt (by omega) hstp, hto]⟩
  have hNSolo : IsPrefixNSoloTrace (extractBTrace αT) (k + 1) N := by
    have hspec := nSoloMsg_spec hkn hk N Spec B himpl
    have hadmB := alphaPlus_admissible hkn hk N Spec B himpl
    let msg := nSoloMsg hkn hk N Spec B himpl
    let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
    refine ⟨msg, hspec.1, ?_, ?_, ?_, ?_⟩
    · intro i hi s
      obtain ⟨t_inv, hlt, _, ha, _⟩ := hspec.2.1 i s
      exact ⟨t_inv, by simp [extractBTrace, hsome_of_lt hlt ha, finInc,
        CAMPStep.toBStep, CAMPAction.toBAction, msg]; rfl⟩
    · intro i hi s
      obtain ⟨td, hlt, _, ha⟩ := hspec.2.2.1 i s
      exact ⟨td, by simp [extractBTrace, hsome_of_lt hlt ha, finInc,
        CAMPStep.toBStep, CAMPAction.toBAction, msg]; rfl⟩
    · intro i hi s
      obtain ⟨t_ret, hlt, ha⟩ := hspec.2.2.2 i s
      exact ⟨t_ret, by simp [extractBTrace, hsome_of_lt hlt ha, finInc,
        CAMPStep.toBStep, CAMPAction.toBAction, msg]; rfl⟩
    · intro i j hi s₁ s₂ hne
      obtain ⟨td₁, hlt₁, hrk₁, hdel₁⟩ := hspec.2.2.1 i s₁
      refine ⟨td₁, ⟨i.val, hi⟩,
        by simp [extractBTrace, hsome_of_lt hlt₁ hdel₁, finInc,
          CAMPStep.toBStep, CAMPAction.toBAction, msg]; rfl,
        fun td₂ f₂ hdel₂ => ?_⟩
      simp only [extractBTrace, Option.bind_eq_some_iff] at hdel₂
      obtain ⟨⟨q, a⟩, hq, hs⟩ := hdel₂
      cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      obtain ⟨hqEq, hfEq, hmEq⟩ := hs
      rw [hqEq, hfEq, hmEq] at hq
      obtain ⟨hlt₂, hα₂⟩ := hlt_of_some hq
      by_cases hlt : i.val < j.val
      · have hdel₂B : (betaPlusTrace hkn hk N B).steps td₂ =
            some ⟨finInc hkn i, .deliver f₂ (msg j s₂)⟩ := by
          simp [betaPlusTrace, extractBTrace, hα₂, finInc, CAMPStep.toBStep, CAMPAction.toBAction]
          rfl
        obtain ⟨ti₂, _, hinv₂⟩ := Spec.bc_validity _ hadmB.2 td₂ _ f₂ _ hdel₂B
        simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hinv₂
        obtain ⟨⟨q₂, a₂⟩, hq₂, hs₂⟩ := hinv₂
        cases a₂ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₂
        obtain ⟨hq₂Eq, hm₂⟩ := hs₂; rw [hq₂Eq, hm₂] at hq₂
        obtain ⟨tj, _, hphJ, hinvJ, _⟩ := hspec.2.1 j s₂
        have hteq := alphaPlus_bcastInvoke_unique hkn hk N B hsafe hq₂ hinvJ
        have hnotLe : ¬ (td₂ ≤ td₁) := fun hle => by
          have hmono := (runSchedState_phaseRank_mono hkn hk N B (by omega : tj ≤ td₁)).1
          rw [hphJ] at hmono
          dsimp only [phaseRank] at hmono
          have := Nat.le_trans hmono hrk₁
          omega
        omega
      · have hgt : j.val < i.val := by
          have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
          omega
        apply Classical.byContradiction; intro hle
        have hadmG := gammaPlus_admissible hkn hk N Spec B himpl i
        have hkpDel : keepPrefixStep hkn hk i oReset td₂
            ⟨finInc hkn i, .bcastDeliver f₂ (msg j s₂)⟩ = true :=
          keepPrefixStep_self hkn hk i oReset td₂ _
        have hdelG : (extractBTrace (gammaPlusTrace hkn hk N Spec B himpl i)).steps td₂ =
            some ⟨finInc hkn i, .deliver f₂ (msg j s₂)⟩ := by
          dsimp only [extractBTrace, gammaPlusTrace, gammaPlusFrom]
          rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
            show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
          simp only [hlt₂, ↓reduceIte, hα₂, finInc]
          have hkp' : keepPrefixStep hkn hk i oReset td₂
              ⟨⟨i.val, hi⟩, .bcastDeliver f₂ (msg j s₂)⟩ = true := hkpDel
          rw [hkp']; rfl
        obtain ⟨ti', _, hinvG⟩ := Spec.bc_validity _ hadmG.2 td₂ _ f₂ _ hdelG
        simp only [extractBTrace, Option.bind_eq_some_iff] at hinvG
        obtain ⟨⟨q', a'⟩, hq', hs'⟩ := hinvG
        cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
        obtain ⟨hqf₂, hm'⟩ := hs'; rw [hqf₂, hm'] at hq'
        dsimp only [gammaPlusTrace, gammaPlusFrom] at hq'
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at hq'
        simp only [show ti' < tS from by omega, ↓reduceIte] at hq'
        cases hα' : alphaPlusTrace hkn hk N B ti' with
        | none => rw [hα'] at hq'; cases hq'
        | some stp' =>
          rw [hα'] at hq'
          by_cases hkp' : keepPrefixStep hkn hk i oReset ti' stp' = true
          · simp only [hkp', ↓reduceIte, Option.some.injEq] at hq'
            rw [hq'] at hα' hkp'
            obtain ⟨tj, _, _, hinvJ, hpostR⟩ := hspec.2.1 j s₂
            have hteq := alphaPlus_bcastInvoke_unique hkn hk N B hsafe hα' hinvJ
            subst hteq
            rw [hα'] at hinvJ; injection hinvJ with hStepEq
            have hfEq : f₂ = finInc hkn j := congrArg CAMPStep.proc hStepEq
            rw [hfEq] at hkp'
            dsimp only [keepPrefixStep] at hkp'
            by_cases hilt : i.val < k
            · simp only [hilt, ↓reduceIte, beq_iff_eq] at hkp'
              exact hne (finInc_inj hkn hkp')
            · simp only [hilt, ↓reduceIte] at hkp'
              cases ho : oReset with
              | none =>
                rw [ho] at hkp'; simp only [beq_iff_eq] at hkp'; exact hne (finInc_inj hkn hkp')
              | some tR =>
                rw [ho] at hkp'
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hkp'
                rcases hkp' with ⟨hltR, hpk⟩ | hpi
                · have hjEqK1 : j.val = k - 1 := congrArg Fin.val (finInc_inj hkn hpk)
                  have htRle := hpostR hjEqK1 tR ho
                  omega
                · exact hne (finInc_inj hkn hpi)
          · simp [hkp'] at hq'
  exact ⟨hadmT, hSpecT, hCorr, hLock, hNSolo⟩

/-- Combined restriction, optional retiming (`deliverFirst = true`), and injective message
renaming operator `deltaTrunc` used in Lemma 15 and Theorem 16. -/
noncomputable def deltaTrunc {n : Nat} (deliverFirst : Bool) (β : BTrace n BMsg)
    (Msub : BMsg → Prop) [DecidablePred Msub] (pairs : List (BMsg × BMsg)) :
    BTrace n BMsg :=
  let β0 := if deliverFirst then retimeSyncTrace β else β
  (β0.restrict Msub).mapMsgs (extendPairsInj pairs)

/-- `deltaTrunc` preserves `Spec.Admissible` under `Compositionality`, `ContentNeutrality`,
`LockstepSelfDelivered`, and `RetimeSyncCompatible`. -/
theorem deltaTrunc_admissible {n : Nat} {Spec : BroadcastSpec n BMsg}
    (hcomp : Compositionality Spec) (hcn : ContentNeutrality Spec)
    (deliverFirst : Bool)
    (hsync : deliverFirst = true →
      ∀ β, Spec.Admissible β → LockstepSelfDelivered β → Spec.Admissible (retimeSyncTrace β))
    {β : BTrace n BMsg} (hβ : Spec.Admissible β) (hlock : LockstepSelfDelivered β)
    (Msub : BMsg → Prop) [DecidablePred Msub]
    {pairs : List (BMsg × BMsg)} (htgt : (pairs.map (fun p => p.2.id)).Nodup) :
    Spec.Admissible (deltaTrunc deliverFirst β Msub pairs) := by
  dsimp only [deltaTrunc]
  apply hcn _ (extendPairsInj pairs) (extendPairsInj_inj htgt)
  apply hcomp
  cases deliverFirst
  · exact hβ
  · exact hsync rfl β hβ hlock

end SoloLockstepAndTruncation

/-! ## Section 3: Lemma 15 and Theorem 16 -/

section Lemma15Theorem16

/-- Witness preparation for Lemma 15: retime the witness when `Spec` realizes the
`retimeSyncTrace` arm (`df = true`), so that each participant's return and self-delivery occur in
the order of its solo lockstep run. -/
private theorem lemma15_witness {n m N : Nat} {Spec : BroadcastSpec n BMsg} (df : Bool)
    (hrbd : df = false → ∀ β, Spec.Admissible β → ReturnBeforeDeliver β)
    (hret : df = true →
      ∀ β, Spec.Admissible β → LockstepSelfDelivered β → Spec.Admissible (retimeSyncTrace β))
    {β : BTrace n BMsg} (hadm : Spec.Admissible β) (hcorr : β.correct = fun _ => False)
    (hlock : LockstepSelfDelivered β) (hpre : IsPrefixNSoloTrace β m N) :
    ∃ β0 : BTrace n BMsg, Spec.Admissible β0 ∧ β0.correct = (fun _ => False) ∧
      LockstepSelfDelivered β0 ∧ IsPrefixNSoloTrace β0 m N ∧
      ∀ ur ud p msg, β0.steps ur = some ⟨p, .ret msg⟩ →
        β0.steps ud = some ⟨p, .deliver p msg⟩ → if df then ud < ur else ur < ud := by
  cases df with
  | false =>
    refine ⟨β, hadm, hcorr, hlock, hpre, fun ur ud p msg hr hd => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hrbd rfl β hadm ur ud p msg hr hd
  | true =>
    refine ⟨retimeSyncTrace β, hret rfl β hadm hlock, hcorr, lockstepSelfDelivered_retime hlock,
      prefixNSolo_retime hpre, fun ur ud p msg hr hd => ?_⟩
    simp only [↓reduceIte]
    exact retime_deliver_before_ret (Spec.bc_no_duplication _ hadm) hr hd

/-- **Lemma 15 (truncated form).** Let `A` strictly solve `k`-set agreement over a compositional,
content-neutral broadcast abstraction `Spec` admitting solo lockstep traces. Then there is a bound
`N ≥ 1` such that `Spec` admits no lockstep self-delivered trace with every process faulty in which
each of the first `k + 1` processes self-delivers `N` of its own broadcasts before any broadcast of
another of these processes (`IsPrefixNSoloTrace _ (k + 1) N`). -/
theorem lemma15_trunc_contradiction {n k : Nat} (hkn : k + 1 ≤ n) {Spec : BroadcastSpec n BMsg}
    (hcomp : Compositionality Spec) (hcn : ContentNeutrality Spec)
    (hsl : AdmitsSoloLockstep Spec) {A : KSAImpl n} (hA : SolvesKSAStrict (k := k) Spec A) :
    ∃ N, 1 ≤ N ∧ ∀ β : BTrace n BMsg, Spec.Admissible β → β.correct = (fun _ => False) →
      LockstepSelfDelivered β → ¬ IsPrefixNSoloTrace β (k + 1) N := by
  obtain ⟨df, hrbd, hret, hsolo⟩ := hsl
  let pp : Fin (k + 1) → Fin n := fun i => ⟨i.val, by omega⟩
  have hterm := fun i : Fin (k + 1) => soloA_terminates A df (pp i) i.val Spec hsolo hA
  let td : Fin (k + 1) → Nat := fun i => Classical.choose (hterm i)
  let Nof : Fin (k + 1) → Nat := fun i => (soloARec A df (pp i) i.val (td i)).bseq
  let N := listMax ((List.finRange (k + 1)).map Nof) + 1
  refine ⟨N, by omega, fun β hadm hcorr hlock hpre => ?_⟩
  obtain ⟨β0, hadm0, hcorr0, hlock0, ⟨msg, hinj, hbc, hdel, hret0, hbef⟩, hpat⟩ :=
    lemma15_witness df hrbd hret hadm hcorr hlock hpre
  let D : JoinData n k := ⟨hkn, A, df, N, β0, msg, td⟩
  have hspec := fun i : Fin (k + 1) => Classical.choose_spec (hterm i)
  have H : JoinHyp Spec D :=
    { adm := hadm0
      corr := hcorr0
      lock := hlock0
      pat := hpat
      minj := hinj
      minv := fun i t => hbc i (by omega) t
      mdel := fun i t => hdel i (by omega) t
      mret := fun i t => hret0 i (by omega) t
      mbef := fun i j t₁ t₂ hne => hbef i j (by omega) t₁ t₂ hne
      tdpos := fun i => (hspec i).1
      tddec := fun i => (hspec i).2.1
      tdph := fun i => (hspec i).2.2.1
      tduniq := fun i => (hspec i).2.2.2.2
      hN := fun i => by
        have := le_listMax (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩ :
          Nof i ∈ (List.finRange (k + 1)).map Nof)
        show Nof i < N
        omega }
  exact joinedRun_contradiction hcomp hcn H hA

/-- **Theorem 16 (mixed form).** For `2 ≤ k` and `k + 1 ≤ n`, no compositional, content-neutral
broadcast abstraction is both implementable in `CAMP_n[k-SA]` and strong enough to strictly solve
`k`-set agreement in `CAMP_n`. -/
theorem theorem16_no_symmetric_broadcast_char_kSA_mixed {n k : Nat} (hk : 2 ≤ k)
    (hkn : k + 1 ≤ n) (Spec : BroadcastSpec n BMsg) (hcomp : Compositionality Spec)
    (hcn : ContentNeutrality Spec) : ¬ EquivalentBroadcastKSAMixed n k Spec := by
  rintro ⟨⟨B, himpl⟩, ⟨A, hA⟩⟩
  have hsl := admitsSoloLockstep_of_implementsBroadcast_weak (by omega) Spec B himpl
  obtain ⟨N, _, hN⟩ := lemma15_trunc_contradiction hkn hcomp hcn hsl hA
  obtain ⟨_, hadmT, hcorrT, hlockT, hpreT⟩ := alphaTruncTrace_admissible hkn hk N Spec B himpl
  exact hN _ hadmT hcorrT hlockT hpreT

/-- **Theorem 16.** For `1 < k < n`, no compositional, content-neutral broadcast abstraction is
computationally equivalent to `k`-set agreement in `CAMP_n`. -/
theorem theorem16_no_symmetric_broadcast_char_kSA {n k : Nat} (hk : 2 ≤ k) (hkn : k + 1 ≤ n)
    (Spec : BroadcastSpec n BMsg) (hcomp : Compositionality Spec)
    (hcn : ContentNeutrality Spec) : ¬ EquivalentBroadcastKSA n k Spec := fun h =>
  theorem16_no_symmetric_broadcast_char_kSA_mixed hk hkn Spec hcomp hcn
    (equivalentBroadcastKSA_to_mixed h)

/-- **Theorem 16 at `n = k + 1`.** For `2 ≤ k`, no compositional, content-neutral broadcast
abstraction on `k + 1` processes is computationally equivalent to `k`-set agreement. -/
theorem theorem16_no_symmetric_broadcast_char_kSA_succ {k : Nat} (hk : 2 ≤ k)
    (Spec : BroadcastSpec (k + 1) BMsg) (hcomp : Compositionality Spec)
    (hcn : ContentNeutrality Spec) : ¬ EquivalentBroadcastKSA (k + 1) k Spec :=
  theorem16_no_symmetric_broadcast_char_kSA hk (Nat.le_refl _) Spec hcomp hcn

/-- Crash-closed abstractions (admissibility survives declaring every process faulty) that
strictly support `k`-set agreement admit no lockstep `(k + 1)`-prefix `N`-solo execution for some
`N ≥ 1`. -/
theorem not_admitsSyncPrefixNSolo_of_solvesKSA_crashClosed {n k : Nat} (hkn : k + 1 ≤ n)
    {Spec : BroadcastSpec n BMsg} (hcomp : Compositionality Spec)
    (hcn : ContentNeutrality Spec) (hsl : AdmitsSoloLockstep Spec)
    (hcc : ∀ β, Spec.Admissible β → Spec.Admissible { β with correct := fun _ => False })
    {A : KSAImpl n} (hA : SolvesKSAStrict (k := k) Spec A) :
    ∃ N, 1 ≤ N ∧ ¬ AdmitsSyncPrefixNSolo Spec (k + 1) N := by
  obtain ⟨N, hN1, hN⟩ := lemma15_trunc_contradiction hkn hcomp hcn hsl hA
  refine ⟨N, hN1, ?_⟩
  rintro ⟨β, hadm, _, hpre, hlock⟩
  exact hN { β with correct := fun _ => False } (hcc β hadm) rfl hlock hpre

/-- Full-system form of `not_admitsSyncPrefixNSolo_of_solvesKSA_crashClosed` at `n = k + 1`. -/
theorem not_admitsSyncNSolo_of_solvesKSA_crashClosed {k : Nat}
    {Spec : BroadcastSpec (k + 1) BMsg} (hcomp : Compositionality Spec)
    (hcn : ContentNeutrality Spec) (hsl : AdmitsSoloLockstep Spec)
    (hcc : ∀ β, Spec.Admissible β → Spec.Admissible { β with correct := fun _ => False })
    {A : KSAImpl (k + 1)} (hA : SolvesKSAStrict (k := k) Spec A) :
    ∃ N, 1 ≤ N ∧ ¬ AdmitsSyncNSolo Spec N := by
  obtain ⟨N, hN1, hN⟩ :=
    not_admitsSyncPrefixNSolo_of_solvesKSA_crashClosed (Nat.le_refl _) hcomp hcn hsl hcc hA
  exact ⟨N, hN1, fun h => hN (admitsSyncPrefixNSolo_full.2 h)⟩

end Lemma15Theorem16

/-! ## Section 4: Send-To-All Endpoints -/

section SendToAllEndpoints

/-- Broadcaster of round `c` in the round-robin trace `rrTrace`: process `c % K`. -/
def rrProc {n K : Nat} (hK : K ≤ n) (hK0 : 0 < K) (c : Nat) : Fin n :=
  ⟨c % K, Nat.lt_of_lt_of_le (Nat.mod_lt _ hK0) hK⟩

/-- Round-robin lockstep trace: round `c < K * N` is a lockstep broadcast of message `⟨c, 0⟩` by
process `c % K` (invoke, self-delivery, return), with every process faulty and no message ever
delivered to another process. -/
def rrTrace (n K N : Nat) (hK : K ≤ n) (hK0 : 0 < K) : BTrace n BMsg where
  steps := fun t =>
    if t / 3 < K * N then some (evStep (rrProc hK hK0 (t / 3)) true ⟨t / 3, 0⟩ (t % 3)) else none
  correct := fun _ => False

private theorem rrTrace_at {n K N : Nat} {hK : K ≤ n} {hK0 : 0 < K} {c r : Nat} (hc : c < K * N)
    (hr : r < 3) :
    (rrTrace n K N hK hK0).steps (3 * c + r) =
      some (evStep (rrProc hK hK0 c) true ⟨c, 0⟩ r) := by
  have h1 : (3 * c + r) / 3 = c := by omega
  have h2 : (3 * c + r) % 3 = r := by omega
  simp only [rrTrace, h1, h2, hc, ↓reduceIte]

/-- Invocation tick of round `c` of `rrTrace`. -/
private theorem rrTrace_at0 {n K N : Nat} {hK : K ≤ n} {hK0 : 0 < K} {c : Nat} (hc : c < K * N) :
    (rrTrace n K N hK hK0).steps (3 * c) = some ⟨rrProc hK hK0 c, .invoke ⟨c, 0⟩⟩ := by
  have h := rrTrace_at (hK := hK) (hK0 := hK0) (r := 0) hc (by omega)
  rw [Nat.add_zero] at h
  rw [h]; rfl

/-- Decode a step of `rrTrace`: its broadcaster, message, round bound, and kind-to-tick map. -/
private theorem rrTrace_decode {n K N : Nat} {hK : K ≤ n} {hK0 : 0 < K} {t : Nat}
    {q : Fin n} {a : BAction n BMsg} (h : (rrTrace n K N hK hK0).steps t = some ⟨q, a⟩) :
    q = rrProc hK hK0 (t / 3) ∧ a.msg = ⟨t / 3, 0⟩ ∧ t / 3 < K * N ∧
      (∀ m, a = .invoke m → t % 3 = 0) ∧ (∀ f m, a = .deliver f m → t % 3 = 1 ∧ f = q) ∧
      (∀ m, a = .ret m → t % 3 = 2) := by
  simp only [rrTrace] at h
  split at h
  · rename_i hlt
    have hst := (Option.some.inj h).symm
    have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> simp only [hr, evStep, ↓reduceIte] at hst <;>
      injection hst with hq ha <;> subst hq <;> subst ha <;>
      refine ⟨rfl, rfl, hlt, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  · cases h

private theorem rrTrace_valid {n K N : Nat} (hK : K ≤ n) (hK0 : 0 < K) :
    IsValidBroadcastTrace (rrTrace n K N hK hK0) := by
  have htick : ∀ t, t = 3 * (t / 3) + t % 3 := fun t => by omega
  have hid : ∀ {t₁ t₂ : Nat} {m : BMsg}, m = ⟨t₁ / 3, 0⟩ → m = ⟨t₂ / 3, 0⟩ → t₁ / 3 = t₂ / 3 :=
    fun h₁ h₂ => congrArg TaggedMsg.id (h₁.symm.trans h₂)
  refine ⟨?_, ?_, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim, ?_, ?_, ?_, ?_⟩
  · intro t pi pj m h
    obtain ⟨hq, hm, hlt, _, hdel, _⟩ := rrTrace_decode h
    obtain ⟨hr, hf⟩ := hdel pj m rfl
    refine ⟨3 * (t / 3), by omega, ?_⟩
    have hm : m = ⟨t / 3, 0⟩ := hm
    rw [rrTrace_at0 hlt, hf, hq, hm]
  · intro t₁ t₂ pi pj₁ pj₂ m h₁ h₂
    obtain ⟨_, hm₁, _, _, hd₁, _⟩ := rrTrace_decode h₁
    obtain ⟨_, hm₂, _, _, hd₂, _⟩ := rrTrace_decode h₂
    have := (hd₁ _ _ rfl).1
    have := (hd₂ _ _ rfl).1
    have := hid hm₁ hm₂
    rw [htick t₁, htick t₂]
    omega
  · intro t₁ t₂ p₁ p₂ m h₁ h₂
    obtain ⟨_, hm₁, _, hi₁, _, _⟩ := rrTrace_decode h₁
    obtain ⟨_, hm₂, _, hi₂, _, _⟩ := rrTrace_decode h₂
    have := hi₁ _ rfl
    have := hi₂ _ rfl
    have := hid hm₁ hm₂
    rw [htick t₁, htick t₂]
    omega
  · intro t₁ t₂ p m h₁ h₂
    obtain ⟨_, hm₁, _, _, _, hr₁⟩ := rrTrace_decode h₁
    obtain ⟨_, hm₂, _, _, _, hr₂⟩ := rrTrace_decode h₂
    have := hr₁ _ rfl
    have := hr₂ _ rfl
    have := hid hm₁ hm₂
    rw [htick t₁, htick t₂]
    omega
  · intro t p m h
    obtain ⟨hq, hm, hlt, _, _, hr⟩ := rrTrace_decode h
    have := hr _ rfl
    refine ⟨3 * (t / 3), by omega, ?_⟩
    have hm : m = ⟨t / 3, 0⟩ := hm
    rw [rrTrace_at0 hlt, hq, hm]
  · intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
    obtain ⟨hq₁, hm₁, hlt₁, hi₁, _, _⟩ := rrTrace_decode h₁
    obtain ⟨_, _, _, hi₂, _, _⟩ := rrTrace_decode h₂
    have := hi₁ _ rfl
    have := hi₂ _ rfl
    refine ⟨3 * (t₁ / 3) + 2, by omega, by omega, ?_⟩
    have hm₁ : m₁ = ⟨t₁ / 3, 0⟩ := hm₁
    rw [rrTrace_at hlt₁ (by omega : 2 < 3), hq₁, hm₁]
    rfl

private theorem rrTrace_lockstep {n K N : Nat} (hK : K ≤ n) (hK0 : 0 < K) :
    LockstepSelfDelivered (rrTrace n K N hK hK0) := by
  intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
  obtain ⟨hq₁, hm₁, hlt₁, hi₁, _, _⟩ := rrTrace_decode h₁
  obtain ⟨_, _, _, hi₂, _, _⟩ := rrTrace_decode h₂
  have := hi₁ _ rfl
  have := hi₂ _ rfl
  refine ⟨3 * (t₁ / 3) + 1, by omega, by omega, ?_⟩
  have hm₁ : m₁ = ⟨t₁ / 3, 0⟩ := hm₁
  rw [rrTrace_at hlt₁ (by omega : 1 < 3), hq₁, hm₁]
  rfl

private theorem rrTrace_prefix {n K N : Nat} (hK : K ≤ n) (hK0 : 0 < K) :
    IsPrefixNSoloTrace (rrTrace n K N hK hK0) K N := by
  have hdm : ∀ (i : Fin K) (s : Fin N), (s.val * K + i.val) / K = s.val ∧
      (s.val * K + i.val) % K = i.val := by
    intro i s
    have hi := i.isLt
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK0, Nat.div_eq_of_lt hi, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hlt : ∀ (i : Fin K) (s : Fin N), s.val * K + i.val < K * N := by
    intro i s
    have h1 := i.isLt
    have h2 : (s.val + 1) * K ≤ N * K := Nat.mul_le_mul_right K s.isLt
    rw [Nat.succ_mul] at h2
    rw [Nat.mul_comm K N]
    omega
  have hat : ∀ (i : Fin K) (hi : i.val < n) (s : Fin N) (r : Nat), r < 3 →
      (rrTrace n K N hK hK0).steps (3 * (s.val * K + i.val) + r) =
        some (evStep ⟨i.val, hi⟩ true ⟨s.val * K + i.val, 0⟩ r) := by
    intro i hi s r hr
    rw [rrTrace_at (hlt i s) hr]
    have hp : rrProc hK hK0 (s.val * K + i.val) = ⟨i.val, hi⟩ := Fin.ext (hdm i s).2
    rw [hp]
  refine ⟨fun i s => ⟨s.val * K + i.val, 0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i₁ t₁ i₂ t₂ h
    injection h with hid
    have e1 := hdm i₁ t₁
    have e2 := hdm i₂ t₂
    rw [hid] at e1
    exact ⟨Fin.ext (e1.2.symm.trans e2.2), Fin.ext (e1.1.symm.trans e2.1)⟩
  · intro i hi s
    exact ⟨_, hat i hi s 0 (by omega)⟩
  · intro i hi s
    exact ⟨_, hat i hi s 1 (by omega)⟩
  · intro i hi s
    exact ⟨_, hat i hi s 2 (by omega)⟩
  · intro i j hi t₁ t₂ hne
    refine ⟨_, ⟨i.val, hi⟩, hat i hi t₁ 1 (by omega), fun u f h => ?_⟩
    exfalso
    obtain ⟨hq, hm, _, _, _, _⟩ := rrTrace_decode h
    have hm : (⟨t₂.val * K + j.val, 0⟩ : BMsg) = ⟨u / 3, 0⟩ := hm
    have hu : t₂.val * K + j.val = u / 3 := congrArg TaggedMsg.id hm
    have hqv : i.val = u / 3 % K := congrArg Fin.val hq
    have e := hdm j t₂
    rw [hu] at e
    exact hne (Fin.ext (by omega))

/-- **Send-To-All cannot solve `k`-set agreement for `k < n`.** For every `k + 1 ≤ n`, no
algorithm strictly solves `k`-set agreement over Send-To-All Broadcast. -/
theorem no_sendToAll_solves_kSA {n k : Nat} (hkn : k + 1 ≤ n) :
    ¬ ∃ A : KSAImpl n, SolvesKSAStrict (k := k) (sendToAllSpec n BMsg) A := by
  rintro ⟨A, hA⟩
  have hsl := admitsSoloLockstep_of_implementsBroadcast (k := 1) (Nat.le_refl 1)
    (sendToAllSpec n BMsg) (sendToAllBImpl n) (sendToAllBImpl_implementsStrict n 1)
  obtain ⟨N, _, hN⟩ := lemma15_trunc_contradiction hkn (sendToAll_compositional n BMsg)
    (sendToAll_contentNeutral n BMsg) hsl hA
  exact hN (rrTrace n (k + 1) N hkn (Nat.succ_pos k)) (rrTrace_valid hkn (Nat.succ_pos k)) rfl
    (rrTrace_lockstep hkn (Nat.succ_pos k)) (rrTrace_prefix hkn (Nat.succ_pos k))

/-- **`k = 1` endpoint.** For `n ≥ 2`, no algorithm strictly solves consensus over Send-To-All
Broadcast. -/
theorem no_sendToAll_solves_one_sa {n : Nat} (hn : 2 ≤ n) :
    ¬ ∃ A : KSAImpl n, SolvesKSAStrict (k := 1) (sendToAllSpec n BMsg) A :=
  no_sendToAll_solves_kSA hn

/-- **`k = n` endpoint.** Send-To-All Broadcast is strictly computationally equivalent to
`n`-set agreement in `CAMP_n`. -/
theorem sendToAll_characterizes_nSA_strict (n : Nat) :
    EquivalentBroadcastKSAStrict n n (sendToAllSpec n BMsg) :=
  ⟨⟨sendToAllBImpl n, sendToAllBImpl_implementsStrict n n⟩,
    ⟨trivialNSAImpl n, trivialNSAImpl_solves_nSA_strict n⟩⟩

end SendToAllEndpoints

/-! ## Section 5: `k`-BO Broadcast Solves `k`-Set Agreement, and Corollary 17 -/

section KBOCorollary17

/-- Local state of `kboToKSAImpl`. -/
structure KBOState where
  -- Proposed value, once proposed.
  prop : Option Nat
  -- Whether the process has invoked its single broadcast.
  invoked : Bool
  -- Whether the process has decided.
  decided : Bool
  -- Payload of the first message the process delivered, once it delivered one.
  cand : Option Nat

/-- Next action of `kboToKSAImpl`: broadcast the proposal once, then decide the payload of the
first delivered message. -/
def kboNext {n : Nat} (s : KBOState) : KSAImplAction n KBOState :=
  if s.invoked then
    if s.decided then .idle
    else match s.cand with
      | some w => .decide w { s with decided := true }
      | none => .idle
  else match s.prop with
    | some v => .bcastInvoke v { s with invoked := true }
    | none => .idle

/-- **`k`-BO to `k`-SA reduction (Corollary 17).** Each process broadcasts its proposal once and
decides the payload of the first message it delivers. -/
def kboToKSAImpl (n : Nat) : KSAImpl n where
  State := KBOState
  init := fun _ => ⟨none, false, false, none⟩
  onPropose := fun _ s v => { s with prop := some v }
  onReceive := fun _ s _ _ => s
  onBcastReturn := fun _ s _ => s
  onBcastDeliver := fun _ s _ m =>
    match s.cand with
    | none => { s with cand := some m.payload }
    | some _ => s
  nextStep := fun _ s => kboNext s

private theorem kboNext_invoke {n : Nat} {s nxt : KBOState} {pay : Nat}
    (h : (kboNext s : KSAImplAction n KBOState) = .bcastInvoke pay nxt) :
    s.invoked = false ∧ s.prop = some pay ∧ nxt = { s with invoked := true } := by
  unfold kboNext at h
  cases hi : s.invoked <;> cases hd : s.decided <;> cases hc : s.cand <;> cases hp : s.prop <;>
    simp [hi, hd, hc, hp] at h ⊢ <;> exact ⟨h.1, h.2.symm⟩

private theorem kboNext_decide {n : Nat} {s nxt : KBOState} {w : Nat}
    (h : (kboNext s : KSAImplAction n KBOState) = .decide w nxt) :
    s.invoked = true ∧ s.decided = false ∧ s.cand = some w ∧ nxt = { s with decided := true } := by
  unfold kboNext at h
  cases hi : s.invoked <;> cases hd : s.decided <;> cases hc : s.cand <;> cases hp : s.prop <;>
    simp [hi, hd, hc, hp] at h ⊢ <;> exact ⟨h.1, h.2.symm⟩

private theorem kboNext_ne_internal {n : Nat} (s nxt : KBOState) :
    (kboNext s : KSAImplAction n KBOState) ≠ .internal nxt := by
  unfold kboNext
  cases s.invoked <;> cases s.decided <;> cases s.cand <;> cases s.prop <;> simp

private theorem kboNext_ne_send {n : Nat} (s nxt : KBOState) (to : Fin n) (pay : Nat) :
    (kboNext s : KSAImplAction n KBOState) ≠ .send to pay nxt := by
  unfold kboNext
  cases s.invoked <;> cases s.decided <;> cases s.cand <;> cases s.prop <;> simp

/-- Client-interface invariant of `kboToKSAImpl` on reachable environment states. -/
private theorem kbo_env_inv {n : Nat} {s : KSAEnvState n (kboToKSAImpl n).State}
    (hr : KSAEnvReachable (kboToKSAImpl n) s) : ∀ q : Fin n,
    ((s.st q).invoked = false → s.openInv q = none) ∧
    ((s.st q).prop ≠ none → s.proposed q = true) ∧
    ((s.st q).invoked = true → (s.st q).prop ≠ none) ∧
    (s.st q).decided = s.decided q := by
  induction hr with
  | init => intro q; simp [kboToKSAImpl]
  | envPropose p val _ _ ih =>
    intro q
    by_cases hq : q = p
    · subst hq; have := ih q; simp_all [kboToKSAImpl]
    · simp only [setAt_ne _ _ hq]; exact ih q
  | envReceive _ pr _ _ _ _ ih =>
    intro q
    by_cases hq : q = pr
    · subst hq; have := ih q; simp_all [kboToKSAImpl]
    · simp only [setAt_ne _ _ hq]; exact ih q
  | envBcastReturn p _ _ _ ih =>
    intro q
    by_cases hq : q = p
    · subst hq; have := ih q; simp_all [kboToKSAImpl]
    · simp only [setAt_ne _ _ hq]; exact ih q
  | envBcastDeliver _ pr _ _ _ _ ih =>
    intro q
    by_cases hq : q = pr
    · subst hq; have := ih q
      simp only [setAt_self, kboToKSAImpl]
      split <;> simp_all
    · simp only [setAt_ne _ _ hq]; exact ih q
  | algInternal p nxt _ hstep _ => exact absurd hstep (kboNext_ne_internal _ _)
  | algSend p to pay _ nxt _ hstep _ _ => exact absurd hstep (kboNext_ne_send _ _ _ _)
  | algBcastInvoke p pay nxt _ hstep _ ih =>
    intro q
    obtain ⟨_, hp, hnxt⟩ := kboNext_invoke hstep
    by_cases hq : q = p
    · subst hq
      obtain ⟨_, h2, _, h4⟩ := ih q
      simp only [setAt_self]
      subst hnxt
      exact ⟨fun h => by simp at h, fun _ => h2 (by simp [hp]), fun _ => by simp [hp], h4⟩
    · simp only [setAt_ne _ _ hq]; exact ih q
  | algDecide p val nxt _ hstep _ _ ih =>
    intro q
    obtain ⟨hi, _, _, hnxt⟩ := kboNext_decide hstep
    by_cases hq : q = p
    · subst hq
      obtain ⟨_, h2, h3, _⟩ := ih q
      simp only [setAt_self]
      subst hnxt
      exact ⟨fun h => by simp [hi] at h, h2, h3, rfl⟩
    · simp only [setAt_ne _ _ hq]; exact ih q

/-- `kboToKSAImpl` never invokes a broadcast while one is open, and never decides before
proposing or twice. -/
theorem kbo_clientSafe (n : Nat) : KSAImplClientSafe (kboToKSAImpl n) := by
  intro s hr p
  obtain ⟨h1, h2, h3, h4⟩ := kbo_env_inv hr p
  refine ⟨fun pay nxt h => h1 (kboNext_invoke h).1, fun val nxt h => ?_⟩
  obtain ⟨hi, hd, _, _⟩ := kboNext_decide h
  exact ⟨h2 (h3 hi), h4 ▸ hd⟩

/-- One-step update of a process state of `kboToKSAImpl` along a trace step. -/
private def kboUpd {n : Nat} (p : Fin n) (s : KBOState) : Option (CAMPStep n) → KBOState
  | some ⟨q, .ksaPropose _ v⟩ => if q = p then { s with prop := some v } else s
  | some ⟨q, .bcastInvoke _⟩ => if q = p then { s with invoked := true } else s
  | some ⟨q, .ksaDecide _ _⟩ => if q = p then { s with decided := true } else s
  | some ⟨q, .bcastDeliver _ m⟩ =>
    if q = p then
      (match s.cand with
        | none => { s with cand := some m.payload }
        | some _ => s)
    else s
  | _ => s

private theorem kbo_step {n : Nat} {ρ : CAMPTrace n} {st : Nat → Fin n → KBOState}
    {bseq : Nat → Fin n → Nat} (hevol : KSAImplStrictEvol (kboToKSAImpl n) ρ st bseq)
    (t : Nat) (p : Fin n) : st (t + 1) p = kboUpd p (st t p) (ρ t) := by
  have hs := hevol t
  cases hρ : ρ t with
  | none => rw [hρ] at hs; rw [hs.1]; rfl
  | some e =>
    rw [hρ] at hs
    rcases e with ⟨q, a⟩
    by_cases hq : q = p
    · subst hq
      cases a with
      | ksaPropose ksa v => obtain ⟨_, h, _⟩ := hs.2; rw [h]; simp [kboUpd, kboToKSAImpl]
      | receive _ _ => rw [hs.2.1]; simp [kboUpd, kboToKSAImpl]
      | bcastReturn _ => rw [hs.2.1]; simp [kboUpd, kboToKSAImpl]
      | bcastDeliver f m => rw [hs.2.1]; simp [kboUpd, kboToKSAImpl]
      | localStep =>
        have h := hs.2.2
        dsimp only [kboToKSAImpl] at h
        split at h
        · rename_i nxt hns; exact absurd hns (kboNext_ne_internal _ _)
        · rw [h]; simp [kboUpd]
      | send _ _ =>
        obtain ⟨_, _, h, _⟩ := hs.2
        exact absurd h (kboNext_ne_send _ _ _ _)
      | bcastInvoke m =>
        obtain ⟨_, _, nxt, h, h'⟩ := hs.2
        obtain ⟨_, _, rfl⟩ := kboNext_invoke h
        rw [h']; simp [kboUpd]
      | ksaDecide ksa w =>
        obtain ⟨_, _, nxt, h, h'⟩ := hs.2
        obtain ⟨_, _, _, rfl⟩ := kboNext_decide h
        rw [h']; simp [kboUpd]
    · rw [(hs.1 p (Ne.symm hq)).1]
      cases a <;> simp [kboUpd, hq]

/-- `p` proposes at tick `t` of `ρ`. -/
private def IsProp {n : Nat} (ρ : CAMPTrace n) (p : Fin n) (t : Nat) : Prop :=
  ∃ ksa v, ρ t = some ⟨p, .ksaPropose ksa v⟩

/-- `p` invokes a broadcast at tick `t` of `ρ`. -/
private def IsInv {n : Nat} (ρ : CAMPTrace n) (p : Fin n) (t : Nat) : Prop :=
  ∃ m, ρ t = some ⟨p, .bcastInvoke m⟩

/-- `p` decides at tick `t` of `ρ`. -/
private def IsDec {n : Nat} (ρ : CAMPTrace n) (p : Fin n) (t : Nat) : Prop :=
  ∃ ksa w, ρ t = some ⟨p, .ksaDecide ksa w⟩

/-- `p` delivers a broadcast at tick `t` of `ρ`. -/
private def IsDel {n : Nat} (ρ : CAMPTrace n) (p : Fin n) (t : Nat) : Prop :=
  ∃ f m, ρ t = some ⟨p, .bcastDeliver f m⟩

private theorem not_before_succ {P : Nat → Prop} {t : Nat} (h1 : ∀ t' < t, ¬ P t') (h2 : ¬ P t) :
    ∀ t' < t + 1, ¬ P t' := fun t' ht' =>
  if hlt : t' < t then h1 t' hlt else (show t' = t by omega) ▸ h2

section KBOStep

variable {n : Nat} {ρ : CAMPTrace n} {st : Nat → Fin n → KBOState} {bseq : Nat → Fin n → Nat}

private theorem kbo_prop_step (hevol : KSAImplStrictEvol (kboToKSAImpl n) ρ st bseq)
    (t : Nat) (p : Fin n) :
    (∃ ksa v, ρ t = some ⟨p, .ksaPropose ksa v⟩ ∧ (st (t + 1) p).prop = some v) ∨
      (¬ IsProp ρ p t ∧ (st (t + 1) p).prop = (st t p).prop) := by
  rw [kbo_step hevol t p]
  rcases hρ : ρ t with _ | ⟨q, a⟩
  · right; simp [IsProp, kboUpd, hρ]
  · by_cases hq : q = p
    · subst hq; cases a <;> cases hc : (st t q).cand <;> simp [IsProp, kboUpd, hc, hρ]
    · right; cases a <;> simp [IsProp, kboUpd, hq, hρ]

private theorem kbo_inv_step (hevol : KSAImplStrictEvol (kboToKSAImpl n) ρ st bseq)
    (t : Nat) (p : Fin n) :
    (IsInv ρ p t ∧ (st (t + 1) p).invoked = true) ∨
      (¬ IsInv ρ p t ∧ (st (t + 1) p).invoked = (st t p).invoked) := by
  rw [kbo_step hevol t p]
  rcases hρ : ρ t with _ | ⟨q, a⟩
  · right; simp [IsInv, kboUpd, hρ]
  · by_cases hq : q = p
    · subst hq; cases a <;> cases hc : (st t q).cand <;> simp [IsInv, kboUpd, hc, hρ]
    · right; cases a <;> simp [IsInv, kboUpd, hq, hρ]

private theorem kbo_dec_step (hevol : KSAImplStrictEvol (kboToKSAImpl n) ρ st bseq)
    (t : Nat) (p : Fin n) :
    (IsDec ρ p t ∧ (st (t + 1) p).decided = true) ∨
      (st (t + 1) p).decided = (st t p).decided := by
  rw [kbo_step hevol t p]
  rcases hρ : ρ t with _ | ⟨q, a⟩
  · right; simp [kboUpd]
  · by_cases hq : q = p
    · subst hq; cases a <;> cases hc : (st t q).cand <;> simp [IsDec, kboUpd, hc, hρ]
    · right; cases a <;> simp [kboUpd, hq]

private theorem kbo_cand_step (hevol : KSAImplStrictEvol (kboToKSAImpl n) ρ st bseq)
    (t : Nat) (p : Fin n) :
    (∃ f m, ρ t = some ⟨p, .bcastDeliver f m⟩ ∧ (st t p).cand = none ∧
      (st (t + 1) p).cand = some m.payload) ∨
      ((¬ IsDel ρ p t ∨ (st t p).cand ≠ none) ∧ (st (t + 1) p).cand = (st t p).cand) := by
  rw [kbo_step hevol t p]
  rcases hρ : ρ t with _ | ⟨q, a⟩
  · right; simp [IsDel, kboUpd, hρ]
  · by_cases hq : q = p
    · subst hq; cases a <;> cases hc : (st t q).cand <;> simp [IsDel, kboUpd, hc, hρ] <;>
        exact ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
    · right; cases a <;> simp [IsDel, kboUpd, hq, hρ]

end KBOStep

/-- Invariants of a `kboToKSAImpl` process state in terms of the trace history. -/
private theorem kbo_trace_inv {n : Nat} {ρ : CAMPTrace n} {st : Nat → Fin n → KBOState}
    {bseq : Nat → Fin n → Nat} (hst0 : st 0 = (kboToKSAImpl n).init)
    (hevol : KSAImplStrictEvol (kboToKSAImpl n) ρ st bseq) (t : Nat) (p : Fin n) :
    (∀ v, (st t p).prop = some v → ∃ t' < t, ∃ ksa, ρ t' = some ⟨p, .ksaPropose ksa v⟩) ∧
    ((st t p).prop = none → ∀ t' < t, ¬ IsProp ρ p t') ∧
    ((st t p).invoked = true ↔ ∃ t' < t, IsInv ρ p t') ∧
    ((st t p).decided = true → ∃ t' < t, IsDec ρ p t') ∧
    ((st t p).cand = none → ∀ t' < t, ¬ IsDel ρ p t') ∧
    (∀ w, (st t p).cand = some w → ∃ t' < t, ∃ f m, ρ t' = some ⟨p, .bcastDeliver f m⟩ ∧
      m.payload = w ∧ ∀ t'' < t', ¬ IsDel ρ p t'') := by
  induction t with
  | zero =>
    have h0 : st 0 p = ⟨none, false, false, none⟩ := by rw [hst0]; rfl
    rw [h0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | succ t ih =>
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih
    have lift : ∀ {P : Nat → Prop}, (∃ t' < t, P t') → ∃ t' < t + 1, P t' :=
      fun ⟨t', h, hp⟩ => ⟨t', by omega, hp⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v h
      rcases kbo_prop_step hevol t p with ⟨ksa, v', hρ, hp⟩ | ⟨_, hp⟩
      · rw [hp] at h; cases h; exact ⟨t, by omega, ksa, hρ⟩
      · rw [hp] at h; exact lift (ih1 v h)
    · intro h
      rcases kbo_prop_step hevol t p with ⟨_, _, _, hp⟩ | ⟨hn, hp⟩
      · rw [hp] at h; cases h
      · rw [hp] at h; exact not_before_succ (ih2 h) hn
    · rcases kbo_inv_step hevol t p with ⟨hi, hp⟩ | ⟨hn, hp⟩
      · rw [hp]; exact ⟨fun _ => ⟨t, by omega, hi⟩, fun _ => rfl⟩
      · rw [hp]
        refine ⟨fun h => lift (ih3.1 h), fun ⟨t', ht', hi⟩ => ih3.2 ⟨t', ?_, hi⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | h
        · exact h
        · subst h; exact absurd hi hn
    · intro h
      rcases kbo_dec_step hevol t p with ⟨hd, _⟩ | hp
      · exact ⟨t, by omega, hd⟩
      · rw [hp] at h; exact lift (ih4 h)
    · intro h
      rcases kbo_cand_step hevol t p with ⟨_, _, _, _, hp⟩ | ⟨hor, hp⟩
      · rw [hp] at h; cases h
      · rw [hp] at h; exact not_before_succ (ih5 h) (hor.resolve_right (fun hc => hc h))
    · intro w h
      rcases kbo_cand_step hevol t p with ⟨f, m, hρ, hc, hp⟩ | ⟨_, hp⟩
      · rw [hp] at h; cases h; exact ⟨t, by omega, f, m, hρ, rfl, ih5 hc⟩
      · rw [hp] at h; exact lift (ih6 w h)

private theorem kboNext_ne_idle_inv {n : Nat} {s : KBOState} (hi : s.invoked = false)
    (hp : s.prop ≠ none) : (kboNext s : KSAImplAction n KBOState) ≠ .idle := by
  unfold kboNext
  cases hc : s.prop <;> simp_all

private theorem kboNext_ne_idle_dec {n : Nat} {s : KBOState} (hi : s.invoked = true)
    (hd : s.decided = false) (hc : s.cand ≠ none) :
    (kboNext s : KSAImplAction n KBOState) ≠ .idle := by
  unfold kboNext
  cases hc' : s.cand <;> simp_all

/-- Fairness of `kboToKSAImpl`: a correct process whose next action is never `idle` eventually
invokes a broadcast or decides. -/
private theorem kbo_fair {n : Nat} {ρ : CAMPTrace n} {st : Nat → Fin n → KBOState}
    {bseq : Nat → Fin n → Nat} (hevol : KSAImplStrictEvol (kboToKSAImpl n) ρ st bseq)
    (hfair : KSAImplFair (kboToKSAImpl n) ρ st) {p : Fin n} (hnf : NonFaulty ρ p) (t₀ : Nat)
    (hni : ∀ t₁ ≥ t₀, (kboNext (st t₁ p) : KSAImplAction n KBOState) ≠ .idle) :
    ∃ t' ≥ t₀, IsInv ρ p t' ∨ IsDec ρ p t' := by
  obtain ⟨t', ht', ⟨q, a⟩, hρ, hq, hact⟩ := hfair t₀ p hnf (fun t₁ ht₁ => by
    have hne : (kboToKSAImpl n).nextStep p (st t₁ p) ≠ .idle := hni t₁ ht₁
    revert hne
    cases (kboToKSAImpl n).nextStep p (st t₁ p) <;> simp)
  dsimp only at hq; subst hq
  refine ⟨t', ht', ?_⟩
  cases a with
  | bcastInvoke m => exact Or.inl ⟨m, hρ⟩
  | ksaDecide ksa w => exact Or.inr ⟨ksa, w, hρ⟩
  | localStep =>
    exfalso
    dsimp only at hact
    have hne : ∀ nxt, (kboToKSAImpl n).nextStep q (st t' q) ≠ .internal nxt :=
      fun nxt => kboNext_ne_internal _ nxt
    revert hact hne
    cases (kboToKSAImpl n).nextStep q (st t' q) <;> simp
  | send to msg =>
    exfalso
    have hs := hevol t'; rw [hρ] at hs; dsimp only at hs
    obtain ⟨_, nxt, h, _⟩ := hs.2
    exact kboNext_ne_send _ _ _ _ h
  | _ => exact hact.elim

private theorem ext_deliver {n : Nat} {ρ : CAMPTrace n} {t : Nat} {p f : Fin n} {m : BMsg}
    (h : ρ t = some ⟨p, .bcastDeliver f m⟩) :
    (extractBTrace ρ).steps t = some ⟨p, .deliver f m⟩ := by
  simp [extractBTrace, h, CAMPStep.toBStep, CAMPAction.toBAction]

private theorem ext_invoke {n : Nat} {ρ : CAMPTrace n} {t : Nat} {p : Fin n} {m : BMsg}
    (h : ρ t = some ⟨p, .bcastInvoke m⟩) :
    (extractBTrace ρ).steps t = some ⟨p, .invoke m⟩ := by
  simp [extractBTrace, h, CAMPStep.toBStep, CAMPAction.toBAction]

private theorem deliver_of_ext {n : Nat} {ρ : CAMPTrace n} {t : Nat} {p f : Fin n} {m : BMsg}
    (h : (extractBTrace ρ).steps t = some ⟨p, .deliver f m⟩) :
    ρ t = some ⟨p, .bcastDeliver f m⟩ := by
  simp only [extractBTrace, Option.bind_eq_some_iff] at h
  obtain ⟨⟨q, a⟩, hq, hs⟩ := h
  cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  subst h1 h2 h3; exact hq

private theorem invoke_of_ext {n : Nat} {ρ : CAMPTrace n} {t : Nat} {p : Fin n} {m : BMsg}
    (h : (extractBTrace ρ).steps t = some ⟨p, .invoke m⟩) :
    ρ t = some ⟨p, .bcastInvoke m⟩ := by
  simp only [extractBTrace, Option.bind_eq_some_iff] at h
  obtain ⟨⟨q, a⟩, hq, hs⟩ := h
  cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
  obtain ⟨h1, h2⟩ := hs
  subst h1 h2; exact hq

/-- Every list of payloads, each carried by some message satisfying `Q`, lifts to a list of such
messages. -/
private theorem exists_msgs_of_payloads (Q : BMsg → Prop) : ∀ l : List Nat,
    (∀ w ∈ l, ∃ m : BMsg, m.payload = w ∧ Q m) →
    ∃ ml : List BMsg, ml.map TaggedMsg.payload = l ∧ ∀ m ∈ ml, Q m
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | w :: ws, h => by
    obtain ⟨m, hm, hq⟩ := h w (by simp)
    obtain ⟨ml, hml, hq'⟩ := exists_msgs_of_payloads Q ws (fun w' hw' => h w' (by simp [hw']))
    refine ⟨m :: ml, by simp [hm, hml], fun m' hm' => ?_⟩
    rcases List.mem_cons.1 hm' with rfl | h'
    · exact hq
    · exact hq' _ h'

/-- **`k`-BO Broadcast solves `k`-set agreement (Corollary 17, positive half).** `kboToKSAImpl`
strictly solves `k`-set agreement in `CAMP_n[kboSpec n k BMsg]`: deciders whose decisions differ
first-delivered different messages, and `k`-BO orders some pair of any `k + 1` messages at the
decider of the later one. -/
theorem kbo_solves_kSA_strict (n k : Nat) :
    SolvesKSAStrict (k := k) (kboSpec n k BMsg) (kboToKSAImpl n) := by
  refine ⟨kbo_clientSafe n, fun ρ ⟨_, hspec, ⟨st, bseq, hst0, _, hevol, hfair, hone⟩, _⟩ => ?_⟩
  have hinv := kbo_trace_inv hst0 hevol
  have hdecC : ∀ {t p ksa w}, ρ t = some ⟨p, .ksaDecide ksa w⟩ →
      ksa = 0 ∧ (st t p).cand = some w := by
    intro t p ksa w h
    have hs := hevol t; rw [h] at hs; dsimp only at hs
    obtain ⟨hk, _, nxt, hns, _⟩ := hs.2
    exact ⟨hk, (kboNext_decide hns).2.2.1⟩
  have hpropK : ∀ {t p ksa v}, ρ t = some ⟨p, .ksaPropose ksa v⟩ → ksa = 0 := by
    intro t p ksa v h
    have hs := hevol t; rw [h] at hs; dsimp only at hs
    exact hs.2.1
  have hinvP : ∀ {t p m}, ρ t = some ⟨p, .bcastInvoke m⟩ →
      (st t p).invoked = false ∧ (st t p).prop = some m.payload := by
    intro t p m h
    have hs := hevol t; rw [h] at hs; dsimp only at hs
    obtain ⟨_, _, nxt, hns, _⟩ := hs.2
    exact ⟨(kboNext_invoke hns).1, (kboNext_invoke hns).2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t p ksa w hdec
    obtain ⟨rfl, hc⟩ := hdecC hdec
    obtain ⟨t₁, ht₁, f, m, hdel, hpay, _⟩ := (hinv t p).2.2.2.2.2 w hc
    obtain ⟨t₂, ht₂, hi⟩ := hspec.1.1 t₁ p f m (ext_deliver hdel)
    obtain ⟨_, hpr⟩ := hinvP (invoke_of_ext hi)
    obtain ⟨t₃, ht₃, ksa, hprop⟩ := (hinv t₂ f).1 _ hpr
    obtain rfl := hpropK hprop
    exact ⟨t₃, by omega, f, hpay ▸ hprop⟩
  · intro ksa l hnd hl
    apply Classical.byContradiction; intro hlen
    let Q : BMsg → Prop := fun m => ∃ p t f, ρ t = some ⟨p, .bcastDeliver f m⟩ ∧
      ∀ t'' < t, ¬ IsDel ρ p t''
    obtain ⟨ml, hmap, hQ⟩ := exists_msgs_of_payloads Q l (fun w hw => by
      obtain ⟨t, p, hdec⟩ := hl w hw
      obtain ⟨_, hc⟩ := hdecC hdec
      obtain ⟨_, _, f, m, hdel, hpay, hfirst⟩ := (hinv t p).2.2.2.2.2 w hc
      exact ⟨m, hpay, p, _, f, hdel, hfirst⟩)
    have hndml : ml.Nodup :=
      List.Pairwise.of_map TaggedMsg.payload (fun _ _ h e => h (congrArg _ e)) (hmap ▸ hnd)
    have hlenml : ml.length = l.length := by rw [← hmap, List.length_map]
    have hmk : ∀ m ∈ ml.take (k + 1), Q m := fun m hm => hQ m (List.mem_of_mem_take hm)
    obtain ⟨m₁, _, m₂, hm₂, _, hprec⟩ := hspec.2 (ml.take (k + 1))
      (hndml.sublist (List.take_sublist _ _)) (by rw [List.length_take]; omega)
      (fun m hm => by
        obtain ⟨p, t, f, hdel, _⟩ := hmk m hm
        obtain ⟨t', _, hi⟩ := hspec.1.1 t p f m (ext_deliver hdel)
        exact ⟨t', f, hi⟩)
    obtain ⟨p₂, t₂, f₂, hdel₂, hfirst₂⟩ := hmk m₂ hm₂
    obtain ⟨t₁, f₁, hlt, hdel₁⟩ := hprec p₂ t₂ f₂ (ext_deliver hdel₂)
    exact hfirst₂ t₁ hlt ⟨f₁, m₁, deliver_of_ext hdel₁⟩
  · intro t p ksa v hnf hprop
    obtain rfl := hpropK hprop
    apply Classical.byContradiction; intro hno
    have hnd : ∀ t', ¬ IsDec ρ p t' := by
      rintro t' ⟨ksa', w, hd⟩
      obtain ⟨rfl, _⟩ := hdecC hd
      obtain ⟨t'', ht'', v', hp'⟩ := hone.2.2 t' p 0 w hd
      have := hone.1 t'' t p 0 v' v hp' hprop
      exact hno ⟨t', by omega, w, hd⟩
    have hpropS : ∀ t₁ ≥ t + 1, (st t₁ p).prop ≠ none := fun t₁ ht₁ hn =>
      (hinv t₁ p).2.1 hn t (by omega) ⟨0, v, hprop⟩
    have hdecF : ∀ t₁, (st t₁ p).decided = false := fun t₁ => by
      cases hd : (st t₁ p).decided
      · rfl
      · obtain ⟨t', _, h⟩ := (hinv t₁ p).2.2.2.1 hd; exact absurd h (hnd t')
    -- `p` invokes its broadcast.
    have ⟨ti, m, hi⟩ : ∃ ti, IsInv ρ p ti := by
      apply Classical.byContradiction; intro hni
      obtain ⟨t', _, h | h⟩ := kbo_fair hevol hfair hnf (t + 1) (fun t₁ ht₁ => by
        have hiF : (st t₁ p).invoked = false := by
          cases h : (st t₁ p).invoked
          · rfl
          · obtain ⟨t', _, hh⟩ := (hinv t₁ p).2.2.1.1 h; exact absurd ⟨t', hh⟩ hni
        exact kboNext_ne_idle_inv hiF (hpropS t₁ ht₁))
      · exact hni ⟨t', h⟩
      · exact hnd t' h
    -- `p` self-delivers it.
    obtain ⟨td, _, hdel⟩ := hspec.1.2.2.2.1 ti p p m hnf hnf (ext_invoke hi)
    -- `p` eventually decides.
    obtain ⟨t', ht', h | h⟩ := kbo_fair hevol hfair hnf (td + ti + 1) (fun t₁ ht₁ => by
      have hiT : (st t₁ p).invoked = true := (hinv t₁ p).2.2.1.2 ⟨ti, by omega, m, hi⟩
      have hcS : (st t₁ p).cand ≠ none := fun hc =>
        (hinv t₁ p).2.2.2.2.1 hc td (by omega) ⟨p, m, deliver_of_ext hdel⟩
      exact kboNext_ne_idle_dec hiT (hdecF t₁) hcS)
    · obtain ⟨m', hm'⟩ := h
      have h1 := (hinvP hm').1
      rw [(hinv t' p).2.2.1.2 ⟨ti, by omega, m, hi⟩] at h1
      cases h1
    · exact hnd t' h

/-- **Consensus endpoint (`k = 1`).** Total Order Broadcast strictly solves consensus. -/
theorem totalOrder_solves_consensus (n : Nat) :
    SolvesKSAStrict (k := 1) (totalOrderSpec n BMsg) (kboToKSAImpl n) := by
  obtain ⟨hcs, hrun⟩ := kbo_solves_kSA_strict n 1
  exact ⟨hcs, fun ρ ⟨hsr, hadm, hwf, hu⟩ =>
    hrun ρ ⟨hsr, (kbo_one_iff_totalOrder n BMsg _).2 hadm, hwf, hu⟩⟩

/-- **Corollary 17 (mixed form).** For `1 < k < n`, `k`-BO Broadcast is not computationally
equivalent to `k`-set agreement. -/
theorem corollary17_kbo_not_equivalent_mixed {n k : Nat} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    ¬ EquivalentBroadcastKSAMixed n k (kboSpec n k BMsg) :=
  theorem16_no_symmetric_broadcast_char_kSA_mixed hk hkn _ (kbo_compositional n k BMsg)
    (kbo_contentNeutral n k BMsg)

/-- **Corollary 17.** For `1 < k < n`, `k`-BO Broadcast is not computationally equivalent to
`k`-set agreement. -/
theorem corollary17_kbo_not_equivalent {n k : Nat} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    ¬ EquivalentBroadcastKSA n k (kboSpec n k BMsg) :=
  theorem16_no_symmetric_broadcast_char_kSA hk hkn _ (kbo_compositional n k BMsg)
    (kbo_contentNeutral n k BMsg)

/-- **`k`-BO is not implementable from `k`-set agreement.** For `1 < k < n`, no algorithm
implements `kboSpec n k BMsg` in `CAMP_n[k-SA]`, since `kboToKSAImpl` would then make the two
equivalent. -/
theorem kbo_no_bimpl {n k : Nat} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    ¬ ∃ B : BImpl n, ImplementsBroadcast (k := k) (kboSpec n k BMsg) B := fun hB =>
  corollary17_kbo_not_equivalent_mixed hk hkn ⟨hB, ⟨kboToKSAImpl n, kbo_solves_kSA_strict n k⟩⟩

/-- Decode a step of the self-delivering solo lockstep trace: its process, message, activity, and
self-delivery tick. -/
private theorem solo_decode {n : Nat} {p : Fin n} {limit : Option Nat} {pay : Nat → Nat}
    {t : Nat} {q : Fin n} {a : BAction n BMsg}
    (h : (soloLockstepTrace n p true limit pay).steps t = some ⟨q, a⟩) :
    q = p ∧ a.msg = ⟨encodeProcSeq n p (t / 3), pay (t / 3)⟩ ∧
      (∀ K, limit = some K → t / 3 < K) ∧ (∀ f m, a = .deliver f m → t % 3 = 1) := by
  have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  cases limit with
  | none =>
    simp only [soloLockstepTrace] at h
    rcases hr with hr | hr | hr <;> simp [hr] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [BAction.msg, hr]
  | some K =>
    simp only [soloLockstepTrace] at h
    by_cases hK : t / 3 < K
    · rcases hr with hr | hr | hr <;> simp [hr, hK] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
        simp [BAction.msg, hr, hK]
    · simp [hK] at h

/-- Self-delivery step of round `s` of the self-delivering solo lockstep trace. -/
private theorem solo_at {n : Nat} {p : Fin n} {limit : Option Nat} {pay : Nat → Nat} {s : Nat}
    (hs : ∀ K, limit = some K → s < K) :
    (soloLockstepTrace n p true limit pay).steps (3 * s + 1) =
      some ⟨p, .deliver p ⟨encodeProcSeq n p s, pay s⟩⟩ := by
  have h1 : (3 * s + 1) / 3 = s := by omega
  have h2 : (3 * s + 1) % 3 = 1 := by omega
  cases limit with
  | none => simp [soloLockstepTrace, h1, h2]
  | some K => simp [soloLockstepTrace, h1, h2, hs K rfl]

/-- Solo lockstep traces satisfy `KBOOrdering k` for `1 ≤ k`: the earlier of any two broadcasts
precedes the later one at every process. -/
private theorem solo_kbo {n k : Nat} (hk : 1 ≤ k) (p : Fin n) (limit : Option Nat)
    (pay : Nat → Nat) : KBOOrdering k (soloLockstepTrace n p true limit pay) := by
  have hprec : ∀ s₁ s₂, s₁ < s₂ → (∀ K, limit = some K → s₂ < K) → ∀ q,
      (soloLockstepTrace n p true limit pay).PrecedesAt q
        ⟨encodeProcSeq n p s₁, pay s₁⟩ ⟨encodeProcSeq n p s₂, pay s₂⟩ := by
    intro s₁ s₂ hlt hact q t₂ f₂ h₂
    obtain ⟨rfl, hm, _, hd⟩ := solo_decode h₂
    have hm : (⟨encodeProcSeq n q s₂, pay s₂⟩ : BMsg) =
        ⟨encodeProcSeq n q (t₂ / 3), pay (t₂ / 3)⟩ := hm
    have hs := encodeProcSeq_left_inj q (congrArg TaggedMsg.id hm)
    have := hd _ _ rfl
    exact ⟨3 * s₁ + 1, q, by omega, solo_at fun K hK => Nat.lt_trans hlt (hact K hK)⟩
  have hdec : ∀ m, (soloLockstepTrace n p true limit pay).BroadcastIn m →
      ∃ s, m = ⟨encodeProcSeq n p s, pay s⟩ ∧ ∀ K, limit = some K → s < K := by
    rintro m ⟨t, q, h⟩
    obtain ⟨_, hm, hact, _⟩ := solo_decode h
    exact ⟨t / 3, hm, hact⟩
  have hne : ∀ s₁ s₂, s₁ ≠ s₂ →
      (⟨encodeProcSeq n p s₁, pay s₁⟩ : BMsg) ≠ ⟨encodeProcSeq n p s₂, pay s₂⟩ :=
    fun _ _ hne he => hne (encodeProcSeq_left_inj p (congrArg TaggedMsg.id he))
  intro l hnd hlen hbc
  match l, hnd, hlen, hbc with
  | [], _, h, _ => simp only [List.length_nil] at h; omega
  | [_], _, h, _ => simp only [List.length_cons, List.length_nil] at h; omega
  | a :: b :: _, hnd, _, hbc =>
    obtain ⟨sa, rfl, hacta⟩ := hdec a (hbc a (by simp))
    obtain ⟨sb, rfl, hactb⟩ := hdec b (hbc b (by simp))
    have hab : sa ≠ sb := by rintro rfl; simp at hnd
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact ⟨_, by simp, _, by simp, hne _ _ hab, hprec sa sb h hactb⟩
    · exact ⟨_, by simp, _, by simp, hne _ _ (Ne.symm hab), hprec sb sa h hacta⟩

/-- `k`-BO Broadcast (`1 ≤ k`) admits solo lockstep traces, in the self-delivery-first arm. -/
theorem kboSpec_admitsSoloLockstep {n k : Nat} (hk : 1 ≤ k) :
    AdmitsSoloLockstep (kboSpec n k BMsg) := by
  refine ⟨true, (fun h => nomatch h), fun _ β h hlock => ?_,
    fun p limit pay => ⟨?_, solo_kbo hk p limit pay⟩⟩
  · refine ⟨retimeSyncTrace_preserves_bc h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 hlock, ?_⟩
    classical
    intro l hnd hlen hbc
    have hbc₁ : ∀ m ∈ l, β.BroadcastIn m := by
      intro m hm
      obtain ⟨u, p, hu⟩ := hbc m hm
      obtain ⟨_, hi⟩ := retimeSyncTrace_invoke_iff.1 hu
      exact ⟨u / 2, p, hi⟩
    obtain ⟨m₁, hm₁, m₂, hm₂, hne, hprec⟩ := h.2 l hnd hlen hbc₁
    refine ⟨m₁, hm₁, m₂, hm₂, hne, fun p u₂ f₂ hu₂ => ?_⟩
    obtain ⟨_, hd₂⟩ := retimeSyncTrace_deliver_iff.1 hu₂
    obtain ⟨t₁, f₁, hlt, ht₁⟩ := hprec p (u₂ / 2) f₂ hd₂
    exact ⟨2 * t₁, f₁, by omega, retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using ht₁⟩⟩
  · -- Send-To-All admits the solo trace in the self-delivery-first arm, since `rrTrace` delivers
    -- before returning.
    have h1n : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
    obtain ⟨df, hrbd, _, hsolo⟩ := admitsSoloLockstep_of_implementsBroadcast (k := 1) (Nat.le_refl 1)
      (sendToAllSpec n BMsg) (sendToAllBImpl n) (sendToAllBImpl_implementsStrict n 1)
    cases df with
    | true => exact hsolo p limit pay
    | false =>
      exfalso
      have hv := rrTrace_valid (N := 1) h1n Nat.one_pos
      have hlt := hrbd rfl _ hv (3 * 0 + 2) (3 * 0 + 1) _ _
        (by rw [rrTrace_at (by decide) (by decide)]; rfl)
        (by rw [rrTrace_at (by decide) (by decide)]; rfl)
      omega

end KBOCorollary17

end PNP.GayMP24ImpossibilityAndKBOTheorem
