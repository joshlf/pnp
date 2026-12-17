/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24NSoloLemma14Core

/-!
# Suffix Admissibility Invariants for `γ_j^+` (`[E3]`)

Proves the suffix environment invariant (`SoloEnvPred`, `gammaFullEnv_inv`), unique non-faultiness
(`gammaPlus_nonFaulty_iff`), and send/receive admissibility (`gammaPlus_srAdmissible`) for the
repaired `Definition 4` execution `γ_j^+` constructed in `PNP.GayMP24NSoloLemma14Core`.
-/

set_option autoImplicit false

namespace PNP.GayMP24GammaPlusAdmissibleCore

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24AdversarialSchedulerCore
open PNP.GayMP24NSoloExistenceCore
open PNP.GayMP24NSoloLemma14Core

section GammaPlusAdmissible

private def soloStepEnv {n : Nat} (B : BImpl n) (p : Fin n)
    (ss : SoloSuffixState n B.State) (env : BEnvState n B.State) :
    BEnvState n B.State :=
  match ss.pendingKSADec with
  | some (ksa, val) =>
    { env with
      st := setAt env.st p (B.onKSADecide p (env.st p) ksa val)
      ksaDec := (p, ksa, val) :: env.ksaDec }
  | none =>
    if ss.parity = false then
      match ss.pendingSelf with
      | [] => env
      | (ps, msg) :: _ =>
        { env with
          st := setAt env.st p (B.onReceive p (env.st p) ps msg)
          recvdIds := msg.id :: env.recvdIds }
    else
      match B.nextStep p (env.st p) with
      | .idle => env
      | .internal nxt => { env with st := setAt env.st p nxt }
      | .send to pay nxt =>
        { env with
          st := setAt env.st p nxt
          sent := (p, to, ⟨ss.nextP2PId, pay⟩) :: env.sent
          sentIds := ss.nextP2PId :: env.sentIds }
      | .ksaPropose ksa val nxt =>
        { env with
          st := setAt env.st p nxt
          ksaProp := (p, ksa, val) :: env.ksaProp }
      | .bcastDeliver _ _ nxt => { env with st := setAt env.st p nxt }
      | .bcastReturn _ nxt =>
        { env with
          st := setAt env.st p nxt
          openInv := setAt env.openInv p none }

private def gammaFullEnv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (tS : Nat) (oReset : Option Nat) (j : Fin (k + 1)) :
    Nat → BEnvState n B.State
  | 0 => gammaPrefixEnv hkn hk N B oReset j tS
  | d + 1 =>
    soloStepEnv B (finInc hkn j) (runSoloSuffix hkn hk N B tS j d)
      (gammaFullEnv hkn hk N B tS oReset j d)

/-- Monotonicity of `nextP2PId` along the `γ_j^+` solo suffix execution. -/
theorem runSoloSuffix_nextP2PId_mono {n k : Nat} (hkn : k + 1 ≤ n)
    (hk : 2 ≤ k) (N : Nat) (B : BImpl n) (tS : Nat) (j : Fin (k + 1))
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    (runSoloSuffix hkn hk N B tS j d₁).nextP2PId ≤
      (runSoloSuffix hkn hk N B tS j d₂).nextP2PId := by
  induction d₂ with
  | zero =>
    have h0 : d₁ = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ d ih =>
    by_cases hlt : d₁ ≤ d
    · have hs : (runSoloSuffix hkn hk N B tS j d).nextP2PId ≤
          (runSoloSuffix hkn hk N B tS j (d + 1)).nextP2PId := by
        dsimp only [runSoloSuffix, soloStep]
        cases (runSoloSuffix hkn hk N B tS j d).pendingKSADec with
        | some _ => exact Nat.le_refl _
        | none =>
          by_cases hp : (runSoloSuffix hkn hk N B tS j d).parity = false
          · simp only [hp, ↓reduceIte]
            cases (runSoloSuffix hkn hk N B tS j d).pendingSelf <;> exact Nat.le_refl _
          · simp only [hp]
            cases B.nextStep (finInc hkn j) (runSoloSuffix hkn hk N B tS j d).st with
            | send to _ _ =>
              by_cases hto : (to == finInc hkn j) = true <;> simp [hto, Nat.le_succ]
            | _ => exact Nat.le_refl _
      exact Nat.le_trans (ih hlt) hs
    · have heq : d₁ = d + 1 := by omega
      subst heq; exact Nat.le_refl _

private theorem gammaFullEnv_mono {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (tS : Nat) (oReset : Option Nat) (j : Fin (k + 1))
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    let e₁ := gammaFullEnv hkn hk N B tS oReset j d₁
    let e₂ := gammaFullEnv hkn hk N B tS oReset j d₂
    (∀ e ∈ e₁.sent, e ∈ e₂.sent) ∧ (∀ r ∈ e₁.recvdIds, r ∈ e₂.recvdIds) ∧
    (∀ e ∈ e₁.ksaProp, e ∈ e₂.ksaProp) ∧ (∀ e ∈ e₁.ksaDec, e ∈ e₂.ksaDec) := by
  induction d₂ with
  | zero =>
    have h0 : d₁ = 0 := by omega
    subst h0; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | succ d ih =>
    by_cases hlt : d₁ ≤ d
    · obtain ⟨hs, hr, hp, hd⟩ := ih hlt
      have hst :
          (∀ e ∈ (gammaFullEnv hkn hk N B tS oReset j d).sent,
            e ∈ (gammaFullEnv hkn hk N B tS oReset j (d + 1)).sent) ∧
          (∀ r ∈ (gammaFullEnv hkn hk N B tS oReset j d).recvdIds,
            r ∈ (gammaFullEnv hkn hk N B tS oReset j (d + 1)).recvdIds) ∧
          (∀ e ∈ (gammaFullEnv hkn hk N B tS oReset j d).ksaProp,
            e ∈ (gammaFullEnv hkn hk N B tS oReset j (d + 1)).ksaProp) ∧
          (∀ e ∈ (gammaFullEnv hkn hk N B tS oReset j d).ksaDec,
            e ∈ (gammaFullEnv hkn hk N B tS oReset j (d + 1)).ksaDec) := by
        dsimp only [gammaFullEnv, soloStepEnv]
        cases (runSoloSuffix hkn hk N B tS j d).pendingKSADec with
        | some _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h,
            fun _ h => List.mem_cons_of_mem _ h⟩
        | none =>
          by_cases hp0 : (runSoloSuffix hkn hk N B tS j d).parity = false
          · simp only [hp0, ↓reduceIte]
            cases (runSoloSuffix hkn hk N B tS j d).pendingSelf with
            | nil => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
            | cons _ _ => exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h,
                fun _ h => h, fun _ h => h⟩
          · simp only [hp0]
            cases B.nextStep (finInc hkn j)
                ((gammaFullEnv hkn hk N B tS oReset j d).st (finInc hkn j)) with
            | send _ _ _ => exact ⟨fun _ h => List.mem_cons_of_mem _ h,
                fun _ h => h, fun _ h => h, fun _ h => h⟩
            | ksaPropose _ _ _ => exact ⟨fun _ h => h, fun _ h => h,
                fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
            | _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      exact ⟨fun e h => hst.1 e (hs e h), fun r h => hst.2.1 r (hr r h),
        fun e h => hst.2.2.1 e (hp e h), fun e h => hst.2.2.2 e (hd e h)⟩
    · have heq : d₁ = d + 1 := by omega
      subst heq; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

private structure SoloEnvPred {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (tS : Nat) (oReset : Option Nat) (j : Fin (k + 1)) (d : Nat)
    (ss : SoloSuffixState n B.State) (env : BEnvState n B.State) : Prop where
  reach : BEnvReachable k B env
  st_eq : env.st (finInc hkn j) = ss.st
  openInv_none : env.openInv (finInc hkn j) = none
  sentIds_lt : ∀ pid ∈ env.sentIds, pid < ss.nextP2PId
  sent_mem_ids : ∀ e ∈ env.sent, e.2.2.id ∈ env.sentIds
  rec_mem_ids : ∀ rid ∈ env.recvdIds, rid ∈ env.sentIds
  pend_spec : ∀ e ∈ ss.pendingSelf,
    e.1 = finInc hkn j ∧ e.2.id < ss.nextP2PId ∧
    (runSchedState hkn hk N B tS).nextP2PId ≤ e.2.id ∧
    (finInc hkn j, finInc hkn j, e.2) ∈ env.sent ∧ e.2.id ∉ env.recvdIds ∧
    ∃ d' < d, (soloStep n B (finInc hkn j) (runSoloSuffix hkn hk N B tS j d')).2 =
      some ⟨finInc hkn j, .send (finInc hkn j) e.2⟩
  pend_nodup : (ss.pendingSelf.map (·.2.id)).Nodup
  ksa_pend : match ss.pendingKSADec with
    | none => True
    | some (ksa, val) => (finInc hkn j, ksa, val) ∈ env.ksaProp ∧
      (∀ w', (finInc hkn j, ksa, w') ∉ env.ksaDec)
  ksaDec_proc : ∀ e ∈ env.ksaDec,
    e.1 = finInc hkn j ∨
      (j.val = k ∧ oReset ≠ none ∧ e.1 = finInc hkn ⟨k - 1, by omega⟩)

private abbrev SoloEnvInv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (tS : Nat) (oReset : Option Nat) (j : Fin (k + 1)) (d : Nat) : Prop :=
  SoloEnvPred hkn hk N B tS oReset j d
    (runSoloSuffix hkn hk N B tS j d) (gammaFullEnv hkn hk N B tS oReset j d)

private theorem gammaFullEnv_inv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) (d : Nat) :
    let tS := firstSuffixTick hkn hk N Spec B himpl
    let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
    SoloEnvInv hkn hk N B tS oReset j d := by
  intro tS oReset
  let pj := finInc hkn j
  let pk := finInc hkn ⟨k - 1, by omega⟩
  have hsafe := himpl.1
  have hphS := firstSuffixTick_spec hkn hk N Spec B himpl
  have hrkLe : ∀ t < tS, phaseRank (runSchedState hkn hk N B t).phase ≤ k :=
    fun _ hlt => phaseRank_le_k_before_firstSuffixTick hkn hk N Spec B himpl hlt
  induction d with
  | zero =>
    have hp := gammaPrefixEnv_inv hkn hk N B hsafe hphS hrkLe j tS (Nat.le_refl tS)
    have hopenS : (runSchedState hkn hk N B tS).openInv pj = none := by
      have hpv := (runSchedState_inv hkn hk N B hsafe tS).phase_inv
      rw [hphS] at hpv; exact hpv pj
    refine ⟨hp.1, ?_, ?_, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.1, (fun _ h => by cases h), List.nodup_nil, trivial,
      (fun e he => (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 e he).2)⟩
    · rw [gammaFullEnv, hp.2.1]; dsimp [gammaInfState, runSoloSuffix, initSoloSuffix]; simp
    · rw [gammaFullEnv, hp.2.2.1, hopenS]
  | succ d ih =>
    let env := gammaFullEnv hkn hk N B tS oReset j d
    let ss := runSoloSuffix hkn hk N B tS j d
    have hPendSame : ∀ e ∈ ss.pendingSelf, ss.pendingSelf = ss.pendingSelf →
        e.1 = pj ∧ e.2.id < ss.nextP2PId ∧ (runSchedState hkn hk N B tS).nextP2PId ≤ e.2.id ∧
        (pj, pj, e.2) ∈ env.sent ∧ e.2.id ∉ env.recvdIds ∧
        ∃ d' < d + 1, (soloStep n B pj (runSoloSuffix hkn hk N B tS j d')).2 =
          some ⟨pj, .send pj e.2⟩ := by
      intro e he _
      obtain ⟨h1, h2, h3, h4, h5, d', hd', hs'⟩ := ih.pend_spec e he
      exact ⟨h1, h2, h3, h4, h5, d', Nat.lt_succ_of_lt hd', hs'⟩
    change SoloEnvPred hkn hk N B tS oReset j (d + 1) (soloStep n B pj ss).1 (soloStepEnv B pj ss env)
    dsimp only [soloStep, soloStepEnv]
    cases hpkd : ss.pendingKSADec with
    | some kv =>
      rcases kv with ⟨ksa, val⟩
      obtain ⟨hpropSelf, hdecFresh⟩ := by have hk0 := ih.ksa_pend; rw [hpkd] at hk0; exact hk0
      have hAgree : DistinctCountAtMost
          (fun u => u = val ∨ ∃ q, (q, ksa, u) ∈ env.ksaDec) k := by
        cases hdPk : decidedAt env.ksaDec pk ksa with
        | none =>
          have hnone : ∀ w', (pk, ksa, w') ∉ env.ksaDec := fun w' hw' => by
            have hm := decidedAt_eq_some_of_mem hw'
              (fun w'' hw'' => (bEnvReachable_ksa_inv ih.reach).2.2 pk ksa w'' w' hw'' hw')
            rw [hdPk] at hm; cases hm
          have hle := distinctCountAtMost_of_subset
            (fun u => u = val ∨ ∃ q, (q, ksa, u) ∈ env.ksaDec) [val] (fun u hu => by
              rcases hu with rfl | ⟨q, hq⟩
              · exact List.mem_cons_self
              · rcases ih.ksaDec_proc (q, ksa, u) hq with hqp | ⟨_, _, hqk⟩
                · dsimp only at hqp; subst q; exact absurd hq (hdecFresh u)
                · dsimp only at hqk; subst q; exact absurd hq (hnone u))
          intro l hnd hp; exact Nat.le_trans (hle l hnd hp) (by simp; omega)
        | some wpk =>
          have hwpk : (pk, ksa, wpk) ∈ env.ksaDec := decidedAt_isSome_mem hdPk
          have hle := distinctCountAtMost_of_subset
            (fun u => u = val ∨ ∃ q, (q, ksa, u) ∈ env.ksaDec) [val, wpk] (fun u hu => by
              rcases hu with rfl | ⟨q, hq⟩
              · exact List.mem_cons_self
              · rcases ih.ksaDec_proc (q, ksa, u) hq with hqp | ⟨_, _, hqk⟩
                · dsimp only at hqp; subst q; exact absurd hq (hdecFresh u)
                · dsimp only at hqk; subst q
                  have huEq := (bEnvReachable_ksa_inv ih.reach).2.2 pk ksa u wpk hq hwpk
                  subst huEq; simp)
          intro l hnd hp; exact Nat.le_trans (hle l hnd hp) (by simp; exact hk)
      refine ⟨BEnvReachable.envKSADecide pj ksa val ih.reach ⟨val, hpropSelf⟩ hdecFresh
        ⟨pj, hpropSelf⟩ hAgree, ?_, ih.openInv_none, ih.sentIds_lt, ih.sent_mem_ids,
        ih.rec_mem_ids, (fun e he => hPendSame e he rfl), ih.pend_nodup, trivial, ?_⟩
      · dsimp only [pj, env, ss]; rw [setAt_self, ih.st_eq]
      · intro e he
        cases List.mem_cons.1 he with
        | inl h => subst h; exact Or.inl rfl
        | inr hr => exact ih.ksaDec_proc e hr
    | none =>
      by_cases hpar : ss.parity = false
      · simp only [hpar, ↓reduceIte]
        cases hps : ss.pendingSelf with
        | nil =>
          exact ⟨ih.reach, ih.st_eq, ih.openInv_none, ih.sentIds_lt, ih.sent_mem_ids,
            ih.rec_mem_ids, (fun _ h => by cases h), by simp, trivial, ih.ksaDec_proc⟩
        | cons hd rest =>
          rcases hd with ⟨ps, msg⟩
          have hhd := ih.pend_spec (ps, msg) (by rw [hps]; exact List.mem_cons_self)
          have hnd : (rest.map (·.2.id)).Nodup ∧ msg.id ∉ rest.map (·.2.id) := by
            have hn0 := ih.pend_nodup
            rw [hps, List.map_cons, List.nodup_cons] at hn0; exact ⟨hn0.2, hn0.1⟩
          have hpsEq : ps = pj := hhd.1
          have hreach' := BEnvReachable.envReceive ps pj msg ih.reach
            (by rw [hpsEq]; exact hhd.2.2.2.1) hhd.2.2.2.2.1
          refine ⟨hreach', ?_, ih.openInv_none, ih.sentIds_lt, ih.sent_mem_ids, ?_, ?_,
            hnd.1, trivial, ih.ksaDec_proc⟩
          · dsimp only [pj, env, ss]; rw [setAt_self, ih.st_eq]
          · intro rid hr
            cases List.mem_cons.1 hr with
            | inl h => subst h; exact ih.sent_mem_ids _ hhd.2.2.2.1
            | inr hr' => exact ih.rec_mem_ids rid hr'
          · intro e he
            have he0 := ih.pend_spec e (by rw [hps]; exact List.mem_cons_of_mem _ he)
            have hneId : e.2.id ≠ msg.id := fun h => hnd.2 (h ▸ List.mem_map.2 ⟨e, he, rfl⟩)
            refine ⟨he0.1, he0.2.1, he0.2.2.1, he0.2.2.2.1, ?_, ?_⟩
            · intro hm
              cases List.mem_cons.1 hm with
              | inl h => exact hneId h
              | inr hm' => exact he0.2.2.2.2.1 hm'
            · obtain ⟨d', hd', hs'⟩ := he0.2.2.2.2.2
              exact ⟨d', Nat.lt_succ_of_lt hd', hs'⟩
      · simp only [hpar, Bool.true_eq_false, ↓reduceIte]
        have hstMatch : B.nextStep pj (env.st pj) = B.nextStep pj ss.st := by rw [ih.st_eq]
        cases hns : B.nextStep pj (env.st pj) with
        | idle =>
          have hns' : B.nextStep pj ss.st = .idle := by rw [← hstMatch, hns]
          simp only [hns']
          exact ⟨ih.reach, ih.st_eq, ih.openInv_none, ih.sentIds_lt, ih.sent_mem_ids,
            ih.rec_mem_ids, (fun e he => hPendSame e he rfl), ih.pend_nodup,
            trivial, ih.ksaDec_proc⟩
        | internal nxt =>
          have hns' : B.nextStep pj ss.st = .internal nxt := by rw [← hstMatch, hns]
          simp only [hns']
          exact ⟨BEnvReachable.algInternal pj nxt ih.reach hns,
            (by dsimp only [pj]; rw [setAt_self]),
            ih.openInv_none, ih.sentIds_lt, ih.sent_mem_ids, ih.rec_mem_ids,
            (fun e he => hPendSame e he rfl), ih.pend_nodup, trivial, ih.ksaDec_proc⟩
        | send to pay nxt =>
          have hns' : B.nextStep pj ss.st = .send to pay nxt := by rw [← hstMatch, hns]
          simp only [hns']
          have hNotSent : ss.nextP2PId ∉ env.sentIds := fun hm => by
            have := ih.sentIds_lt _ hm; dsimp only [ss] at *; omega
          have hreach' := BEnvReachable.algSend pj to pay ss.nextP2PId nxt ih.reach hns hNotSent
          have hbase : (runSchedState hkn hk N B tS).nextP2PId ≤ ss.nextP2PId := by
            simpa [ss, runSoloSuffix, initSoloSuffix] using
              runSoloSuffix_nextP2PId_mono hkn hk N B tS j (Nat.zero_le d)
          by_cases hto : (to == pj) = true
          · have htoEq : to = pj := beq_iff_eq.1 hto
            subst to; simp only [beq_self_eq_true, ↓reduceIte]
            have hNotMemMap : ss.nextP2PId ∉ ss.pendingSelf.map (·.2.id) := fun hm => by
              rw [List.mem_map] at hm; obtain ⟨e, he, hid⟩ := hm
              have hlt := (ih.pend_spec e he).2.1; dsimp only [ss] at *; omega
            refine ⟨hreach', (by dsimp only [pj]; rw [setAt_self]), ih.openInv_none, ?_, ?_, ?_, ?_, ?_,
              trivial, ih.ksaDec_proc⟩
            · intro pid hp
              cases List.mem_cons.1 hp with
              | inl h => subst h; simp
              | inr hr => exact Nat.lt_of_lt_of_le (ih.sentIds_lt pid hr) (Nat.le_succ _)
            · intro e he
              cases List.mem_cons.1 he with
              | inl h => subst h; exact List.mem_cons_self
              | inr hr => exact List.mem_cons_of_mem _ (ih.sent_mem_ids e hr)
            · intro rid hr; exact List.mem_cons_of_mem _ (ih.rec_mem_ids rid hr)
            · intro e he
              rw [List.mem_append, List.mem_singleton] at he
              rcases he with hr | rfl
              · obtain ⟨h1, h2, h3, h4, h5, d', hd', hs'⟩ := ih.pend_spec e hr
                exact ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.le_succ _), h3,
                  List.mem_cons_of_mem _ h4, h5, d', Nat.lt_succ_of_lt hd', hs'⟩
              · refine ⟨rfl, Nat.lt_succ_self _, hbase, List.mem_cons_self,
                  fun hr => hNotSent (ih.rec_mem_ids _ hr), d, Nat.lt_succ_self _, ?_⟩
                have hsEmit : (soloStep n B pj ss).2 =
                    some ⟨pj, .send pj ⟨ss.nextP2PId, pay⟩⟩ := by
                  dsimp only [soloStep]; rw [hpkd]
                  simp only [hpar, Bool.true_eq_false, ↓reduceIte, hns', beq_self_eq_true]
                exact hsEmit
            · rw [List.map_append, List.map_singleton, List.nodup_append]
              refine ⟨ih.pend_nodup, (by simp : ([ss.nextP2PId] : List Nat).Nodup),
                fun a ha b hb hEq => ?_⟩
              rw [List.mem_singleton] at hb; subst hb; subst hEq; exact hNotMemMap ha
          · have htoF : (to == pj) = false := Bool.eq_false_iff.2 hto
            simp only [htoF, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hreach', (by dsimp only [pj]; rw [setAt_self]), ih.openInv_none, ?_, ?_, ?_, ?_,
              ih.pend_nodup, trivial, ih.ksaDec_proc⟩
            · intro pid hp
              cases List.mem_cons.1 hp with
              | inl h => subst h; exact Nat.lt_succ_self _
              | inr hr => exact Nat.lt_of_lt_of_le (ih.sentIds_lt pid hr) (Nat.le_succ _)
            · intro e he
              cases List.mem_cons.1 he with
              | inl h => subst h; exact List.mem_cons_self
              | inr hr => exact List.mem_cons_of_mem _ (ih.sent_mem_ids e hr)
            · intro rid hr; exact List.mem_cons_of_mem _ (ih.rec_mem_ids rid hr)
            · intro e he
              obtain ⟨h1, h2, h3, h4, h5, d', hd', hs'⟩ := hPendSame e he rfl
              exact ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.le_succ _), h3,
                List.mem_cons_of_mem _ h4, h5, d', hd', hs'⟩
        | ksaPropose ksa val nxt =>
          have hns' : B.nextStep pj ss.st = .ksaPropose ksa val nxt := by rw [← hstMatch, hns]
          simp only [hns']
          have hFreshProp := (hsafe env ih.reach pj).1 ksa val nxt hns
          have hFreshDec : ∀ w', (pj, ksa, w') ∉ env.ksaDec := fun w' hm => by
            obtain ⟨v, hv⟩ := (bEnvReachable_ksa_inv ih.reach).1 pj ksa w' hm
            exact hFreshProp v hv
          exact ⟨BEnvReachable.algKSAPropose pj ksa val nxt ih.reach hns hFreshProp,
            (by dsimp only [pj]; rw [setAt_self]), ih.openInv_none, ih.sentIds_lt, ih.sent_mem_ids,
            ih.rec_mem_ids, (fun e he => hPendSame e he rfl), ih.pend_nodup,
            ⟨List.mem_cons_self, hFreshDec⟩, ih.ksaDec_proc⟩
        | bcastDeliver sender msg nxt =>
          have hns' : B.nextStep pj ss.st = .bcastDeliver sender msg nxt := by rw [← hstMatch, hns]
          simp only [hns']
          exact ⟨BEnvReachable.algBcastDeliver pj sender msg nxt ih.reach hns,
            (by dsimp only [pj]; rw [setAt_self]), ih.openInv_none, ih.sentIds_lt, ih.sent_mem_ids,
            ih.rec_mem_ids, (fun e he => hPendSame e he rfl), ih.pend_nodup,
            trivial, ih.ksaDec_proc⟩
        | bcastReturn msg nxt =>
          have hopen := (hsafe env ih.reach pj).2 msg nxt hns
          rw [ih.openInv_none] at hopen; cases hopen

private theorem soloStep_never_bcastInvoke_or_Return {n k : Nat} (hkn : k + 1 ≤ n)
    (hk : 2 ≤ k) (N : Nat) (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) (d : Nat) :
    let tS := firstSuffixTick hkn hk N Spec B himpl
    let act := (soloStep n B (finInc hkn j) (runSoloSuffix hkn hk N B tS j d)).2
    (∀ q m, act ≠ some ⟨q, .bcastInvoke m⟩) ∧ (∀ q m, act ≠ some ⟨q, .bcastReturn m⟩) := by
  intro tS act
  have hinv := gammaFullEnv_inv hkn hk N Spec B himpl j d
  let pj := finInc hkn j
  dsimp only [act, soloStep]
  cases hpkd : (runSoloSuffix hkn hk N B tS j d).pendingKSADec with
  | some _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | none =>
    by_cases hpar : (runSoloSuffix hkn hk N B tS j d).parity = false
    · simp only [hpar, ↓reduceIte]
      cases hps : (runSoloSuffix hkn hk N B tS j d).pendingSelf with
      | nil => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      | cons _ _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · simp only [hpar, Bool.true_eq_false, ↓reduceIte]
      cases hns : B.nextStep pj (runSoloSuffix hkn hk N B tS j d).st with
      | bcastReturn msg nxt =>
        rw [← hinv.st_eq] at hns
        have hopen := (himpl.1 _ hinv.reach pj).2 msg nxt hns
        rw [hinv.openInv_none] at hopen; cases hopen
      | idle => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      | internal _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      | send to _ _ =>
        dsimp only [pj] at hns
        by_cases hto : (to == finInc hkn j) = true
        · simp only [hto, ↓reduceIte]
          exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        · have htoF : (to == finInc hkn j) = false := Bool.eq_false_iff.2 hto
          simp only [htoF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      | ksaPropose _ _ _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      | bcastDeliver _ _ _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem firstSuffixTick_pos {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    0 < firstSuffixTick hkn hk N Spec B himpl := by
  cases h0 : firstSuffixTick hkn hk N Spec B himpl with
  | zero =>
    have hph := firstSuffixTick_spec hkn hk N Spec B himpl
    rw [h0] at hph; simp [runSchedState, initSchedState] at hph
  | succ _ => exact Nat.zero_lt_succ _

private theorem keepPrefixStep_prefix_closed {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (j : Fin (k + 1)) (oReset : Option Nat) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    {p : Fin n} {a₁ a₂ : CAMPAction n}
    (hkeep : keepPrefixStep hkn hk j oReset t₂ ⟨p, a₂⟩ = true) :
    keepPrefixStep hkn hk j oReset t₁ ⟨p, a₁⟩ = true := by
  dsimp only [keepPrefixStep] at hkeep ⊢
  by_cases hlt : j.val < k
  · simp only [hlt, ↓reduceIte] at hkeep ⊢; exact hkeep
  · simp only [hlt, ↓reduceIte] at hkeep ⊢
    cases ho : oReset with
    | none => rw [ho] at hkeep; exact hkeep
    | some tR =>
      rw [ho] at hkeep
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkeep ⊢
      rcases hkeep with ⟨hltR, hpk⟩ | hpj
      · exact Or.inl ⟨Nat.lt_of_le_of_lt hle hltR, hpk⟩
      · exact Or.inr hpj

/-- In `γ_j^+`, process `p_j = finInc hkn j` is the unique non-faulty process (`[E3]`). -/
theorem gammaPlus_nonFaulty_iff {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) (q : Fin n) :
    NonFaulty (gammaPlusTrace hkn hk N Spec B himpl j) q ↔ q = finInc hkn j := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let pj := finInc hkn j
  constructor
  · intro hnf
    obtain ⟨t', ht', s, hs, hq⟩ := hnf tS
    have hge : ¬ (t' < tS) := by omega
    dsimp only [gammaPlusTrace, gammaPlusFrom] at hs
    rw [ite_eq_right_iff.2 (fun h => absurd h hge)] at hs
    have hproc : s.proc = pj := by
      change (soloStep n B pj (runSoloSuffix hkn hk N B tS j (t' - tS))).2 = some s at hs
      dsimp only [soloStep] at hs
      cases hpkd : (runSoloSuffix hkn hk N B tS j (t' - tS)).pendingKSADec with
      | some _ => rw [hpkd] at hs; injection hs with hEq; exact hEq ▸ rfl
      | none =>
        rw [hpkd] at hs
        by_cases hpar : (runSoloSuffix hkn hk N B tS j (t' - tS)).parity = false
        · simp only [hpar, ↓reduceIte] at hs
          cases hps : (runSoloSuffix hkn hk N B tS j (t' - tS)).pendingSelf with
          | nil => rw [hps] at hs; cases hs
          | cons _ _ => rw [hps] at hs; injection hs with hEq; exact hEq ▸ rfl
        · simp only [hpar, Bool.true_eq_false, ↓reduceIte] at hs
          cases hns : B.nextStep pj (runSoloSuffix hkn hk N B tS j (t' - tS)).st with
          | send to _ _ =>
            by_cases hto : (to == pj) = true
            · simp only [hns, hto, ↓reduceIte, Option.some.injEq] at hs; cases hs; rfl
            · have htoF : (to == pj) = false := Bool.eq_false_iff.2 hto
              simp only [hns, htoF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
              cases hs; rfl
          | _ => rw [hns] at hs; injection hs with hEq; exact hEq ▸ rfl
    exact hq.symm.trans hproc
  · rintro rfl t
    let d := max t tS - tS
    have hge : ¬ (tS + d < tS) := by omega
    dsimp only [gammaPlusTrace, gammaPlusFrom]
    rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl]
    cases hpkd : (runSoloSuffix hkn hk N B tS j d).pendingKSADec with
    | some kv =>
      refine ⟨tS + d, by omega, ⟨pj, .ksaDecide kv.1 kv.2⟩, ?_, rfl⟩
      rw [ite_eq_right_iff.2 (fun h => absurd h hge), show tS + d - tS = d from by omega]
      dsimp only [soloStep]; rw [hpkd]
    | none =>
      by_cases hpar : (runSoloSuffix hkn hk N B tS j d).parity = false
      · cases hps : (runSoloSuffix hkn hk N B tS j d).pendingSelf with
        | nil =>
          have hnxt : (runSoloSuffix hkn hk N B tS j (d + 1)).pendingKSADec = none ∧
              (runSoloSuffix hkn hk N B tS j (d + 1)).parity = true := by
            dsimp only [runSoloSuffix, soloStep]; rw [hpkd]; simp [hpar, hps]
          refine ⟨tS + (d + 1), by omega, ?_⟩
          rw [ite_eq_right_iff.2 (fun h => absurd h (by omega : ¬ (tS + (d + 1) < tS))),
            show tS + (d + 1) - tS = d + 1 from by omega]
          dsimp only [soloStep]; rw [hnxt.1]; simp only [hnxt.2, Bool.true_eq_false, ↓reduceIte]
          cases B.nextStep (finInc hkn j) (runSoloSuffix hkn hk N B tS j (d + 1)).st with
          | send to _ _ =>
            by_cases hto : (to == finInc hkn j) = true
            · exact ⟨_, by simp only [hto, ↓reduceIte]; rfl, rfl⟩
            · have htoF : (to == finInc hkn j) = false := Bool.eq_false_iff.2 hto
              exact ⟨_, by simp only [htoF, Bool.false_eq_true, ↓reduceIte]; rfl, rfl⟩
          | _ => exact ⟨_, rfl, rfl⟩
        | cons hd _ =>
          refine ⟨tS + d, by omega, ⟨pj, .receive hd.1 hd.2⟩, ?_, rfl⟩
          rw [ite_eq_right_iff.2 (fun h => absurd h hge), show tS + d - tS = d from by omega]
          dsimp only [soloStep]; rw [hpkd]; simp only [hpar, ↓reduceIte, hps, pj]
      · refine ⟨tS + d, by omega, ?_⟩
        rw [ite_eq_right_iff.2 (fun h => absurd h hge), show tS + d - tS = d from by omega]
        dsimp only [soloStep]; rw [hpkd]; simp only [hpar, Bool.true_eq_false, ↓reduceIte]
        cases B.nextStep (finInc hkn j) (runSoloSuffix hkn hk N B tS j d).st with
        | send to _ _ =>
          by_cases hto : (to == finInc hkn j) = true
          · exact ⟨_, by simp only [hto, ↓reduceIte]; rfl, rfl⟩
          · have htoF : (to == finInc hkn j) = false := Bool.eq_false_iff.2 hto
            exact ⟨_, by simp only [htoF, Bool.false_eq_true, ↓reduceIte]; rfl, rfl⟩
        | _ => exact ⟨_, rfl, rfl⟩

private theorem soloStep_pop_pendingSelf {n : Nat} (B : BImpl n) (pj : Fin n)
    (ss : SoloSuffixState n B.State) (hpkd : ss.pendingKSADec = none)
    (hpar : ss.parity = false) {idx : Nat} {ps : Fin n} {msg : P2PMsg}
    (hidx : ss.pendingSelf[idx]? = some (ps, msg)) :
    (idx = 0 ∧ (soloStep n B pj ss).2 = some ⟨pj, .receive ps msg⟩) ∨
    (∃ idx' < idx, (soloStep n B pj ss).1.pendingSelf[idx']? = some (ps, msg)) := by
  dsimp only [soloStep]
  rw [hpkd]; simp only [hpar, ↓reduceIte]
  cases hps : ss.pendingSelf with
  | nil => rw [hps] at hidx; cases hidx
  | cons hd rest =>
    rw [hps] at hidx
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx
      subst hidx; exact Or.inl ⟨rfl, rfl⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hidx
      exact Or.inr ⟨idx', Nat.lt_succ_self _, hidx⟩

private theorem soloStep_of_some {n : Nat} (B : BImpl n) (p : Fin n)
    (ss : SoloSuffixState n B.State) {ksa val : Nat}
    (hpkd : ss.pendingKSADec = some (ksa, val)) :
    (soloStep n B p ss).1 =
      { ss with st := B.onKSADecide p ss.st ksa val, pendingKSADec := none, parity := false } := by
  unfold soloStep; split <;> simp_all

private theorem soloStep_of_odd_step {n : Nat} (B : BImpl n) (p : Fin n)
    (ss : SoloSuffixState n B.State) (hpkd : ss.pendingKSADec = none)
    (hpar : ss.parity = true) :
    (soloStep n B p ss).1 =
      match B.nextStep p ss.st with
      | .idle => { ss with parity := false }
      | .internal nxt => { ss with st := nxt, parity := false }
      | .send to pay nxt =>
        if to == p then
          { ss with
            st := nxt
            nextP2PId := ss.nextP2PId + 1
            parity := false
            pendingSelf := ss.pendingSelf ++ [(p, ⟨ss.nextP2PId, pay⟩)] }
        else
          { ss with st := nxt, nextP2PId := ss.nextP2PId + 1, parity := false }
      | .ksaPropose ksa val nxt => { ss with st := nxt, pendingKSADec := some (ksa, val) }
      | .bcastDeliver _ _ nxt => { ss with st := nxt, parity := false }
      | .bcastReturn _ nxt => { ss with st := nxt, parity := false } := by
  unfold soloStep; split
  · simp_all
  · split
    · simp_all
    · cases B.nextStep p ss.st <;> (first | rfl | (dsimp only; split <;> rfl))

private theorem soloStep_pendingSelf_eventually_receive_aux {n k : Nat} (hkn : k + 1 ≤ n)
    (hk : 2 ≤ k) (N : Nat) (B : BImpl n) (tS : Nat) (j : Fin (k + 1)) :
    ∀ (bound idx d : Nat) (ps : Fin n) (msg : P2PMsg), idx ≤ bound →
      (runSoloSuffix hkn hk N B tS j d).pendingSelf[idx]? = some (ps, msg) →
      ∃ d' ≥ d, (soloStep n B (finInc hkn j) (runSoloSuffix hkn hk N B tS j d')).2 =
        some ⟨finInc hkn j, .receive ps msg⟩ := by
  intro bound
  induction bound with
  | zero =>
    intro idx d ps msg hle hidx
    have h0 : idx = 0 := by omega
    subst h0
    let pj := finInc hkn j
    let ss := runSoloSuffix hkn hk N B tS j d
    have hstep0 : ∀ d1, (runSoloSuffix hkn hk N B tS j d1).pendingKSADec = none →
        (runSoloSuffix hkn hk N B tS j d1).parity = false →
        (runSoloSuffix hkn hk N B tS j d1).pendingSelf[0]? = some (ps, msg) →
        d ≤ d1 → ∃ d' ≥ d, (soloStep n B pj (runSoloSuffix hkn hk N B tS j d')).2 =
          some ⟨pj, .receive ps msg⟩ := by
      intro d1 hk1 hp1 hi1 hle1
      rcases soloStep_pop_pendingSelf B pj _ hk1 hp1 hi1 with ⟨_, hrec⟩ | ⟨idx', hlt', _⟩
      · exact ⟨d1, hle1, hrec⟩
      · omega
    cases hpkd : ss.pendingKSADec with
    | some kv =>
      have hn1 : runSoloSuffix hkn hk N B tS j (d + 1) =
          { ss with
            st := B.onKSADecide pj ss.st kv.1 kv.2
            pendingKSADec := none
            parity := false } := by
        change (soloStep n B pj ss).1 = _; exact soloStep_of_some B pj ss hpkd
      exact hstep0 (d + 1) (by rw [hn1]) (by rw [hn1]) (by rw [hn1]; exact hidx) (Nat.le_succ d)
    | none =>
      by_cases hpar : ss.parity = false
      · exact hstep0 d hpkd hpar hidx (Nat.le_refl d)
      · have hparT : ss.parity = true := by cases h : ss.parity <;> simp_all
        cases hns : B.nextStep pj ss.st with
        | ksaPropose ksa val nxt =>
          have hn1 : runSoloSuffix hkn hk N B tS j (d + 1) =
              { ss with st := nxt, pendingKSADec := some (ksa, val) } := by
            change (soloStep n B pj ss).1 = _
            rw [soloStep_of_odd_step B pj ss hpkd hparT, hns]
          have hn2 : runSoloSuffix hkn hk N B tS j (d + 2) =
              { ss with
                st := B.onKSADecide pj nxt ksa val
                pendingKSADec := none
                parity := false } := by
            change (soloStep n B pj (runSoloSuffix hkn hk N B tS j (d + 1))).1 = _
            rw [hn1, soloStep_of_some B pj _ rfl]
          exact hstep0 (d + 2) (by rw [hn2]) (by rw [hn2])
            (by rw [hn2]; exact hidx) (by omega)
        | send to pay nxt =>
          by_cases hto : (to == pj) = true
          · have hlen : 0 < ss.pendingSelf.length :=
              Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at hidx; cases hidx
            have hn1 : (runSoloSuffix hkn hk N B tS j (d + 1)).pendingKSADec = none ∧
                (runSoloSuffix hkn hk N B tS j (d + 1)).parity = false ∧
                (runSoloSuffix hkn hk N B tS j (d + 1)).pendingSelf =
                  ss.pendingSelf ++ [(pj, ⟨ss.nextP2PId, pay⟩)] := by
              change (soloStep n B pj ss).1.pendingKSADec = none ∧
                (soloStep n B pj ss).1.parity = false ∧ (soloStep n B pj ss).1.pendingSelf = _
              rw [soloStep_of_odd_step B pj ss hpkd hparT, hns]
              simp only [hto, ↓reduceIte]; exact ⟨hpkd, trivial, trivial⟩
            exact hstep0 (d + 1) hn1.1 hn1.2.1
              (by rw [hn1.2.2, List.getElem?_append_left hlen]; exact hidx) (Nat.le_succ d)
          · have htoF : (to == pj) = false := Bool.eq_false_iff.2 hto
            have hn1 : (runSoloSuffix hkn hk N B tS j (d + 1)).pendingKSADec = none ∧
                (runSoloSuffix hkn hk N B tS j (d + 1)).parity = false ∧
                (runSoloSuffix hkn hk N B tS j (d + 1)).pendingSelf = ss.pendingSelf := by
              change (soloStep n B pj ss).1.pendingKSADec = none ∧
                (soloStep n B pj ss).1.parity = false ∧ (soloStep n B pj ss).1.pendingSelf = _
              rw [soloStep_of_odd_step B pj ss hpkd hparT, hns]
              simp only [htoF, Bool.false_eq_true, ↓reduceIte]; exact ⟨hpkd, trivial, trivial⟩
            exact hstep0 (d + 1) hn1.1 hn1.2.1 (hn1.2.2 ▸ hidx) (Nat.le_succ d)
        | idle | internal _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
          have hn1 : (runSoloSuffix hkn hk N B tS j (d + 1)).pendingKSADec = none ∧
              (runSoloSuffix hkn hk N B tS j (d + 1)).parity = false ∧
              (runSoloSuffix hkn hk N B tS j (d + 1)).pendingSelf = ss.pendingSelf := by
            change (soloStep n B pj ss).1.pendingKSADec = none ∧
              (soloStep n B pj ss).1.parity = false ∧ (soloStep n B pj ss).1.pendingSelf = _
            rw [soloStep_of_odd_step B pj ss hpkd hparT, hns]; exact ⟨hpkd, rfl, rfl⟩
          exact hstep0 (d + 1) hn1.1 hn1.2.1 (hn1.2.2 ▸ hidx) (Nat.le_succ d)
  | succ bound ih =>
    intro idx d ps msg hle hidx
    let pj := finInc hkn j
    let ss := runSoloSuffix hkn hk N B tS j d
    have hstep1 : ∀ d1, (runSoloSuffix hkn hk N B tS j d1).pendingKSADec = none →
        (runSoloSuffix hkn hk N B tS j d1).parity = false →
        (runSoloSuffix hkn hk N B tS j d1).pendingSelf[idx]? = some (ps, msg) →
        d ≤ d1 → ∃ d' ≥ d, (soloStep n B pj (runSoloSuffix hkn hk N B tS j d')).2 =
          some ⟨pj, .receive ps msg⟩ := by
      intro d1 hk1 hp1 hi1 hle1
      rcases soloStep_pop_pendingSelf B pj _ hk1 hp1 hi1 with ⟨_, hrec⟩ | ⟨idx', hlt', hi'⟩
      · exact ⟨d1, hle1, hrec⟩
      · obtain ⟨d', hd', hr'⟩ := ih idx' (d1 + 1) ps msg (by omega) hi'
        exact ⟨d', by omega, hr'⟩
    cases hpkd : ss.pendingKSADec with
    | some kv =>
      have hn1 : runSoloSuffix hkn hk N B tS j (d + 1) =
          { ss with
            st := B.onKSADecide pj ss.st kv.1 kv.2
            pendingKSADec := none
            parity := false } := by
        change (soloStep n B pj ss).1 = _; exact soloStep_of_some B pj ss hpkd
      exact hstep1 (d + 1) (by rw [hn1]) (by rw [hn1]) (by rw [hn1]; exact hidx) (Nat.le_succ d)
    | none =>
      by_cases hpar : ss.parity = false
      · exact hstep1 d hpkd hpar hidx (Nat.le_refl d)
      · have hparT : ss.parity = true := by cases h : ss.parity <;> simp_all
        cases hns : B.nextStep pj ss.st with
        | ksaPropose ksa val nxt =>
          have hn1 : runSoloSuffix hkn hk N B tS j (d + 1) =
              { ss with st := nxt, pendingKSADec := some (ksa, val) } := by
            change (soloStep n B pj ss).1 = _
            rw [soloStep_of_odd_step B pj ss hpkd hparT, hns]
          have hn2 : runSoloSuffix hkn hk N B tS j (d + 2) =
              { ss with
                st := B.onKSADecide pj nxt ksa val
                pendingKSADec := none
                parity := false } := by
            change (soloStep n B pj (runSoloSuffix hkn hk N B tS j (d + 1))).1 = _
            rw [hn1, soloStep_of_some B pj _ rfl]
          exact hstep1 (d + 2) (by rw [hn2]) (by rw [hn2])
            (by rw [hn2]; exact hidx) (by omega)
        | send to pay nxt =>
          by_cases hto : (to == pj) = true
          · have hlen : idx < ss.pendingSelf.length :=
              Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at hidx; cases hidx
            have hn1 : (runSoloSuffix hkn hk N B tS j (d + 1)).pendingKSADec = none ∧
                (runSoloSuffix hkn hk N B tS j (d + 1)).parity = false ∧
                (runSoloSuffix hkn hk N B tS j (d + 1)).pendingSelf =
                  ss.pendingSelf ++ [(pj, ⟨ss.nextP2PId, pay⟩)] := by
              change (soloStep n B pj ss).1.pendingKSADec = none ∧
                (soloStep n B pj ss).1.parity = false ∧ (soloStep n B pj ss).1.pendingSelf = _
              rw [soloStep_of_odd_step B pj ss hpkd hparT, hns]
              simp only [hto, ↓reduceIte]; exact ⟨hpkd, trivial, trivial⟩
            exact hstep1 (d + 1) hn1.1 hn1.2.1
              (by rw [hn1.2.2, List.getElem?_append_left hlen]; exact hidx) (Nat.le_succ d)
          · have htoF : (to == pj) = false := Bool.eq_false_iff.2 hto
            have hn1 : (runSoloSuffix hkn hk N B tS j (d + 1)).pendingKSADec = none ∧
                (runSoloSuffix hkn hk N B tS j (d + 1)).parity = false ∧
                (runSoloSuffix hkn hk N B tS j (d + 1)).pendingSelf = ss.pendingSelf := by
              change (soloStep n B pj ss).1.pendingKSADec = none ∧
                (soloStep n B pj ss).1.parity = false ∧ (soloStep n B pj ss).1.pendingSelf = _
              rw [soloStep_of_odd_step B pj ss hpkd hparT, hns]
              simp only [htoF, Bool.false_eq_true, ↓reduceIte]; exact ⟨hpkd, trivial, trivial⟩
            exact hstep1 (d + 1) hn1.1 hn1.2.1 (hn1.2.2 ▸ hidx) (Nat.le_succ d)
        | idle | internal _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
          have hn1 : (runSoloSuffix hkn hk N B tS j (d + 1)).pendingKSADec = none ∧
              (runSoloSuffix hkn hk N B tS j (d + 1)).parity = false ∧
              (runSoloSuffix hkn hk N B tS j (d + 1)).pendingSelf = ss.pendingSelf := by
            change (soloStep n B pj ss).1.pendingKSADec = none ∧
              (soloStep n B pj ss).1.parity = false ∧ (soloStep n B pj ss).1.pendingSelf = _
            rw [soloStep_of_odd_step B pj ss hpkd hparT, hns]; exact ⟨hpkd, rfl, rfl⟩
          exact hstep1 (d + 1) hn1.1 hn1.2.1 (hn1.2.2 ▸ hidx) (Nat.le_succ d)

private theorem soloStep_pendingSelf_eventually_receive {n k : Nat} (hkn : k + 1 ≤ n)
    (hk : 2 ≤ k) (N : Nat) (B : BImpl n) (tS : Nat) (j : Fin (k + 1)) :
    ∀ (idx d : Nat) (ps : Fin n) (msg : P2PMsg),
      (runSoloSuffix hkn hk N B tS j d).pendingSelf[idx]? = some (ps, msg) →
      ∃ d' ≥ d, (soloStep n B (finInc hkn j) (runSoloSuffix hkn hk N B tS j d')).2 =
        some ⟨finInc hkn j, .receive ps msg⟩ :=
  fun idx d ps msg hidx =>
    soloStep_pendingSelf_eventually_receive_aux hkn hk N B tS j idx idx d ps msg
      (Nat.le_refl idx) hidx

/-- Every step performed by process `finInc hkn j` is retained by `keepPrefixStep`. -/
theorem keepPrefixStep_self {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (j : Fin (k + 1)) (oReset : Option Nat) (t : Nat) (a : CAMPAction n) :
    keepPrefixStep hkn hk j oReset t ⟨finInc hkn j, a⟩ = true := by
  dsimp only [keepPrefixStep]
  split
  · simp
  · cases oReset <;> simp

private theorem schedStep_selfRecv_snd {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (s : SchedState n k B.State) (i : Fin (k + 1)) (msg : P2PMsg)
    (hph : s.phase = .selfRecv i msg) :
    (schedStep hkn hk N B s).2 = some ⟨finInc hkn i, .receive (finInc hkn i) msg⟩ := by
  unfold schedStep; rw [hph]

private theorem schedStep_loopKSADecide_act {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (s : SchedState n k B.State) (i : Fin (k + 1)) (ksa val : Nat)
    (hph : s.phase = .loopKSADecide i ksa val) :
    ∃ w, (schedStep hkn hk N B s).2 = some ⟨finInc hkn i, .ksaDecide ksa w⟩ := by
  have hif : ∀ {α β : Type} (c : Prop) [Decidable c] (a b : α) (y : β),
      (if c then (a, y) else (b, y)).2 = y := fun {α β} c _ a b y => by split <;> rfl
  unfold schedStep; rw [hph]; dsimp only
  exact ⟨_, hif _ _ _ _⟩

/-- `γ_j^+` satisfies `SRAdmissible` (`[E3]`). -/
theorem gammaPlus_srAdmissible {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) :
    SRAdmissible (gammaPlusTrace hkn hk N Spec B himpl j) := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
  let pj := finInc hkn j
  let pk := finInc hkn ⟨k - 1, by omega⟩
  have hsafe := himpl.1
  have hphS := firstSuffixTick_spec hkn hk N Spec B himpl
  have hrkLe : ∀ t < tS, phaseRank (runSchedState hkn hk N B t).phase ≤ k :=
    fun _ hlt => phaseRank_le_k_before_firstSuffixTick hkn hk N Spec B himpl hlt
  have hcover := prefix_reset_cover hkn hk N B hsafe hphS hrkLe
  refine ⟨?_, ?_, ?_⟩
  · intro t pr ps msg hrec
    dsimp only [gammaPlusTrace, gammaPlusFrom] at hrec
    rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
      show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at hrec
    by_cases hlt : t < tS
    · simp only [hlt, ↓reduceIte] at hrec
      cases hα : alphaPlusTrace hkn hk N B t with
      | none => rw [hα] at hrec; cases hrec
      | some stp =>
        rw [hα] at hrec
        by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
        · simp only [hkp, ↓reduceIte, Option.some.injEq] at hrec
          rw [hrec] at hα hkp
          obtain ⟨ts, hts, hsend⟩ := alphaPlus_srValidity hkn hk N B hsafe t pr ps msg hα
          have hkeepTs : keepPrefixStep hkn hk j oReset ts ⟨ps, .send pr msg⟩ = true := by
            rcases alphaPlus_receive_cases_before_suffix hkn hk N B (hrkLe t hlt) hα with
              ⟨hphD, hprK, hpsPk⟩ | rfl
            · obtain ⟨tR, hoEq, hltR⟩ : ∃ tR, oReset = some tR ∧ t < tR := by
                cases ho : oReset with
                | none => exact absurd hphD ((hcover.1 ho).1 t (Nat.le_of_lt hlt))
                | some tR => exact ⟨tR, rfl, (hcover.2 tR ho).2.2.1 t (Nat.le_of_lt hlt) hphD⟩
              dsimp only [keepPrefixStep] at hkp ⊢
              have hjk : j.val = k := by
                by_cases hltj : j.val < k
                · simp only [hltj, ↓reduceIte, beq_iff_eq] at hkp
                  have hinj := congrArg Fin.val (finInc_inj hkn (hprK.symm.trans hkp))
                  dsimp at hinj; omega
                · have := j.isLt; omega
              have hnk : ¬ (j.val < k) := by omega
              have hltTs : ts < tR := Nat.lt_trans hts hltR
              rw [hoEq]; simp [hnk, hpsPk, hltTs]
            · exact keepPrefixStep_prefix_closed hkn hk j oReset (Nat.le_of_lt hts) hkp
          refine ⟨ts, hts, ?_⟩
          dsimp only [gammaPlusTrace, gammaPlusFrom]
          rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
            show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
          simp only [Nat.lt_trans hts hlt, ↓reduceIte, hsend, hkeepTs]
        · simp [hkp] at hrec
    · rw [ite_eq_right_iff.2 (fun h => absurd h hlt)] at hrec
      have hinv := gammaFullEnv_inv hkn hk N Spec B himpl j (t - tS)
      dsimp only [soloStep] at hrec
      cases hpkd : (runSoloSuffix hkn hk N B tS j (t - tS)).pendingKSADec with
      | some _ => rw [hpkd] at hrec; cases hrec
      | none =>
        rw [hpkd] at hrec
        by_cases hpar : (runSoloSuffix hkn hk N B tS j (t - tS)).parity = false
        · simp only [hpar, ↓reduceIte] at hrec
          cases hps : (runSoloSuffix hkn hk N B tS j (t - tS)).pendingSelf with
          | nil => rw [hps] at hrec; cases hrec
          | cons hd rest =>
            rw [hps] at hrec; simp only [Option.some.injEq] at hrec
            have hpEq : pj = pr := congrArg CAMPStep.proc hrec
            have haEq : CAMPAction.receive hd.1 hd.2 = .receive ps msg := congrArg CAMPStep.act hrec
            injection haEq with hpsEq hmEq
            have hhd := hinv.pend_spec hd (by rw [hps]; exact List.mem_cons_self)
            obtain ⟨d', hd', hs'⟩ := hhd.2.2.2.2.2
            refine ⟨tS + d', by omega, ?_⟩
            dsimp only [gammaPlusTrace, gammaPlusFrom]
            rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
              ← hpEq, ← hpsEq, ← hmEq, hhd.1]
            simp only [show ¬ (tS + d' < tS) from by omega, ↓reduceIte,
              show tS + d' - tS = d' from by omega]; exact hs'
        · simp only [hpar, Bool.true_eq_false, ↓reduceIte] at hrec
          cases hns : B.nextStep (finInc hkn j) (runSoloSuffix hkn hk N B tS j (t - tS)).st with
          | send to _ _ =>
            rw [hns] at hrec
            by_cases hto : (to == finInc hkn j) = true
            · simp only [hto, ↓reduceIte] at hrec; cases hrec
            · have htoF : (to == finInc hkn j) = false := Bool.eq_false_iff.2 hto
              simp only [htoF, Bool.false_eq_true, ↓reduceIte] at hrec; cases hrec
          | idle | internal _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
            rw [hns] at hrec; cases hrec
  · intro t₁ t₂ pr ps₁ ps₂ msg h₁ h₂
    have hpref : ∀ t p ps m, t < tS →
        gammaPlusTrace hkn hk N Spec B himpl j t = some ⟨p, .receive ps m⟩ →
        alphaPlusTrace hkn hk N B t = some ⟨p, .receive ps m⟩ ∧
        m.id < (runSchedState hkn hk N B tS).nextP2PId := by
      intro t p ps m hlt ht
      dsimp only [gammaPlusTrace, gammaPlusFrom] at ht
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at ht
      simp only [hlt, ↓reduceIte] at ht
      cases hα : alphaPlusTrace hkn hk N B t with
      | none => rw [hα] at ht; cases ht
      | some stp =>
        rw [hα] at ht
        by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
        · simp only [hkp, ↓reduceIte, Option.some.injEq] at ht; rw [ht] at hα ⊢
          have hr := (runSchedState_summary hkn hk N B hsafe t).recv_spec p ps m hα
          have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t + 1 ≤ tS)).2.2.2.1 _ hr.2.2
          exact ⟨rfl, (runSchedState_inv hkn hk N B hsafe tS).recvdIds_lt _ hm⟩
        · simp [hkp] at ht
    have hsuf : ∀ t p ps m, ¬ (t < tS) →
        gammaPlusTrace hkn hk N Spec B himpl j t = some ⟨p, .receive ps m⟩ →
        (runSchedState hkn hk N B tS).nextP2PId ≤ m.id ∧
        m.id ∉ (gammaFullEnv hkn hk N B tS oReset j (t - tS)).recvdIds ∧
        m.id ∈ (gammaFullEnv hkn hk N B tS oReset j (t - tS + 1)).recvdIds := by
      intro t p ps m hge ht
      dsimp only [gammaPlusTrace, gammaPlusFrom] at ht
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        ite_eq_right_iff.2 (fun h => absurd h hge)] at ht
      have hinv := gammaFullEnv_inv hkn hk N Spec B himpl j (t - tS)
      dsimp only [soloStep] at ht
      cases hpkd : (runSoloSuffix hkn hk N B tS j (t - tS)).pendingKSADec with
      | some _ => rw [hpkd] at ht; cases ht
      | none =>
        rw [hpkd] at ht
        by_cases hpar : (runSoloSuffix hkn hk N B tS j (t - tS)).parity = false
        · simp only [hpar, ↓reduceIte] at ht
          cases hps : (runSoloSuffix hkn hk N B tS j (t - tS)).pendingSelf with
          | nil => rw [hps] at ht; cases ht
          | cons hd rest =>
            rw [hps] at ht; simp only [Option.some.injEq] at ht
            have haEq : CAMPAction.receive hd.1 hd.2 = .receive ps m := congrArg CAMPStep.act ht
            injection haEq with _ hmEq
            have hhd := hinv.pend_spec hd (by rw [hps]; exact List.mem_cons_self)
            refine ⟨hmEq ▸ hhd.2.2.1, hmEq ▸ hhd.2.2.2.2.1, ?_⟩
            dsimp only [gammaFullEnv, soloStepEnv]
            rw [hpkd]; simp only [hpar, ↓reduceIte, hps]
            rw [← hmEq]; exact List.mem_cons_self
        · simp only [hpar, Bool.true_eq_false, ↓reduceIte] at ht
          cases hns : B.nextStep (finInc hkn j) (runSoloSuffix hkn hk N B tS j (t - tS)).st with
          | send to _ _ =>
            rw [hns] at ht
            by_cases hto : (to == finInc hkn j) = true
            · simp only [hto, ↓reduceIte] at ht; cases ht
            · have htoF : (to == finInc hkn j) = false := Bool.eq_false_iff.2 hto
              simp only [htoF, Bool.false_eq_true, ↓reduceIte] at ht; cases ht
          | idle | internal _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
            rw [hns] at ht; cases ht
    by_cases hlt1 : t₁ < tS <;> by_cases hlt2 : t₂ < tS
    · exact alphaPlus_srNoDuplication hkn hk N B hsafe t₁ t₂ pr ps₁ ps₂ msg
        (hpref t₁ pr ps₁ msg hlt1 h₁).1 (hpref t₂ pr ps₂ msg hlt2 h₂).1
    · have ha := (hpref t₁ pr ps₁ msg hlt1 h₁).2
      have hb := (hsuf t₂ pr ps₂ msg hlt2 h₂).1
      omega
    · have ha := (hsuf t₁ pr ps₁ msg hlt1 h₁).1
      have hb := (hpref t₂ pr ps₂ msg hlt2 h₂).2
      omega
    · rcases Nat.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · have hsub : ∀ {a b psa psb}, a < b → ¬ (a < tS) → ¬ (b < tS) →
            gammaPlusTrace hkn hk N Spec B himpl j a = some ⟨pr, .receive psa msg⟩ →
            gammaPlusTrace hkn hk N Spec B himpl j b = some ⟨pr, .receive psb msg⟩ → False := by
          intro a b psa psb hltab hgea hgeb ha hb
          have hin := (hsuf a pr psa msg hgea ha).2.2
          have hnot := (hsuf b pr psb msg hgeb hb).2.1
          have hmono := (gammaFullEnv_mono hkn hk N B tS oReset j (by omega : a - tS + 1 ≤ b - tS)).2.1
          exact hnot (hmono _ hin)
        exact False.elim (hsub hlt hlt1 hlt2 h₁ h₂)
      · rfl
      · have hsub : ∀ {a b psa psb}, a < b → ¬ (a < tS) → ¬ (b < tS) →
            gammaPlusTrace hkn hk N Spec B himpl j a = some ⟨pr, .receive psa msg⟩ →
            gammaPlusTrace hkn hk N Spec B himpl j b = some ⟨pr, .receive psb msg⟩ → False := by
          intro a b psa psb hltab hgea hgeb ha hb
          have hin := (hsuf a pr psa msg hgea ha).2.2
          have hnot := (hsuf b pr psb msg hgeb hb).2.1
          have hmono := (gammaFullEnv_mono hkn hk N B tS oReset j (by omega : a - tS + 1 ≤ b - tS)).2.1
          exact hnot (hmono _ hin)
        exact False.elim (hsub hgt hlt2 hlt1 h₂ h₁)
  · intro t ps pr m hnf hs
    have hprEq : pr = pj := (gammaPlus_nonFaulty_iff hkn hk N Spec B himpl j pr).1 hnf
    subst hprEq
    dsimp only [gammaPlusTrace, gammaPlusFrom] at hs
    rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
      show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at hs
    by_cases hlt : t < tS
    · simp only [hlt, ↓reduceIte] at hs
      cases hα : alphaPlusTrace hkn hk N B t with
      | none => rw [hα] at hs; cases hs
      | some stp =>
        rw [hα] at hs
        by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
        · simp only [hkp, ↓reduceIte, Option.some.injEq] at hs; rw [hs] at hα hkp
          by_cases hsame : ps = pj
          · subst hsame
            let s := runSchedState hkn hk N B t
            have hα' : (schedStep hkn hk N B s).2 = some ⟨pj, .send pj m⟩ := hα
            have hrk := hrkLe t hlt
            cases hph : s.phase with
            | loopStep i0 =>
              have hkc : ∃ m0, (runSchedState hkn hk N B (t + 1)).phase = .selfRecv i0 m0 ∧
                  alphaPlusTrace hkn hk N B (t + 1) = some ⟨finInc hkn i0, .receive (finInc hkn i0) m0⟩ ∧
                  finInc hkn i0 = pj ∧ m0 = m := by
                simp only [schedStep, hph] at hα'
                by_cases hc : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = true
                · simp only [hc, ↓reduceIte] at hα'
                  by_cases hn : s.localDel < (N : Int)
                  · simp only [hn, ↓reduceIte, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα'
                  · simp only [hn, ↓reduceIte] at hα'; simp at hα'
                · have hcf : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = false :=
                    Bool.eq_false_iff.2 hc
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hα'
                  cases hns : B.nextStep (finInc hkn i0) (s.bState (finInc hkn i0)) with
                  | send to pay nxt =>
                    simp only [hns] at hα'
                    have htoEq : to = finInc hkn i0 := by
                      by_cases hts : (to == finInc hkn i0) = true
                      · simp only [hts, ↓reduceIte, Option.some.injEq] at hα'
                        have hp0 : finInc hkn i0 = pj := congrArg CAMPStep.proc hα'
                        have ha0 := congrArg CAMPStep.act hα'
                        injection ha0 with hto' _; exact hto'.trans hp0.symm
                      · have htsF : (to == finInc hkn i0) = false := Bool.eq_false_iff.2 hts
                        simp only [htsF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hα'
                        have hp0 : finInc hkn i0 = pj := congrArg CAMPStep.proc hα'
                        have ha0 := congrArg CAMPStep.act hα'
                        injection ha0 with hto' _; exact hto'.trans hp0.symm
                    have htsT : (to == finInc hkn i0) = true := beq_iff_eq.2 htoEq
                    simp only [htsT, ↓reduceIte, Option.some.injEq] at hα'
                    have hp0 : finInc hkn i0 = pj := congrArg CAMPStep.proc hα'
                    have ha0 := congrArg CAMPStep.act hα'
                    injection ha0 with _ hm0
                    refine ⟨⟨s.nextP2PId, pay⟩, ?_, ?_, hp0, hm0⟩
                    · change (schedStep hkn hk N B s).1.phase = _
                      simp [schedStep, hph, hcf, hns, htsT]
                    · have hph1 : (schedStep hkn hk N B s).1.phase =
                          .selfRecv i0 ⟨s.nextP2PId, pay⟩ := by
                        simp [schedStep, hph, hcf, hns, htsT]
                      exact schedStep_selfRecv_snd hkn hk N B _ i0 _ hph1
                  | _ => simp only [hns, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα'
              obtain ⟨m0, hph1, hrec1, hp1, hm1⟩ := hkc
              have hlt1 : t + 1 < tS := by
                by_cases hlt1' : t + 1 < tS
                · exact hlt1'
                · exfalso; have heq1 : t + 1 = tS := by omega
                  rw [heq1, hphS] at hph1; cases hph1
              have hkp1 : keepPrefixStep hkn hk j oReset (t + 1) ⟨pj, .receive pj m⟩ = true :=
                keepPrefixStep_self hkn hk j oReset (t + 1) (.receive pj m)
              refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
              dsimp only [gammaPlusTrace, gammaPlusFrom]
              rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
                show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
              simp only [hlt1, ↓reduceIte]
              rw [← hp1, ← hm1] at hkp1 ⊢; rw [hrec1]; simp only [hkp1, ↓reduceIte]
            | selfRecv _ _ => simp [schedStep, hph] at hα'
            | loopKSADecide i0 ksa0 val0 =>
              obtain ⟨w0, hw0⟩ := schedStep_loopKSADecide_act hkn hk N B s i0 ksa0 val0 hph
              rw [hw0] at hα'; injection hα' with h0; cases congrArg CAMPStep.act h0
            | drainL23 =>
              simp only [schedStep, hph] at hα'
              cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
                  e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
                  s.pendingP2P with
              | none => simp [hpop] at hα'
              | some yr =>
                rcases yr with ⟨⟨_, _, _⟩, _⟩; simp only [hpop] at hα'
                injection hα' with h0; cases congrArg CAMPStep.act h0
            | suffixStep _ => rw [hph] at hrk; simp [phaseRank] at hrk; omega
            | suffixKSADecide _ _ _ _ => rw [hph] at hrk; simp [phaseRank] at hrk; omega
          · have hoR : ∃ tR, oReset = some tR ∧ t < tR ∧ j.val = k ∧ ps = pk := by
              dsimp only [keepPrefixStep] at hkp
              by_cases hltj : j.val < k
              · simp only [hltj, ↓reduceIte, beq_iff_eq] at hkp; exact absurd hkp hsame
              · simp only [hltj, ↓reduceIte] at hkp
                cases ho : oReset with
                | none => rw [ho] at hkp; simp only [beq_iff_eq] at hkp; exact absurd hkp hsame
                | some tR =>
                  rw [ho] at hkp
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hkp
                  rcases hkp with ⟨hltR, hps⟩ | hps
                  · exact ⟨tR, rfl, hltR, (by have := j.isLt; omega), hps⟩
                  · exact absurd hps hsame
            obtain ⟨tR, hoEq, hltR, hjk, hpsPk⟩ := hoR
            have hpjPk1 : pj = finInc hkn ⟨k, Nat.lt_succ_self k⟩ :=
              congrArg (finInc hkn) (Fin.ext hjk)
            obtain ⟨t_rec, htrLt, hrec⟩ := reset_drains_all_pk_pk1_before hkn hk N B hsafe
              (t := tS) hoEq hltR (hpsPk ▸ hpjPk1 ▸ hα)
            have htrLtS : t_rec < tS := Nat.lt_of_lt_of_le htrLt (hcover.2 tR hoEq).1
            have hltTrec : t < t_rec := by
              obtain ⟨t', hlt', hs'⟩ := alphaPlus_srValidity hkn hk N B hsafe t_rec
                (finInc hkn ⟨k, Nat.lt_succ_self k⟩) pk m hrec
              rw [alphaPlus_send_id_unique hkn hk N B hsafe hs' (hpsPk ▸ hpjPk1 ▸ hα)] at hlt'
              exact hlt'
            have hkpRec : keepPrefixStep hkn hk j oReset t_rec ⟨pj, .receive ps m⟩ = true :=
              keepPrefixStep_self hkn hk j oReset t_rec (.receive ps m)
            refine ⟨t_rec, hltTrec, ?_⟩
            dsimp only [gammaPlusTrace, gammaPlusFrom]
            rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
              show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
            simp only [htrLtS, ↓reduceIte]
            dsimp only [pk] at hpsPk; rw [← hpsPk, ← hpjPk1] at hrec
            rw [hrec]; simp only [hkpRec, ↓reduceIte]
        · simp [hkp] at hs
    · rw [ite_eq_right_iff.2 (fun h => absurd h hlt)] at hs
      let d := t - tS
      have hs' : (soloStep n B pj (runSoloSuffix hkn hk N B tS j d)).2 = some ⟨ps, .send pj m⟩ := hs
      have hpend : ∃ idx : Nat,
          (runSoloSuffix hkn hk N B tS j (d + 1)).pendingSelf[idx]? = some (pj, m) ∧
          ps = pj := by
        dsimp only [runSoloSuffix, soloStep, pj] at hs' ⊢
        cases hpkd : (runSoloSuffix hkn hk N B tS j d).pendingKSADec with
        | some _ => rw [hpkd] at hs'; cases hs'
        | none =>
          rw [hpkd] at hs'
          by_cases hpar : (runSoloSuffix hkn hk N B tS j d).parity = false
          · simp only [hpar, ↓reduceIte] at hs'
            cases hps : (runSoloSuffix hkn hk N B tS j d).pendingSelf <;> rw [hps] at hs' <;> cases hs'
          · simp only [hpar, Bool.true_eq_false, ↓reduceIte] at hs' ⊢
            cases hns : B.nextStep (finInc hkn j) (runSoloSuffix hkn hk N B tS j d).st with
            | send to pay nxt =>
              rw [hns] at hs'
              have hprocAct : finInc hkn j = ps ∧ to = finInc hkn j ∧
                  (⟨(runSoloSuffix hkn hk N B tS j d).nextP2PId, pay⟩ : P2PMsg) = m := by
                by_cases hto' : (to == finInc hkn j) = true
                · simp only [hto', ↓reduceIte, Option.some.injEq] at hs'
                  have hp0 : finInc hkn j = ps := congrArg CAMPStep.proc hs'
                  have ha0 := congrArg CAMPStep.act hs'
                  injection ha0 with hto hm; exact ⟨hp0, hto, hm⟩
                · have htoF : (to == finInc hkn j) = false := Bool.eq_false_iff.2 hto'
                  simp only [htoF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs'
                  have hp0 : finInc hkn j = ps := congrArg CAMPStep.proc hs'
                  have ha0 := congrArg CAMPStep.act hs'
                  injection ha0 with hto hm; exact ⟨hp0, hto, hm⟩
              rcases hprocAct with ⟨hp0, hto, hm⟩
              have htoT : (to == finInc hkn j) = true := beq_iff_eq.2 hto
              simp only [htoT, ↓reduceIte]
              refine ⟨(runSoloSuffix hkn hk N B tS j d).pendingSelf.length, ?_, hp0.symm⟩
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, ← hm]; rfl
            | idle | internal _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
              rw [hns] at hs'; cases hs'
      obtain ⟨idx, hidx, hpsPj⟩ := hpend
      obtain ⟨d', hd', hrec⟩ :=
        soloStep_pendingSelf_eventually_receive hkn hk N B tS j idx (d + 1) pj m hidx
      refine ⟨tS + d', by omega, ?_⟩
      dsimp only [gammaPlusTrace, gammaPlusFrom]
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl]
      simp only [show ¬ (tS + d' < tS) from by omega, ↓reduceIte,
        show tS + d' - tS = d' from by omega]
      rw [hpsPj]; exact hrec

private theorem mem_gammaFullEnv_ksaProp_exists {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) :
    let tS := firstSuffixTick hkn hk N Spec B himpl
    let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
    ∀ d q ksa v, (q, ksa, v) ∈ (gammaFullEnv hkn hk N B tS oReset j d).ksaProp →
      ∃ tp < tS + d, gammaPlusTrace hkn hk N Spec B himpl j tp = some ⟨q, .ksaPropose ksa v⟩ := by
  intro tS oReset
  have hpre : ∀ t q ksa v, (q, ksa, v) ∈ (gammaPrefixEnv hkn hk N B oReset j t).ksaProp →
      ∃ tp < t, alphaPlusTrace hkn hk N B tp = some ⟨q, .ksaPropose ksa v⟩ ∧
        keepPrefixStep hkn hk j oReset tp ⟨q, .ksaPropose ksa v⟩ = true := by
    intro t
    induction t with
    | zero => intro _ _ _ h; cases h
    | succ t ih =>
      intro q ksa v hmem
      dsimp only [gammaPrefixEnv] at hmem
      cases hα : alphaPlusTrace hkn hk N B t with
      | none =>
        rw [hα] at hmem
        obtain ⟨tp, hlt, ha, hk'⟩ := ih q ksa v hmem
        exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩
      | some stp =>
        rcases stp with ⟨p0, a0⟩
        rw [hα] at hmem
        by_cases hkp : keepPrefixStep hkn hk j oReset t ⟨p0, a0⟩ = true
        · simp only [hkp, ↓reduceIte] at hmem
          cases a0 with
          | ksaPropose ksa0 v0 =>
            cases List.mem_cons.1 hmem with
            | inl h =>
              rcases h with ⟨rfl, rfl, rfl⟩
              exact ⟨t, Nat.lt_succ_self t, hα, hkp⟩
            | inr hr =>
              obtain ⟨tp, hlt, ha, hk'⟩ := ih q ksa v hr
              exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩
          | localStep =>
            dsimp only at hmem
            cases hns : B.nextStep p0 ((gammaPrefixEnv hkn hk N B oReset j t).st p0) with
            | internal _ | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _
            | bcastReturn _ _ =>
              rw [hns] at hmem
              obtain ⟨tp, hlt, ha, hk'⟩ := ih q ksa v hmem
              exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩
          | bcastInvoke _ | receive _ _ | ksaDecide _ _
          | send _ _ | bcastDeliver _ _ | bcastReturn _ =>
            dsimp only at hmem
            obtain ⟨tp, hlt, ha, hk'⟩ := ih q ksa v hmem
            exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩
        · have hkpF : keepPrefixStep hkn hk j oReset t ⟨p0, a0⟩ = false := Bool.eq_false_iff.2 hkp
          simp only [hkpF, Bool.false_eq_true, ↓reduceIte] at hmem
          obtain ⟨tp, hlt, ha, hk'⟩ := ih q ksa v hmem
          exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩
  intro d
  induction d with
  | zero =>
    intro q ksa v hmem
    obtain ⟨tp, hlt, ha, hk'⟩ := hpre tS q ksa v hmem
    exact ⟨tp, hlt, by dsimp only [gammaPlusTrace, gammaPlusFrom]; simp [hlt, ha, hk', tS, oReset]⟩
  | succ d ih =>
    intro q ksa v hmem
    have hinv := gammaFullEnv_inv hkn hk N Spec B himpl j d
    dsimp only [gammaFullEnv, soloStepEnv] at hmem
    cases hpkd : (runSoloSuffix hkn hk N B tS j d).pendingKSADec with
    | some _ =>
      rw [hpkd] at hmem
      obtain ⟨tp, hlt, hp⟩ := ih q ksa v hmem
      exact ⟨tp, Nat.lt_succ_of_lt hlt, hp⟩
    | none =>
      rw [hpkd] at hmem
      by_cases hpar : (runSoloSuffix hkn hk N B tS j d).parity = false
      · simp only [hpar, ↓reduceIte] at hmem
        cases hps : (runSoloSuffix hkn hk N B tS j d).pendingSelf with
        | nil =>
          rw [hps] at hmem; obtain ⟨tp, hlt, hp⟩ := ih q ksa v hmem
          exact ⟨tp, Nat.lt_succ_of_lt hlt, hp⟩
        | cons _ _ =>
          rw [hps] at hmem; obtain ⟨tp, hlt, hp⟩ := ih q ksa v hmem
          exact ⟨tp, Nat.lt_succ_of_lt hlt, hp⟩
      · simp only [hpar, Bool.true_eq_false, ↓reduceIte] at hmem
        have hstEq : (gammaFullEnv hkn hk N B tS oReset j d).st (finInc hkn j) =
            (runSoloSuffix hkn hk N B tS j d).st := hinv.st_eq
        rw [hstEq] at hmem
        cases hns : B.nextStep (finInc hkn j) (runSoloSuffix hkn hk N B tS j d).st with
        | ksaPropose ksa0 v0 nxt =>
          rw [hns] at hmem
          cases List.mem_cons.1 hmem with
          | inl h =>
            cases h
            refine ⟨tS + d, by omega, ?_⟩
            dsimp only [gammaPlusTrace, gammaPlusFrom]
            rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl]
            rw [ite_eq_right_iff.2 (fun h => absurd h (by omega : ¬ (tS + d < tS))),
              show tS + d - tS = d from by omega]
            dsimp only [soloStep]
            rw [hpkd]; simp only [hpar, Bool.true_eq_false, ↓reduceIte, hns]
          | inr hr =>
            obtain ⟨tp, hlt, hp⟩ := ih q ksa v hr
            exact ⟨tp, Nat.lt_succ_of_lt hlt, hp⟩
        | _ =>
          rw [hns] at hmem
          obtain ⟨tp, hlt, hp⟩ := ih q ksa v hmem
          exact ⟨tp, Nat.lt_succ_of_lt hlt, hp⟩

private theorem gammaPrefixEnv_mono {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (oReset : Option Nat) (j : Fin (k + 1)) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    let e₁ := gammaPrefixEnv hkn hk N B oReset j t₁
    let e₂ := gammaPrefixEnv hkn hk N B oReset j t₂
    (∀ e ∈ e₁.sent, e ∈ e₂.sent) ∧ (∀ r ∈ e₁.recvdIds, r ∈ e₂.recvdIds) ∧
    (∀ e ∈ e₁.ksaProp, e ∈ e₂.ksaProp) ∧ (∀ e ∈ e₁.ksaDec, e ∈ e₂.ksaDec) := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | succ t ih =>
    by_cases hlt : t₁ ≤ t
    · obtain ⟨hs, hr, hp, hd⟩ := ih hlt
      have hstep :
          (∀ e ∈ (gammaPrefixEnv hkn hk N B oReset j t).sent,
            e ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).sent) ∧
          (∀ r ∈ (gammaPrefixEnv hkn hk N B oReset j t).recvdIds,
            r ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).recvdIds) ∧
          (∀ e ∈ (gammaPrefixEnv hkn hk N B oReset j t).ksaProp,
            e ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).ksaProp) ∧
          (∀ e ∈ (gammaPrefixEnv hkn hk N B oReset j t).ksaDec,
            e ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).ksaDec) := by
        dsimp only [gammaPrefixEnv]
        cases alphaPlusTrace hkn hk N B t with
        | none => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
        | some stp =>
          rcases stp with ⟨p0, a0⟩
          by_cases hkp : keepPrefixStep hkn hk j oReset t ⟨p0, a0⟩ = true
          · simp only [hkp, ↓reduceIte]
            cases a0 with
            | bcastInvoke _ | bcastDeliver _ _ | bcastReturn _ =>
              exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
            | receive _ _ =>
              exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h⟩
            | ksaDecide _ _ =>
              exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
            | localStep =>
              dsimp only
              cases B.nextStep p0 ((gammaPrefixEnv hkn hk N B oReset j t).st p0) <;>
                exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
            | send _ _ =>
              exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h, fun _ h => h⟩
            | ksaPropose _ _ =>
              exact ⟨fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
          · simp only [hkp, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      exact ⟨fun e h => hstep.1 e (hs e h), fun r h => hstep.2.1 r (hr r h),
        fun e h => hstep.2.2.1 e (hp e h), fun e h => hstep.2.2.2 e (hd e h)⟩
    · have heq : t₁ = t + 1 := by omega
      subst heq; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem mem_gammaPrefixEnv_ksaProp_exists {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (B : BImpl n) (oReset : Option Nat) (j : Fin (k + 1)) :
    ∀ t q ksa v, (q, ksa, v) ∈ (gammaPrefixEnv hkn hk N B oReset j t).ksaProp →
      ∃ tp < t, alphaPlusTrace hkn hk N B tp = some ⟨q, .ksaPropose ksa v⟩ ∧
        keepPrefixStep hkn hk j oReset tp ⟨q, .ksaPropose ksa v⟩ = true
  | 0, _, _, _, h => by cases h
  | t + 1, q, ksa, v, hmem => by
    dsimp only [gammaPrefixEnv] at hmem
    cases hα : alphaPlusTrace hkn hk N B t with
    | none =>
      rw [hα] at hmem
      obtain ⟨tp, hlt, ha, hk'⟩ := mem_gammaPrefixEnv_ksaProp_exists hkn hk N B oReset j t q ksa v hmem
      exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩
    | some stp =>
      rcases stp with ⟨p0, a0⟩
      rw [hα] at hmem
      by_cases hkp : keepPrefixStep hkn hk j oReset t ⟨p0, a0⟩ = true
      · simp only [hkp, ↓reduceIte] at hmem
        cases a0 with
        | ksaPropose ksa0 v0 =>
          cases List.mem_cons.1 hmem with
          | inl h =>
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨t, Nat.lt_succ_self t, hα, hkp⟩
          | inr hr =>
            obtain ⟨tp, hlt, ha, hk'⟩ := mem_gammaPrefixEnv_ksaProp_exists hkn hk N B oReset j t q ksa v hr
            exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩
        | localStep =>
          dsimp only at hmem
          cases hns : B.nextStep p0 ((gammaPrefixEnv hkn hk N B oReset j t).st p0) with
          | internal _ | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _
          | bcastReturn _ _ =>
            rw [hns] at hmem
            obtain ⟨tp, hlt, ha, hk'⟩ := mem_gammaPrefixEnv_ksaProp_exists hkn hk N B oReset j t q ksa v hmem
            exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩
        | bcastInvoke _ | receive _ _ | ksaDecide _ _
        | send _ _ | bcastDeliver _ _ | bcastReturn _ =>
          dsimp only at hmem
          obtain ⟨tp, hlt, ha, hk'⟩ := mem_gammaPrefixEnv_ksaProp_exists hkn hk N B oReset j t q ksa v hmem
          exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩
      · have hkpF : keepPrefixStep hkn hk j oReset t ⟨p0, a0⟩ = false := Bool.eq_false_iff.2 hkp
        simp only [hkpF, Bool.false_eq_true, ↓reduceIte] at hmem
        obtain ⟨tp, hlt, ha, hk'⟩ := mem_gammaPrefixEnv_ksaProp_exists hkn hk N B oReset j t q ksa v hmem
        exact ⟨tp, Nat.lt_succ_of_lt hlt, ha, hk'⟩

private theorem step_mem_gammaPrefixEnv_ksaDec {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (B : BImpl n) (oReset : Option Nat) (j : Fin (k + 1))
    {t : Nat} {p : Fin n} {ksa w : Nat}
    (hα : alphaPlusTrace hkn hk N B t = some ⟨p, .ksaDecide ksa w⟩)
    (hkp : keepPrefixStep hkn hk j oReset t ⟨p, .ksaDecide ksa w⟩ = true) :
    (p, ksa, w) ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).ksaDec := by
  dsimp only [gammaPrefixEnv]; rw [hα]; simp only [hkp, ↓reduceIte]; exact List.mem_cons_self

private theorem gammaPlus_proc_cases {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1))
    {t : Nat} {s : CAMPStep n}
    (hs : gammaPlusTrace hkn hk N Spec B himpl j t = some s) :
    s.proc = finInc hkn j ∨
      (j.val = k ∧ ∃ tR, (runSchedState hkn hk N B (firstSuffixTick hkn hk N Spec B himpl)).lastResetEndTick = some tR ∧
        t < tR ∧ s.proc = finInc hkn ⟨k - 1, by omega⟩) := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
  dsimp only [gammaPlusTrace, gammaPlusFrom] at hs
  rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
    show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at hs
  by_cases hlt : t < tS
  · simp only [hlt, ↓reduceIte] at hs
    cases hα : alphaPlusTrace hkn hk N B t with
    | none => rw [hα] at hs; cases hs
    | some stp =>
      rw [hα] at hs
      by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
      · simp only [hkp, ↓reduceIte, Option.some.injEq] at hs
        rw [hs] at hkp
        dsimp only [keepPrefixStep] at hkp
        by_cases hltj : j.val < k
        · simp only [hltj, ↓reduceIte, beq_iff_eq] at hkp; exact Or.inl hkp
        · simp only [hltj, ↓reduceIte] at hkp
          cases ho : oReset with
          | none => rw [ho] at hkp; simp only [beq_iff_eq] at hkp; exact Or.inl hkp
          | some tR =>
            rw [ho] at hkp
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hkp
            rcases hkp with ⟨hltR, hpk⟩ | hpj
            · exact Or.inr ⟨(by have := j.isLt; omega), tR, ho, hltR, hpk⟩
            · exact Or.inl hpj
      · simp [hkp] at hs
  · rw [ite_eq_right_iff.2 (fun h => absurd h hlt)] at hs
    left
    dsimp only [soloStep] at hs
    cases hpkd : (runSoloSuffix hkn hk N B tS j (t - tS)).pendingKSADec with
    | some _ => rw [hpkd] at hs; injection hs with hEq; exact hEq ▸ rfl
    | none =>
      rw [hpkd] at hs
      by_cases hpar : (runSoloSuffix hkn hk N B tS j (t - tS)).parity = false
      · simp only [hpar, ↓reduceIte] at hs
        cases hps : (runSoloSuffix hkn hk N B tS j (t - tS)).pendingSelf with
        | nil => rw [hps] at hs; cases hs
        | cons _ _ => rw [hps] at hs; injection hs with hEq; exact hEq ▸ rfl
      · simp only [hpar, Bool.true_eq_false, ↓reduceIte] at hs
        cases hns : B.nextStep (finInc hkn j) (runSoloSuffix hkn hk N B tS j (t - tS)).st with
        | send to _ _ =>
          rw [hns] at hs
          by_cases hto : (to == finInc hkn j) = true
          · simp only [hto, ↓reduceIte, Option.some.injEq] at hs; cases hs; rfl
          · have htoF : (to == finInc hkn j) = false := Bool.eq_false_iff.2 hto
            simp only [htoF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; cases hs; rfl
        | idle | internal _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
          rw [hns] at hs; injection hs with hEq; exact hEq ▸ rfl

private theorem soloStep_emit_ksaPropose {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) (d : Nat)
    {p : Fin n} {ksa v : Nat}
    (hs : (soloStep n B (finInc hkn j) (runSoloSuffix hkn hk N B
        (firstSuffixTick hkn hk N Spec B himpl) j d)).2 = some ⟨p, .ksaPropose ksa v⟩) :
    let tS := firstSuffixTick hkn hk N Spec B himpl
    let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
    p = finInc hkn j ∧
    (∃ nxt, B.nextStep (finInc hkn j) ((gammaFullEnv hkn hk N B tS oReset j d).st (finInc hkn j)) =
      .ksaPropose ksa v nxt) ∧
    (finInc hkn j, ksa, v) ∈ (gammaFullEnv hkn hk N B tS oReset j (d + 1)).ksaProp ∧
    (runSoloSuffix hkn hk N B tS j (d + 1)).pendingKSADec = some (ksa, v) := by
  intro tS oReset
  have hinv := gammaFullEnv_inv hkn hk N Spec B himpl j d
  let pj := finInc hkn j
  let ss := runSoloSuffix hkn hk N B tS j d
  change (soloStep n B pj ss).2 = some ⟨p, .ksaPropose ksa v⟩ at hs
  dsimp only [soloStep] at hs
  cases hpkd : ss.pendingKSADec with
  | some kv =>
    rw [hpkd] at hs
    simp only [Option.some.injEq, CAMPStep.mk.injEq] at hs
    cases hs.2
  | none =>
    rw [hpkd] at hs
    by_cases hpar : ss.parity = false
    · simp only [hpar, ↓reduceIte] at hs
      cases hps : ss.pendingSelf with
      | nil => rw [hps] at hs; cases hs
      | cons hd rest =>
        rw [hps] at hs
        simp only [Option.some.injEq, CAMPStep.mk.injEq] at hs
        cases hs.2
    · have hparT : ss.parity = true := by cases h : ss.parity <;> simp_all
      simp only [hpar, Bool.true_eq_false, ↓reduceIte] at hs
      cases hns : B.nextStep pj ss.st with
      | ksaPropose ksa' v' nxt =>
        rw [hns] at hs; simp only [Option.some.injEq] at hs
        have hpEq : pj = p := congrArg CAMPStep.proc hs
        have haEq : CAMPAction.ksaPropose ksa' v' = .ksaPropose ksa v := congrArg CAMPStep.act hs
        injection haEq with hkEq hvEq
        subst hkEq hvEq
        have hstMatch : B.nextStep pj ((gammaFullEnv hkn hk N B tS oReset j d).st pj) =
            .ksaPropose ksa' v' nxt := by
          rw [hinv.st_eq]; exact hns
        have hmem : (pj, ksa', v') ∈ (gammaFullEnv hkn hk N B tS oReset j (d + 1)).ksaProp := by
          change (pj, ksa', v') ∈ (soloStepEnv B pj ss (gammaFullEnv hkn hk N B tS oReset j d)).ksaProp
          dsimp only [soloStepEnv]
          rw [hpkd]; simp only [hpar, Bool.true_eq_false, ↓reduceIte, hstMatch]
          exact List.mem_cons_self
        have hpkd1 : (runSoloSuffix hkn hk N B tS j (d + 1)).pendingKSADec = some (ksa', v') := by
          change (soloStep n B pj ss).1.pendingKSADec = some (ksa', v')
          rw [soloStep_of_odd_step B pj ss hpkd hparT, hns]
        exact ⟨hpEq.symm, ⟨nxt, hstMatch⟩, hmem, hpkd1⟩
      | send to _ _ =>
        rw [hns] at hs
        by_cases hto : (to == pj) = true
        · simp only [hto, ↓reduceIte, Option.some.injEq, CAMPStep.mk.injEq] at hs; cases hs.2
        · have htoF : (to == pj) = false := Bool.eq_false_iff.2 hto
          simp only [htoF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, CAMPStep.mk.injEq] at hs
          cases hs.2
      | idle | internal _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
        rw [hns] at hs
        simp only [Option.some.injEq, CAMPStep.mk.injEq] at hs
        cases hs.2

private theorem soloStep_emit_ksaDecide {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) (d : Nat)
    {p : Fin n} {ksa w : Nat}
    (hs : (soloStep n B (finInc hkn j) (runSoloSuffix hkn hk N B
        (firstSuffixTick hkn hk N Spec B himpl) j d)).2 = some ⟨p, .ksaDecide ksa w⟩) :
    let tS := firstSuffixTick hkn hk N Spec B himpl
    let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
    p = finInc hkn j ∧
    (runSoloSuffix hkn hk N B tS j d).pendingKSADec = some (ksa, w) ∧
    (finInc hkn j, ksa, w) ∈ (gammaFullEnv hkn hk N B tS oReset j (d + 1)).ksaDec := by
  intro tS oReset
  let pj := finInc hkn j
  let ss := runSoloSuffix hkn hk N B tS j d
  change (soloStep n B pj ss).2 = some ⟨p, .ksaDecide ksa w⟩ at hs
  dsimp only [soloStep] at hs
  cases hpkd : ss.pendingKSADec with
  | some kv =>
    rw [hpkd] at hs; simp only [Option.some.injEq] at hs
    have hpEq : pj = p := congrArg CAMPStep.proc hs
    have haEq : CAMPAction.ksaDecide kv.1 kv.2 = .ksaDecide ksa w := congrArg CAMPStep.act hs
    injection haEq with hkEq hwEq
    refine ⟨hpEq.symm, (by cases kv; dsimp at hkEq hwEq; simp [hkEq, hwEq]), ?_⟩
    change (pj, ksa, w) ∈ (soloStepEnv B pj ss (gammaFullEnv hkn hk N B tS oReset j d)).ksaDec
    dsimp only [soloStepEnv]
    rw [hpkd]; cases kv; dsimp at hkEq hwEq; simp [hkEq, hwEq]
  | none =>
    rw [hpkd] at hs
    by_cases hpar : ss.parity = false
    · simp only [hpar, ↓reduceIte] at hs
      cases hps : ss.pendingSelf with
      | nil => rw [hps] at hs; cases hs
      | cons hd rest =>
        rw [hps] at hs
        simp only [Option.some.injEq, CAMPStep.mk.injEq] at hs
        cases hs.2
    · simp only [hpar, Bool.true_eq_false, ↓reduceIte] at hs
      cases hns : B.nextStep pj ss.st with
      | send to _ _ =>
        rw [hns] at hs
        by_cases hto : (to == pj) = true
        · simp only [hto, ↓reduceIte, Option.some.injEq, CAMPStep.mk.injEq] at hs; cases hs.2
        · have htoF : (to == pj) = false := Bool.eq_false_iff.2 hto
          simp only [htoF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, CAMPStep.mk.injEq] at hs
          cases hs.2
      | idle | internal _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
        rw [hns] at hs
        simp only [Option.some.injEq, CAMPStep.mk.injEq] at hs
        cases hs.2

private theorem gammaPlus_ksaOneShot {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) :
    KSAOneShot (gammaPlusTrace hkn hk N Spec B himpl j) := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
  let pj := finInc hkn j
  have hsafe := himpl.1
  have hphS := firstSuffixTick_spec hkn hk N Spec B himpl
  have hrkLe : ∀ t < tS, phaseRank (runSchedState hkn hk N B t).phase ≤ k :=
    fun _ hlt => phaseRank_le_k_before_firstSuffixTick hkn hk N Spec B himpl hlt
  have hpreProp : ∀ t p ksa v, t < tS →
      gammaPlusTrace hkn hk N Spec B himpl j t = some ⟨p, .ksaPropose ksa v⟩ →
      alphaPlusTrace hkn hk N B t = some ⟨p, .ksaPropose ksa v⟩ ∧
      keepPrefixStep hkn hk j oReset t ⟨p, .ksaPropose ksa v⟩ = true ∧
      (p, ksa, v) ∈ (gammaPrefixEnv hkn hk N B oReset j tS).ksaProp := by
    intro t p ksa v hlt ht
    dsimp only [gammaPlusTrace, gammaPlusFrom] at ht
    rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
      show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at ht
    simp only [hlt, ↓reduceIte] at ht
    cases hα : alphaPlusTrace hkn hk N B t with
    | none => rw [hα] at ht; cases ht
    | some stp =>
      rw [hα] at ht
      by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
      · simp only [hkp, ↓reduceIte, Option.some.injEq] at ht; rw [ht] at hα hkp
        have hmem := (gammaPrefixEnv_inv hkn hk N B hsafe hphS hrkLe j tS (Nat.le_refl _)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          t hlt p ksa v hα hkp
        exact ⟨congrArg some ht, hkp, hmem⟩
      · simp [hkp] at ht
  have hpreDec : ∀ t p ksa w, t < tS →
      gammaPlusTrace hkn hk N Spec B himpl j t = some ⟨p, .ksaDecide ksa w⟩ →
      alphaPlusTrace hkn hk N B t = some ⟨p, .ksaDecide ksa w⟩ ∧
      keepPrefixStep hkn hk j oReset t ⟨p, .ksaDecide ksa w⟩ = true ∧
      (p, ksa, w) ∈ (gammaPrefixEnv hkn hk N B oReset j tS).ksaDec := by
    intro t p ksa w hlt ht
    dsimp only [gammaPlusTrace, gammaPlusFrom] at ht
    rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
      show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at ht
    simp only [hlt, ↓reduceIte] at ht
    cases hα : alphaPlusTrace hkn hk N B t with
    | none => rw [hα] at ht; cases ht
    | some stp =>
      rw [hα] at ht
      by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
      · simp only [hkp, ↓reduceIte, Option.some.injEq] at ht; rw [ht] at hα hkp
        have h1 := step_mem_gammaPrefixEnv_ksaDec hkn hk N B oReset j hα hkp
        have h2 := (gammaPrefixEnv_mono hkn hk N B oReset j (by omega : t + 1 ≤ tS)).2.2.2 _ h1
        exact ⟨congrArg some ht, hkp, h2⟩
      · simp [hkp] at ht
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ p ksa v₁ v₂ h₁ h₂
    have hltProp : ∀ a b va vb, a < b →
        gammaPlusTrace hkn hk N Spec B himpl j a = some ⟨p, .ksaPropose ksa va⟩ →
        gammaPlusTrace hkn hk N Spec B himpl j b = some ⟨p, .ksaPropose ksa vb⟩ → False := by
      intro a b va vb hlt ha hb
      by_cases hbS : b < tS
      · have hteq := (alphaPlus_ksaOneShot hkn hk N B hsafe).1 a b p ksa va vb
          (hpreProp a p ksa va (Nat.lt_trans hlt hbS) ha).1
          (hpreProp b p ksa vb hbS hb).1
        omega
      · have hb' : (soloStep n B pj (runSoloSuffix hkn hk N B tS j (b - tS))).2 =
            some ⟨p, .ksaPropose ksa vb⟩ := by
          dsimp only [gammaPlusTrace, gammaPlusFrom] at hb
          rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
            ite_eq_right_iff.2 (fun h => absurd h hbS)] at hb
          exact hb
        obtain ⟨hpEq, ⟨nxt, hns⟩, _, _⟩ := soloStep_emit_ksaPropose hkn hk N Spec B himpl j (b - tS) hb'
        subst hpEq
        have hinvB := gammaFullEnv_inv hkn hk N Spec B himpl j (b - tS)
        have hFresh := (hsafe _ hinvB.reach pj).1 ksa vb nxt hns
        by_cases haS : a < tS
        · have hm0 := (hpreProp a pj ksa va haS ha).2.2
          have hm := (gammaFullEnv_mono hkn hk N B tS oReset j (Nat.zero_le (b - tS))).2.2.1 _ hm0
          exact hFresh va hm
        · have ha' : (soloStep n B pj (runSoloSuffix hkn hk N B tS j (a - tS))).2 =
              some ⟨pj, .ksaPropose ksa va⟩ := by
            dsimp only [gammaPlusTrace, gammaPlusFrom] at ha
            rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
              ite_eq_right_iff.2 (fun h => absurd h haS)] at ha
            exact ha
          obtain ⟨_, _, hm0, _⟩ := soloStep_emit_ksaPropose hkn hk N Spec B himpl j (a - tS) ha'
          have hm := (gammaFullEnv_mono hkn hk N B tS oReset j (by omega : a - tS + 1 ≤ b - tS)).2.2.1 _ hm0
          exact hFresh va hm
    rcases Nat.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact False.elim (hltProp t₁ t₂ v₁ v₂ hlt h₁ h₂)
    · rfl
    · exact False.elim (hltProp t₂ t₁ v₂ v₁ hgt h₂ h₁)
  · intro t₁ t₂ p ksa w₁ w₂ h₁ h₂
    have hltDec : ∀ a b wa wb, a < b →
        gammaPlusTrace hkn hk N Spec B himpl j a = some ⟨p, .ksaDecide ksa wa⟩ →
        gammaPlusTrace hkn hk N Spec B himpl j b = some ⟨p, .ksaDecide ksa wb⟩ → False := by
      intro a b wa wb hlt ha hb
      by_cases hbS : b < tS
      · have hteq := (alphaPlus_ksaOneShot hkn hk N B hsafe).2.1 a b p ksa wa wb
          (hpreDec a p ksa wa (Nat.lt_trans hlt hbS) ha).1
          (hpreDec b p ksa wb hbS hb).1
        omega
      · have hb' : (soloStep n B pj (runSoloSuffix hkn hk N B tS j (b - tS))).2 =
            some ⟨p, .ksaDecide ksa wb⟩ := by
          dsimp only [gammaPlusTrace, gammaPlusFrom] at hb
          rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
            ite_eq_right_iff.2 (fun h => absurd h hbS)] at hb
          exact hb
        obtain ⟨hpEq, hpkd, _⟩ := soloStep_emit_ksaDecide hkn hk N Spec B himpl j (b - tS) hb'
        subst hpEq
        have hinvB := gammaFullEnv_inv hkn hk N Spec B himpl j (b - tS)
        have hFresh : ∀ w', (pj, ksa, w') ∉ (gammaFullEnv hkn hk N B tS oReset j (b - tS)).ksaDec := by
          have hk0 := hinvB.ksa_pend; rw [hpkd] at hk0; exact hk0.2
        by_cases haS : a < tS
        · have hm0 := (hpreDec a pj ksa wa haS ha).2.2
          have hm := (gammaFullEnv_mono hkn hk N B tS oReset j (Nat.zero_le (b - tS))).2.2.2 _ hm0
          exact hFresh wa hm
        · have ha' : (soloStep n B pj (runSoloSuffix hkn hk N B tS j (a - tS))).2 =
              some ⟨pj, .ksaDecide ksa wa⟩ := by
            dsimp only [gammaPlusTrace, gammaPlusFrom] at ha
            rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
              ite_eq_right_iff.2 (fun h => absurd h haS)] at ha
            exact ha
          obtain ⟨_, _, hm0⟩ := soloStep_emit_ksaDecide hkn hk N Spec B himpl j (a - tS) ha'
          have hm := (gammaFullEnv_mono hkn hk N B tS oReset j (by omega : a - tS + 1 ≤ b - tS)).2.2.2 _ hm0
          exact hFresh wa hm
    rcases Nat.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact False.elim (hltDec t₁ t₂ w₁ w₂ hlt h₁ h₂)
    · rfl
    · exact False.elim (hltDec t₂ t₁ w₂ w₁ hgt h₂ h₁)
  · intro t p ksa w hdec
    by_cases hlt : t < tS
    · obtain ⟨hα, hkp, _⟩ := hpreDec t p ksa w hlt hdec
      obtain ⟨tp, htpLt, v, hpStep⟩ := (alphaPlus_ksaOneShot hkn hk N B hsafe).2.2 t p ksa w hα
      have hkpP : keepPrefixStep hkn hk j oReset tp ⟨p, .ksaPropose ksa v⟩ = true :=
        keepPrefixStep_prefix_closed hkn hk j oReset (Nat.le_of_lt htpLt) hkp
      refine ⟨tp, htpLt, v, ?_⟩
      dsimp only [gammaPlusTrace, gammaPlusFrom]
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
      simp [Nat.lt_trans htpLt hlt, hpStep, hkpP]
    · have ht' : (soloStep n B pj (runSoloSuffix hkn hk N B tS j (t - tS))).2 =
          some ⟨p, .ksaDecide ksa w⟩ := by
        dsimp only [gammaPlusTrace, gammaPlusFrom] at hdec
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          ite_eq_right_iff.2 (fun h => absurd h hlt)] at hdec
        exact hdec
      obtain ⟨hpEq, hpkd, _⟩ := soloStep_emit_ksaDecide hkn hk N Spec B himpl j (t - tS) ht'
      subst hpEq
      have hinv := gammaFullEnv_inv hkn hk N Spec B himpl j (t - tS)
      have hmemP : (pj, ksa, w) ∈ (gammaFullEnv hkn hk N B tS oReset j (t - tS)).ksaProp := by
        have hk0 := hinv.ksa_pend; rw [hpkd] at hk0; exact hk0.1
      obtain ⟨tp, htpLt, htp⟩ := mem_gammaFullEnv_ksaProp_exists hkn hk N Spec B himpl j (t - tS) pj ksa w hmemP
      exact ⟨tp, by omega, w, htp⟩

/-- `γ_j^+` satisfies `KSAAdmissible` (`Lemmas 5–7`). -/
theorem gammaPlus_ksaAdmissible {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) :
    KSAAdmissible (gammaPlusTrace hkn hk N Spec B himpl j) k := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
  let pj := finInc hkn j
  let pk := finInc hkn ⟨k - 1, by omega⟩
  have hsafe := himpl.1
  have hphS := firstSuffixTick_spec hkn hk N Spec B himpl
  have hrkLe : ∀ t < tS, phaseRank (runSchedState hkn hk N B t).phase ≤ k :=
    fun _ hlt => phaseRank_le_k_before_firstSuffixTick hkn hk N Spec B himpl hlt
  have hos := gammaPlus_ksaOneShot hkn hk N Spec B himpl j
  refine ⟨?_, ?_, ?_, hos⟩
  · -- `KSAValidity`
    intro t p ksa w hdec
    by_cases hlt : t < tS
    · dsimp only [gammaPlusTrace, gammaPlusFrom] at hdec
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at hdec
      simp only [hlt, ↓reduceIte] at hdec
      cases hα : alphaPlusTrace hkn hk N B t with
      | none => rw [hα] at hdec; cases hdec
      | some stp =>
        rw [hα] at hdec
        by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
        · simp only [hkp, ↓reduceIte, Option.some.injEq] at hdec; rw [hdec] at hα hkp
          have hmemD := step_mem_gammaPrefixEnv_ksaDec hkn hk N B oReset j hα hkp
          have hinv1 := gammaPrefixEnv_inv hkn hk N B hsafe hphS hrkLe j (t + 1) (by omega)
          obtain ⟨q, hq⟩ := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (p, ksa, w) hmemD
          obtain ⟨tp, htpLt, hpA, hkpP⟩ :=
            mem_gammaPrefixEnv_ksaProp_exists hkn hk N B oReset j (t + 1) q ksa w hq
          have hne : tp ≠ t := fun heq => by rw [heq, hα] at hpA; cases hpA
          have htpLtT : tp < t := by omega
          refine ⟨tp, htpLtT, q, ?_⟩
          dsimp only [gammaPlusTrace, gammaPlusFrom]
          rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
            show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
          simp [Nat.lt_trans htpLtT hlt, hpA, hkpP]
        · simp [hkp] at hdec
    · have ht' : (soloStep n B pj (runSoloSuffix hkn hk N B tS j (t - tS))).2 =
          some ⟨p, .ksaDecide ksa w⟩ := by
        dsimp only [gammaPlusTrace, gammaPlusFrom] at hdec
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          ite_eq_right_iff.2 (fun h => absurd h hlt)] at hdec
        exact hdec
      obtain ⟨hpEq, hpkd, _⟩ := soloStep_emit_ksaDecide hkn hk N Spec B himpl j (t - tS) ht'
      subst hpEq
      have hinv := gammaFullEnv_inv hkn hk N Spec B himpl j (t - tS)
      have hmemP : (pj, ksa, w) ∈ (gammaFullEnv hkn hk N B tS oReset j (t - tS)).ksaProp := by
        have hk0 := hinv.ksa_pend; rw [hpkd] at hk0; exact hk0.1
      obtain ⟨tp, htpLt, htp⟩ := mem_gammaFullEnv_ksaProp_exists hkn hk N Spec B himpl j (t - tS) pj ksa w hmemP
      exact ⟨tp, by omega, pj, htp⟩
  · -- `KSAAgreement`: at most `{pj, pk}` decide, so at most `2 ≤ k` distinct values
    intro ksa l hnd hl
    let ρ := gammaPlusTrace hkn hk N Spec B himpl j
    have hsub : ∀ w ∈ l, ∃ q, (q = pj ∨ q = pk) ∧ ∃ t, ρ t = some ⟨q, .ksaDecide ksa w⟩ := by
      intro w hw
      obtain ⟨t, q, hq⟩ := hl w hw
      rcases gammaPlus_proc_cases hkn hk N Spec B himpl j hq with hpj | ⟨_, _, _, _, hpk⟩
      · exact ⟨q, Or.inl hpj, t, hq⟩
      · exact ⟨q, Or.inr hpk, t, hq⟩
    have huniq : ∀ q t₁ t₂ w₁ w₂,
        ρ t₁ = some ⟨q, .ksaDecide ksa w₁⟩ → ρ t₂ = some ⟨q, .ksaDecide ksa w₂⟩ → w₁ = w₂ := by
      intro q t₁ t₂ w₁ w₂ ha hb
      have heq := hos.2.1 t₁ t₂ q ksa w₁ w₂ ha hb
      subst heq; rw [ha] at hb; cases hb; rfl
    have hNodupInj : ∀ {xs : List Nat}, xs.Nodup →
        ∀ {x y : Fin xs.length}, xs[x.val] = xs[y.val] → x = y := by
      intro xs; induction xs with
      | nil => intro _ x; exact Fin.elim0 x
      | cons hd tl ih =>
        intro hnd' x y hxy
        rcases List.nodup_cons.1 hnd' with ⟨hnot, htl⟩
        cases x using Fin.cases with
        | zero =>
          cases y using Fin.cases with
          | zero => rfl
          | succ y' => simp at hxy; exact absurd (hxy ▸ List.getElem_mem y'.isLt) hnot
        | succ x' =>
          cases y using Fin.cases with
          | zero => simp at hxy; exact absurd (hxy.symm ▸ List.getElem_mem x'.isLt) hnot
          | succ y' => simp at hxy; exact congrArg Fin.succ (ih htl hxy)
    have hlen2 : l.length ≤ 2 := by
      apply Classical.byContradiction
      intro hgt
      classical
      let f : Fin 3 → Fin 2 := fun idx =>
        let w := l[idx.val]'(by omega)
        if _ : ∃ t, ρ t = some ⟨pj, .ksaDecide ksa w⟩ then ⟨0, by omega⟩ else ⟨1, by omega⟩
      obtain ⟨a, b, hab, hfab⟩ := pigeonhole_fin f
      have haLt : a.val < l.length := by omega
      have hbLt : b.val < l.length := by omega
      have hwa : l[a.val] = l[b.val] := by
        obtain ⟨qa, hqa, ta, hta⟩ := hsub _ (List.getElem_mem haLt)
        obtain ⟨qb, hqb, tb, htb⟩ := hsub _ (List.getElem_mem hbLt)
        dsimp [f] at hfab
        by_cases ha0 : ∃ t, ρ t = some ⟨pj, .ksaDecide ksa l[a.val]⟩ <;>
          by_cases hb0 : ∃ t, ρ t = some ⟨pj, .ksaDecide ksa l[b.val]⟩
        · obtain ⟨ta', hta'⟩ := ha0; obtain ⟨tb', htb'⟩ := hb0
          exact huniq pj ta' tb' _ _ hta' htb'
        · simp [ha0, hb0] at hfab
        · simp [ha0, hb0] at hfab
        · have hqa' : qa = pk := by rcases hqa with h | h; exact absurd ⟨ta, hta⟩ (h ▸ ha0); exact h
          have hqb' : qb = pk := by rcases hqb with h | h; exact absurd ⟨tb, htb⟩ (h ▸ hb0); exact h
          exact huniq pk ta tb _ _ (hqa' ▸ hta) (hqb' ▸ htb)
      exact hab (Fin.ext (congrArg (Fin.val (n := l.length))
        (hNodupInj hnd (x := ⟨a.val, haLt⟩) (y := ⟨b.val, hbLt⟩) hwa)))
    exact Nat.le_trans hlen2 hk
  · -- `KSATermination`
    intro t p ksa v _ hprop
    by_cases hlt : t < tS
    · dsimp only [gammaPlusTrace, gammaPlusFrom] at hprop
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at hprop
      simp only [hlt, ↓reduceIte] at hprop
      cases hα : alphaPlusTrace hkn hk N B t with
      | none => rw [hα] at hprop; cases hprop
      | some stp =>
        rw [hα] at hprop
        by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
        · simp only [hkp, ↓reduceIte, Option.some.injEq] at hprop; rw [hprop] at hα hkp
          obtain ⟨w, hw0⟩ := schedStep_propose_next_decide hα
          have hw : alphaPlusTrace hkn hk N B (t + 1) = some ⟨p, .ksaDecide ksa w⟩ := hw0
          have hlt1 : t + 1 < tS := by
            by_cases hlt1' : t + 1 < tS
            · exact hlt1'
            · exfalso
              have heq1 : t + 1 = tS := by omega
              have hdec : alphaPlusTrace hkn hk N B tS = some ⟨p, .ksaDecide ksa w⟩ := by
                rw [← heq1]; exact hw
              have hd' : (schedStep hkn hk N B (runSchedState hkn hk N B tS)).2 =
                  some ⟨p, .ksaDecide ksa w⟩ := hdec
              simp only [schedStep] at hd'
              rw [hphS] at hd'
              dsimp only at hd'
              split at hd'
              · cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
                    e.2.1 == finInc hkn ⟨(0 / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
                    (runSchedState hkn hk N B tS).pendingP2P with
                | none => rw [hpop] at hd'; cases hd'
                | some yr =>
                  rcases yr with ⟨⟨_, _, _⟩, _⟩
                  rw [hpop] at hd'
                  injection hd' with hStep
                  cases congrArg CAMPStep.act hStep
              · omega
          have hkp1 : keepPrefixStep hkn hk j oReset (t + 1) ⟨p, .ksaDecide ksa w⟩ = true := by
            by_cases hpj : p = pj
            · rw [hpj]; exact keepPrefixStep_self hkn hk j oReset (t + 1) (.ksaDecide ksa w)
            · dsimp only [keepPrefixStep] at hkp
              by_cases hltj : j.val < k
              · simp only [hltj, ↓reduceIte, beq_iff_eq] at hkp; exact absurd hkp hpj
              · simp only [hltj, ↓reduceIte] at hkp
                cases ho : oReset with
                | none => rw [ho] at hkp; simp only [beq_iff_eq] at hkp; exact absurd hkp hpj
                | some tR =>
                  rw [ho] at hkp
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hkp
                  rcases hkp with ⟨hltR, hpk⟩ | hpi
                  · have hnePrev : t ≠ tR - 1 := by
                      intro heq
                      have hri := runSchedState_resetInv hkn hk N B hsafe tS
                      have hnone := (hri.reset_lt tR ho).2.2.2.1
                      rw [← heq, hα] at hnone; cases hnone
                    have ht1R : t + 1 < tR := by omega
                    dsimp only [keepPrefixStep]
                    simp only [hltj, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
                      decide_eq_true_eq, beq_iff_eq]
                    exact Or.inl ⟨ht1R, hpk⟩
                  · exact absurd hpi hpj
          refine ⟨t + 1, Nat.lt_succ_self t, w, ?_⟩
          dsimp only [gammaPlusTrace, gammaPlusFrom]
          rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
            show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
          simp [hlt1, hw, hkp1]
        · simp [hkp] at hprop
    · have ht' : (soloStep n B pj (runSoloSuffix hkn hk N B tS j (t - tS))).2 =
          some ⟨p, .ksaPropose ksa v⟩ := by
        dsimp only [gammaPlusTrace, gammaPlusFrom] at hprop
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          ite_eq_right_iff.2 (fun h => absurd h hlt)] at hprop
        exact hprop
      obtain ⟨hpEq, _, _, hpkd1⟩ := soloStep_emit_ksaPropose hkn hk N Spec B himpl j (t - tS) ht'
      subst hpEq
      refine ⟨t + 1, Nat.lt_succ_self t, v, ?_⟩
      dsimp only [gammaPlusTrace, gammaPlusFrom]
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        ite_eq_right_iff.2 (fun h => absurd h (by omega : ¬ (t + 1 < tS))),
        show t + 1 - tS = t - tS + 1 from by omega]
      dsimp only [soloStep]; rw [hpkd1]

/-- Weak fairness and trace well-formedness (`WellFormedBImpl`) for `γ_j^+` (`Lemma 10`). -/
theorem gammaPlus_wellFormedBImpl {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) :
    WellFormedBImpl B (gammaPlusTrace hkn hk N Spec B himpl j) := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
  let pj := finInc hkn j
  have hsafe := himpl.1
  have hphS := firstSuffixTick_spec hkn hk N Spec B himpl
  have hrkLe : ∀ t < tS, phaseRank (runSchedState hkn hk N B t).phase ≤ k :=
    fun _ hlt => phaseRank_le_k_before_firstSuffixTick hkn hk N Spec B himpl hlt
  have hEvol := gammaInfState_evol hkn hk N B hsafe j oReset
  have hPreEq : (gammaFullEnv hkn hk N B tS oReset j 0).st = gammaInfState hkn hk N B j oReset tS :=
    (gammaPrefixEnv_inv hkn hk N B hsafe hphS hrkLe j tS (Nat.le_refl _)).2.1
  let stFull : Nat → Fin n → B.State := fun t =>
    if t < tS then gammaInfState hkn hk N B j oReset t
    else (gammaFullEnv hkn hk N B tS oReset j (t - tS)).st
  have hSt0 : stFull 0 = B.init := by
    dsimp only [stFull]
    simp only [show 0 < tS from firstSuffixTick_pos hkn hk N Spec B himpl, ↓reduceIte]
    exact hEvol.1
  have hStEvol : ∀ t, match gammaPlusTrace hkn hk N Spec B himpl j t with
      | none => stFull (t + 1) = stFull t
      | some s =>
        (∀ q, q ≠ s.proc → stFull (t + 1) q = stFull t q) ∧
        match s.act with
        | .bcastInvoke msg => stFull (t + 1) s.proc = B.onBcastInvoke s.proc (stFull t s.proc) msg
        | .receive sender msg => stFull (t + 1) s.proc = B.onReceive s.proc (stFull t s.proc) sender msg
        | .ksaDecide ksa val => stFull (t + 1) s.proc = B.onKSADecide s.proc (stFull t s.proc) ksa val
        | .localStep =>
          (B.nextStep s.proc (stFull t s.proc) matches .internal _) →
            ∃ next, B.nextStep s.proc (stFull t s.proc) = .internal next ∧ stFull (t + 1) s.proc = next
        | .send to msg =>
          ∃ next, B.nextStep s.proc (stFull t s.proc) = .send to msg.payload next ∧
            stFull (t + 1) s.proc = next
        | .ksaPropose ksa val =>
          ∃ next, B.nextStep s.proc (stFull t s.proc) = .ksaPropose ksa val next ∧
            stFull (t + 1) s.proc = next
        | .bcastDeliver sender msg =>
          ∃ next, B.nextStep s.proc (stFull t s.proc) = .bcastDeliver sender msg next ∧
            stFull (t + 1) s.proc = next
        | .bcastReturn msg =>
          ∃ next, B.nextStep s.proc (stFull t s.proc) = .bcastReturn msg next ∧
            stFull (t + 1) s.proc = next := by
    intro t
    by_cases hlt : t < tS
    · have hstT : stFull t = gammaInfState hkn hk N B j oReset t := by simp [stFull, hlt]
      have hstT1 : stFull (t + 1) = gammaInfState hkn hk N B j oReset (t + 1) := by
        dsimp only [stFull]
        by_cases hlt1 : t + 1 < tS
        · simp [hlt1]
        · have heq : t + 1 = tS := by omega
          rw [ite_eq_right_iff.2 (fun h => absurd h hlt1), heq, Nat.sub_self, hPreEq]
      have htr : gammaPlusTrace hkn hk N Spec B himpl j t = gammaInfTrace hkn hk N B j oReset t := by
        dsimp only [gammaPlusTrace, gammaPlusFrom, gammaInfTrace]
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl,
          ite_eq_left_iff.2 (fun h => absurd hlt h)]
        rfl
      rw [htr, hstT, hstT1]; exact hEvol.2 t
    · have hge : ¬ (t + 1 < tS) := by omega
      have hstT : stFull t = (gammaFullEnv hkn hk N B tS oReset j (t - tS)).st := by
        simp [stFull, hlt]
      have hstT1 : stFull (t + 1) = (gammaFullEnv hkn hk N B tS oReset j (t - tS + 1)).st := by
        dsimp only [stFull]; simp [hge, show t + 1 - tS = t - tS + 1 from by omega]
      have htr : gammaPlusTrace hkn hk N Spec B himpl j t =
          (soloStep n B pj (runSoloSuffix hkn hk N B tS j (t - tS))).2 := by
        dsimp only [gammaPlusTrace, gammaPlusFrom]
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl]
        rw [ite_eq_right_iff.2 (fun h => absurd h hlt)]
      rw [htr, hstT, hstT1]
      let d := t - tS
      let env := gammaFullEnv hkn hk N B tS oReset j d
      let ss := runSoloSuffix hkn hk N B tS j d
      have hinv := gammaFullEnv_inv hkn hk N Spec B himpl j d
      change match (soloStep n B pj ss).2 with
        | none => (soloStepEnv B pj ss env).st = env.st
        | some s =>
          (∀ q, q ≠ s.proc → (soloStepEnv B pj ss env).st q = env.st q) ∧
          match s.act with
          | .bcastInvoke msg =>
            (soloStepEnv B pj ss env).st s.proc = B.onBcastInvoke s.proc (env.st s.proc) msg
          | .receive sender msg =>
            (soloStepEnv B pj ss env).st s.proc = B.onReceive s.proc (env.st s.proc) sender msg
          | .ksaDecide ksa val =>
            (soloStepEnv B pj ss env).st s.proc = B.onKSADecide s.proc (env.st s.proc) ksa val
          | .localStep =>
            (B.nextStep s.proc (env.st s.proc) matches .internal _) →
              ∃ next, B.nextStep s.proc (env.st s.proc) = .internal next ∧
                (soloStepEnv B pj ss env).st s.proc = next
          | .send to msg =>
            ∃ next, B.nextStep s.proc (env.st s.proc) = .send to msg.payload next ∧
              (soloStepEnv B pj ss env).st s.proc = next
          | .ksaPropose ksa val =>
            ∃ next, B.nextStep s.proc (env.st s.proc) = .ksaPropose ksa val next ∧
              (soloStepEnv B pj ss env).st s.proc = next
          | .bcastDeliver sender msg =>
            ∃ next, B.nextStep s.proc (env.st s.proc) = .bcastDeliver sender msg next ∧
              (soloStepEnv B pj ss env).st s.proc = next
          | .bcastReturn msg =>
            ∃ next, B.nextStep s.proc (env.st s.proc) = .bcastReturn msg next ∧
              (soloStepEnv B pj ss env).st s.proc = next
      dsimp only [soloStep, soloStepEnv]
      cases hpkd : ss.pendingKSADec with
      | some kv =>
        rcases kv with ⟨ksa, val⟩
        dsimp only
        exact ⟨fun q hq => setAt_ne _ _ hq, setAt_self _ _ _⟩
      | none =>
        by_cases hpar : ss.parity = false
        · simp only [hpar, ↓reduceIte]
          cases hps : ss.pendingSelf with
          | nil => dsimp only
          | cons hd rest =>
            rcases hd with ⟨ps, msg⟩
            dsimp only
            exact ⟨fun q hq => setAt_ne _ _ hq, setAt_self _ _ _⟩
        · simp only [hpar, Bool.true_eq_false, ↓reduceIte]
          have hstMatch : B.nextStep pj (env.st pj) = B.nextStep pj ss.st := by rw [hinv.st_eq]
          cases hns : B.nextStep pj ss.st with
          | idle =>
            rw [← hstMatch] at hns
            rw [hns]
            dsimp only
            refine ⟨fun _ _ => rfl, fun hm => ?_⟩
            rw [hns] at hm; simp at hm
          | internal nxt =>
            rw [← hstMatch] at hns
            rw [hns]
            dsimp only
            refine ⟨fun q hq => setAt_ne _ _ hq, fun _ => ⟨nxt, hns, setAt_self _ _ _⟩⟩
          | send to pay nxt =>
            rw [← hstMatch] at hns
            rw [hns]
            dsimp only
            by_cases hto : (to == pj) = true
            · simp only [hto, ↓reduceIte]
              exact ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩
            · have htoF : (to == pj) = false := Bool.eq_false_iff.2 hto
              simp only [htoF, Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩
          | ksaPropose ksa val nxt =>
            rw [← hstMatch] at hns
            rw [hns]
            dsimp only
            exact ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩
          | bcastDeliver sender m nxt =>
            rw [← hstMatch] at hns
            rw [hns]
            dsimp only
            exact ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩
          | bcastReturn m nxt =>
            rw [← hstMatch] at hns
            have hopen := (hsafe env hinv.reach pj).2 m nxt hns
            rw [hinv.openInv_none] at hopen; cases hopen
  have hFair : ∀ t p, NonFaulty (gammaPlusTrace hkn hk N Spec B himpl j) p →
      (∀ t₀ ≥ t, !(B.nextStep p (stFull t₀ p) matches .idle)) →
      ∃ t' ≥ t, ∃ s, gammaPlusTrace hkn hk N Spec B himpl j t' = some s ∧ s.proc = p ∧
        (match s.act with
          | .localStep => (B.nextStep p (stFull t' p) matches .internal _)
          | .send _ _ => True
          | .ksaPropose _ _ => True
          | .bcastDeliver _ _ => True
          | .bcastReturn _ => True
          | _ => False) := by
    intro t p hnf hnoIdle
    have hpEq : p = pj := (gammaPlus_nonFaulty_iff hkn hk N Spec B himpl j p).1 hnf
    subst hpEq
    let d := max t tS - tS
    let ss := runSoloSuffix hkn hk N B tS j d
    have hexParity : ∃ d' ≥ d,
        (runSoloSuffix hkn hk N B tS j d').pendingKSADec = none ∧
        (runSoloSuffix hkn hk N B tS j d').parity = true := by
      have hfromFalse : ∀ d1, (runSoloSuffix hkn hk N B tS j d1).pendingKSADec = none →
          (runSoloSuffix hkn hk N B tS j d1).parity = false →
          (runSoloSuffix hkn hk N B tS j (d1 + 1)).pendingKSADec = none ∧
          (runSoloSuffix hkn hk N B tS j (d1 + 1)).parity = true := by
        intro d1 hk1 hp1
        dsimp only [runSoloSuffix, soloStep]; rw [hk1]; simp only [hp1, ↓reduceIte]
        cases (runSoloSuffix hkn hk N B tS j d1).pendingSelf <;> exact ⟨rfl, rfl⟩
      cases hpkd : ss.pendingKSADec with
      | some kv =>
        have hn1 : runSoloSuffix hkn hk N B tS j (d + 1) =
            { ss with
              st := B.onKSADecide pj ss.st kv.1 kv.2
              pendingKSADec := none
              parity := false } := by
          change (soloStep n B pj ss).1 = _; exact soloStep_of_some B pj ss hpkd
        obtain ⟨h1, h2⟩ := hfromFalse (d + 1) (by rw [hn1]) (by rw [hn1])
        exact ⟨d + 2, by omega, h1, h2⟩
      | none =>
        by_cases hpar : ss.parity = false
        · obtain ⟨h1, h2⟩ := hfromFalse d hpkd hpar
          exact ⟨d + 1, by omega, h1, h2⟩
        · have hparT : ss.parity = true := by cases h : ss.parity <;> simp_all
          exact ⟨d, Nat.le_refl d, hpkd, hparT⟩
    obtain ⟨d', hd'Ge, hpkd', hpar'⟩ := hexParity
    let t' := tS + d'
    have ht'Ge : t ≤ t' := by omega
    have hge : ¬ (t' < tS) := by omega
    have hst' : stFull t' pj = (runSoloSuffix hkn hk N B tS j d').st := by
      dsimp only [stFull]
      rw [ite_eq_right_iff.2 (fun h => absurd h hge), show t' - tS = d' from by omega]
      exact (gammaFullEnv_inv hkn hk N Spec B himpl j d').st_eq
    have hinv' := gammaFullEnv_inv hkn hk N Spec B himpl j d'
    have hni : B.nextStep pj (stFull t' pj) ≠ .idle := by
      have h0 := hnoIdle t' ht'Ge
      intro hEq; rw [hEq] at h0; simp at h0
    refine ⟨t', ht'Ge, ?_⟩
    rw [hst'] at hni ⊢
    have htr' : gammaPlusTrace hkn hk N Spec B himpl j t' =
        (soloStep n B pj (runSoloSuffix hkn hk N B tS j d')).2 := by
      dsimp only [gammaPlusTrace, gammaPlusFrom]
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        ite_eq_right_iff.2 (fun h => absurd h hge), show t' - tS = d' from by omega]
    rw [htr']
    dsimp only [soloStep]; rw [hpkd']; simp only [hpar', Bool.true_eq_false, ↓reduceIte]
    cases hns : B.nextStep pj (runSoloSuffix hkn hk N B tS j d').st with
    | idle => exact absurd hns hni
    | internal _ => exact ⟨⟨pj, .localStep⟩, rfl, rfl, by simp⟩
    | send to pay _ =>
      by_cases hto : (to == pj) = true
      · exact ⟨_, by simp only [hto, ↓reduceIte]; rfl, rfl, trivial⟩
      · have htoF : (to == pj) = false := Bool.eq_false_iff.2 hto
        exact ⟨_, by simp only [htoF, Bool.false_eq_true, ↓reduceIte]; rfl, rfl, trivial⟩
    | ksaPropose ksa val _ => exact ⟨_, rfl, rfl, trivial⟩
    | bcastDeliver sender m _ => exact ⟨_, rfl, rfl, trivial⟩
    | bcastReturn m nxt =>
      rw [← hinv'.st_eq] at hns
      have hopen := (hsafe _ hinv'.reach pj).2 m nxt hns
      rw [hinv'.openInv_none] at hopen; cases hopen
  have hBWF : BWellFormed (extractBTrace (gammaPlusTrace hkn hk N Spec B himpl j)) := by
    have hbwA := alphaPlus_bWellFormed hkn hk N B hsafe
    have hinv_pre : ∀ t p m,
        (extractBTrace (gammaPlusTrace hkn hk N Spec B himpl j)).steps t = some ⟨p, .invoke m⟩ →
        t < tS ∧ (betaPlusTrace hkn hk N B).steps t = some ⟨p, .invoke m⟩ ∧
        keepPrefixStep hkn hk j oReset t ⟨p, .bcastInvoke m⟩ = true := by
      intro t p m ht
      simp only [extractBTrace, Option.bind_eq_some_iff] at ht
      obtain ⟨⟨q, a⟩, hq, hs⟩ := ht
      cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      obtain ⟨rfl, rfl⟩ := hs
      by_cases hlt : t < tS
      · dsimp only [gammaPlusTrace, gammaPlusFrom] at hq
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at hq
        simp only [hlt, ↓reduceIte] at hq
        cases hα : alphaPlusTrace hkn hk N B t with
        | none => rw [hα] at hq; cases hq
        | some stp =>
          rw [hα] at hq
          by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
          · simp only [hkp, ↓reduceIte, Option.some.injEq] at hq
            rw [hq] at hα hkp
            exact ⟨hlt, by simp [betaPlusTrace, extractBTrace, hα, CAMPStep.toBStep, CAMPAction.toBAction], hkp⟩
          · simp [hkp] at hq
      · dsimp only [gammaPlusTrace, gammaPlusFrom] at hq
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          ite_eq_right_iff.2 (fun h => absurd h hlt)] at hq
        exact absurd hq (by
          simpa [tS] using (soloStep_never_bcastInvoke_or_Return hkn hk N Spec B himpl j (t - tS)).1 q _)
    have hret_pre : ∀ t p m,
        (extractBTrace (gammaPlusTrace hkn hk N Spec B himpl j)).steps t = some ⟨p, .ret m⟩ →
        t < tS ∧ (betaPlusTrace hkn hk N B).steps t = some ⟨p, .ret m⟩ ∧
        keepPrefixStep hkn hk j oReset t ⟨p, .bcastReturn m⟩ = true := by
      intro t p m ht
      simp only [extractBTrace, Option.bind_eq_some_iff] at ht
      obtain ⟨⟨q, a⟩, hq, hs⟩ := ht
      cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      obtain ⟨rfl, rfl⟩ := hs
      by_cases hlt : t < tS
      · dsimp only [gammaPlusTrace, gammaPlusFrom] at hq
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at hq
        simp only [hlt, ↓reduceIte] at hq
        cases hα : alphaPlusTrace hkn hk N B t with
        | none => rw [hα] at hq; cases hq
        | some stp =>
          rw [hα] at hq
          by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
          · simp only [hkp, ↓reduceIte, Option.some.injEq] at hq
            rw [hq] at hα hkp
            exact ⟨hlt, by simp [betaPlusTrace, extractBTrace, hα, CAMPStep.toBStep, CAMPAction.toBAction], hkp⟩
          · simp [hkp] at hq
      · dsimp only [gammaPlusTrace, gammaPlusFrom] at hq
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          ite_eq_right_iff.2 (fun h => absurd h hlt)] at hq
        exact absurd hq (by
          simpa [tS] using (soloStep_never_bcastInvoke_or_Return hkn hk N Spec B himpl j (t - tS)).2 q _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ p₁ p₂ m h₁ h₂
      exact hbwA.1 t₁ t₂ p₁ p₂ m (hinv_pre t₁ p₁ m h₁).2.1 (hinv_pre t₂ p₂ m h₂).2.1
    · intro t₁ t₂ p m h₁ h₂
      exact hbwA.2.1 t₁ t₂ p m (hret_pre t₁ p m h₁).2.1 (hret_pre t₂ p m h₂).2.1
    · intro t p m h
      obtain ⟨hltS, hretB, hkp⟩ := hret_pre t p m h
      obtain ⟨t', hlt, hinvB⟩ := hbwA.2.2.1 t p m hretB
      simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hinvB
      obtain ⟨⟨q, a⟩, hq, hs⟩ := hinvB
      cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      obtain ⟨hqEq, hmEq⟩ := hs
      rw [hqEq, hmEq] at hq
      have hkp' := @keepPrefixStep_prefix_closed _ _ hkn hk j oReset t' t (Nat.le_of_lt hlt)
        p (.bcastInvoke m) _ hkp
      have hltS' : t' < tS := Nat.lt_trans hlt hltS
      refine ⟨t', hlt, ?_⟩
      dsimp only [extractBTrace, gammaPlusTrace, gammaPlusFrom]
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
      simp [hltS', hq, hkp', CAMPStep.toBStep, CAMPAction.toBAction]
    · intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
      obtain ⟨_, hi₁, _⟩ := hinv_pre t₁ p m₁ h₁
      obtain ⟨hltS₂, hi₂, hkp₂⟩ := hinv_pre t₂ p m₂ h₂
      obtain ⟨tret, h1, h2, hretB⟩ := hbwA.2.2.2 t₁ t₂ p m₁ m₂ hlt hi₁ hi₂
      simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hretB
      obtain ⟨⟨q, a⟩, hq, hs⟩ := hretB
      cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      obtain ⟨hqEq, hmEq⟩ := hs
      rw [hqEq, hmEq] at hq
      have hkp' := @keepPrefixStep_prefix_closed _ _ hkn hk j oReset tret t₂ (Nat.le_of_lt h2)
        p (.bcastReturn m₁) _ hkp₂
      have hltSr : tret < tS := Nat.lt_trans h2 hltS₂
      refine ⟨tret, h1, h2, ?_⟩
      dsimp only [extractBTrace, gammaPlusTrace, gammaPlusFrom]
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
      simp [hltSr, hq, hkp', CAMPStep.toBStep, CAMPAction.toBAction]
  exact ⟨stFull, hSt0, hStEvol, hFair, hBWF⟩

end GammaPlusAdmissible

/-! ## Section 3: Concrete Non-Vacuity & Cold-P2 Witnesses (`[P2-2]`) -/

section ConcreteWitnesses

/-- Local process state for the canonical `Send-To-All` broadcast implementation `sendToAllBImpl`
in `CAMP_n[∅]` (hence in `CAMP_n[k-SA]`). -/
structure SendToAllState (n : Nat) where
  -- Currently open unreturned broadcast message at this process, if any.
  openInv : Option BMsg
  -- Pending P2P `(recipient, encodedMsg)` dispatches for the current broadcast.
  sendQueue : List (Fin n × Nat)
  -- Distinct broadcast messages already seen (delivered or queued) for deduplication.
  seenMsgs : List BMsg
  -- FIFO queue of `(sender, bmsg)` awaiting `bcastDeliver`.
  delivQueue : List (Fin n × BMsg)
  -- Fairness turn bit alternating delivery before new sends after a return.
  preferDeliver : Bool

/-- Initial state for `sendToAllBImpl`. -/
def initSendToAllState (n : Nat) : SendToAllState n where
  openInv := none
  sendQueue := []
  seenMsgs := []
  delivQueue := []
  preferDeliver := false

/-- Next enabled action of `sendToAllBImpl` at a process in state `st`. -/
def sendToAllNextStep {n : Nat} (st : SendToAllState n) : BImplAction n (SendToAllState n) :=
  if st.preferDeliver then
    match st.delivQueue with
    | (ps, bm) :: rest =>
      .bcastDeliver ps bm { st with delivQueue := rest, preferDeliver := false }
    | [] =>
      match st.sendQueue with
      | (to, pay) :: rest => .send to pay { st with sendQueue := rest }
      | [] =>
        match st.openInv with
        | some m => .bcastReturn m { st with openInv := none, preferDeliver := true }
        | none => .idle
  else
    match st.sendQueue with
    | (to, pay) :: rest => .send to pay { st with sendQueue := rest }
    | [] =>
      match st.openInv with
      | some m => .bcastReturn m { st with openInv := none, preferDeliver := true }
      | none =>
        match st.delivQueue with
        | (ps, bm) :: rest =>
          .bcastDeliver ps bm { st with delivQueue := rest, preferDeliver := false }
        | [] => .idle

/-- Canonical `Send-To-All` broadcast algorithm `BImpl n` in `CAMP_n[∅]` (and `CAMP_n[k-SA]`). -/
def sendToAllBImpl (n : Nat) : BImpl n where
  State := SendToAllState n
  init := fun _ => initSendToAllState n
  onBcastInvoke := fun _ st m =>
    { st with
      openInv := some m
      sendQueue := st.sendQueue ++ (List.finRange n).map (fun q => (q, pairNat m.id m.payload)) }
  onReceive := fun _ st ps msg =>
    let dec := unpairNat msg.payload
    let bm : BMsg := ⟨dec.1, dec.2⟩
    if bm ∈ st.seenMsgs then st
    else
      { st with
        seenMsgs := bm :: st.seenMsgs
        delivQueue := st.delivQueue ++ [(ps, bm)] }
  onKSADecide := fun _ st _ _ => st
  nextStep := fun _ st => sendToAllNextStep st

private theorem sendToAllNextStep_cases {n : Nat} (st : SendToAllState n) :
    (∃ to pay rest, st.sendQueue = (to, pay) :: rest ∧
      sendToAllNextStep st = .send to pay { st with sendQueue := rest } ∧
      (st.preferDeliver = false ∨ st.delivQueue = [])) ∨
    (∃ ps bm rest, st.delivQueue = (ps, bm) :: rest ∧
      sendToAllNextStep st = .bcastDeliver ps bm { st with delivQueue := rest, preferDeliver := false } ∧
      (st.preferDeliver = true ∨ (st.openInv = none ∧ st.sendQueue = []))) ∨
    (∃ m, st.openInv = some m ∧ st.sendQueue = [] ∧
      sendToAllNextStep st = .bcastReturn m { st with openInv := none, preferDeliver := true } ∧
      (st.preferDeliver = false ∨ st.delivQueue = [])) ∨
    (st.openInv = none ∧ st.sendQueue = [] ∧ st.delivQueue = [] ∧ sendToAllNextStep st = .idle) := by
  dsimp only [sendToAllNextStep]
  cases st.preferDeliver
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.sendQueue with
    | cons hd rest => exact Or.inl ⟨hd.1, hd.2, rest, rfl, rfl, Or.inl trivial⟩
    | nil =>
      cases st.openInv with
      | some m => exact Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl, rfl, Or.inl trivial⟩))
      | none =>
        cases st.delivQueue with
        | cons hd rest => exact Or.inr (Or.inl ⟨hd.1, hd.2, rest, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)
        | nil => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  · simp only [↓reduceIte]
    cases st.delivQueue with
    | cons hd rest => exact Or.inr (Or.inl ⟨hd.1, hd.2, rest, rfl, rfl, Or.inl trivial⟩)
    | nil =>
      cases st.sendQueue with
      | cons hd rest => exact Or.inl ⟨hd.1, hd.2, rest, rfl, rfl, Or.inr rfl⟩
      | nil =>
        cases st.openInv with
        | some m => exact Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl, rfl, Or.inr rfl⟩))
        | none => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

private theorem sendToAllNextStep_no_ksaPropose {n : Nat} {st : SendToAllState n}
    {ksa val : Nat} {nxt : SendToAllState n} :
    sendToAllNextStep st ≠ .ksaPropose ksa val nxt := by
  rcases sendToAllNextStep_cases st with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
    ⟨_, _, _, h, _⟩ | ⟨_, _, _, h⟩ <;> rw [h] <;> simp

private theorem sendToAllNextStep_no_internal {n : Nat} {st : SendToAllState n}
    {nxt : SendToAllState n} :
    sendToAllNextStep st ≠ .internal nxt := by
  rcases sendToAllNextStep_cases st with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
    ⟨_, _, _, h, _⟩ | ⟨_, _, _, h⟩ <;> rw [h] <;> simp

private theorem sendToAllNextStep_send_spec {n : Nat} {st : SendToAllState n}
    {to : Fin n} {pay : Nat} {nxt : SendToAllState n}
    (h : sendToAllNextStep st = .send to pay nxt) :
    ∃ rest, st.sendQueue = (to, pay) :: rest ∧ nxt = { st with sendQueue := rest } := by
  rcases sendToAllNextStep_cases st with ⟨_, _, rest, hsq, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ |
    ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc⟩ <;> rw [hc] at h
  · simp only [BImplAction.send.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rest, hsq, rfl⟩
  · cases h
  · cases h
  · cases h

private theorem sendToAllNextStep_deliver_spec {n : Nat} {st : SendToAllState n}
    {ps : Fin n} {bm : BMsg} {nxt : SendToAllState n}
    (h : sendToAllNextStep st = .bcastDeliver ps bm nxt) :
    ∃ rest, st.delivQueue = (ps, bm) :: rest ∧
      nxt = { st with delivQueue := rest, preferDeliver := false } := by
  rcases sendToAllNextStep_cases st with ⟨_, _, _, _, hc, _⟩ | ⟨_, _, rest, hdq, hc, _⟩ |
    ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc⟩ <;> rw [hc] at h
  · cases h
  · simp only [BImplAction.bcastDeliver.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rest, hdq, rfl⟩
  · cases h
  · cases h

private theorem sendToAllNextStep_return_spec {n : Nat} {st : SendToAllState n}
    {m : BMsg} {nxt : SendToAllState n}
    (h : sendToAllNextStep st = .bcastReturn m nxt) :
    st.openInv = some m ∧ st.sendQueue = [] ∧
      nxt = { st with openInv := none, preferDeliver := true } := by
  rcases sendToAllNextStep_cases st with ⟨_, _, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ |
    ⟨_, ho, hsq, hc, _⟩ | ⟨_, _, _, hc⟩ <;> rw [hc] at h
  · cases h
  · cases h
  · simp only [BImplAction.bcastReturn.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ho, hsq, rfl⟩
  · cases h

private theorem sendToAll_env_openInv {n k : Nat} {s : BEnvState n (SendToAllState n)}
    (hr : BEnvReachable k (sendToAllBImpl n) s) :
    ∀ p, (s.st p).openInv = s.openInv p :=
  match hr with
  | .init => fun _ => rfl
  | .envInvoke p m hr' _ _ =>
    let ih := sendToAll_env_openInv hr'
    fun q => by
      by_cases hq : q = p
      · subst q; simp [sendToAllBImpl]
      · simp [hq, ih q]
  | .envReceive ps pr msg hr' _ _ =>
    let ih := sendToAll_env_openInv hr'
    fun q => by
      by_cases hq : q = pr
      · subst q; simp only [setAt_self, sendToAllBImpl]; split <;> exact ih pr
      · simp [hq, ih q]
  | .envKSADecide p ksa w hr' _ _ _ _ =>
    let ih := sendToAll_env_openInv hr'
    fun q => by
      by_cases hq : q = p
      · subst q; simp [sendToAllBImpl, ih p]
      · simp [hq, ih q]
  | .algInternal _ _ _ hstep => absurd hstep sendToAllNextStep_no_internal
  | .algSend p _ _ _ nxt hr' hstep _ =>
    let ih := sendToAll_env_openInv hr'
    fun q => by
      by_cases hq : q = p
      · subst q; obtain ⟨_, _, hn⟩ := sendToAllNextStep_send_spec hstep; simp [setAt, hn, ih p]
      · simp [hq, ih q]
  | .algKSAPropose _ _ _ _ _ hstep _ => absurd hstep sendToAllNextStep_no_ksaPropose
  | .algBcastDeliver p _ _ nxt hr' hstep =>
    let ih := sendToAll_env_openInv hr'
    fun q => by
      by_cases hq : q = p
      · subst q; obtain ⟨_, _, hn⟩ := sendToAllNextStep_deliver_spec hstep; simp [setAt, hn, ih p]
      · simp [hq, ih q]
  | .algBcastReturn p _ nxt hr' hstep _ =>
    let ih := sendToAll_env_openInv hr'
    fun q => by
      by_cases hq : q = p
      · subst q; obtain ⟨_, _, hn⟩ := sendToAllNextStep_return_spec hstep; simp [setAt, hn]
      · simp [hq, ih q]

private theorem sendToAllNextStep_not_idle_iff {n : Nat} {st : SendToAllState n} :
    sendToAllNextStep st ≠ .idle ↔
      (st.sendQueue ≠ [] ∨ st.openInv ≠ none ∨ st.delivQueue ≠ []) := by
  dsimp only [sendToAllNextStep]
  cases st.preferDeliver <;> cases st.delivQueue <;> cases st.sendQueue <;> cases st.openInv <;> simp

/-- Single-step strict trajectory transition relation for `B : BImpl n` along `ρ`. -/
def BImplStrictEvol {n : Nat} (B : BImpl n) (ρ : CAMPTrace n)
    (st : Nat → Fin n → B.State) : Prop :=
  ∀ t, match ρ t with
    | none => st (t + 1) = st t
    | some s =>
      (∀ q, q ≠ s.proc → st (t + 1) q = st t q) ∧
      match s.act with
      | .bcastInvoke msg => st (t + 1) s.proc = B.onBcastInvoke s.proc (st t s.proc) msg
      | .receive sender msg => st (t + 1) s.proc = B.onReceive s.proc (st t s.proc) sender msg
      | .ksaDecide ksa val => st (t + 1) s.proc = B.onKSADecide s.proc (st t s.proc) ksa val
      | .localStep =>
        match B.nextStep s.proc (st t s.proc) with
        | .internal next => st (t + 1) s.proc = next
        | _ => st (t + 1) s.proc = st t s.proc
      | .send to msg =>
        ∃ next, B.nextStep s.proc (st t s.proc) = .send to msg.payload next ∧
          st (t + 1) s.proc = next
      | .ksaPropose ksa val =>
        ∃ next, B.nextStep s.proc (st t s.proc) = .ksaPropose ksa val next ∧
          st (t + 1) s.proc = next
      | .bcastDeliver sender msg =>
        ∃ next, B.nextStep s.proc (st t s.proc) = .bcastDeliver sender msg next ∧
          st (t + 1) s.proc = next
      | .bcastReturn msg =>
        ∃ next, B.nextStep s.proc (st t s.proc) = .bcastReturn msg next ∧
          st (t + 1) s.proc = next

/-- Non-idle check predicate required by `BImplFair`. -/
def BImplNotIdle {n : Nat} (B : BImpl n) (p : Fin n) (s : B.State) : Prop :=
  !(B.nextStep p s matches .idle)

/-- Enabled-step action predicate required by `BImplFair`. -/
def BImplFairAct {n : Nat} (B : BImpl n) (p : Fin n) (s : B.State) (a : CAMPAction n) : Prop :=
  match a with
  | .localStep => (B.nextStep p s matches .internal _)
  | .send _ _ => True | .ksaPropose _ _ => True
  | .bcastDeliver _ _ => True | .bcastReturn _ => True | _ => False

/-- Enabled-step fairness condition for `B : BImpl n` along `ρ`. -/
def BImplFair {n : Nat} (B : BImpl n) (ρ : CAMPTrace n)
    (st : Nat → Fin n → B.State) : Prop :=
  ∀ t p, NonFaulty ρ p → (∀ t₀ ≥ t, BImplNotIdle B p (st t₀ p)) →
    ∃ t' ≥ t, ∃ s, ρ t' = some s ∧ s.proc = p ∧ BImplFairAct B p (st t' p) s.act

/-- Strict trajectory well-formedness for a reactive broadcast implementation `B : BImpl n`,
matching `WellFormedBImpl` and additionally pinning `.localStep` when `B.nextStep` is non-internal
so idle local steps preserve process state. -/
def WellFormedBImplStrict {n : Nat} (B : BImpl n) (ρ : CAMPTrace n) : Prop :=
  ∃ st : Nat → Fin n → B.State,
    st 0 = B.init ∧ BImplStrictEvol B ρ st ∧ BImplFair B ρ st ∧ BWellFormed (extractBTrace ρ)

/-- Every strictly well-formed `BImpl` trace is well-formed in the sense of `WellFormedBImpl`. -/
theorem wellFormedBImplStrict_to_wellFormed {n : Nat} {B : BImpl n} {ρ : CAMPTrace n}
    (h : WellFormedBImplStrict B ρ) : WellFormedBImpl B ρ := by
  obtain ⟨st, h0, hevol, hfair, hbwf⟩ := h
  refine ⟨st, h0, fun t => ?_, fun t p hnf hni => ?_, hbwf⟩
  · have ht := hevol t
    cases hρ : ρ t with
    | none => rw [hρ] at ht; exact ht
    | some s =>
      rw [hρ] at ht
      refine ⟨ht.1, ?_⟩
      rcases s with ⟨proc, act⟩
      dsimp only at ht ⊢
      cases act with
      | localStep =>
        have hl := ht.2
        cases hns : B.nextStep proc (st t proc) with
        | internal next => rw [hns] at hl; exact fun _ => ⟨next, rfl, hl⟩
        | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
          intro hm; cases hm
      | bcastInvoke _ | receive _ _ | ksaDecide _ _ | send _ _ | ksaPropose _ _
      | bcastDeliver _ _ | bcastReturn _ => exact ht.2
  · obtain ⟨t', ht', s, hρt', hsp, hact⟩ := hfair t p hnf fun t₀ ht0 => by
      have h0 := hni t₀ ht0
      dsimp only [BImplNotIdle]
      cases hns : B.nextStep p (st t₀ p) with
      | idle => rw [hns] at h0; cases h0
      | internal _ | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ => rfl
    refine ⟨t', ht', s, hρt', hsp, ?_⟩
    dsimp only [BImplFairAct] at hact
    cases ha : s.act with
    | bcastInvoke _ | receive _ _ | ksaDecide _ _ => rw [ha] at hact; cases hact
    | send _ _ | ksaPropose _ _ | bcastDeliver _ _ | bcastReturn _ => trivial
    | localStep =>
      rw [ha] at hact; dsimp only at hact ⊢
      cases hns : B.nextStep p (st t' p) with
      | internal _ => rfl
      | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
        rw [hns] at hact; cases hact

/-- Admissible `CAMP_n[k-SA]` run for `B : BImpl n` using `WellFormedBImplStrict`. -/
def AdmissibleBImplStrictRun {n k : Nat} (B : BImpl n) (ρ : CAMPTrace n) : Prop :=
  SRAdmissible ρ ∧ KSAAdmissible ρ k ∧ WellFormedBImplStrict B ρ ∧
  (∀ t₁ t₂ p₁ p₂ to₁ to₂ m,
    ρ t₁ = some ⟨p₁, .send to₁ m⟩ → ρ t₂ = some ⟨p₂, .send to₂ m⟩ → t₁ = t₂)

/-- Every strictly admissible `BImpl` run is an `AdmissibleBImplRun`. -/
theorem admissibleBImplStrictRun_to_admissible {n k : Nat} {B : BImpl n} {ρ : CAMPTrace n}
    (h : AdmissibleBImplStrictRun (k := k) B ρ) : AdmissibleBImplRun (k := k) B ρ :=
  ⟨h.1, h.2.1, wellFormedBImplStrict_to_wellFormed h.2.2.1, h.2.2.2⟩

/-- Broadcast implementation relation under strict local-step state preservation. -/
def ImplementsBroadcastStrict {n k : Nat} (Spec : BroadcastSpec n BMsg) (B : BImpl n) : Prop :=
  BImplClientSafe k B ∧
  ∀ ρ : CAMPTrace n, AdmissibleBImplStrictRun (k := k) B ρ → Spec.Admissible (extractBTrace ρ)

/-- Any `B : BImpl n` satisfying `ImplementsBroadcast` also satisfies `ImplementsBroadcastStrict`. -/
theorem implementsBroadcast_to_strict {n k : Nat} {Spec : BroadcastSpec n BMsg} {B : BImpl n}
    (h : ImplementsBroadcast (k := k) Spec B) : ImplementsBroadcastStrict (k := k) Spec B :=
  ⟨h.1, fun ρ hρ => h.2 ρ (admissibleBImplStrictRun_to_admissible hρ)⟩

/-- `sendToAllBImpl` satisfies the client-interface discipline `BImplClientSafe`. -/
theorem sendToAllBImpl_clientSafe (n k : Nat) :
    BImplClientSafe k (sendToAllBImpl n) := by
  intro s hr p
  refine ⟨fun ksa val nxt hstep => absurd hstep sendToAllNextStep_no_ksaPropose, fun m nxt hstep => ?_⟩
  have hret := (sendToAllNextStep_return_spec hstep).1
  rw [← sendToAll_env_openInv hr p, hret]

private structure SendToAllTrajInv {n : Nat} (ρ : CAMPTrace n)
    (st : Nat → Fin n → SendToAllState n) (t : Nat) (p : Fin n) : Prop where
  open_none_sendEmpty : (st t p).openInv = none → (st t p).sendQueue = []
  open_some_inv : ∀ m, (st t p).openInv = some m →
    ∃ t_inv < t, ρ t_inv = some ⟨p, .bcastInvoke m⟩ ∧
      ∀ tr, t_inv < tr → tr < t → ρ tr ≠ some ⟨p, .bcastReturn m⟩
  sendQueue_spec : ∀ e ∈ (st t p).sendQueue,
    let d := unpairNat e.2
    ∃ t_inv < t, ρ t_inv = some ⟨p, .bcastInvoke ⟨d.1, d.2⟩⟩
  delivQueue_spec : ∀ ps bm, (ps, bm) ∈ (st t p).delivQueue →
    ∃ t_r < t, ∃ pmsg, ρ t_r = some ⟨p, .receive ps pmsg⟩ ∧
      unpairNat pmsg.payload = (bm.id, bm.payload)
  seen_iff : ∀ bm, bm ∈ (st t p).seenMsgs ↔
    (∃ ps, (ps, bm) ∈ (st t p).delivQueue) ∨
      ∃ t_d < t, ∃ ps, ρ t_d = some ⟨p, .bcastDeliver ps bm⟩
  deliv_not_yet : ∀ ps bm, (ps, bm) ∈ (st t p).delivQueue →
    ∀ t_d < t, ∀ ps', ρ t_d ≠ some ⟨p, .bcastDeliver ps' bm⟩
  deliv_nodup : ((st t p).delivQueue.map Prod.snd).Nodup

private theorem sendToAllNextStep_deliver_prefer_or {n : Nat} {st : SendToAllState n}
    {ps : Fin n} {bm : BMsg} {nxt : SendToAllState n}
    (h : sendToAllNextStep st = .bcastDeliver ps bm nxt) :
    st.preferDeliver = true ∨ (st.openInv = none ∧ st.sendQueue = []) := by
  rcases sendToAllNextStep_cases st with ⟨_, _, _, _, hc, _⟩ | ⟨_, _, _, _, hc, hp⟩ |
    ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc⟩ <;> rw [hc] at h
  · cases h
  · exact hp
  · cases h
  · cases h

private theorem sendToAll_trajInv {n : Nat} {ρ : CAMPTrace n} {st : Nat → Fin n → SendToAllState n}
    (hst0 : st 0 = (sendToAllBImpl n).init) (hevol : BImplStrictEvol (sendToAllBImpl n) ρ st)
    (hbwf : BWellFormed (extractBTrace ρ)) : ∀ t p, SendToAllTrajInv ρ st t p := by
  intro t
  induction t with
  | zero =>
    intro p
    have h0 : st 0 p = initSendToAllState n := by rw [hst0]; rfl
    refine ⟨(fun _ => by rw [h0]; rfl),
      (fun _ h => by rw [h0] at h; simp [initSendToAllState] at h),
      (fun _ h => by rw [h0] at h; simp [initSendToAllState] at h),
      (fun _ _ h => by rw [h0] at h; simp [initSendToAllState] at h),
      (fun bm => ⟨fun h => by rw [h0] at h; simp [initSendToAllState] at h, fun h => ?_⟩),
      (fun _ _ h => by rw [h0] at h; simp [initSendToAllState] at h),
      by rw [h0]; exact List.nodup_nil⟩
    rcases h with ⟨_, h⟩ | ⟨_, h, _⟩
    · rw [h0] at h; simp [initSendToAllState] at h
    · omega
  | succ t ih =>
    intro p
    have itp := ih p
    have hstep := hevol t
    have hOpenSame :
        (st (t + 1) p).openInv = (st t p).openInv →
        (st (t + 1) p).sendQueue = (st t p).sendQueue →
        (∀ m, ρ t ≠ some ⟨p, .bcastReturn m⟩) →
        ((st (t + 1) p).openInv = none → (st (t + 1) p).sendQueue = []) ∧
        (∀ m, (st (t + 1) p).openInv = some m →
          ∃ t_inv < t + 1, ρ t_inv = some ⟨p, .bcastInvoke m⟩ ∧
            ∀ tr, t_inv < tr → tr < t + 1 → ρ tr ≠ some ⟨p, .bcastReturn m⟩) ∧
        (∀ e ∈ (st (t + 1) p).sendQueue,
          let d := unpairNat e.2
          ∃ t_inv < t + 1, ρ t_inv = some ⟨p, .bcastInvoke ⟨d.1, d.2⟩⟩) := by
      intro hO hS hNoR
      rw [hO, hS]
      refine ⟨itp.open_none_sendEmpty, ?_, ?_⟩
      · intro m hm
        obtain ⟨ti, hlt, hi, hnr⟩ := itp.open_some_inv m hm
        refine ⟨ti, Nat.lt_succ_of_lt hlt, hi, fun tr h1 h2 => ?_⟩
        cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h2) with
        | inl hlt' => exact hnr tr h1 hlt'
        | inr heq => subst heq; exact hNoR m
      · intro e he; obtain ⟨ti, hlt, hi⟩ := itp.sendQueue_spec e he
        exact ⟨ti, Nat.lt_succ_of_lt hlt, hi⟩
    have hDelivSame :
        (st (t + 1) p).delivQueue = (st t p).delivQueue →
        (st (t + 1) p).seenMsgs = (st t p).seenMsgs →
        (∀ q m, ρ t ≠ some ⟨p, .bcastDeliver q m⟩) →
        (∀ ps bm, (ps, bm) ∈ (st (t + 1) p).delivQueue →
          ∃ t_r < t + 1, ∃ pmsg, ρ t_r = some ⟨p, .receive ps pmsg⟩ ∧
            unpairNat pmsg.payload = (bm.id, bm.payload)) ∧
        (∀ bm, bm ∈ (st (t + 1) p).seenMsgs ↔
          (∃ ps, (ps, bm) ∈ (st (t + 1) p).delivQueue) ∨
            ∃ t_d < t + 1, ∃ ps, ρ t_d = some ⟨p, .bcastDeliver ps bm⟩) ∧
        (∀ ps bm, (ps, bm) ∈ (st (t + 1) p).delivQueue →
          ∀ t_d < t + 1, ∀ ps', ρ t_d ≠ some ⟨p, .bcastDeliver ps' bm⟩) ∧
        ((st (t + 1) p).delivQueue.map Prod.snd).Nodup := by
      intro hD hM hNoB
      rw [hD, hM]
      refine ⟨?_, ?_, ?_, itp.deliv_nodup⟩
      · intro ps bm hm; obtain ⟨tr, hlt, pm, hr, hd⟩ := itp.delivQueue_spec ps bm hm
        exact ⟨tr, Nat.lt_succ_of_lt hlt, pm, hr, hd⟩
      · intro bm; constructor
        · intro hm; rcases (itp.seen_iff bm).1 hm with h1 | ⟨td, hlt, ps, hd⟩
          · exact Or.inl h1
          · exact Or.inr ⟨td, Nat.lt_succ_of_lt hlt, ps, hd⟩
        · intro h; rcases h with h1 | ⟨td, hlt, ps, hd⟩
          · exact (itp.seen_iff bm).2 (Or.inl h1)
          · cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with
            | inl hlt' => exact (itp.seen_iff bm).2 (Or.inr ⟨td, hlt', ps, hd⟩)
            | inr heq => subst heq; exact absurd hd (hNoB ps bm)
      · intro ps bm hm td hlt ps' hd
        cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with
        | inl hlt' => exact itp.deliv_not_yet ps bm hm td hlt' ps' hd
        | inr heq => subst heq; exact hNoB ps' bm hd
    have hstay : st (t + 1) p = st t p → (∀ q m, ρ t ≠ some ⟨p, .bcastDeliver q m⟩) →
        (∀ m, ρ t ≠ some ⟨p, .bcastReturn m⟩) → SendToAllTrajInv ρ st (t + 1) p := by
      intro hEq hNoB hNoR
      have ho := hOpenSame (congrArg SendToAllState.openInv hEq)
        (congrArg SendToAllState.sendQueue hEq) hNoR
      have hd := hDelivSame (congrArg SendToAllState.delivQueue hEq)
        (congrArg SendToAllState.seenMsgs hEq) hNoB
      exact ⟨ho.1, ho.2.1, ho.2.2, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
    cases hρ : ρ t with
    | none =>
      rw [hρ] at hstep
      exact hstay (congrFun hstep p) (fun _ _ h => by rw [hρ] at h; cases h)
        (fun _ h => by rw [hρ] at h; cases h)
    | some s =>
      rw [hρ] at hstep
      by_cases hp : s.proc = p
      · rcases s with ⟨q0, a0⟩; dsimp only at hp hstep; subst q0
        cases a0 with
        | bcastInvoke msg =>
          have hst1 : st (t + 1) p = (sendToAllBImpl n).onBcastInvoke p (st t p) msg := hstep.2
          have hOpenNone : (st t p).openInv = none := by
            cases ho : (st t p).openInv with
            | none => rfl
            | some mOld =>
              obtain ⟨t_old, hltOld, hinvOld, hnoRetOld⟩ := itp.open_some_inv mOld ho
              have h1B : (extractBTrace ρ).steps t_old = some ⟨p, .invoke mOld⟩ := by
                simp [extractBTrace, hinvOld, CAMPStep.toBStep, CAMPAction.toBAction]
              have h2B : (extractBTrace ρ).steps t = some ⟨p, .invoke msg⟩ := by
                simp [extractBTrace, hρ, CAMPStep.toBStep, CAMPAction.toBAction]
              obtain ⟨tret, hl1, hl2, hretB⟩ := hbwf.2.2.2 t_old t p mOld msg hltOld h1B h2B
              simp only [extractBTrace, Option.bind_eq_some_iff] at hretB
              obtain ⟨⟨q', a'⟩, hq', hs'⟩ := hretB
              cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
              obtain ⟨rfl, rfl⟩ := hs'
              exact absurd hq' (hnoRetOld tret hl1 hl2)
          have hEmpty : (st t p).sendQueue = [] := itp.open_none_sendEmpty hOpenNone
          have hd := hDelivSame (by rw [hst1]; rfl) (by rw [hst1]; rfl)
            (fun _ _ h => by rw [hρ] at h; cases h)
          refine ⟨(fun h => by rw [hst1] at h; cases h), ?_, ?_, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
          · intro m hm; rw [hst1] at hm; simp only [sendToAllBImpl, Option.some.injEq] at hm
            subst hm; exact ⟨t, Nat.lt_succ_self t, hρ, fun _ h1 h2 => by omega⟩
          · intro e he; rw [hst1] at he
            dsimp only [sendToAllBImpl] at he
            rw [hEmpty, List.nil_append, List.mem_map] at he
            obtain ⟨q, _, hEq⟩ := he; rw [← hEq]; dsimp only; rw [unpairNat_pairNat]
            exact ⟨t, Nat.lt_succ_self t, hρ⟩
        | receive sender msg =>
          have hst1 : st (t + 1) p = (sendToAllBImpl n).onReceive p (st t p) sender msg := hstep.2
          let bm0 : BMsg := ⟨(unpairNat msg.payload).1, (unpairNat msg.payload).2⟩
          by_cases hseen : bm0 ∈ (st t p).seenMsgs
          · have hEq : st (t + 1) p = st t p := by
              rw [hst1]; dsimp only [sendToAllBImpl]; split
              · rfl
              · next hc => exact absurd hseen hc
            exact hstay hEq (fun _ _ h => by rw [hρ] at h; cases h)
              (fun _ h => by rw [hρ] at h; cases h)
          · have hEq : st (t + 1) p = { st t p with
                seenMsgs := bm0 :: (st t p).seenMsgs
                delivQueue := (st t p).delivQueue ++ [(sender, bm0)] } := by
              rw [hst1]; dsimp only [sendToAllBImpl]; split
              · next hc => exact absurd hc hseen
              · rfl
            have ho := hOpenSame (by rw [hEq]) (by rw [hEq])
              (fun _ h => by rw [hρ] at h; cases h)
            have hNotInDeliv : bm0 ∉ (st t p).delivQueue.map Prod.snd := by
              intro hm; rw [List.mem_map] at hm
              obtain ⟨⟨ps', bm'⟩, hmem, hbm⟩ := hm; dsimp only at hbm; subst hbm
              exact hseen ((itp.seen_iff bm0).2 (Or.inl ⟨ps', hmem⟩))
            have hNodupNew : ((st (t + 1) p).delivQueue.map Prod.snd).Nodup := by
              rw [hEq]; dsimp only
              rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
              refine ⟨itp.deliv_nodup, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩,
                fun a ha b hb heq => ?_⟩
              simp only [List.mem_singleton] at hb; rw [heq, hb] at ha; exact hNotInDeliv ha
            refine ⟨ho.1, ho.2.1, ho.2.2, ?_, ?_, ?_, hNodupNew⟩
            · intro ps bm hm; rw [hEq] at hm; dsimp only at hm
              rw [List.mem_append, List.mem_singleton] at hm
              rcases hm with h1 | h2
              · obtain ⟨tr, hlt, pm, hr, hd⟩ := itp.delivQueue_spec ps bm h1
                exact ⟨tr, Nat.lt_succ_of_lt hlt, pm, hr, hd⟩
              · obtain ⟨hps, hbm⟩ := Prod.mk.inj h2; rw [hps, hbm]
                exact ⟨t, Nat.lt_succ_self t, msg, hρ, Prod.ext rfl rfl⟩
            · intro bm; rw [hEq]; dsimp only; constructor
              · intro hm; cases List.mem_cons.1 hm with
                | inl h => subst h; exact Or.inl ⟨sender, by simp⟩
                | inr hr =>
                  rcases (itp.seen_iff bm).1 hr with ⟨ps, hps⟩ | ⟨td, hlt, ps, hd⟩
                  · exact Or.inl ⟨ps, List.mem_append_left _ hps⟩
                  · exact Or.inr ⟨td, Nat.lt_succ_of_lt hlt, ps, hd⟩
              · intro h; rcases h with ⟨ps, hps⟩ | ⟨td, hlt, ps, hd⟩
                · rw [List.mem_append, List.mem_singleton] at hps
                  rcases hps with h1 | h2
                  · exact List.mem_cons_of_mem _ ((itp.seen_iff bm).2 (Or.inl ⟨ps, h1⟩))
                  · obtain ⟨_, hbm⟩ := Prod.mk.inj h2; rw [hbm]; exact List.mem_cons_self
                · cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with
                  | inl hlt' =>
                    exact List.mem_cons_of_mem _ ((itp.seen_iff bm).2 (Or.inr ⟨td, hlt', ps, hd⟩))
                  | inr heq => subst heq; rw [hρ] at hd; cases hd
            · intro ps bm hm td hlt ps' hd; rw [hEq] at hm; dsimp only at hm
              rw [List.mem_append, List.mem_singleton] at hm
              rcases hm with h1 | h2
              · cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with
                | inl hlt' => exact itp.deliv_not_yet ps bm h1 td hlt' ps' hd
                | inr heq => subst heq; rw [hρ] at hd; cases hd
              · obtain ⟨_, hbm⟩ := Prod.mk.inj h2; rw [hbm] at hd
                cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with
                | inl hlt' => exact hseen ((itp.seen_iff bm0).2 (Or.inr ⟨td, hlt', ps', hd⟩))
                | inr heq => subst heq; rw [hρ] at hd; cases hd
        | ksaDecide _ _ =>
          exact hstay (by rw [hstep.2]; rfl) (fun _ _ h => by rw [hρ] at h; cases h)
            (fun _ h => by rw [hρ] at h; cases h)
        | localStep =>
          have hEq : st (t + 1) p = st t p := by
            have hl := hstep.2
            cases hns : (sendToAllBImpl n).nextStep p (st t p) with
            | internal _ => exact absurd hns sendToAllNextStep_no_internal
            | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _
            | bcastReturn _ _ => rw [hns] at hl; exact hl
          exact hstay hEq (fun _ _ h => by rw [hρ] at h; cases h) (fun _ h => by rw [hρ] at h; cases h)
        | send _ _ =>
          obtain ⟨nxt, hns, hnext⟩ := hstep.2
          obtain ⟨rest, hsq, hnxtEq⟩ := sendToAllNextStep_send_spec hns
          have hd := hDelivSame (by rw [hnext, hnxtEq]) (by rw [hnext, hnxtEq])
            (fun _ _ h => by rw [hρ] at h; cases h)
          refine ⟨fun ho => ?_, ?_, ?_, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
          · rw [hnext, hnxtEq] at ho; exact absurd (itp.open_none_sendEmpty ho) (by rw [hsq]; simp)
          · intro m hm; rw [hnext, hnxtEq] at hm; dsimp only at hm
            obtain ⟨ti, hlt, hi, hnr⟩ := itp.open_some_inv m hm
            refine ⟨ti, Nat.lt_succ_of_lt hlt, hi, fun tr h1 h2 => ?_⟩
            cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h2) with
            | inl hlt' => exact hnr tr h1 hlt'
            | inr heq => subst heq; rw [hρ]; intro h; cases h
          · intro e he; rw [hnext, hnxtEq] at he; dsimp only at he
            obtain ⟨ti, hlt, hi⟩ := itp.sendQueue_spec e (by rw [hsq]; exact List.mem_cons_of_mem _ he)
            exact ⟨ti, Nat.lt_succ_of_lt hlt, hi⟩
        | ksaPropose _ _ =>
          obtain ⟨_, hns, _⟩ := hstep.2; exact absurd hns sendToAllNextStep_no_ksaPropose
        | bcastDeliver sender msg =>
          obtain ⟨nxt, hns, hnext⟩ := hstep.2
          obtain ⟨rest, hdq, hnxtEq⟩ := sendToAllNextStep_deliver_spec hns
          have ho := hOpenSame (by rw [hnext, hnxtEq]) (by rw [hnext, hnxtEq])
            (fun _ h => by rw [hρ] at h; cases h)
          have hndFull := itp.deliv_nodup
          rw [hdq, List.map_cons, List.nodup_cons] at hndFull
          refine ⟨ho.1, ho.2.1, ho.2.2, ?_, ?_, ?_, by rw [hnext, hnxtEq]; exact hndFull.2⟩
          · intro ps bm hm; rw [hnext, hnxtEq] at hm; dsimp only at hm
            obtain ⟨tr, hlt, pm, hr, hd⟩ := itp.delivQueue_spec ps bm (by rw [hdq]; simp [hm])
            exact ⟨tr, Nat.lt_succ_of_lt hlt, pm, hr, hd⟩
          · intro bm; rw [hnext, hnxtEq]; dsimp only; constructor
            · intro hm; rcases (itp.seen_iff bm).1 hm with ⟨ps, hps⟩ | ⟨td, hlt, ps, hd⟩
              · rw [hdq] at hps; cases List.mem_cons.1 hps with
                | inl h => obtain ⟨_, hbm⟩ := Prod.mk.inj h
                           exact Or.inr ⟨t, Nat.lt_succ_self t, sender, by rw [hbm]; exact hρ⟩
                | inr htail => exact Or.inl ⟨ps, htail⟩
              · exact Or.inr ⟨td, Nat.lt_succ_of_lt hlt, ps, hd⟩
            · intro h; rcases h with ⟨ps, hps⟩ | ⟨td, hlt, ps, hd⟩
              · exact (itp.seen_iff bm).2 (Or.inl ⟨ps, by rw [hdq]; exact List.mem_cons_of_mem _ hps⟩)
              · cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with
                | inl hlt' => exact (itp.seen_iff bm).2 (Or.inr ⟨td, hlt', ps, hd⟩)
                | inr heq =>
                  subst heq; rw [hρ] at hd
                  simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.bcastDeliver.injEq] at hd
                  rw [← hd.2.2]; exact (itp.seen_iff msg).2 (Or.inl ⟨sender, by rw [hdq]; simp⟩)
          · intro ps bm hm td hlt ps' hd; rw [hnext, hnxtEq] at hm; dsimp only at hm
            cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with
            | inl hlt' =>
              exact itp.deliv_not_yet ps bm (by rw [hdq]; exact List.mem_cons_of_mem _ hm) td hlt' ps' hd
            | inr heq =>
              subst heq; rw [hρ] at hd
              simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.bcastDeliver.injEq] at hd
              apply hndFull.1; rw [hd.2.2]; exact List.mem_map.2 ⟨(ps, bm), hm, rfl⟩
        | bcastReturn _ =>
          obtain ⟨nxt, hns, hnext⟩ := hstep.2
          obtain ⟨_, hsq, hnxtEq⟩ := sendToAllNextStep_return_spec hns
          have hd := hDelivSame (by rw [hnext, hnxtEq]) (by rw [hnext, hnxtEq])
            (fun _ _ h => by rw [hρ] at h; cases h)
          refine ⟨(fun _ => by rw [hnext, hnxtEq]; exact hsq),
            (fun _ h => by rw [hnext, hnxtEq] at h; cases h),
            (fun e he => by rw [hnext, hnxtEq] at he; dsimp only at he; rw [hsq] at he; cases he),
            hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
      · exact hstay (hstep.1 p (Ne.symm hp))
          (fun q m h => by
            rw [hρ] at h; simp only [Option.some.injEq] at h; exact hp (congrArg CAMPStep.proc h))
          (fun m h => by
            rw [hρ] at h; simp only [Option.some.injEq] at h; exact hp (congrArg CAMPStep.proc h))

private theorem sendToAll_sendQueue_removed_by_send {n : Nat} {ρ : CAMPTrace n}
    {st : Nat → Fin n → SendToAllState n} (hevol : BImplStrictEvol (sendToAllBImpl n) ρ st)
    {ps : Fin n} {e : Fin n × Nat} {u₀ u : Nat} (hle : u₀ ≤ u)
    (hin : e ∈ (st u₀ ps).sendQueue) (hout : e ∉ (st u ps).sendQueue) :
    ∃ ts, u₀ ≤ ts ∧ ts < u ∧ ∃ pid, ρ ts = some ⟨ps, .send e.1 ⟨pid, e.2⟩⟩ := by
  induction u with
  | zero => rw [show u₀ = 0 from by omega] at hin; exact absurd hin hout
  | succ u ih =>
    by_cases hle' : u₀ ≤ u
    · by_cases hinu : e ∈ (st u ps).sendQueue
      · have hs := hevol u
        cases hρ : ρ u with
        | none => rw [hρ] at hs; exact absurd (by rw [congrFun hs ps]; exact hinu) hout
        | some s =>
          rw [hρ] at hs
          by_cases hp : s.proc = ps
          · rcases s with ⟨q0, a0⟩; dsimp only at hp hs; subst q0
            cases a0 with
            | bcastInvoke _ => rw [hs.2] at hout; exact absurd (List.mem_append_left _ hinu) hout
            | receive _ _ =>
              rw [hs.2] at hout
              dsimp only [sendToAllBImpl] at hout
              split at hout <;> exact absurd hinu hout
            | ksaDecide _ _ => rw [hs.2] at hout; exact absurd hinu hout
            | localStep =>
              have hl := hs.2
              cases hns : (sendToAllBImpl n).nextStep ps (st u ps) with
              | internal _ => exact absurd hns sendToAllNextStep_no_internal
              | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _
              | bcastReturn _ _ => rw [hns] at hl; rw [hl] at hout; exact absurd hinu hout
            | ksaPropose _ _ => obtain ⟨_, hns, _⟩ := hs.2; exact absurd hns sendToAllNextStep_no_ksaPropose
            | bcastDeliver _ _ =>
              obtain ⟨_, hns, hnext⟩ := hs.2; obtain ⟨_, _, hn⟩ := sendToAllNextStep_deliver_spec hns
              rw [hnext, hn] at hout; exact absurd hinu hout
            | bcastReturn _ =>
              obtain ⟨_, hns, _⟩ := hs.2; rw [(sendToAllNextStep_return_spec hns).2.1] at hinu; cases hinu
            | send to msg =>
              obtain ⟨_, hns, hnext⟩ := hs.2; obtain ⟨_, hsq, hn⟩ := sendToAllNextStep_send_spec hns
              rw [hsq] at hinu; rw [hnext, hn] at hout
              cases List.mem_cons.1 hinu with
              | inl hEq => refine ⟨u, hle', Nat.lt_succ_self u, msg.id, ?_⟩; rw [hEq]; exact hρ
              | inr htail => exact absurd htail hout
          · rw [hs.1 ps (Ne.symm hp)] at hout; exact absurd hinu hout
      · obtain ⟨ts, h1, h2, pid, hts⟩ := ih hle' hinu
        exact ⟨ts, h1, Nat.lt_trans h2 (Nat.lt_succ_self u), pid, hts⟩
    · rw [show u₀ = u + 1 from by omega] at hin; exact absurd hin hout

private theorem sendToAll_delivQueue_removed_by_deliver {n : Nat} {ρ : CAMPTrace n}
    {st : Nat → Fin n → SendToAllState n} (hevol : BImplStrictEvol (sendToAllBImpl n) ρ st)
    {pr : Fin n} {d : Fin n × BMsg} {u₀ u : Nat} (hle : u₀ ≤ u)
    (hin : d ∈ (st u₀ pr).delivQueue) (hout : d ∉ (st u pr).delivQueue) :
    ∃ td, u₀ ≤ td ∧ td < u ∧ ρ td = some ⟨pr, .bcastDeliver d.1 d.2⟩ := by
  induction u with
  | zero => rw [show u₀ = 0 from by omega] at hin; exact absurd hin hout
  | succ u ih =>
    by_cases hle' : u₀ ≤ u
    · by_cases hinu : d ∈ (st u pr).delivQueue
      · have hs := hevol u
        cases hρ : ρ u with
        | none => rw [hρ] at hs; exact absurd (by rw [congrFun hs pr]; exact hinu) hout
        | some s =>
          rw [hρ] at hs
          by_cases hp : s.proc = pr
          · rcases s with ⟨q0, a0⟩; dsimp only at hp hs; subst q0
            cases a0 with
            | bcastInvoke _ => rw [hs.2] at hout; exact absurd hinu hout
            | receive _ _ =>
              rw [hs.2] at hout; dsimp only [sendToAllBImpl] at hout
              split at hout
              · exact absurd hinu hout
              · exact absurd (List.mem_append_left _ hinu) hout
            | ksaDecide _ _ => rw [hs.2] at hout; exact absurd hinu hout
            | localStep =>
              have hl := hs.2
              cases hns : (sendToAllBImpl n).nextStep pr (st u pr) with
              | internal _ => exact absurd hns sendToAllNextStep_no_internal
              | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _
              | bcastReturn _ _ => rw [hns] at hl; rw [hl] at hout; exact absurd hinu hout
            | ksaPropose _ _ => obtain ⟨_, hns, _⟩ := hs.2; exact absurd hns sendToAllNextStep_no_ksaPropose
            | send _ _ =>
              obtain ⟨_, hns, hnext⟩ := hs.2; obtain ⟨_, _, hn⟩ := sendToAllNextStep_send_spec hns
              rw [hnext, hn] at hout; exact absurd hinu hout
            | bcastReturn _ =>
              obtain ⟨_, hns, hnext⟩ := hs.2; obtain ⟨_, _, hn⟩ := sendToAllNextStep_return_spec hns
              rw [hnext, hn] at hout; exact absurd hinu hout
            | bcastDeliver _ _ =>
              obtain ⟨_, hns, hnext⟩ := hs.2; obtain ⟨_, hdq, hn⟩ := sendToAllNextStep_deliver_spec hns
              rw [hdq] at hinu; rw [hnext, hn] at hout
              cases List.mem_cons.1 hinu with
              | inl hEq => refine ⟨u, hle', Nat.lt_succ_self u, ?_⟩; rw [hEq]; exact hρ
              | inr htail => exact absurd htail hout
          · rw [hs.1 pr (Ne.symm hp)] at hout; exact absurd hinu hout
      · obtain ⟨td, h1, h2, htd⟩ := ih hle' hinu
        exact ⟨td, h1, Nat.lt_trans h2 (Nat.lt_succ_self u), htd⟩
    · rw [show u₀ = u + 1 from by omega] at hin; exact absurd hin hout

private theorem sendToAll_no_bcastInvoke_when_open {n : Nat} {ρ : CAMPTrace n}
    {st : Nat → Fin n → SendToAllState n} (hbwf : BWellFormed (extractBTrace ρ))
    (hinv : ∀ t p, SendToAllTrajInv ρ st t p) {u : Nat} {p : Fin n} {m m' : BMsg}
    (ho : (st u p).openInv = some m) (hρ : ρ u = some ⟨p, .bcastInvoke m'⟩) : False := by
  obtain ⟨t0, hlt0, hinv0, hnr0⟩ := (hinv u p).open_some_inv m ho
  have h1B : (extractBTrace ρ).steps t0 = some ⟨p, .invoke m⟩ := by
    simp [extractBTrace, hinv0, CAMPStep.toBStep, CAMPAction.toBAction]
  have h2B : (extractBTrace ρ).steps u = some ⟨p, .invoke m'⟩ := by
    simp [extractBTrace, hρ, CAMPStep.toBStep, CAMPAction.toBAction]
  obtain ⟨tr, hl1, hl2, hretB⟩ := hbwf.2.2.2 t0 u p m m' hlt0 h1B h2B
  simp only [extractBTrace, Option.bind_eq_some_iff] at hretB
  obtain ⟨⟨q', a'⟩, hq', hs'⟩ := hretB
  cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  exact hnr0 tr hl1 hl2 hq'

private def sendToAllMeas {n : Nat} (s : SendToAllState n) : Nat :=
  (if s.preferDeliver then 1 else 0) + 2 * s.sendQueue.length

private theorem sendToAll_open_step {n : Nat} {ρ : CAMPTrace n}
    {st : Nat → Fin n → SendToAllState n} (hevol : BImplStrictEvol (sendToAllBImpl n) ρ st)
    (hbwf : BWellFormed (extractBTrace ρ)) (hinv : ∀ t p, SendToAllTrajInv ρ st t p)
    {u : Nat} {p : Fin n} {m : BMsg} (ho : (st u p).openInv = some m)
    (hNoRet : ρ u ≠ some ⟨p, .bcastReturn m⟩) :
    (st (u + 1) p).openInv = some m ∧ sendToAllMeas (st (u + 1) p) ≤ sendToAllMeas (st u p) := by
  have hs := hevol u
  cases hρu : ρ u with
  | none => rw [hρu] at hs; rw [congrFun hs p]; exact ⟨ho, Nat.le_refl _⟩
  | some s =>
    rw [hρu] at hs; by_cases hp : s.proc = p
    · rcases s with ⟨q0, a0⟩; dsimp only at hp hs; subst q0
      cases a0 with
      | bcastInvoke _ => exact absurd hρu (sendToAll_no_bcastInvoke_when_open hbwf hinv ho)
      | receive _ _ => rw [hs.2]; dsimp only [sendToAllBImpl]; split <;> exact ⟨ho, Nat.le_refl _⟩
      | ksaDecide _ _ => rw [hs.2]; exact ⟨ho, Nat.le_refl _⟩
      | localStep =>
        have hl := hs.2; cases hns : (sendToAllBImpl n).nextStep p (st u p) with
        | internal _ => exact absurd hns sendToAllNextStep_no_internal
        | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _
        | bcastReturn _ _ => rw [hns] at hl; rw [hl]; exact ⟨ho, Nat.le_refl _⟩
      | ksaPropose _ _ => obtain ⟨_, hns, _⟩ := hs.2; exact absurd hns sendToAllNextStep_no_ksaPropose
      | send _ _ =>
        obtain ⟨_, hns, hnext⟩ := hs.2; obtain ⟨_, hsq, hn⟩ := sendToAllNextStep_send_spec hns
        rw [hnext, hn]; exact ⟨ho, by simp [sendToAllMeas, hsq]; omega⟩
      | bcastDeliver _ _ =>
        obtain ⟨_, hns, hnext⟩ := hs.2; obtain ⟨_, _, hn⟩ := sendToAllNextStep_deliver_spec hns
        rw [hnext, hn]
        exact ⟨ho, by cases (st u p).preferDeliver <;> simp [sendToAllMeas]⟩
      | bcastReturn _ =>
        obtain ⟨_, hns, _⟩ := hs.2; have ho' := (sendToAllNextStep_return_spec hns).1
        rw [ho] at ho'; injection ho' with hoEq; subst hoEq; exact absurd hρu hNoRet
    · rw [hs.1 p (Ne.symm hp)]; exact ⟨ho, Nat.le_refl _⟩

private theorem sendToAll_bcastReturn_eventually {n : Nat} {ρ : CAMPTrace n}
    {st : Nat → Fin n → SendToAllState n} (hevol : BImplStrictEvol (sendToAllBImpl n) ρ st)
    (hfair : BImplFair (sendToAllBImpl n) ρ st)
    (hbwf : BWellFormed (extractBTrace ρ)) (hinv : ∀ t p, SendToAllTrajInv ρ st t p)
    {p : Fin n} {m : BMsg} {t_inv : Nat}
    (hnf : NonFaulty ρ p) (hinvStep : ρ t_inv = some ⟨p, .bcastInvoke m⟩) :
    ∃ tr, t_inv < tr ∧ ρ tr = some ⟨p, .bcastReturn m⟩ := by
  apply Classical.byContradiction; intro hNoRet
  have hNoRetAll : ∀ tr, t_inv < tr → ρ tr ≠ some ⟨p, .bcastReturn m⟩ := fun tr hlt h => hNoRet ⟨tr, hlt, h⟩
  have hOpen1 : (st (t_inv + 1) p).openInv = some m := by
    have hs := hevol t_inv; rw [hinvStep] at hs; rw [hs.2]; rfl
  have hOpen : ∀ u, t_inv + 1 ≤ u → (st u p).openInv = some m := by
    intro u hu; induction u with
    | zero => omega
    | succ u ih =>
      by_cases hle : t_inv + 1 ≤ u
      · exact (sendToAll_open_step hevol hbwf hinv (ih hle) (hNoRetAll u (by omega))).1
      · have : u + 1 = t_inv + 1 := by omega
        rw [this]; exact hOpen1
  have hMeasStep : ∀ M u, t_inv + 1 ≤ u → sendToAllMeas (st u p) ≤ M → False := by
    intro M; induction M using Nat.strongRecOn with
    | ind M ihM =>
      intro u hu hle
      obtain ⟨t', ht'Ge, s, hρt', hsp, hact⟩ := hfair u p hnf fun t₀ ht0 => by
        have hne := sendToAllNextStep_not_idle_iff.2 (Or.inr (Or.inl (by rw [hOpen t₀ (by omega)]; simp)))
        dsimp only [BImplNotIdle, sendToAllBImpl]
        cases hns : sendToAllNextStep (st t₀ p) with
        | idle => exact absurd hns hne
        | internal _ | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ => rfl
      have hLeT' : sendToAllMeas (st t' p) ≤ M := by
        have hrec : ∀ d, sendToAllMeas (st (u + d) p) ≤ sendToAllMeas (st u p) := by
          intro d; induction d with
          | zero => exact Nat.le_refl _
          | succ d ihd =>
            exact Nat.le_trans (sendToAll_open_step hevol hbwf hinv (hOpen (u + d) (by omega))
              (hNoRetAll (u + d) (by omega))).2 ihd
        have := hrec (t' - u); rw [show u + (t' - u) = t' from by omega] at this; omega
      obtain ⟨q0, a0⟩ := s; dsimp only at hsp; subst q0
      have hst' := hevol t'; rw [hρt'] at hst'; dsimp only at hst'
      cases a0 with
      | localStep =>
        dsimp only [BImplFairAct] at hact; revert hact
        cases h : (sendToAllBImpl n).nextStep p (st t' p) with
        | internal nxt => intro _; exact absurd h sendToAllNextStep_no_internal
        | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
          intro hact; cases hact
      | ksaPropose _ _ => obtain ⟨_, hns, _⟩ := hst'.2; exact absurd hns sendToAllNextStep_no_ksaPropose
      | send _ _ =>
        obtain ⟨_, hns, hnext⟩ := hst'.2; obtain ⟨_, hsq, hn⟩ := sendToAllNextStep_send_spec hns
        have hDrop : sendToAllMeas (st (t' + 1) p) < M := by
          rw [hnext, hn]; simp only [sendToAllMeas]
          simp only [sendToAllMeas, hsq, List.length_cons] at hLeT'; omega
        exact ihM (sendToAllMeas (st (t' + 1) p)) hDrop (t' + 1) (by omega) (Nat.le_refl _)
      | bcastDeliver _ _ =>
        obtain ⟨_, hns, hnext⟩ := hst'.2
        obtain ⟨_, _, hn⟩ := sendToAllNextStep_deliver_spec hns
        rcases sendToAllNextStep_deliver_prefer_or hns with hpd | ⟨ho0, _⟩
        · have hDrop : sendToAllMeas (st (t' + 1) p) < M := by
            rw [hnext, hn]
            simp [sendToAllMeas]
            simp [sendToAllMeas, hpd] at hLeT'; omega
          exact ihM (sendToAllMeas (st (t' + 1) p)) hDrop (t' + 1) (by omega) (Nat.le_refl _)
        · rw [hOpen t' (by omega)] at ho0; cases ho0
      | bcastReturn _ =>
        obtain ⟨_, hns, _⟩ := hst'.2; have ho'2 := (sendToAllNextStep_return_spec hns).1
        rw [hOpen t' (by omega)] at ho'2; injection ho'2 with hoEq; subst hoEq; exact hNoRetAll t' (by omega) hρt'
      | bcastInvoke _ | receive _ _ | ksaDecide _ _ => cases hact
  exact hMeasStep (sendToAllMeas (st (t_inv + 1) p)) (t_inv + 1) (Nat.le_refl _) (Nat.le_refl _)

private theorem sendToAll_fair_nonDeliv_absurd {n : Nat} {ρ : CAMPTrace n}
    {st : Nat → Fin n → SendToAllState n} (hevol : BImplStrictEvol (sendToAllBImpl n) ρ st)
    {t' : Nat} {pr : Fin n} {s : CAMPStep n} (hρt' : ρ t' = some s) (hsp : s.proc = pr)
    (hact : BImplFairAct (sendToAllBImpl n) pr (st t' pr) s.act)
    (hpd_or : (st t' pr).preferDeliver = true ∨ ((st t' pr).openInv = none ∧ (st t' pr).sendQueue = []))
    (hne : (st t' pr).delivQueue ≠ []) (hNoD : ∀ q m, ρ t' ≠ some ⟨pr, .bcastDeliver q m⟩) : False := by
  obtain ⟨q0, a0⟩ := s; dsimp only at hsp; subst q0
  dsimp only [BImplFairAct] at hact
  have hst' := hevol t'; rw [hρt'] at hst'
  cases hdq' : (st t' pr).delivQueue with
  | nil => exact absurd hdq' hne
  | cons hd rest =>
    have hDeliv : sendToAllNextStep (st t' pr) =
        .bcastDeliver hd.1 hd.2 { st t' pr with delivQueue := rest, preferDeliver := false } := by
      dsimp only [sendToAllNextStep]
      rcases hpd_or with hpd | ⟨ho, hsq⟩
      · simp only [hpd, ↓reduceIte, hdq']
      · cases hpd : (st t' pr).preferDeliver
        · simp only [Bool.false_eq_true, ↓reduceIte, hsq, ho, hdq']
        · simp only [↓reduceIte, hdq']
    cases a0 with
    | localStep =>
      dsimp only at hact
      cases h : (sendToAllBImpl n).nextStep pr (st t' pr) with
      | internal nxt => exact absurd h sendToAllNextStep_no_internal
      | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
        rw [h] at hact; cases hact
    | ksaPropose _ _ => obtain ⟨_, hns, _⟩ := hst'.2; exact absurd hns sendToAllNextStep_no_ksaPropose
    | send _ _ => obtain ⟨_, hns, _⟩ := hst'.2; dsimp only [sendToAllBImpl] at hns; rw [hDeliv] at hns; cases hns
    | bcastReturn _ => obtain ⟨_, hns, _⟩ := hst'.2; dsimp only [sendToAllBImpl] at hns; rw [hDeliv] at hns; cases hns
    | bcastDeliver q m => exact absurd hρt' (hNoD q m)
    | bcastInvoke _ | receive _ _ | ksaDecide _ _ => cases hact

/-- `sendToAllBImpl` implements `sendToAllSpec` under `ImplementsBroadcastStrict`. -/
theorem sendToAllBImpl_implementsStrict (n k : Nat) :
    ImplementsBroadcastStrict (k := k) (sendToAllSpec n BMsg) (sendToAllBImpl n) := by
  refine ⟨sendToAllBImpl_clientSafe n k, fun ρ hρ => ?_⟩
  obtain ⟨hsr, _, hwfStrict, _⟩ := hρ
  obtain ⟨stB, hst0, hevol, hfair, hbwf⟩ := hwfStrict
  let st : Nat → Fin n → SendToAllState n := stB
  have hst0 : st 0 = (sendToAllBImpl n).init := hst0
  have hevol : BImplStrictEvol (sendToAllBImpl n) ρ st := hevol
  have hfair : BImplFair (sendToAllBImpl n) ρ st := hfair
  have hinv := sendToAll_trajInv hst0 hevol hbwf
  have hBCVal : BCValidity (extractBTrace ρ) := by
    intro t pi pj m hd
    simp only [extractBTrace, Option.bind_eq_some_iff] at hd
    obtain ⟨⟨q, a⟩, hq, hs⟩ := hd; cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
    obtain ⟨hqEq, hfEq, hmEq⟩ := hs; rw [hqEq, hfEq, hmEq] at hq
    have hstep := hevol t; rw [hq] at hstep; dsimp only at hstep
    obtain ⟨_, hns, _⟩ := hstep.2; obtain ⟨_, hdq, _⟩ := sendToAllNextStep_deliver_spec hns
    obtain ⟨t_r, hlt1, pmsg, hrec, hdec⟩ := (hinv t pi).delivQueue_spec pj m (by rw [hdq]; simp)
    obtain ⟨t_s, hlt2, hsnd⟩ := hsr.1 t_r pi pj pmsg hrec
    have hsteps := hevol t_s; rw [hsnd] at hsteps; dsimp only at hsteps
    obtain ⟨_, hns2, _⟩ := hsteps.2; obtain ⟨_, hsq, _⟩ := sendToAllNextStep_send_spec hns2
    obtain ⟨t_inv, hlt3, hinvStep⟩ :=
      (hinv t_s pj).sendQueue_spec (pi, pmsg.payload) (by rw [hsq]; simp)
    dsimp only at hinvStep; rw [hdec] at hinvStep
    exact ⟨t_inv, by omega, by simp [extractBTrace, hinvStep, CAMPStep.toBStep, CAMPAction.toBAction]⟩
  have hBCNoDup : BCNoDuplication (extractBTrace ρ) := by
    have hAntisym : ∀ t₁ t₂ pi pj₁ pj₂ m, t₁ < t₂ →
        (extractBTrace ρ).steps t₁ = some ⟨pi, .deliver pj₁ m⟩ →
        (extractBTrace ρ).steps t₂ = some ⟨pi, .deliver pj₂ m⟩ → False := by
      intro t₁ t₂ pi pj₁ pj₂ m hlt h₁ h₂
      simp only [extractBTrace, Option.bind_eq_some_iff] at h₁ h₂
      obtain ⟨⟨q₁, a₁⟩, hq₁, hs₁⟩ := h₁; obtain ⟨⟨q₂, a₂⟩, hq₂, hs₂⟩ := h₂
      cases a₁ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₁
      cases a₂ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₂
      obtain ⟨hq₁Eq, hpj₁, hm₁⟩ := hs₁; rw [hq₁Eq, hpj₁, hm₁] at hq₁
      obtain ⟨hq₂Eq, hpj₂, hm₂⟩ := hs₂; rw [hq₂Eq, hpj₂, hm₂] at hq₂
      have hstep := hevol t₂; rw [hq₂] at hstep; dsimp only at hstep
      obtain ⟨_, hns, _⟩ := hstep.2; obtain ⟨_, hdq, _⟩ := sendToAllNextStep_deliver_spec hns
      exact (hinv t₂ pi).deliv_not_yet pj₂ m (by rw [hdq]; simp) t₁ hlt pj₁ hq₁
    intro t₁ t₂ pi pj₁ pj₂ m h₁ h₂
    by_cases hlt : t₁ < t₂
    · exact absurd h₁ (fun h => hAntisym t₁ t₂ pi pj₁ pj₂ m hlt h h₂)
    · by_cases hgt : t₂ < t₁
      · exact absurd h₂ (fun h => hAntisym t₂ t₁ pi pj₂ pj₁ m hgt h h₁)
      · omega
  have hBCLocal : BCLocalTermination (extractBTrace ρ) := by
    intro t p m hcorr hinvStep
    simp only [extractBTrace, Option.bind_eq_some_iff] at hinvStep
    obtain ⟨⟨q, a⟩, hq, hs⟩ := hinvStep; cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
    obtain ⟨hqEq, hmEq⟩ := hs; rw [hqEq, hmEq] at hq
    obtain ⟨tr, hlt, hret⟩ := sendToAll_bcastReturn_eventually hevol hfair hbwf hinv hcorr hq
    exact ⟨tr, hlt, by simp [extractBTrace, hret, CAMPStep.toBStep, CAMPAction.toBAction]⟩
  have hSomeDeliv : ∀ {pr : Fin n} {u : Nat}, NonFaulty ρ pr → (st u pr).delivQueue ≠ [] →
      ∃ td ≥ u, ∃ ps' bm, ρ td = some ⟨pr, .bcastDeliver ps' bm⟩ := by
    intro pr u hnf hne; apply Classical.byContradiction; intro hNoDeliv
    have hNoD : ∀ t' ≥ u, ∀ ps' bm, ρ t' ≠ some ⟨pr, .bcastDeliver ps' bm⟩ :=
      fun t' ht' ps' bm hd => hNoDeliv ⟨t', ht', ps', bm, hd⟩
    have hDelivStay : ∀ t ≥ u, (st t pr).delivQueue ≠ [] := by
      intro t ht hem; obtain ⟨hd, hhd⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨td, h1, _, htd⟩ := sendToAll_delivQueue_removed_by_deliver hevol ht hhd (by rw [hem]; simp)
      exact hNoD td h1 _ _ htd
    have hNotIdleAll : ∀ t₀ ≥ u, BImplNotIdle (sendToAllBImpl n) pr (st t₀ pr) :=
      fun t₀ ht0 => by
        have hne := sendToAllNextStep_not_idle_iff.2 (Or.inr (Or.inr (hDelivStay t₀ ht0)))
        dsimp only [BImplNotIdle, sendToAllBImpl]
        cases hns : sendToAllNextStep (st t₀ pr) with
        | idle => exact absurd hns hne
        | internal _ | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ => rfl
    have hPrefTrueContrad : ∀ t₁ ≥ u, (st t₁ pr).preferDeliver = true → False := by
      intro t₁ ht₁ hpd₁
      have hpdAll : ∀ t ≥ t₁, (st t pr).preferDeliver = true := by
        intro t ht; induction t with
        | zero => rw [← show t₁ = 0 from by omega]; exact hpd₁
        | succ t iht =>
          by_cases hle : t₁ ≤ t
          · have hpd := iht hle; have hs := hevol t
            cases hρt : ρ t with
            | none => rw [hρt] at hs; rw [congrFun hs pr]; exact hpd
            | some s =>
              rw [hρt] at hs; by_cases hp : s.proc = pr
              · rcases s with ⟨q0, a0⟩; dsimp only at hp hs; subst q0
                cases a0 with
                | bcastInvoke _ | ksaDecide _ _ => rw [hs.2]; exact hpd
                | receive _ _ => rw [hs.2]; dsimp only [sendToAllBImpl]; split <;> exact hpd
                | localStep =>
                  have hl := hs.2; cases hns : (sendToAllBImpl n).nextStep pr (st t pr) with
                  | internal _ => exact absurd hns sendToAllNextStep_no_internal
                  | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _
                  | bcastReturn _ _ => rw [hns] at hl; rw [hl]; exact hpd
                | ksaPropose _ _ => obtain ⟨_, hns, _⟩ := hs.2; exact absurd hns sendToAllNextStep_no_ksaPropose
                | send _ _ =>
                  obtain ⟨_, hns, hnext⟩ := hs.2
                  obtain ⟨_, _, hn⟩ := sendToAllNextStep_send_spec hns
                  rw [hnext, hn]
                  exact hpd
                | bcastDeliver ps' bm' => exact absurd hρt (hNoD t (by omega) ps' bm')
                | bcastReturn _ =>
                  obtain ⟨_, hns, hnext⟩ := hs.2
                  rw [hnext, (sendToAllNextStep_return_spec hns).2.2]
              · rw [hs.1 pr (Ne.symm hp)]; exact hpd
          · rw [← show t₁ = t + 1 from by omega]; exact hpd₁
      obtain ⟨t', ht', s, hρt', hsp, hact⟩ := hfair t₁ pr hnf (fun t₀ ht0 => hNotIdleAll t₀ (by omega))
      exact sendToAll_fair_nonDeliv_absurd hevol hρt' hsp hact (Or.inl (hpdAll t' ht'))
        (hDelivStay t' (by omega)) (hNoD t' (by omega))
    by_cases hexOpen : ∃ t₁ ≥ u, ∃ m', (st t₁ pr).openInv = some m'
    · obtain ⟨t₁, ht₁, m', ho₁⟩ := hexOpen
      obtain ⟨t_inv, _, hinvStep, hnr⟩ := (hinv t₁ pr).open_some_inv m' ho₁
      obtain ⟨tr, hlt_tr, hret⟩ := sendToAll_bcastReturn_eventually hevol hfair hbwf hinv hnf hinvStep
      have htrGe : t₁ ≤ tr := by
        apply Classical.byContradiction; intro hlt'; exact hnr tr hlt_tr (by omega) hret
      have hs := hevol tr; rw [hret] at hs; dsimp only at hs; obtain ⟨_, hns, hnext⟩ := hs.2
      exact hPrefTrueContrad (tr + 1) (by omega) (by rw [hnext, (sendToAllNextStep_return_spec hns).2.2])
    · have hAllNone : ∀ t ≥ u, (st t pr).openInv = none := fun t ht =>
        match ho : (st t pr).openInv with | none => rfl | some m' => absurd ⟨t, ht, m', ho⟩ hexOpen
      obtain ⟨t', ht', s, hρt', hsp, hact⟩ := hfair u pr hnf hNotIdleAll
      have ho' := hAllNone t' ht'
      exact sendToAll_fair_nonDeliv_absurd hevol hρt' hsp hact
        (Or.inr ⟨ho', (hinv t' pr).open_none_sendEmpty ho'⟩) (hDelivStay t' ht') (hNoD t' ht')
  have hDelivMemEventually : ∀ {pr : Fin n} {ps' : Fin n} {m : BMsg} {u : Nat},
      NonFaulty ρ pr → (ps', m) ∈ (st u pr).delivQueue → ∃ td ≥ u, ρ td = some ⟨pr, .bcastDeliver ps' m⟩ := by
    intro pr ps' m u hnf hmem
    have hDelivSplitPreserved : ∀ {u td : Nat} {pfx sfx : List (Fin n × BMsg)} {d : Fin n × BMsg},
        (st u pr).delivQueue = pfx ++ d :: sfx →
        (∀ w, u ≤ w → w < td → ∀ q bm, ρ w ≠ some ⟨pr, .bcastDeliver q bm⟩) →
        ∀ w, u ≤ w → w ≤ td → ∃ sfx', (st w pr).delivQueue = pfx ++ d :: sfx' := by
      intro u td pfx sfx d hdq hno w huw hwtd; induction w with
      | zero => exact ⟨sfx, by rw [← show u = 0 from by omega]; exact hdq⟩
      | succ w ih =>
        by_cases hle : u ≤ w
        · obtain ⟨sfx', hdw⟩ := ih hle (by omega); have hs := hevol w
          cases hρw : ρ w with
          | none => rw [hρw] at hs; exact ⟨sfx', by rw [congrFun hs pr]; exact hdw⟩
          | some s =>
            rw [hρw] at hs; by_cases hp : s.proc = pr
            · rcases s with ⟨q0, a0⟩; dsimp only at hp hs; subst q0
              cases a0 with
              | bcastInvoke _ | ksaDecide _ _ => rw [hs.2]; exact ⟨sfx', hdw⟩
              | receive ps2 msg2 =>
                rw [hs.2]; dsimp only [sendToAllBImpl]; split
                · exact ⟨sfx', hdw⟩
                · refine ⟨sfx' ++ [(ps2, ⟨(unpairNat msg2.payload).1, (unpairNat msg2.payload).2⟩)], ?_⟩
                  rw [hdw, List.append_assoc, List.cons_append]
              | localStep =>
                have hl := hs.2; cases hns : (sendToAllBImpl n).nextStep pr (st w pr) with
                | internal _ => exact absurd hns sendToAllNextStep_no_internal
                | idle | send _ _ _ | ksaPropose _ _ _ | bcastDeliver _ _ _
                | bcastReturn _ _ => rw [hns] at hl; rw [hl]; exact ⟨sfx', hdw⟩
              | ksaPropose _ _ => obtain ⟨_, hns, _⟩ := hs.2; exact absurd hns sendToAllNextStep_no_ksaPropose
              | send _ _ =>
                obtain ⟨_, hns, hn⟩ := hs.2
                obtain ⟨_, _, hnx⟩ := sendToAllNextStep_send_spec hns
                rw [hn, hnx]
                exact ⟨sfx', hdw⟩
              | bcastReturn _ =>
                obtain ⟨_, hns, hn⟩ := hs.2
                rw [hn, (sendToAllNextStep_return_spec hns).2.2]
                exact ⟨sfx', hdw⟩
              | bcastDeliver q2 bm2 => exact absurd hρw (hno w hle (by omega) q2 bm2)
            · exact ⟨sfx', by rw [hs.1 pr (Ne.symm hp)]; exact hdw⟩
        · exact ⟨sfx, by rw [← show u = w + 1 from by omega]; exact hdq⟩
    have hFirstDeliv : ∀ (d u : Nat), (∃ q bm, ρ (u + d) = some ⟨pr, .bcastDeliver q bm⟩) →
        ∃ td0 ≥ u, ∃ q bm, ρ td0 = some ⟨pr, .bcastDeliver q bm⟩ ∧
          ∀ w, u ≤ w → w < td0 → ∀ q' bm', ρ w ≠ some ⟨pr, .bcastDeliver q' bm'⟩ := by
      intro d; induction d with
      | zero => intro u ⟨q, bm, h⟩; exact ⟨u, Nat.le_refl u, q, bm, h, fun _ _ _ => by omega⟩
      | succ d ih =>
        intro u ⟨q, bm, h⟩
        by_cases hu : ∃ q0 bm0, ρ u = some ⟨pr, .bcastDeliver q0 bm0⟩
        · obtain ⟨q0, bm0, h0⟩ := hu; exact ⟨u, Nat.le_refl u, q0, bm0, h0, fun _ _ _ => by omega⟩
        · obtain ⟨td0, htd0Ge, q0, bm0, htd0, hmin⟩ :=
            ih (u + 1) ⟨q, bm, by rw [show u + 1 + d = u + (d + 1) from by omega]; exact h⟩
          refine ⟨td0, by omega, q0, bm0, htd0, fun w hw1 hw2 q' bm' hrw => ?_⟩
          by_cases hwu : w = u
          · subst hwu; exact hu ⟨q', bm', hrw⟩
          · exact hmin w (by omega) hw2 q' bm' hrw
    have hsplit : ∀ pfx u sfx, (st u pr).delivQueue = pfx ++ (ps', m) :: sfx →
        ∃ td ≥ u, ρ td = some ⟨pr, .bcastDeliver ps' m⟩ := by
      intro pfx; induction pfx with
      | nil =>
        intro u sfx hdq
        obtain ⟨td, _, ps2, bm2, htd⟩ := hSomeDeliv hnf (by rw [hdq]; simp)
        obtain ⟨td0, htd0Ge, _, _, htd0, hmin⟩ :=
          hFirstDeliv (td - u) u ⟨ps2, bm2, by rw [show u + (td - u) = td from by omega]; exact htd⟩
        obtain ⟨_, hdw⟩ := hDelivSplitPreserved hdq hmin td0 htd0Ge (Nat.le_refl td0)
        have hs0 := hevol td0; rw [htd0] at hs0; dsimp only at hs0
        obtain ⟨_, hns0, _⟩ := hs0.2; obtain ⟨_, hdq0, _⟩ := sendToAllNextStep_deliver_spec hns0
        rw [hdw, List.nil_append, List.cons.injEq] at hdq0
        obtain ⟨hps0, hm0⟩ := Prod.mk.inj hdq0.1
        rw [← hps0, ← hm0] at htd0; exact ⟨td0, htd0Ge, htd0⟩
      | cons _ _ ih =>
        intro u sfx hdq
        obtain ⟨td, _, ps2, bm2, htd⟩ := hSomeDeliv hnf (by rw [hdq]; simp)
        obtain ⟨td0, htd0Ge, _, _, htd0, hmin⟩ :=
          hFirstDeliv (td - u) u ⟨ps2, bm2, by rw [show u + (td - u) = td from by omega]; exact htd⟩
        obtain ⟨sfx', hdw⟩ := hDelivSplitPreserved hdq hmin td0 htd0Ge (Nat.le_refl td0)
        have hs0 := hevol td0; rw [htd0] at hs0; dsimp only at hs0
        obtain ⟨_, hns0, hnext0⟩ := hs0.2; obtain ⟨_, hdq0, hn0⟩ := sendToAllNextStep_deliver_spec hns0
        rw [hdw, List.cons_append, List.cons.injEq] at hdq0
        obtain ⟨td1, _, htd1⟩ := ih (td0 + 1) sfx' (by rw [hnext0, hn0]; exact hdq0.2.symm)
        exact ⟨td1, by omega, htd1⟩
    obtain ⟨pfx, sfx, hsplitDq⟩ := List.append_of_mem hmem; exact hsplit pfx u sfx hsplitDq
  have hBCGlobal : BCGlobalCSTermination (extractBTrace ρ) := by
    intro t_inv ps pr m hcorr_s hcorr_r hinvStep
    simp only [extractBTrace, Option.bind_eq_some_iff] at hinvStep
    obtain ⟨⟨q, a⟩, hq, hs⟩ := hinvStep; cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
    obtain ⟨hqEq, hmEq⟩ := hs; rw [hqEq, hmEq] at hq
    obtain ⟨tr, _, hret⟩ := sendToAll_bcastReturn_eventually hevol hfair hbwf hinv hcorr_s hq
    have hInSq : (pr, pairNat m.id m.payload) ∈ (st (t_inv + 1) ps).sendQueue := by
      have hstInv := hevol t_inv; rw [hq] at hstInv; dsimp only at hstInv; rw [hstInv.2]
      exact List.mem_append_right _ (List.mem_map.2 ⟨pr, List.mem_finRange pr, rfl⟩)
    have hNotInSq : (pr, pairNat m.id m.payload) ∉ (st tr ps).sendQueue := by
      have hstRet := hevol tr; rw [hret] at hstRet; dsimp only at hstRet
      obtain ⟨_, hns, _⟩ := hstRet.2
      rw [(sendToAllNextStep_return_spec hns).2.1]; simp
    obtain ⟨t_s, _, _, pid, hSend⟩ :=
      sendToAll_sendQueue_removed_by_send hevol (by omega : t_inv + 1 ≤ tr) hInSq hNotInSq
    obtain ⟨t_r, _, hRec⟩ := hsr.2.2 t_s ps pr ⟨pid, pairNat m.id m.payload⟩ hcorr_r hSend
    have hSeenAt : m ∈ (st (t_r + 1) pr).seenMsgs := by
      have hstRec := hevol t_r; rw [hRec] at hstRec; rw [hstRec.2]
      dsimp only [sendToAllBImpl]; rw [unpairNat_pairNat]
      have hmEq : ({ id := m.id, payload := m.payload } : BMsg) = m := rfl
      rw [hmEq]; by_cases hm : m ∈ (st t_r pr).seenMsgs <;> simp [hm]
    have hDelivHelper : ∀ {td : Nat} {ps' : Fin n},
        ρ td = some ⟨pr, .bcastDeliver ps' m⟩ → ps' = ps ∧ t_inv < td := by
      intro td ps' htd
      have hdelB : (extractBTrace ρ).steps td = some ⟨pr, .deliver ps' m⟩ := by
        simp [extractBTrace, htd, CAMPStep.toBStep, CAMPAction.toBAction]
      obtain ⟨ti', hlt_ti, hinvB'⟩ := hBCVal td pr ps' m hdelB
      have hinvB : (extractBTrace ρ).steps t_inv = some ⟨ps, .invoke m⟩ := by
        simp [extractBTrace, hq, CAMPStep.toBStep, CAMPAction.toBAction]
      have hEqInv := hbwf.1 ti' t_inv ps' ps m hinvB' hinvB
      rw [hEqInv, hinvB] at hinvB'
      simp only [Option.some.injEq, BStep.mk.injEq] at hinvB'
      exact ⟨hinvB'.1.symm, by omega⟩
    rcases ((hinv (t_r + 1) pr).seen_iff m).1 hSeenAt with ⟨_, hmemDq⟩ | ⟨td, _, _, htd⟩
    · obtain ⟨td, _, htd⟩ := hDelivMemEventually hcorr_r hmemDq
      obtain ⟨hpsEq, hlt_td⟩ := hDelivHelper htd; subst hpsEq
      exact ⟨td, hlt_td, by simp [extractBTrace, htd, CAMPStep.toBStep, CAMPAction.toBAction]⟩
    · obtain ⟨hpsEq, hlt_td⟩ := hDelivHelper htd; subst hpsEq
      exact ⟨td, hlt_td, by simp [extractBTrace, htd, CAMPStep.toBStep, CAMPAction.toBAction]⟩
  exact ⟨hBCVal, hBCNoDup, hBCLocal, hBCGlobal, hbwf⟩

/-- Concrete deterministic witness trace `[P2-2]` for `sendToAllBImpl 1` with one complete
broadcast of `⟨0, 42⟩`, local delivery, and fair idle progress thereafter. -/
def sendToAllWitnessTrace1 : CAMPTrace 1 := fun t =>
  match t with
  | 0 => some ⟨0, .bcastInvoke ⟨0, 42⟩⟩
  | 1 => some ⟨0, .send 0 ⟨0, pairNat 0 42⟩⟩
  | 2 => some ⟨0, .bcastReturn ⟨0, 42⟩⟩
  | 3 => some ⟨0, .receive 0 ⟨0, pairNat 0 42⟩⟩
  | 4 => some ⟨0, .bcastDeliver 0 ⟨0, 42⟩⟩
  | _ => some ⟨0, .localStep⟩

private def sendToAllWitnessSt1 (t : Nat) (_ : Fin 1) : SendToAllState 1 :=
  if t = 0 then initSendToAllState 1
  else if t = 1 then
    { openInv := some ⟨0, 42⟩, sendQueue := [(0, pairNat 0 42)],
      seenMsgs := [], delivQueue := [], preferDeliver := false }
  else if t = 2 then
    { openInv := some ⟨0, 42⟩, sendQueue := [],
      seenMsgs := [], delivQueue := [], preferDeliver := false }
  else if t = 3 then
    { openInv := none, sendQueue := [],
      seenMsgs := [], delivQueue := [], preferDeliver := true }
  else if t = 4 then
    { openInv := none, sendQueue := [],
      seenMsgs := [⟨0, 42⟩], delivQueue := [(0, ⟨0, 42⟩)], preferDeliver := true }
  else
    { openInv := none, sendQueue := [],
      seenMsgs := [⟨0, 42⟩], delivQueue := [], preferDeliver := false }

/-- `[GayMP24-P2-2]` Concrete non-vacuity witness: `sendToAllWitnessTrace1` is a strictly
admissible run of `sendToAllBImpl 1` in `CAMP_1[k-SA]` that invokes, returns, and delivers `⟨0, 42⟩`,
and is admissible in `sendToAllSpec 1 BMsg`. -/
theorem p2_2_sendToAll_strict_nonVacuous (k : Nat) :
    AdmissibleBImplStrictRun (k := k) (sendToAllBImpl 1) sendToAllWitnessTrace1 ∧
    (sendToAllSpec 1 BMsg).Admissible (extractBTrace sendToAllWitnessTrace1) ∧
    sendToAllWitnessTrace1 0 = some ⟨0, .bcastInvoke ⟨0, 42⟩⟩ ∧
    sendToAllWitnessTrace1 2 = some ⟨0, .bcastReturn ⟨0, 42⟩⟩ ∧
    sendToAllWitnessTrace1 4 = some ⟨0, .bcastDeliver 0 ⟨0, 42⟩⟩ := by
  have hSR : SRAdmissible sendToAllWitnessTrace1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro tr pr ps msg hrec
      rcases tr with _ | _ | _ | _ | _ | tr <;> simp [sendToAllWitnessTrace1] at hrec
      obtain ⟨hpr, hps, hmsg⟩ := hrec
      exact ⟨1, by omega, by simp [sendToAllWitnessTrace1, ← hpr, ← hps, ← hmsg]⟩
    · intro t₁ t₂ pr ps₁ ps₂ msg h₁ h₂
      rcases t₁ with _ | _ | _ | _ | _ | t₁ <;> rcases t₂ with _ | _ | _ | _ | _ | t₂ <;>
        simp [sendToAllWitnessTrace1] at h₁ h₂ <;> rfl
    · intro ts ps pr msg _ hsend
      rcases ts with _ | _ | _ | _ | _ | ts <;> simp [sendToAllWitnessTrace1] at hsend
      obtain ⟨hps, hpr, hmsg⟩ := hsend
      exact ⟨3, by omega, by simp [sendToAllWitnessTrace1, ← hpr, ← hps, ← hmsg]⟩
  have hKSA : KSAAdmissible sendToAllWitnessTrace1 k := by
    have hNP : ∀ t q ksa v, sendToAllWitnessTrace1 t ≠ some ⟨q, .ksaPropose ksa v⟩ := by
      intro t q ksa v h; rcases t with _ | _ | _ | _ | _ | t <;> simp [sendToAllWitnessTrace1] at h
    have hND : ∀ t q ksa w, sendToAllWitnessTrace1 t ≠ some ⟨q, .ksaDecide ksa w⟩ := by
      intro t q ksa w h; rcases t with _ | _ | _ | _ | _ | t <;> simp [sendToAllWitnessTrace1] at h
    refine ⟨fun t p _ w h => absurd h (hND t p _ w), fun _ l _ hl => by
        cases l with
        | nil => simp
        | cons x _ => obtain ⟨t, p, h⟩ := hl x List.mem_cons_self; exact absurd h (hND t p _ x),
      fun t p _ v _ h => absurd h (hNP t p _ v), fun t₁ _ p _ v₁ _ h _ => absurd h (hNP t₁ p _ v₁),
      fun t₁ _ p _ w₁ _ h _ => absurd h (hND t₁ p _ w₁), fun t p _ w h => absurd h (hND t p _ w)⟩
  have hSendUniq : ∀ t₁ t₂ p₁ p₂ to₁ to₂ m,
      sendToAllWitnessTrace1 t₁ = some ⟨p₁, .send to₁ m⟩ →
      sendToAllWitnessTrace1 t₂ = some ⟨p₂, .send to₂ m⟩ → t₁ = t₂ := by
    intro t₁ t₂ p₁ p₂ to₁ to₂ m h₁ h₂
    rcases t₁ with _ | _ | _ | _ | _ | t₁ <;> rcases t₂ with _ | _ | _ | _ | _ | t₂ <;>
      simp [sendToAllWitnessTrace1] at h₁ h₂ <;> rfl
  have hBWF : BWellFormed (extractBTrace sendToAllWitnessTrace1) := by
    have hInv0 : ∀ t p m, (extractBTrace sendToAllWitnessTrace1).steps t = some ⟨p, .invoke m⟩ →
        t = 0 ∧ p = 0 ∧ m = ⟨0, 42⟩ := by
      intro t p m h; rcases t with _ | _ | _ | _ | _ | t <;>
        simp [extractBTrace, sendToAllWitnessTrace1, CAMPStep.toBStep, CAMPAction.toBAction] at h
      exact ⟨rfl, h.1.symm, h.2.symm⟩
    have hRet2 : ∀ t p m, (extractBTrace sendToAllWitnessTrace1).steps t = some ⟨p, .ret m⟩ →
        t = 2 ∧ p = 0 ∧ m = ⟨0, 42⟩ := by
      intro t p m h; rcases t with _ | _ | _ | _ | _ | t <;>
        simp [extractBTrace, sendToAllWitnessTrace1, CAMPStep.toBStep, CAMPAction.toBAction] at h
      exact ⟨rfl, h.1.symm, h.2.symm⟩
    refine ⟨fun t₁ t₂ p₁ p₂ m h₁ h₂ => by rw [(hInv0 t₁ p₁ m h₁).1, (hInv0 t₂ p₂ m h₂).1],
      fun t₁ t₂ p m h₁ h₂ => by rw [(hRet2 t₁ p m h₁).1, (hRet2 t₂ p m h₂).1],
      fun t p m h => by
        obtain ⟨rfl, rfl, rfl⟩ := hRet2 t p m h
        exact ⟨0, by omega, by simp [extractBTrace, sendToAllWitnessTrace1, CAMPStep.toBStep, CAMPAction.toBAction]⟩,
      fun t₁ t₂ p m₁ m₂ hlt h₁ h₂ => by
        have c1 := (hInv0 t₁ p m₁ h₁).1; have c2 := (hInv0 t₂ p m₂ h₂).1; omega⟩
  have hsGe5 : ∀ u, 5 ≤ u → sendToAllWitnessSt1 u 0 =
      { openInv := none, sendQueue := [], seenMsgs := [⟨0, 42⟩],
        delivQueue := [], preferDeliver := false } := fun u hu => by
    dsimp only [sendToAllWitnessSt1]
    simp [show u ≠ 0 from by omega, show u ≠ 1 from by omega,
      show u ≠ 2 from by omega, show u ≠ 3 from by omega, show u ≠ 4 from by omega]
  have hWF : WellFormedBImplStrict (sendToAllBImpl 1) sendToAllWitnessTrace1 := by
    refine ⟨sendToAllWitnessSt1, by funext q; have hq : q = 0 := Fin.ext (by omega); subst hq; rfl,
      ?_, ?_, hBWF⟩
    · intro t
      rcases t with _ | _ | _ | _ | _ | t <;>
        refine ⟨fun q hq => absurd (Fin.ext (by omega : q.val = 0)) hq, ?_⟩
      · rfl
      · refine ⟨sendToAllWitnessSt1 2 0, rfl, rfl⟩
      · refine ⟨sendToAllWitnessSt1 3 0, rfl, rfl⟩
      · dsimp only [sendToAllWitnessTrace1, sendToAllWitnessSt1, sendToAllBImpl]
        rw [unpairNat_pairNat]; rfl
      · refine ⟨sendToAllWitnessSt1 5 0, rfl, rfl⟩
      · dsimp only [sendToAllWitnessTrace1]
        change match (sendToAllBImpl 1).nextStep 0 (sendToAllWitnessSt1 (t + 5) 0) with
          | .internal next => sendToAllWitnessSt1 (t + 6) 0 = next
          | _ => sendToAllWitnessSt1 (t + 6) 0 = sendToAllWitnessSt1 (t + 5) 0
        rw [hsGe5 (t + 5) (by omega), hsGe5 (t + 6) (by omega)]; rfl
    · intro t p _ hnoIdle
      have hni := hnoIdle (t + 5) (by omega)
      have hp : p = 0 := Fin.ext (by omega); subst hp
      rw [hsGe5 (t + 5) (by omega)] at hni
      simp [BImplNotIdle, sendToAllBImpl, sendToAllNextStep] at hni
  have hAdm : AdmissibleBImplStrictRun (k := k) (sendToAllBImpl 1) sendToAllWitnessTrace1 :=
    ⟨hSR, hKSA, hWF, hSendUniq⟩
  exact ⟨hAdm, (sendToAllBImpl_implementsStrict 1 k).2 _ hAdm, rfl, rfl, rfl⟩

end ConcreteWitnesses
