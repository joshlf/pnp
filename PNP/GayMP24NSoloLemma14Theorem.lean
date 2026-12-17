/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24GammaPlusAdmissibleCore

/-!
# **Lemma 14**: `N`-Solo Broadcast Executions in `CAMP_n[k-SA]`

Proves full admissibility of `γ_j^+` (`gammaPlus_admissible`), the `(k + 1)`-prefix `N`-solo
property of `β^+` (`betaPlus_isPrefixNSoloTrace`), and **Lemma 14**
(`admitsPrefixNSolo_of_implementsBroadcast`, `admitsNSolo_of_implementsBroadcast`) plus `[P2-1]`
(`p2_1_nSolo_returns_before_loop_exit`).
-/

set_option autoImplicit false

namespace PNP.GayMP24NSoloLemma14Theorem

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24AdversarialSchedulerCore
open PNP.GayMP24NSoloExistenceCore
open PNP.GayMP24NSoloLemma14Core
open PNP.GayMP24GammaPlusAdmissibleCore

section GammaPlusAdmissibleTheorem

/-- **Full Admissibility of `γ_j^+` (`[E3]`):** For every `j : Fin (k + 1)`, `gammaPlusTrace` is an
`AdmissibleBImplRun` of `B` in `CAMP_n[k-SA]`, and its broadcast trace is admitted by `Spec`. -/
theorem gammaPlus_admissible {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) :
    AdmissibleBImplRun (k := k) B (gammaPlusTrace hkn hk N Spec B himpl j) ∧
    Spec.Admissible (extractBTrace (gammaPlusTrace hkn hk N Spec B himpl j)) := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
  let pj := finInc hkn j
  have hsafe := himpl.1
  have hphS := firstSuffixTick_spec hkn hk N Spec B himpl
  have hrkLe : ∀ t < tS, phaseRank (runSchedState hkn hk N B t).phase ≤ k :=
    fun _ hlt => phaseRank_le_k_before_firstSuffixTick hkn hk N Spec B himpl hlt
  have hSendUniq : ∀ t₁ t₂ p₁ p₂ to₁ to₂ m,
      gammaPlusTrace hkn hk N Spec B himpl j t₁ = some ⟨p₁, .send to₁ m⟩ →
      gammaPlusTrace hkn hk N Spec B himpl j t₂ = some ⟨p₂, .send to₂ m⟩ →
      t₁ = t₂ := by
    have hpre : ∀ t p to m, t < tS →
        gammaPlusTrace hkn hk N Spec B himpl j t = some ⟨p, .send to m⟩ →
        alphaPlusTrace hkn hk N B t = some ⟨p, .send to m⟩ ∧
        m.id < (runSchedState hkn hk N B tS).nextP2PId := by
      intro t p to m hlt ht
      dsimp only [gammaPlusTrace, gammaPlusFrom] at ht
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at ht
      simp only [hlt, ↓reduceIte] at ht
      cases hα : alphaPlusTrace hkn hk N B t with
      | none => rw [hα] at ht; cases ht
      | some stp =>
        rw [hα] at ht
        by_cases hkp : keepPrefixStep hkn hk j oReset t stp = true
        · simp only [hkp, ↓reduceIte, Option.some.injEq] at ht; rw [ht] at hα
          have hs := (runSchedState_summary hkn hk N B hsafe t).send_spec p to m hα
          have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t + 1 ≤ tS)).2.2.1 _ hs.2.2
          exact ⟨congrArg some ht, ((runSchedState_inv hkn hk N B hsafe tS).sent_lt _ hm).2⟩
        · simp [hkp] at ht
    have hsuf : ∀ t p to m, ¬ (t < tS) →
        gammaPlusTrace hkn hk N Spec B himpl j t = some ⟨p, .send to m⟩ →
        (runSchedState hkn hk N B tS).nextP2PId ≤ m.id ∧
        m.id = (runSoloSuffix hkn hk N B tS j (t - tS)).nextP2PId := by
      intro t p to m hge ht
      dsimp only [gammaPlusTrace, gammaPlusFrom] at ht
      rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
        ite_eq_right_iff.2 (fun h => absurd h hge)] at ht
      dsimp only [soloStep] at ht
      cases hpkd : (runSoloSuffix hkn hk N B tS j (t - tS)).pendingKSADec with
      | some _ => rw [hpkd] at ht; cases ht
      | none =>
        rw [hpkd] at ht
        by_cases hpar : (runSoloSuffix hkn hk N B tS j (t - tS)).parity = false
        · simp only [hpar, ↓reduceIte] at ht
          cases hps : (runSoloSuffix hkn hk N B tS j (t - tS)).pendingSelf <;> rw [hps] at ht <;> cases ht
        · simp only [hpar, Bool.true_eq_false, ↓reduceIte] at ht
          cases hns : B.nextStep pj (runSoloSuffix hkn hk N B tS j (t - tS)).st with
          | send to' pay nxt =>
            rw [hns] at ht
            have hmEq : m.id = (runSoloSuffix hkn hk N B tS j (t - tS)).nextP2PId := by
              dsimp only [pj] at ht
              by_cases hto : (to' == finInc hkn j) = true
              · simp only [hto, ↓reduceIte, Option.some.injEq] at ht
                have ha := congrArg CAMPStep.act ht; injection ha with _ hm; rw [← hm]
              · have htoF : (to' == finInc hkn j) = false := Bool.eq_false_iff.2 hto
                simp only [htoF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ht
                have ha := congrArg CAMPStep.act ht; injection ha with _ hm; rw [← hm]
            have hbase : (runSchedState hkn hk N B tS).nextP2PId ≤
                (runSoloSuffix hkn hk N B tS j (t - tS)).nextP2PId := by
              simpa [runSoloSuffix, initSoloSuffix] using
                runSoloSuffix_nextP2PId_mono hkn hk N B tS j (Nat.zero_le (t - tS))
            exact ⟨hmEq ▸ hbase, hmEq⟩
          | idle | internal _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
            rw [hns] at ht; cases ht
    have hltSuf : ∀ a b pa pb toa tob m, a < b → ¬ (a < tS) → ¬ (b < tS) →
        gammaPlusTrace hkn hk N Spec B himpl j a = some ⟨pa, .send toa m⟩ →
        gammaPlusTrace hkn hk N Spec B himpl j b = some ⟨pb, .send tob m⟩ → False := by
      intro a b pa pb toa tob m hlt hgea hgeb ha hb
      have hma := (hsuf a pa toa m hgea ha).2
      have hmb := (hsuf b pb tob m hgeb hb).2
      have hinc : (runSoloSuffix hkn hk N B tS j (a - tS)).nextP2PId + 1 =
          (runSoloSuffix hkn hk N B tS j (a - tS + 1)).nextP2PId := by
        dsimp only [gammaPlusTrace, gammaPlusFrom] at ha
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          ite_eq_right_iff.2 (fun h => absurd h hgea)] at ha
        change (soloStep n B pj (runSoloSuffix hkn hk N B tS j (a - tS))).2 =
          some ⟨pa, .send toa m⟩ at ha
        dsimp only [runSoloSuffix, soloStep] at ha ⊢
        cases hpkd : (runSoloSuffix hkn hk N B tS j (a - tS)).pendingKSADec with
        | some _ => rw [hpkd] at ha; cases ha
        | none =>
          rw [hpkd] at ha
          by_cases hpar : (runSoloSuffix hkn hk N B tS j (a - tS)).parity = false
          · simp only [hpar, ↓reduceIte] at ha ⊢
            cases hps : (runSoloSuffix hkn hk N B tS j (a - tS)).pendingSelf <;>
              rw [hps] at ha <;> cases ha
          · simp only [hpar, Bool.true_eq_false, ↓reduceIte] at ha ⊢
            cases hns : B.nextStep pj (runSoloSuffix hkn hk N B tS j (a - tS)).st with
            | send to' _ _ =>
              rw [hns] at ha
              dsimp only [pj]
              by_cases hto : (to' == finInc hkn j) = true
              · simp [hto]
              · have htoF : (to' == finInc hkn j) = false := Bool.eq_false_iff.2 hto
                simp [htoF]
            | idle | internal _ | ksaPropose _ _ _ | bcastDeliver _ _ _ | bcastReturn _ _ =>
              rw [hns] at ha; cases ha
      have hmono := runSoloSuffix_nextP2PId_mono hkn hk N B tS j (by omega : a - tS + 1 ≤ b - tS)
      omega
    intro t₁ t₂ p₁ p₂ to₁ to₂ m h₁ h₂
    by_cases hlt1 : t₁ < tS <;> by_cases hlt2 : t₂ < tS
    · exact alphaPlus_send_id_unique hkn hk N B hsafe
        (hpre t₁ p₁ to₁ m hlt1 h₁).1 (hpre t₂ p₂ to₂ m hlt2 h₂).1
    · have ha := (hpre t₁ p₁ to₁ m hlt1 h₁).2
      have hb := (hsuf t₂ p₂ to₂ m hlt2 h₂).1
      omega
    · have ha := (hsuf t₁ p₁ to₁ m hlt1 h₁).1
      have hb := (hpre t₂ p₂ to₂ m hlt2 h₂).2
      omega
    · rcases Nat.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact False.elim (hltSuf t₁ t₂ p₁ p₂ to₁ to₂ m hlt hlt1 hlt2 h₁ h₂)
      · rfl
      · exact False.elim (hltSuf t₂ t₁ p₂ p₁ to₂ to₁ m hgt hlt2 hlt1 h₂ h₁)
  have hadm : AdmissibleBImplRun (k := k) B (gammaPlusTrace hkn hk N Spec B himpl j) :=
    ⟨gammaPlus_srAdmissible hkn hk N Spec B himpl j,
     gammaPlus_ksaAdmissible hkn hk N Spec B himpl j,
     gammaPlus_wellFormedBImpl hkn hk N Spec B himpl j,
     hSendUniq⟩
  exact ⟨hadm, himpl.2 _ hadm⟩

end GammaPlusAdmissibleTheorem

/-! ## **Lemma 14** (`N`-Solo Executions in `CAMP_n[k-SA]`) -/

section Lemma14

/-- **`betaPlusTrace` is an `(k + 1)`-Prefix `N`-Solo Execution (`Lemma 14`, Core Witness):**
Using the last `N` post-reset self-delivered messages `nSoloMsg ... j s` per active process
`p_j` (`0 ≤ j ≤ k`), every `p_j` invokes, self-delivers, and returns all `N` of its messages, and
`B`-delivers all of them strictly before any `nSoloMsg ... i s'` with `i ≠ j` (via sequential
ordering for `j < i` and `γ_j^+` indistinguishability + `BC-Validity` for `i < j`). -/
theorem betaPlus_isPrefixNSoloTrace {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    IsPrefixNSoloTrace (betaPlusTrace hkn hk N B) (k + 1) N := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
  let msg := nSoloMsg hkn hk N Spec B himpl
  have hsafe := himpl.1
  have hadmA := alphaPlus_admissible hkn hk N Spec B himpl
  have hspec := nSoloMsg_spec hkn hk N Spec B himpl
  refine ⟨msg, hspec.1, ?_, ?_, ?_, ?_⟩
  · intro j hj s
    obtain ⟨t_inv, _, _, hinv, _⟩ := hspec.2.1 j s
    exact ⟨t_inv, by dsimp only [betaPlusTrace, extractBTrace]; rw [hinv]; rfl⟩
  · intro j hj s
    obtain ⟨td, _, _, hdel⟩ := hspec.2.2.1 j s
    exact ⟨td, by dsimp only [betaPlusTrace, extractBTrace]; rw [hdel]; rfl⟩
  · intro j hj s
    obtain ⟨t_ret, _, hret⟩ := hspec.2.2.2 j s
    exact ⟨t_ret, by dsimp only [betaPlusTrace, extractBTrace]; rw [hret]; rfl⟩
  · intro j i hj s₁ s₂ hne
    obtain ⟨td₁, htd₁Lt, hrk₁, hdel₁⟩ := hspec.2.2.1 j s₁
    refine ⟨td₁, ⟨j.val, hj⟩, ?_, ?_⟩
    · dsimp only [betaPlusTrace, extractBTrace]; rw [hdel₁]; rfl
    · intro td₂ f₂ hdel₂
      simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hdel₂
      obtain ⟨⟨q, a⟩, hq, hs⟩ := hdel₂
      cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      obtain ⟨rfl, hf₂, rfl⟩ := hs
      rw [hf₂] at hq
      by_cases hlt : j.val < i.val
      · have hdel₂B : (betaPlusTrace hkn hk N B).steps td₂ =
            some ⟨finInc hkn j, .deliver f₂ (msg i s₂)⟩ := by
          dsimp only [betaPlusTrace, extractBTrace]; rw [hq]; rfl
        obtain ⟨t_inv₂, ht_inv₂Lt, hinv₂⟩ := Spec.bc_validity _ hadmA.2 td₂ _ f₂ _ hdel₂B
        simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hinv₂
        obtain ⟨⟨q₂, a₂⟩, hq₂, hs₂⟩ := hinv₂
        cases a₂ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₂
        obtain ⟨hq₂Eq, hm₂⟩ := hs₂
        rw [hq₂Eq, hm₂] at hq₂
        obtain ⟨t_i, _, hph_i, hinv_i, _⟩ := hspec.2.1 i s₂
        have hteq : t_inv₂ = t_i := alphaPlus_bcastInvoke_unique hkn hk N B hsafe hq₂ hinv_i
        have hnotLe : ¬ (td₂ ≤ td₁) := fun hle => by
          have hmono := (runSchedState_phaseRank_mono hkn hk N B (by omega : t_i ≤ td₁)).1
          rw [hph_i] at hmono
          have hj : i.val ≤ j.val := Nat.le_trans hmono hrk₁
          omega
        omega
      · have hgt : i.val < j.val := by
          have hvalNe : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        apply Classical.byContradiction
        intro hle
        have htd₂LtS : td₂ < tS := by omega
        have hkpDel : keepPrefixStep hkn hk j oReset td₂ ⟨finInc hkn j, .bcastDeliver f₂ (msg i s₂)⟩ = true :=
          keepPrefixStep_self hkn hk j oReset td₂ _
        have hadmG := gammaPlus_admissible hkn hk N Spec B himpl j
        have hdelG : (extractBTrace (gammaPlusTrace hkn hk N Spec B himpl j)).steps td₂ =
            some ⟨finInc hkn j, .deliver f₂ (msg i s₂)⟩ := by
          dsimp only [extractBTrace, gammaPlusTrace, gammaPlusFrom]
          rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
            show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl]
          simp only [htd₂LtS, ↓reduceIte, hq]
          change (if keepPrefixStep hkn hk j oReset td₂ ⟨⟨j.val, hj⟩, .bcastDeliver f₂ (msg i s₂)⟩ = true
            then some ⟨⟨j.val, hj⟩, .bcastDeliver f₂ (msg i s₂)⟩ else none).bind CAMPStep.toBStep = _
          have hkpDel' : keepPrefixStep hkn hk j oReset td₂ ⟨⟨j.val, hj⟩, .bcastDeliver f₂ (msg i s₂)⟩ = true :=
            hkpDel
          rw [hkpDel']; rfl
        obtain ⟨t_inv', ht_inv'Lt, hinvG⟩ := Spec.bc_validity _ hadmG.2 td₂ _ f₂ _ hdelG
        have ht_inv'LtS : t_inv' < tS := by omega
        simp only [extractBTrace, Option.bind_eq_some_iff] at hinvG
        obtain ⟨⟨q', a'⟩, hq', hs'⟩ := hinvG
        cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
        obtain ⟨hqf₂, hm'⟩ := hs'
        rw [hqf₂, hm'] at hq'
        dsimp only [gammaPlusTrace, gammaPlusFrom] at hq'
        rw [show firstSuffixTick hkn hk N Spec B himpl = tS from rfl,
          show (runSchedState hkn hk N B tS).lastResetEndTick = oReset from rfl] at hq'
        simp only [ht_inv'LtS, ↓reduceIte] at hq'
        cases hα' : alphaPlusTrace hkn hk N B t_inv' with
        | none => rw [hα'] at hq'; cases hq'
        | some stp' =>
          rw [hα'] at hq'
          by_cases hkp' : keepPrefixStep hkn hk j oReset t_inv' stp' = true
          · simp only [hkp', ↓reduceIte, Option.some.injEq] at hq'
            rw [hq'] at hα' hkp'
            obtain ⟨t_i, _, _, hinv_i, hpostR⟩ := hspec.2.1 i s₂
            have hteq : t_inv' = t_i := alphaPlus_bcastInvoke_unique hkn hk N B hsafe hα' hinv_i
            subst hteq
            rw [hα'] at hinv_i; injection hinv_i with hStepEq
            have hfEq : f₂ = finInc hkn i := congrArg CAMPStep.proc hStepEq
            rw [hfEq] at hkp'
            dsimp only [keepPrefixStep] at hkp'
            by_cases hjlt : j.val < k
            · simp only [hjlt, ↓reduceIte, beq_iff_eq] at hkp'
              exact hne (finInc_inj hkn hkp')
            · simp only [hjlt, ↓reduceIte] at hkp'
              cases ho : oReset with
              | none =>
                rw [ho] at hkp'; simp only [beq_iff_eq] at hkp'; exact hne (finInc_inj hkn hkp')
              | some tR =>
                rw [ho] at hkp'
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hkp'
                rcases hkp' with ⟨hltR, hpk⟩ | hpj
                · have hiEqK1 : i.val = k - 1 :=
                    congrArg Fin.val (finInc_inj hkn hpk)
                  have htRle := hpostR hiEqK1 tR ho
                  omega
                · exact hne (finInc_inj hkn hpj)
          · simp [hkp'] at hq'

/-- **Lemma 14 (Prefix Form for `n ≥ k + 1`):** If `B : BImpl n` implements `Spec` in
`CAMP_n[k-SA]` (`k ≥ 2`, `k + 1 ≤ n`), then for every `N : Nat`, `Spec` admits an `(k + 1)`-prefix
`N`-solo execution `betaPlusTrace` where processes `0..k` are correct and `≥ k + 1` crash initially. -/
theorem admitsPrefixNSolo_of_implementsBroadcast {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    AdmitsPrefixNSolo Spec (k + 1) N :=
  ⟨betaPlusTrace hkn hk N B,
   (alphaPlus_admissible hkn hk N Spec B himpl).2,
   fun p => (alphaPlus_nonFaulty_iff hkn hk N Spec B himpl p).symm,
   betaPlus_isPrefixNSoloTrace hkn hk N Spec B himpl⟩

/-- **Lemma 14 (Full `k + 1`-Process Form):** If `B : BImpl (k + 1)` implements `Spec` in
`CAMP_{k+1}[k-SA]` (`k ≥ 2`), then `Spec` admits an `N`-solo execution for every `N : Nat`. -/
theorem admitsNSolo_of_implementsBroadcast {k : Nat} (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec (k + 1) BMsg) (B : BImpl (k + 1))
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    AdmitsNSolo Spec N :=
  admitsPrefixNSolo_full.1
    (admitsPrefixNSolo_of_implementsBroadcast (Nat.le_refl (k + 1)) hk N Spec B himpl)

/-- `[GayMP24-P2-1]` For any `N ≥ 1` (in particular `N = max 1 (max_i N_i)` in Lemma 15), `Spec`
admits a finite `N`-solo prefix broadcast execution whose final `msg i (N - 1)` invocation returns
before the scheduler enters the suffix. -/
theorem p2_1_nSolo_returns_before_loop_exit {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (_hN : 1 ≤ N) (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    ∃ β : BTrace n BMsg, Spec.Admissible β ∧ IsPrefixNSoloTrace β (k + 1) N := by
  obtain ⟨β, hadm, _, htr⟩ := admitsPrefixNSolo_of_implementsBroadcast hkn hk N Spec B himpl
  exact ⟨β, hadm, htr⟩

end Lemma14

end PNP.GayMP24NSoloLemma14Theorem
