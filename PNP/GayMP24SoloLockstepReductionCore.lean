/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24GammaPlusAdmissibleCore
import PNP.GayMP24SoloTraceAndStrictCore

/-!
# Solo Lockstep Broadcast Execution Reduction (`AdmitsSoloLockstep`)

Proves that any deterministic reactive broadcast implementation `B : BImpl n` solving
`ImplementsBroadcastStrict` (or `ImplementsBroadcast`) for a broadcast abstraction `Spec` in
`CAMP_n[k-SA]` (`k ≥ 1`) induces single-process lockstep executions `soloLockstepTrace` matching
`Spec`'s synchronization arm (`retimeSyncTrace` or `ReturnBeforeDeliver`).
-/

set_option autoImplicit false

namespace PNP.GayMP24SoloLockstepReductionCore

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24GammaPlusAdmissibleCore
open PNP.GayMP24SoloTraceAndStrictCore

/-- Build a `StutterEquiv β₁ β₂` from a strictly monotone map `fwd` on active ticks of `β₁`
covering all active ticks of `β₂`. -/
noncomputable def stutterEquivOfFwd {n : Nat} {M : Type} (β₁ β₂ : BTrace n M)
    (hcorr : β₁.correct = β₂.correct) (fwd : Nat → Nat)
    (hmono : ∀ {t₁ t₂}, β₁.steps t₁ ≠ none → β₁.steps t₂ ≠ none → t₁ < t₂ → fwd t₁ < fwd t₂)
    (hfwd : ∀ t s, β₁.steps t = some s → β₂.steps (fwd t) = some s)
    (hbwd : ∀ u s, β₂.steps u = some s → ∃ t, β₁.steps t = some s ∧ fwd t = u) :
    StutterEquiv β₁ β₂ :=
  let bwdFn : Nat → Nat := fun u =>
    @dite Nat (∃ t, β₁.steps t ≠ none ∧ fwd t = u) (Classical.propDecidable _)
      (fun h => Classical.choose h) (fun _ => 0)
  have hbwd_eq : ∀ {t s}, β₁.steps t = some s → bwdFn (fwd t) = t := by
    intro t s hs
    have hex : ∃ t', β₁.steps t' ≠ none ∧ fwd t' = fwd t := ⟨t, by simp [hs], rfl⟩
    have hsplit : bwdFn (fwd t) = Classical.choose hex := by
      dsimp only [bwdFn]
      split
      · rfl
      · rename_i hneg; exact absurd hex hneg
    rw [hsplit]
    have hsp := Classical.choose_spec hex
    rcases Nat.lt_trichotomy (Classical.choose hex) t with hlt | heq | hgt
    · have hltf := hmono hsp.1 (by simp [hs]) hlt
      exact absurd hsp.2 (Nat.ne_of_lt hltf)
    · exact heq
    · have hltf := hmono (by simp [hs]) hsp.1 hgt
      exact absurd hsp.2 (Nat.ne_of_gt hltf)
  { correct_eq := hcorr
    fwd := fwd
    bwd := bwdFn
    fwd_strictMono := hmono
    bwd_strictMono := by
      intro u₁ u₂ hu₁ hu₂ hlt
      cases hs₁ : β₂.steps u₁ with
      | none => exact absurd hs₁ hu₁
      | some s₁ =>
        cases hs₂ : β₂.steps u₂ with
        | none => exact absurd hs₂ hu₂
        | some s₂ =>
          obtain ⟨t₁, ht₁, hf₁⟩ := hbwd u₁ s₁ hs₁
          obtain ⟨t₂, ht₂, hf₂⟩ := hbwd u₂ s₂ hs₂
          rw [← hf₁, ← hf₂, hbwd_eq ht₁, hbwd_eq ht₂]
          rcases Nat.lt_trichotomy t₁ t₂ with h12 | rfl | h21
          · exact h12
          · rw [hf₁] at hf₂; omega
          · have hf := hmono (by simp [ht₂]) (by simp [ht₁]) h21
            rw [hf₁, hf₂] at hf; omega
    fwd_spec := fun t s hs => ⟨hfwd t s hs, hbwd_eq hs⟩
    bwd_spec := fun u s hs => by
      obtain ⟨t, ht, hf⟩ := hbwd u s hs
      have hbq := hbwd_eq ht
      rw [hf] at hbq
      rw [← hbq] at ht hf
      exact ⟨ht, hf⟩ }

/-! ### Section 2b: Solo Lockstep Broadcast Execution Reduction (`AdmitsSoloLockstep`) -/

private def soloMsg (n : Nat) (p : Fin n) (pay : Nat → Nat) (s : Nat) : BMsg :=
  ⟨encodeProcSeq n p s, pay s⟩

private def soloLimitActive (limit : Option Nat) (r : Nat) : Bool :=
  match limit with
  | none => true
  | some K => decide (r < K)

/-- Total `Option`-valued indexing into a list by natural-number position `idx`. -/
def listIdx? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listIdx? xs k

/-- If `listIdx? xs idx = some x`, then `idx < xs.length`. -/
theorem listIdx_lt_len {α : Type} {xs : List α} {idx : Nat} {x : α}
    (h : listIdx? xs idx = some x) : idx < xs.length := by
  induction xs generalizing idx with
  | nil => cases h
  | cons y ys ih =>
    cases idx with
    | zero => exact Nat.zero_lt_succ _
    | succ idx' => exact Nat.succ_lt_succ (ih h)

/-- Indexing within `xs` commutes with right-append `xs ++ ys`. -/
theorem listIdx_append_left {α : Type} {xs ys : List α} {idx : Nat}
    (h : idx < xs.length) : listIdx? (xs ++ ys) idx = listIdx? xs idx := by
  induction xs generalizing idx with
  | nil => cases h
  | cons x xs' ih =>
    cases idx with
    | zero => rfl
    | succ idx' => exact ih (Nat.lt_of_succ_lt_succ h)

/-- Indexing at `xs.length` in `xs ++ [x]` yields `some x`. -/
theorem listIdx_append_last {α : Type} (xs : List α) (x : α) :
    listIdx? (xs ++ [x]) xs.length = some x := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Any element returned by `listIdx? xs idx` belongs to `xs`. -/
theorem listIdx_mem {α : Type} {xs : List α} {idx : Nat} {x : α}
    (h : listIdx? xs idx = some x) : x ∈ xs := by
  induction xs generalizing idx with
  | nil => cases h
  | cons y ys ih =>
    cases idx with
    | zero => simp [listIdx?] at h; exact h ▸ List.mem_cons_self
    | succ idx' => exact List.mem_cons_of_mem y (ih h)

/-- Every member `x ∈ xs` occurs at some index `idx` under `listIdx?`. -/
theorem mem_listIdx {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ idx, listIdx? xs idx = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · exact ⟨0, rfl⟩
    · obtain ⟨idx, hi⟩ := ih h'; exact ⟨idx + 1, hi⟩

private structure SoloBState (n : Nat) (State : Type) where
  st : State
  round : Nat
  invoked : Bool
  delivered : Bool
  returned : Bool
  sendQueue : List P2PMsg
  sendSeq : Nat
  sent : List (Fin n × Fin n × P2PMsg)
  sentIds : List Nat
  recvdIds : List Nat
  invIds : List Nat
  ksaProp : List (Nat × Nat)
  ksaDec : List (Nat × Nat)
  pendingKSA : List (Nat × Nat)

private def soloBInit (n : Nat) (p : Fin n) (B : BImpl n) : SoloBState n B.State where
  st := B.init p
  round := 0
  invoked := false
  delivered := false
  returned := false
  sendQueue := []
  sendSeq := 0
  sent := []
  sentIds := []
  recvdIds := []
  invIds := []
  ksaProp := []
  ksaDec := []
  pendingKSA := []

private def soloBToEnv {n : Nat} (p : Fin n) {B : BImpl n} (pay : Nat → Nat)
    (s : SoloBState n B.State) : BEnvState n B.State where
  st := fun q => if q = p then s.st else B.init q
  openInv := fun q =>
    if q = p && s.invoked && !s.returned then some (soloMsg n p pay s.round) else none
  invIds := s.invIds
  sent := s.sent
  sentIds := s.sentIds
  recvdIds := s.recvdIds
  ksaProp := s.ksaProp.map (fun kv => (p, kv.1, kv.2))
  ksaDec := s.ksaDec.map (fun kw => (p, kw.1, kw.2))

private def soloBDeliverStep {n : Nat} (p : Fin n) {State : Type} (pay : Nat → Nat)
    (s : SoloBState n State) (sender : Fin n) (m : BMsg) (nxt : State) :
    SoloBState n State × CAMPStep n :=
  if s.invoked && !s.delivered && sender == p && m == soloMsg n p pay s.round then
    if s.returned then
      ({ s with
         st := nxt
         round := s.round + 1
         invoked := false
         delivered := false
         returned := false },
       ⟨p, .bcastDeliver sender m⟩)
    else
      ({ s with st := nxt, delivered := true }, ⟨p, .bcastDeliver sender m⟩)
  else
    ({ s with st := nxt }, ⟨p, .bcastDeliver sender m⟩)

private def soloBReturnStep {n : Nat} (p : Fin n) {State : Type}
    (s : SoloBState n State) (m : BMsg) (nxt : State) : SoloBState n State × CAMPStep n :=
  if s.delivered then
    ({ s with
       st := nxt
       round := s.round + 1
       invoked := false
       delivered := false
       returned := false },
     ⟨p, .bcastReturn m⟩)
  else
    ({ s with st := nxt, returned := true }, ⟨p, .bcastReturn m⟩)

private def soloBProcStep {n : Nat} (p : Fin n) (B : BImpl n) (limit : Option Nat)
    (pay : Nat → Nat) (s : SoloBState n B.State) : SoloBState n B.State × CAMPStep n :=
  if !s.invoked && soloLimitActive limit s.round then
    let m := soloMsg n p pay s.round
    ({ s with st := B.onBcastInvoke p s.st m, invoked := true, invIds := m.id :: s.invIds },
     ⟨p, .bcastInvoke m⟩)
  else
    match B.nextStep p s.st with
    | .idle => (s, ⟨p, .localStep⟩)
    | .internal nxt => ({ s with st := nxt }, ⟨p, .localStep⟩)
    | .send to payload nxt =>
      let msg : P2PMsg := ⟨s.sendSeq, payload⟩
      ({ s with
         st := nxt
         sendSeq := s.sendSeq + 1
         sent := (p, to, msg) :: s.sent
         sentIds := msg.id :: s.sentIds
         sendQueue := if to = p then s.sendQueue ++ [msg] else s.sendQueue },
       ⟨p, .send to msg⟩)
    | .ksaPropose ksa val nxt =>
      ({ s with
         st := nxt
         ksaProp := (ksa, val) :: s.ksaProp
         pendingKSA := s.pendingKSA ++ [(ksa, val)] },
       ⟨p, .ksaPropose ksa val⟩)
    | .bcastDeliver sender m nxt => soloBDeliverStep p pay s sender m nxt
    | .bcastReturn m nxt => soloBReturnStep p s m nxt

private def soloBStep {n : Nat} (p : Fin n) (B : BImpl n) (limit : Option Nat) (pay : Nat → Nat)
    (t : Nat) (s : SoloBState n B.State) : SoloBState n B.State × Option (CAMPStep n) :=
  if t % 3 = 0 then
    match s.sendQueue with
    | [] => (s, none)
    | msg :: rest =>
      ({ s with
         st := B.onReceive p s.st p msg
         sendQueue := rest
         recvdIds := msg.id :: s.recvdIds },
       some ⟨p, .receive p msg⟩)
  else if t % 3 = 1 then
    match s.pendingKSA with
    | [] => (s, none)
    | (ksa, w) :: rest =>
      ({ s with
         st := B.onKSADecide p s.st ksa w
         pendingKSA := rest
         ksaDec := (ksa, w) :: s.ksaDec },
       some ⟨p, .ksaDecide ksa w⟩)
  else
    let r := soloBProcStep p B limit pay s
    (r.1, some r.2)

private def soloBRun (n : Nat) (p : Fin n) (B : BImpl n) (limit : Option Nat) (pay : Nat → Nat) :
    Nat → SoloBState n B.State
  | 0 => soloBInit n p B
  | t + 1 => (soloBStep p B limit pay t (soloBRun n p B limit pay t)).1

private def soloBTrace (n : Nat) (p : Fin n) (B : BImpl n) (limit : Option Nat) (pay : Nat → Nat) :
    CAMPTrace n :=
  fun t => (soloBStep p B limit pay t (soloBRun n p B limit pay t)).2

private structure SoloBStepMono {n : Nat} {State : Type} (s s' : SoloBState n State) : Prop where
  round_le : s.round ≤ s'.round
  sendSeq_le : s.sendSeq ≤ s'.sendSeq
  recvd_sub : ∀ id ∈ s.recvdIds, id ∈ s'.recvdIds
  ksaProp_sub : ∀ kv ∈ s.ksaProp, kv ∈ s'.ksaProp
  ksaDec_sub : ∀ kw ∈ s.ksaDec, kw ∈ s'.ksaDec
  inv_pres : s.round = s'.round → s.invoked = true → s'.invoked = true
  ret_pres : s.round = s'.round → s.returned = true → s'.returned = true
  del_pres : s.round = s'.round → s.delivered = true → s'.delivered = true

private theorem soloBStepMono_refl {n : Nat} {State : Type} (s : SoloBState n State) :
    SoloBStepMono s s :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h,
   fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem soloBStepMono_trans {n : Nat} {State : Type} {s₁ s₂ s₃ : SoloBState n State}
    (h₁ : SoloBStepMono s₁ s₂) (h₂ : SoloBStepMono s₂ s₃) : SoloBStepMono s₁ s₃ :=
  ⟨Nat.le_trans h₁.round_le h₂.round_le,
   Nat.le_trans h₁.sendSeq_le h₂.sendSeq_le,
   fun id hid => h₂.recvd_sub id (h₁.recvd_sub id hid),
   fun kv hkv => h₂.ksaProp_sub kv (h₁.ksaProp_sub kv hkv),
   fun kw hkw => h₂.ksaDec_sub kw (h₁.ksaDec_sub kw hkw),
   fun heq hi =>
     have h12 : s₁.round = s₂.round := by have := h₁.round_le; have := h₂.round_le; omega
     have h23 : s₂.round = s₃.round := by have := h₁.round_le; have := h₂.round_le; omega
     h₂.inv_pres h23 (h₁.inv_pres h12 hi),
   fun heq hr =>
     have h12 : s₁.round = s₂.round := by have := h₁.round_le; have := h₂.round_le; omega
     have h23 : s₂.round = s₃.round := by have := h₁.round_le; have := h₂.round_le; omega
     h₂.ret_pres h23 (h₁.ret_pres h12 hr),
   fun heq hd =>
     have h12 : s₁.round = s₂.round := by have := h₁.round_le; have := h₂.round_le; omega
     have h23 : s₂.round = s₃.round := by have := h₁.round_le; have := h₂.round_le; omega
     h₂.del_pres h23 (h₁.del_pres h12 hd)⟩

private theorem soloBStep_mono_step {n : Nat} (p : Fin n) (B : BImpl n) (limit : Option Nat)
    (pay : Nat → Nat) (t : Nat) (s : SoloBState n B.State) :
    SoloBStepMono s (soloBStep p B limit pay t s).1 := by
  dsimp only [soloBStep]
  by_cases h0 : t % 3 = 0
  · simp only [h0, ↓reduceIte]
    cases s.sendQueue with
    | nil => exact soloBStepMono_refl s
    | cons msg _ =>
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  · by_cases h1 : t % 3 = 1
    · simp only [h1, ↓reduceIte]
      cases s.pendingKSA with
      | nil => exact soloBStepMono_refl s
      | cons kw _ =>
        rcases kw with ⟨ksa, w⟩
        exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h,
          fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h, fun _ h => h⟩
    · simp only [h0, h1, ↓reduceIte]
      dsimp only [soloBProcStep]
      by_cases hc : (!s.invoked && soloLimitActive limit s.round) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h,
          fun _ _ => rfl, fun _ h => h, fun _ h => h⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases B.nextStep p s.st with
        | idle => exact soloBStepMono_refl s
        | internal _ =>
          exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h,
            fun _ h => h, fun _ h => h, fun _ h => h⟩
        | send to payload _ =>
          exact ⟨Nat.le_refl _, Nat.le_add_right _ _, fun _ h => h, fun _ h => h, fun _ h => h,
            fun _ h => h, fun _ h => h, fun _ h => h⟩
        | ksaPropose ksa val _ =>
          exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h,
            fun _ h => List.mem_cons_of_mem _ h, fun _ h => h,
            fun _ h => h, fun _ h => h, fun _ h => h⟩
        | bcastDeliver sender m nxt =>
          dsimp only [soloBDeliverStep]
          by_cases hmc : (s.invoked && !s.delivered && sender == p &&
              m == soloMsg n p pay s.round) = true
          · simp only [hmc, ↓reduceIte]
            cases hsret : s.returned
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h,
                fun _ h => h, fun _ h => hsret ▸ h, fun _ _ => rfl⟩
            · simp only [↓reduceIte]
              refine ⟨Nat.le_add_right _ _, Nat.le_refl _, fun _ h => h, fun _ h => h,
                fun _ h => h, ?_, ?_, ?_⟩
              · intro heq; simp at heq
              · intro heq; simp at heq
              · intro heq; simp at heq
          · simp only [hmc, Bool.false_eq_true, ↓reduceIte]
            exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h,
              fun _ h => h, fun _ h => h, fun _ h => h⟩
        | bcastReturn m nxt =>
          dsimp only [soloBReturnStep]
          cases hsdel : s.delivered
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h,
              fun _ h => h, fun _ _ => rfl, fun _ h => hsdel ▸ h⟩
          · simp only [↓reduceIte]
            refine ⟨Nat.le_add_right _ _, Nat.le_refl _, fun _ h => h, fun _ h => h,
              fun _ h => h, ?_, ?_, ?_⟩
            · intro heq; simp at heq
            · intro heq; simp at heq
            · intro heq; simp at heq

private theorem soloBRun_mono {n : Nat} {p : Fin n} {B : BImpl n} {limit : Option Nat}
    {pay : Nat → Nat} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    SoloBStepMono (soloBRun n p B limit pay t₁) (soloBRun n p B limit pay t₂) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact soloBStepMono_refl _
  | succ d ih =>
    exact soloBStepMono_trans (ih (Nat.le_add_right _ _))
      (soloBStep_mono_step p B limit pay (t₁ + d) _)

private theorem soloBRun_keep_env {n : Nat} {p : Fin n} {B : BImpl n} {limit : Option Nat}
    {pay : Nat → Nat} {u : Nat} (hu : u % 3 = 0 ∨ u % 3 = 1) :
    (soloBRun n p B limit pay (u + 1)).round = (soloBRun n p B limit pay u).round ∧
    (soloBRun n p B limit pay (u + 1)).invoked = (soloBRun n p B limit pay u).invoked := by
  change (soloBStep p B limit pay u _).1.round = _ ∧ (soloBStep p B limit pay u _).1.invoked = _
  dsimp only [soloBStep]
  rcases hu with h0 | h1
  · simp only [h0, ↓reduceIte]
    cases (soloBRun n p B limit pay u).sendQueue <;> exact ⟨rfl, rfl⟩
  · simp only [h1, ↓reduceIte]
    cases (soloBRun n p B limit pay u).pendingKSA <;> exact ⟨rfl, rfl⟩

private structure SoloBInv {n k : Nat} (p : Fin n) (B : BImpl n)
    (limit : Option Nat) (pay : Nat → Nat) (t : Nat) : Prop where
  env_reach : BEnvReachable k B (soloBToEnv p pay (soloBRun n p B limit pay t))
  round_active : (soloBRun n p B limit pay t).invoked = true →
    soloLimitActive limit (soloBRun n p B limit pay t).round = true
  flags_of_not_invoked : (soloBRun n p B limit pay t).invoked = false →
    (soloBRun n p B limit pay t).delivered = false ∧
    (soloBRun n p B limit pay t).returned = false
  not_both_flags : ¬ ((soloBRun n p B limit pay t).delivered = true ∧
    (soloBRun n p B limit pay t).returned = true)
  invIds_spec : ∀ id ∈ (soloBRun n p B limit pay t).invIds,
    ∃ r < (soloBRun n p B limit pay t).round +
      (if (soloBRun n p B limit pay t).invoked then 1 else 0), id = encodeProcSeq n p r
  sentIds_bound : ∀ id ∈ (soloBRun n p B limit pay t).sentIds,
    id < (soloBRun n p B limit pay t).sendSeq
  recvdIds_bound : ∀ id ∈ (soloBRun n p B limit pay t).recvdIds,
    id < (soloBRun n p B limit pay t).sendSeq
  sendQueue_spec : ∀ msg ∈ (soloBRun n p B limit pay t).sendQueue,
    (p, p, msg) ∈ (soloBRun n p B limit pay t).sent ∧
    msg.id < (soloBRun n p B limit pay t).sendSeq ∧
    msg.id ∉ (soloBRun n p B limit pay t).recvdIds
  sendQueue_nodup : ((soloBRun n p B limit pay t).sendQueue.map TaggedMsg.id).Nodup
  pendingKSA_spec : ∀ kv ∈ (soloBRun n p B limit pay t).pendingKSA,
    (p, kv.1, kv.2) ∈ (soloBToEnv p pay (soloBRun n p B limit pay t)).ksaProp ∧
    ∀ w', (p, kv.1, w') ∉ (soloBToEnv p pay (soloBRun n p B limit pay t)).ksaDec
  pendingKSA_nodup : ((soloBRun n p B limit pay t).pendingKSA.map Prod.fst).Nodup
  ksaDec_sub : ∀ kw ∈ (soloBRun n p B limit pay t).ksaDec,
    ∃ v, (p, kw.1, v) ∈ (soloBToEnv p pay (soloBRun n p B limit pay t)).ksaProp
  past_invoked : ∀ r < (soloBRun n p B limit pay t).round,
    soloLimitActive limit r = true ∧
    ∃ ti < t, (extractBTrace (soloBTrace n p B limit pay)).steps ti =
      some ⟨p, .invoke (soloMsg n p pay r)⟩
  past_delivered : ∀ r < (soloBRun n p B limit pay t).round,
    ∃ td < t, (extractBTrace (soloBTrace n p B limit pay)).steps td =
      some ⟨p, .deliver p (soloMsg n p pay r)⟩
  past_returned : ∀ r < (soloBRun n p B limit pay t).round,
    ∃ tr < t, (extractBTrace (soloBTrace n p B limit pay)).steps tr =
      some ⟨p, .ret (soloMsg n p pay r)⟩
  cur_invoked : (soloBRun n p B limit pay t).invoked = true →
    ∃ ti < t, (extractBTrace (soloBTrace n p B limit pay)).steps ti =
      some ⟨p, .invoke (soloMsg n p pay (soloBRun n p B limit pay t).round)⟩
  cur_delivered : (soloBRun n p B limit pay t).delivered = true →
    ∃ td < t, (extractBTrace (soloBTrace n p B limit pay)).steps td =
      some ⟨p, .deliver p (soloMsg n p pay (soloBRun n p B limit pay t).round)⟩
  cur_returned : (soloBRun n p B limit pay t).returned = true →
    ∃ tr < t, (extractBTrace (soloBTrace n p B limit pay)).steps tr =
      some ⟨p, .ret (soloMsg n p pay (soloBRun n p B limit pay t).round)⟩

private theorem soloBToEnv_ksaDec_mem_proc {n : Nat} {p q : Fin n} {B : BImpl n}
    {pay : Nat → Nat} {s : SoloBState n B.State} {ksa w : Nat}
    (h : (q, ksa, w) ∈ (soloBToEnv p pay s).ksaDec) : q = p := by
  simp only [soloBToEnv, List.mem_map] at h
  obtain ⟨kw, _, hEq⟩ := h
  exact (congrArg Prod.fst hEq).symm

private theorem soloBInv_same_meta {n k : Nat} {p : Fin n} {B : BImpl n}
    {limit : Option Nat} {pay : Nat → Nat} {t : Nat} (ih : SoloBInv (k := k) p B limit pay t)
    (hst : soloBRun n p B limit pay (t + 1) = { soloBRun n p B limit pay t with
      st := (soloBRun n p B limit pay (t + 1)).st })
    (henv : BEnvReachable k B (soloBToEnv p pay (soloBRun n p B limit pay (t + 1)))) :
    SoloBInv (k := k) p B limit pay (t + 1) := by
  have hlt : ∀ {α : Type} {P : α → Nat → Prop},
      (∀ x, (∃ u < t, P x u) → ∃ u < t + 1, P x u) :=
    fun _ ⟨u, hu, hp⟩ => ⟨u, Nat.lt_succ_of_lt hu, hp⟩
  have hr : (soloBRun n p B limit pay (t + 1)).round = (soloBRun n p B limit pay t).round := by
    rw [hst]
  have hi : (soloBRun n p B limit pay (t + 1)).invoked = (soloBRun n p B limit pay t).invoked := by
    rw [hst]
  have hd : (soloBRun n p B limit pay (t + 1)).delivered = (soloBRun n p B limit pay t).delivered := by
    rw [hst]
  have hrt : (soloBRun n p B limit pay (t + 1)).returned = (soloBRun n p B limit pay t).returned := by
    rw [hst]
  have hii : (soloBRun n p B limit pay (t + 1)).invIds = (soloBRun n p B limit pay t).invIds := by
    rw [hst]
  have hss : (soloBRun n p B limit pay (t + 1)).sendSeq = (soloBRun n p B limit pay t).sendSeq := by
    rw [hst]
  have hsi : (soloBRun n p B limit pay (t + 1)).sentIds = (soloBRun n p B limit pay t).sentIds := by
    rw [hst]
  have hri : (soloBRun n p B limit pay (t + 1)).recvdIds = (soloBRun n p B limit pay t).recvdIds := by
    rw [hst]
  have hsq : (soloBRun n p B limit pay (t + 1)).sendQueue = (soloBRun n p B limit pay t).sendQueue := by
    rw [hst]
  have hst' : (soloBRun n p B limit pay (t + 1)).sent = (soloBRun n p B limit pay t).sent := by
    rw [hst]
  have hpk : (soloBRun n p B limit pay (t + 1)).pendingKSA = (soloBRun n p B limit pay t).pendingKSA := by
    rw [hst]
  have hkd : (soloBRun n p B limit pay (t + 1)).ksaDec = (soloBRun n p B limit pay t).ksaDec := by
    rw [hst]
  have hkp : (soloBRun n p B limit pay (t + 1)).ksaProp = (soloBRun n p B limit pay t).ksaProp := by
    rw [hst]
  have hpkEnv : (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))).ksaProp =
      (soloBToEnv p pay (soloBRun n p B limit pay t)).ksaProp := by
    dsimp only [soloBToEnv]; rw [hkp]
  have hkdEnv : (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))).ksaDec =
      (soloBToEnv p pay (soloBRun n p B limit pay t)).ksaDec := by
    dsimp only [soloBToEnv]; rw [hkd]
  refine ⟨henv, fun h => by rw [hi] at h; rw [hr]; exact ih.round_active h,
    fun h => by rw [hi] at h; rw [hd, hrt]; exact ih.flags_of_not_invoked h,
    fun h => by rw [hd, hrt] at h; exact ih.not_both_flags h,
    fun id hid => by rw [hii] at hid; rw [hr, hi]; exact ih.invIds_spec id hid,
    fun id hid => by rw [hsi] at hid; rw [hss]; exact ih.sentIds_bound id hid,
    fun id hid => by rw [hri] at hid; rw [hss]; exact ih.recvdIds_bound id hid,
    fun msg hm => by
      rw [hsq] at hm; rw [hst', hss, hri]; exact ih.sendQueue_spec msg hm,
    by rw [hsq]; exact ih.sendQueue_nodup,
    fun kv hkv => by rw [hpk] at hkv; rw [hpkEnv, hkdEnv]; exact ih.pendingKSA_spec kv hkv,
    by rw [hpk]; exact ih.pendingKSA_nodup,
    fun kw hkw => by rw [hkd] at hkw; rw [hpkEnv]; exact ih.ksaDec_sub kw hkw,
    fun r h => by
      rw [hr] at h
      obtain ⟨a, ti, hti, hst0⟩ := ih.past_invoked r h
      exact ⟨a, ti, Nat.lt_succ_of_lt hti, hst0⟩,
    fun r h => by
      rw [hr] at h
      obtain ⟨td, htd, hst0⟩ := ih.past_delivered r h
      exact ⟨td, Nat.lt_succ_of_lt htd, hst0⟩,
    fun r h => by
      rw [hr] at h
      obtain ⟨tr, htr, hst0⟩ := ih.past_returned r h
      exact ⟨tr, Nat.lt_succ_of_lt htr, hst0⟩,
    fun h => by
      rw [hi] at h; rw [hr]
      obtain ⟨ti, hti, hst0⟩ := ih.cur_invoked h
      exact ⟨ti, Nat.lt_succ_of_lt hti, hst0⟩,
    fun h => by
      rw [hd] at h; rw [hr]
      obtain ⟨td, htd, hst0⟩ := ih.cur_delivered h
      exact ⟨td, Nat.lt_succ_of_lt htd, hst0⟩,
    fun h => by
      rw [hrt] at h; rw [hr]
      obtain ⟨tr, htr, hst0⟩ := ih.cur_returned h
      exact ⟨tr, Nat.lt_succ_of_lt htr, hst0⟩⟩

private theorem soloBRun_inv {n k : Nat} (hk : 1 ≤ k) (p : Fin n) (B : BImpl n)
    (hsafe : BImplClientSafe k B) (limit : Option Nat) (pay : Nat → Nat) :
    ∀ t, SoloBInv (k := k) p B limit pay t := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hEq : soloBToEnv p pay (soloBRun n p B limit pay 0) =
          { st := B.init, openInv := fun _ => none, invIds := [], sent := [],
            sentIds := [], recvdIds := [], ksaProp := [], ksaDec := [] } := by
        dsimp only [soloBToEnv, soloBRun, soloBInit]
        congr 1
        · funext q; by_cases hq : q = p <;> simp [hq]
        · funext q; simp
      rw [hEq]; exact BEnvReachable.init
    · intro h; simp [soloBRun, soloBInit] at h
    · intro _; simp [soloBRun, soloBInit]
    · rintro ⟨h, _⟩; simp [soloBRun, soloBInit] at h
    · intro id hid; simp [soloBRun, soloBInit] at hid
    · intro id hid; simp [soloBRun, soloBInit] at hid
    · intro id hid; simp [soloBRun, soloBInit] at hid
    · intro msg hmsg; simp [soloBRun, soloBInit] at hmsg
    · simp [soloBRun, soloBInit]
    · intro kv hkv; simp [soloBRun, soloBInit] at hkv
    · simp [soloBRun, soloBInit]
    · intro kw hkw; simp [soloBRun, soloBInit] at hkw
    · intro r hr; simp [soloBRun, soloBInit] at hr
    · intro r hr; simp [soloBRun, soloBInit] at hr
    · intro r hr; simp [soloBRun, soloBInit] at hr
    · intro h; simp [soloBRun, soloBInit] at h
    · intro h; simp [soloBRun, soloBInit] at h
    · intro h; simp [soloBRun, soloBInit] at h
  | succ t ih =>
    let s := soloBRun n p B limit pay t
    have hs1 : soloBRun n p B limit pay (t + 1) = (soloBStep p B limit pay t s).1 := rfl
    have hlt_lt : ∀ {P : Nat → Prop},
        (∃ u < t, P u) → ∃ u < t + 1, P u :=
      fun ⟨u, hu, hp⟩ => ⟨u, Nat.lt_succ_of_lt hu, hp⟩
    dsimp only [soloBStep] at hs1
    by_cases ht0 : t % 3 = 0
    · simp only [ht0, ↓reduceIte] at hs1
      cases hsq : s.sendQueue with
      | nil =>
        simp only [hsq] at hs1
        exact soloBInv_same_meta ih (by rw [hs1]; try rfl) (by rw [hs1]; exact ih.env_reach)
      | cons msg rest =>
        simp only [hsq] at hs1
        have hmsg_sp := ih.sendQueue_spec msg (by rw [hsq]; exact List.mem_cons_self)
        have hnd := ih.sendQueue_nodup
        rw [hsq, List.map_cons, List.nodup_cons] at hnd
        have henv : BEnvReachable k B (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
          have hr' := BEnvReachable.envReceive p p msg ih.env_reach hmsg_sp.1 hmsg_sp.2.2
          have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
              { soloBToEnv p pay s with
                st := setAt (soloBToEnv p pay s).st p (B.onReceive p ((soloBToEnv p pay s).st p) p msg)
                recvdIds := msg.id :: (soloBToEnv p pay s).recvdIds } := by
            rw [hs1]; dsimp only [soloBToEnv]; congr 1
            funext q; by_cases hq : q = p <;> simp [setAt, hq]
          rw [hEq]; exact hr'
        refine ⟨henv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [hs1]
        · exact ih.round_active
        · exact ih.flags_of_not_invoked
        · exact ih.not_both_flags
        · exact ih.invIds_spec
        · exact ih.sentIds_bound
        · intro id hid
          rcases List.mem_cons.1 hid with rfl | hid'
          · exact hmsg_sp.2.1
          · exact ih.recvdIds_bound id hid'
        · intro m hm
          have hsp := ih.sendQueue_spec m (by rw [hsq]; exact List.mem_cons_of_mem msg hm)
          refine ⟨hsp.1, hsp.2.1, ?_⟩
          intro hmem
          rcases List.mem_cons.1 hmem with heq | hmem'
          · exact hnd.1 (heq ▸ List.mem_map.2 ⟨m, hm, rfl⟩)
          · exact hsp.2.2 hmem'
        · exact hnd.2
        · exact ih.pendingKSA_spec
        · exact ih.pendingKSA_nodup
        · exact ih.ksaDec_sub
        · intro r hr; obtain ⟨ha, ti, hti, hi⟩ := ih.past_invoked r hr
          exact ⟨ha, ti, Nat.lt_succ_of_lt hti, hi⟩
        · intro r hr; exact hlt_lt (ih.past_delivered r hr)
        · intro r hr; exact hlt_lt (ih.past_returned r hr)
        · intro hi; exact hlt_lt (ih.cur_invoked hi)
        · intro hd; exact hlt_lt (ih.cur_delivered hd)
        · intro hr; exact hlt_lt (ih.cur_returned hr)
    · by_cases ht1 : t % 3 = 1
      · simp only [ht1, Nat.one_ne_zero, ↓reduceIte] at hs1
        cases hpk : s.pendingKSA with
        | nil =>
          simp only [hpk] at hs1
          exact soloBInv_same_meta ih (by rw [hs1]) (by rw [hs1]; exact ih.env_reach)
        | cons kw rest =>
          rcases kw with ⟨ksa, w⟩
          simp only [hpk] at hs1
          have hkw_sp := ih.pendingKSA_spec (ksa, w) (by rw [hpk]; exact List.mem_cons_self)
          have hnd := ih.pendingKSA_nodup
          rw [hpk, List.map_cons, List.nodup_cons] at hnd
          have hagree : DistinctCountAtMost
              (fun u => u = w ∨ ∃ q, (q, ksa, u) ∈ (soloBToEnv p pay s).ksaDec) k := by
            intro l hlnd hlP
            have hsub1 : DistinctCountAtMost
                (fun u => u = w ∨ ∃ q, (q, ksa, u) ∈ (soloBToEnv p pay s).ksaDec) [w].length :=
              distinctCountAtMost_of_subset _ [w] fun u hu => by
                rcases hu with rfl | ⟨q, hq⟩
                · exact List.mem_cons_self
                · have hqp := soloBToEnv_ksaDec_mem_proc hq
                  rw [hqp] at hq
                  exact absurd hq (hkw_sp.2 u)
            exact Nat.le_trans (hsub1 l hlnd hlP) (by simpa using hk)
          have henv : BEnvReachable k B (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
            have hr' := BEnvReachable.envKSADecide p ksa w ih.env_reach
              ⟨w, hkw_sp.1⟩ hkw_sp.2 ⟨p, hkw_sp.1⟩ hagree
            have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                { soloBToEnv p pay s with
                  st := setAt (soloBToEnv p pay s).st p
                    (B.onKSADecide p ((soloBToEnv p pay s).st p) ksa w)
                  ksaDec := (p, ksa, w) :: (soloBToEnv p pay s).ksaDec } := by
              rw [hs1]; dsimp only [soloBToEnv]; congr 1
              funext q; by_cases hq : q = p <;> simp [setAt, hq]
            rw [hEq]; exact hr'
          refine ⟨henv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            rw [hs1]
          · exact ih.round_active
          · exact ih.flags_of_not_invoked
          · exact ih.not_both_flags
          · exact ih.invIds_spec
          · exact ih.sentIds_bound
          · exact ih.recvdIds_bound
          · exact ih.sendQueue_spec
          · exact ih.sendQueue_nodup
          · intro kv hkv
            have hsp := ih.pendingKSA_spec kv (by rw [hpk]; exact List.mem_cons_of_mem _ hkv)
            refine ⟨hsp.1, ?_⟩
            intro w' hmem
            dsimp only [soloBToEnv] at hmem
            rw [List.map_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem'
            · have hksaEq : ksa = kv.1 := (congrArg (fun z => z.2.1) heq).symm
              exact hnd.1 (hksaEq ▸ List.mem_map.2 ⟨kv, hkv, rfl⟩)
            · exact hsp.2 w' hmem'
          · exact hnd.2
          · intro kw' hkw'
            rcases List.mem_cons.1 hkw' with rfl | hkw''
            · exact ⟨w, hkw_sp.1⟩
            · exact ih.ksaDec_sub kw' hkw''
          · intro r hr; obtain ⟨ha, ti, hti, hi⟩ := ih.past_invoked r hr
            exact ⟨ha, ti, Nat.lt_succ_of_lt hti, hi⟩
          · intro r hr; exact hlt_lt (ih.past_delivered r hr)
          · intro r hr; exact hlt_lt (ih.past_returned r hr)
          · intro hi; exact hlt_lt (ih.cur_invoked hi)
          · intro hd; exact hlt_lt (ih.cur_delivered hd)
          · intro hr; exact hlt_lt (ih.cur_returned hr)
      · simp only [ht0, ht1, ↓reduceIte] at hs1
        dsimp only [soloBProcStep] at hs1
        by_cases hinvCase : (!s.invoked && soloLimitActive limit s.round) = true
        · simp only [hinvCase, ↓reduceIte] at hs1
          have hnotInv : s.invoked = false := by
            cases hi : s.invoked
            · rfl
            · simp [hi] at hinvCase
          have hact : soloLimitActive limit s.round = true := by
            simpa [hnotInv] using hinvCase
          have hfl := ih.flags_of_not_invoked hnotInv
          have hopen : (soloBToEnv p pay s).openInv p = none := by
            simp [soloBToEnv, hnotInv]
          have hsr : (soloBRun n p B limit pay t).round = s.round := rfl
          have hfresh : (soloMsg n p pay s.round).id ∉ (soloBToEnv p pay s).invIds := by
            intro hmem
            obtain ⟨r, hr, heq⟩ := ih.invIds_spec _ hmem
            rw [hnotInv] at hr
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hr
            have hreq := encodeProcSeq_left_inj p heq
            omega
          have henv : BEnvReachable k B (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
            have hr' := BEnvReachable.envInvoke p (soloMsg n p pay s.round) ih.env_reach hopen hfresh
            have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                { soloBToEnv p pay s with
                  st := setAt (soloBToEnv p pay s).st p
                    (B.onBcastInvoke p ((soloBToEnv p pay s).st p) (soloMsg n p pay s.round))
                  openInv := setAt (soloBToEnv p pay s).openInv p (some (soloMsg n p pay s.round))
                  invIds := (soloMsg n p pay s.round).id :: (soloBToEnv p pay s).invIds } := by
              rw [hs1]; dsimp only [soloBToEnv]; congr 1
              · funext q; by_cases hq : q = p <;> simp [setAt, hq]
              · funext q
                have hfl2 : s.returned = false := hfl.2
                by_cases hq : q = p <;> simp [setAt, hq, hnotInv, hfl2]
            rw [hEq]; exact hr'
          have hinvStep : (extractBTrace (soloBTrace n p B limit pay)).steps t =
              some ⟨p, .invoke (soloMsg n p pay s.round)⟩ := by
            rw [show (extractBTrace (soloBTrace n p B limit pay)).steps t =
              Option.bind (soloBStep p B limit pay t s).2 CAMPStep.toBStep from rfl]
            dsimp only [soloBStep, soloBProcStep]
            simp only [ht0, ht1, hinvCase, ↓reduceIte]
            rfl
          refine ⟨henv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            rw [hs1]
          · intro _; exact hact
          · intro h; simp at h
          · exact ih.not_both_flags
          · intro id hid
            rcases List.mem_cons.1 hid with rfl | hid'
            · exact ⟨s.round, by simp, rfl⟩
            · obtain ⟨r, hr, heq⟩ := ih.invIds_spec id hid'
              rw [hnotInv] at hr
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hr
              exact ⟨r, by simp; omega, heq⟩
          · exact ih.sentIds_bound
          · exact ih.recvdIds_bound
          · exact ih.sendQueue_spec
          · exact ih.sendQueue_nodup
          · exact ih.pendingKSA_spec
          · exact ih.pendingKSA_nodup
          · exact ih.ksaDec_sub
          · intro r hr; obtain ⟨ha, ti, hti, hi⟩ := ih.past_invoked r hr
            exact ⟨ha, ti, Nat.lt_succ_of_lt hti, hi⟩
          · intro r hr; exact hlt_lt (ih.past_delivered r hr)
          · intro r hr; exact hlt_lt (ih.past_returned r hr)
          · intro _; exact ⟨t, Nat.lt_succ_self t, hinvStep⟩
          · intro hd; dsimp only at hd; rw [hfl.1] at hd; cases hd
          · intro hr; dsimp only at hr; rw [hfl.2] at hr; cases hr
        · have hinvF : (!s.invoked && soloLimitActive limit s.round) = false :=
            Bool.eq_false_iff.2 hinvCase
          simp only [hinvF, Bool.false_eq_true, ↓reduceIte] at hs1
          cases hns : B.nextStep p s.st with
          | idle =>
            simp only [hns] at hs1
            exact soloBInv_same_meta ih (by rw [hs1]; try rfl) (by rw [hs1]; exact ih.env_reach)
          | internal nxt =>
            simp only [hns] at hs1
            have hns' : B.nextStep p ((soloBToEnv p pay s).st p) = .internal nxt := by
              simpa [soloBToEnv] using hns
            have henv : BEnvReachable k B
                (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
              have hr' := BEnvReachable.algInternal p nxt ih.env_reach hns'
              have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                  { soloBToEnv p pay s with st := setAt (soloBToEnv p pay s).st p nxt } := by
                rw [hs1]; dsimp only [soloBToEnv]; congr 1
                funext q; by_cases hq : q = p <;> simp [setAt, hq]
              rw [hEq]; exact hr'
            exact soloBInv_same_meta ih (by rw [hs1]) henv
          | send to payload nxt =>
            simp only [hns] at hs1
            have hns' : B.nextStep p ((soloBToEnv p pay s).st p) = .send to payload nxt := by
              simpa [soloBToEnv] using hns
            have hfresh : s.sendSeq ∉ (soloBToEnv p pay s).sentIds :=
              fun h => Nat.lt_irrefl _ (ih.sentIds_bound _ h)
            have henv : BEnvReachable k B
                (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
              have hr' := BEnvReachable.algSend p to payload s.sendSeq nxt ih.env_reach hns' hfresh
              have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                  { soloBToEnv p pay s with
                    st := setAt (soloBToEnv p pay s).st p nxt
                    sent := (p, to, ⟨s.sendSeq, payload⟩) :: (soloBToEnv p pay s).sent
                    sentIds := s.sendSeq :: (soloBToEnv p pay s).sentIds } := by
                rw [hs1]; dsimp only [soloBToEnv]; congr 1
                funext q; by_cases hq : q = p <;> simp [setAt, hq]
              rw [hEq]; exact hr'
            refine ⟨henv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              rw [hs1]
            · exact ih.round_active
            · exact ih.flags_of_not_invoked
            · exact ih.not_both_flags
            · exact ih.invIds_spec
            · intro id hid
              rcases List.mem_cons.1 hid with rfl | hid'
              · exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (ih.sentIds_bound id hid')
            · intro id hid
              exact Nat.lt_succ_of_lt (ih.recvdIds_bound id hid)
            · intro msg hmsg
              by_cases htop : to = p
              · rw [htop] at hmsg ⊢
                simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hmsg
                rcases hmsg with hmsg' | rfl
                · have hsp := ih.sendQueue_spec msg hmsg'
                  exact ⟨List.mem_cons_of_mem _ hsp.1, Nat.lt_succ_of_lt hsp.2.1, hsp.2.2⟩
                · refine ⟨List.mem_cons_self, Nat.lt_succ_self _, ?_⟩
                  intro hmem; exact Nat.lt_irrefl _ (ih.recvdIds_bound _ hmem)
              · simp only [htop, ↓reduceIte] at hmsg
                have hsp := ih.sendQueue_spec msg hmsg
                exact ⟨List.mem_cons_of_mem _ hsp.1, Nat.lt_succ_of_lt hsp.2.1, hsp.2.2⟩
            · by_cases htop : to = p
              · rw [htop]
                simp only [↓reduceIte, List.map_append, List.map_singleton]
                refine List.nodup_append.2 ⟨ih.sendQueue_nodup, by simp,
                  fun a ha b hb heq => by
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
                    rw [List.mem_singleton] at hb
                    rw [hb] at heq
                    have hlt := (ih.sendQueue_spec x hx).2.1
                    rw [heq] at hlt
                    exact Nat.lt_irrefl _ hlt⟩
              · simp only [htop, ↓reduceIte]
                exact ih.sendQueue_nodup
            · exact ih.pendingKSA_spec
            · exact ih.pendingKSA_nodup
            · exact ih.ksaDec_sub
            · intro r hr; obtain ⟨ha, ti, hti, hi⟩ := ih.past_invoked r hr
              exact ⟨ha, ti, Nat.lt_succ_of_lt hti, hi⟩
            · intro r hr; exact hlt_lt (ih.past_delivered r hr)
            · intro r hr; exact hlt_lt (ih.past_returned r hr)
            · intro hi; exact hlt_lt (ih.cur_invoked hi)
            · intro hd; exact hlt_lt (ih.cur_delivered hd)
            · intro hr; exact hlt_lt (ih.cur_returned hr)
          | ksaPropose ksa val nxt =>
            simp only [hns] at hs1
            have hns' : B.nextStep p ((soloBToEnv p pay s).st p) = .ksaPropose ksa val nxt := by
              simpa [soloBToEnv] using hns
            have hfresh : ∀ v, (p, ksa, v) ∉ (soloBToEnv p pay s).ksaProp :=
              (hsafe _ ih.env_reach p).1 ksa val nxt hns'
            have henv : BEnvReachable k B
                (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
              have hr' := BEnvReachable.algKSAPropose p ksa val nxt ih.env_reach hns' hfresh
              have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                  { soloBToEnv p pay s with
                    st := setAt (soloBToEnv p pay s).st p nxt
                    ksaProp := (p, ksa, val) :: (soloBToEnv p pay s).ksaProp } := by
                rw [hs1]; dsimp only [soloBToEnv]; congr 1
                funext q; by_cases hq : q = p <;> simp [setAt, hq]
              rw [hEq]; exact hr'
            refine ⟨henv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              rw [hs1]
            · exact ih.round_active
            · exact ih.flags_of_not_invoked
            · exact ih.not_both_flags
            · exact ih.invIds_spec
            · exact ih.sentIds_bound
            · exact ih.recvdIds_bound
            · exact ih.sendQueue_spec
            · exact ih.sendQueue_nodup
            · intro kv hkv
              rw [List.mem_append, List.mem_singleton] at hkv
              rcases hkv with hkv' | rfl
              · have hsp := ih.pendingKSA_spec kv hkv'
                refine ⟨?_, hsp.2⟩
                dsimp only [soloBToEnv] at hsp ⊢
                obtain ⟨z, hz, hzEq⟩ := List.mem_map.1 hsp.1
                exact List.mem_map.2 ⟨z, List.mem_cons_of_mem _ hz, hzEq⟩
              · refine ⟨by simp [soloBToEnv], fun w' hmem => ?_⟩
                have hw := ih.ksaDec_sub (ksa, w') (by
                  dsimp only [soloBToEnv] at hmem
                  obtain ⟨⟨k1, w1⟩, hkw, hEq⟩ := List.mem_map.1 hmem
                  have h1 : k1 = ksa := congrArg (fun z => z.2.1) hEq
                  have h2 : w1 = w' := congrArg (fun z => z.2.2) hEq
                  rw [h1, h2] at hkw; exact hkw)
                obtain ⟨v0, hv0⟩ := hw
                exact hfresh v0 hv0
            · rw [List.map_append, List.map_singleton]
              refine List.nodup_append.2 ⟨ih.pendingKSA_nodup, by simp,
                fun a ha b hb heq => by
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
                  rw [List.mem_singleton] at hb
                  rw [hb] at heq
                  have hx_eq : x.1 = ksa := heq
                  have hsp := (ih.pendingKSA_spec x hx).1
                  rw [← hx_eq] at hfresh
                  exact hfresh x.2 hsp⟩
            · intro kw hkw
              obtain ⟨v0, hv0⟩ := ih.ksaDec_sub kw hkw
              dsimp only [soloBToEnv] at hv0 ⊢
              obtain ⟨z, hz, hzEq⟩ := List.mem_map.1 hv0
              exact ⟨v0, List.mem_map.2 ⟨z, List.mem_cons_of_mem _ hz, hzEq⟩⟩
            · intro r hr; obtain ⟨ha, ti, hti, hi⟩ := ih.past_invoked r hr
              exact ⟨ha, ti, Nat.lt_succ_of_lt hti, hi⟩
            · intro r hr; exact hlt_lt (ih.past_delivered r hr)
            · intro r hr; exact hlt_lt (ih.past_returned r hr)
            · intro hi; exact hlt_lt (ih.cur_invoked hi)
            · intro hd; exact hlt_lt (ih.cur_delivered hd)
            · intro hr; exact hlt_lt (ih.cur_returned hr)
          | bcastDeliver sender m nxt =>
            simp only [hns] at hs1
            have hns' : B.nextStep p ((soloBToEnv p pay s).st p) = .bcastDeliver sender m nxt := by
              simpa [soloBToEnv] using hns
            have hdelStep : (extractBTrace (soloBTrace n p B limit pay)).steps t =
                some ⟨p, .deliver sender m⟩ := by
              rw [show (extractBTrace (soloBTrace n p B limit pay)).steps t =
                Option.bind (soloBStep p B limit pay t s).2 CAMPStep.toBStep from rfl]
              dsimp only [soloBStep, soloBProcStep]
              simp only [ht0, ht1, hinvF, Bool.false_eq_true, ↓reduceIte, hns, soloBDeliverStep]
              by_cases hmc0 : (s.invoked && !s.delivered && sender == p &&
                  m == soloMsg n p pay s.round) = true
              · simp only [hmc0, ↓reduceIte]
                cases s.returned <;> rfl
              · have hmc0F : (s.invoked && !s.delivered && sender == p &&
                    m == soloMsg n p pay s.round) = false := Bool.eq_false_iff.2 hmc0
                simp only [hmc0F, Bool.false_eq_true, ↓reduceIte]; rfl
            dsimp only [soloBDeliverStep] at hs1
            by_cases hmc : (s.invoked && !s.delivered && sender == p &&
                m == soloMsg n p pay s.round) = true
            · simp only [hmc, ↓reduceIte] at hs1
              have hhmc := hmc
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hhmc
              have hsInv : s.invoked = true := hhmc.1.1.1
              have hsNdel : s.delivered = false := hhmc.1.1.2
              have hsp : sender = p := hhmc.1.2
              have hmp : m = soloMsg n p pay s.round := hhmc.2
              by_cases hsRet : s.returned = true
              · simp only [hsRet, ↓reduceIte] at hs1
                have henv : BEnvReachable k B
                    (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
                  have hr' := BEnvReachable.algBcastDeliver p sender m nxt ih.env_reach hns'
                  have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                      { soloBToEnv p pay s with st := setAt (soloBToEnv p pay s).st p nxt } := by
                    rw [hs1]; dsimp only [soloBToEnv]; congr 1
                    · funext q; by_cases hq : q = p <;> simp [setAt, hq]
                    · funext q; by_cases hq : q = p <;> simp [hq, hsRet]
                  rw [hEq]; exact hr'
                refine ⟨henv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                  rw [hs1]
                · intro h; simp at h
                · intro _; exact ⟨rfl, rfl⟩
                · rintro ⟨h, _⟩; simp at h
                · intro id hid
                  obtain ⟨r, hr, heq⟩ := ih.invIds_spec id hid
                  rw [hsInv] at hr
                  exact ⟨r, by simpa using hr, heq⟩
                · exact ih.sentIds_bound
                · exact ih.recvdIds_bound
                · exact ih.sendQueue_spec
                · exact ih.sendQueue_nodup
                · exact ih.pendingKSA_spec
                · exact ih.pendingKSA_nodup
                · exact ih.ksaDec_sub
                · intro r hr
                  dsimp only at hr
                  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hrlt | rfl
                  · obtain ⟨ha, ti, hti, hi⟩ := ih.past_invoked r hrlt
                    exact ⟨ha, ti, Nat.lt_succ_of_lt hti, hi⟩
                  · exact ⟨ih.round_active hsInv, hlt_lt (ih.cur_invoked hsInv)⟩
                · intro r hr
                  dsimp only at hr
                  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hrlt | rfl
                  · exact hlt_lt (ih.past_delivered r hrlt)
                  · exact ⟨t, Nat.lt_succ_self t, by simpa [hsp, hmp] using hdelStep⟩
                · intro r hr
                  dsimp only at hr
                  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hrlt | rfl
                  · exact hlt_lt (ih.past_returned r hrlt)
                  · exact hlt_lt (ih.cur_returned hsRet)
                · intro h; simp at h
                · intro h; simp at h
                · intro h; simp at h
              · have hsNret : s.returned = false := by cases hsr : s.returned <;> simp_all
                simp only [hsNret, Bool.false_eq_true, ↓reduceIte] at hs1
                have henv : BEnvReachable k B
                    (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
                  have hr' := BEnvReachable.algBcastDeliver p sender m nxt ih.env_reach hns'
                  have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                      { soloBToEnv p pay s with st := setAt (soloBToEnv p pay s).st p nxt } := by
                    rw [hs1]; dsimp only [soloBToEnv]; congr 1
                    · funext q; by_cases hq : q = p <;> simp [setAt, hq]
                    · funext q; simp [hsNret]
                  rw [hEq]; exact hr'
                refine ⟨henv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                  rw [hs1]
                · exact ih.round_active
                · intro h; dsimp only at h; rw [hsInv] at h; cases h
                · rintro ⟨_, hr⟩; cases hr
                · exact ih.invIds_spec
                · exact ih.sentIds_bound
                · exact ih.recvdIds_bound
                · exact ih.sendQueue_spec
                · exact ih.sendQueue_nodup
                · exact ih.pendingKSA_spec
                · exact ih.pendingKSA_nodup
                · exact ih.ksaDec_sub
                · intro r hr; obtain ⟨ha, ti, hti, hi⟩ := ih.past_invoked r hr
                  exact ⟨ha, ti, Nat.lt_succ_of_lt hti, hi⟩
                · intro r hr; exact hlt_lt (ih.past_delivered r hr)
                · intro r hr; exact hlt_lt (ih.past_returned r hr)
                · intro hi; exact hlt_lt (ih.cur_invoked hi)
                · intro _; exact ⟨t, Nat.lt_succ_self t, by simpa [hsp, hmp] using hdelStep⟩
                · intro hr; cases hr
            · have hmcf : (s.invoked && !s.delivered && sender == p &&
                  m == soloMsg n p pay s.round) = false := by
                cases h : s.invoked && !s.delivered && sender == p &&
                    m == soloMsg n p pay s.round <;> simp_all
              simp only [hmcf, Bool.false_eq_true, ↓reduceIte] at hs1
              have henv : BEnvReachable k B
                  (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
                have hr' := BEnvReachable.algBcastDeliver p sender m nxt ih.env_reach hns'
                have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                    { soloBToEnv p pay s with st := setAt (soloBToEnv p pay s).st p nxt } := by
                  rw [hs1]; dsimp only [soloBToEnv]; congr 1
                  funext q; by_cases hq : q = p <;> simp [setAt, hq]
                rw [hEq]; exact hr'
              exact soloBInv_same_meta ih (by rw [hs1]) henv
          | bcastReturn m nxt =>
            simp only [hns] at hs1
            have hns' : B.nextStep p ((soloBToEnv p pay s).st p) = .bcastReturn m nxt := by
              simpa [soloBToEnv] using hns
            have hopen := (hsafe _ ih.env_reach p).2 m nxt hns'
            have hopen0 := hopen
            simp [soloBToEnv] at hopen0
            have hsInv : s.invoked = true := hopen0.1.1
            have hsNret : s.returned = false := hopen0.1.2
            have hmEq : m = soloMsg n p pay s.round := hopen0.2.symm
            have hretStep : (extractBTrace (soloBTrace n p B limit pay)).steps t =
                some ⟨p, .ret (soloMsg n p pay s.round)⟩ := by
              rw [show (extractBTrace (soloBTrace n p B limit pay)).steps t =
                Option.bind (soloBStep p B limit pay t s).2 CAMPStep.toBStep from rfl]
              dsimp only [soloBStep, soloBProcStep]
              simp only [ht0, ht1, hinvF, Bool.false_eq_true, ↓reduceIte, hns, soloBReturnStep, hmEq]
              cases s.delivered <;> rfl
            dsimp only [soloBReturnStep] at hs1
            by_cases hsDel : s.delivered = true
            · simp only [hsDel, ↓reduceIte] at hs1
              have henv : BEnvReachable k B
                  (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
                have hr' := BEnvReachable.algBcastReturn p m nxt ih.env_reach hns' hopen
                have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                    { soloBToEnv p pay s with
                      st := setAt (soloBToEnv p pay s).st p nxt
                      openInv := setAt (soloBToEnv p pay s).openInv p none } := by
                  rw [hs1]; dsimp only [soloBToEnv]; congr 1
                  · funext q; by_cases hq : q = p <;> simp [setAt, hq]
                  · funext q; by_cases hq : q = p <;> simp [setAt, hq]
                rw [hEq]; exact hr'
              refine ⟨henv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                rw [hs1]
              · intro h; simp at h
              · intro _; exact ⟨rfl, rfl⟩
              · rintro ⟨h, _⟩; simp at h
              · intro id hid
                obtain ⟨r, hr, heq⟩ := ih.invIds_spec id hid
                dsimp only [s] at hsInv
                simp only [hsInv, ↓reduceIte] at hr
                exact ⟨r, by simpa [s] using hr, heq⟩
              · exact ih.sentIds_bound
              · exact ih.recvdIds_bound
              · exact ih.sendQueue_spec
              · exact ih.sendQueue_nodup
              · exact ih.pendingKSA_spec
              · exact ih.pendingKSA_nodup
              · exact ih.ksaDec_sub
              · intro r hr
                rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hrlt | rfl
                · obtain ⟨ha, ti, hti, hi⟩ := ih.past_invoked r hrlt
                  exact ⟨ha, ti, Nat.lt_succ_of_lt hti, hi⟩
                · exact ⟨ih.round_active hsInv, hlt_lt (ih.cur_invoked hsInv)⟩
              · intro r hr
                rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hrlt | rfl
                · exact hlt_lt (ih.past_delivered r hrlt)
                · exact hlt_lt (ih.cur_delivered hsDel)
              · intro r hr
                rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hrlt | rfl
                · exact hlt_lt (ih.past_returned r hrlt)
                · exact ⟨t, Nat.lt_succ_self t, hretStep⟩
              · intro h; simp at h
              · intro h; simp at h
              · intro h; simp at h
            · have hsNdel : s.delivered = false := by cases hsd : s.delivered <;> simp_all
              simp only [hsNdel, Bool.false_eq_true, ↓reduceIte] at hs1
              have henv : BEnvReachable k B
                  (soloBToEnv p pay (soloBRun n p B limit pay (t + 1))) := by
                have hr' := BEnvReachable.algBcastReturn p m nxt ih.env_reach hns' hopen
                have hEq : soloBToEnv p pay (soloBRun n p B limit pay (t + 1)) =
                    { soloBToEnv p pay s with
                      st := setAt (soloBToEnv p pay s).st p nxt
                      openInv := setAt (soloBToEnv p pay s).openInv p none } := by
                  rw [hs1]; dsimp only [soloBToEnv]; congr 1
                  · funext q; by_cases hq : q = p <;> simp [setAt, hq]
                  · funext q; by_cases hq : q = p <;> simp [setAt, hq]
                rw [hEq]; exact hr'
              refine ⟨henv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                rw [hs1]
              · exact ih.round_active
              · intro h; rw [hsInv] at h; cases h
              · rintro ⟨hd, _⟩; simp at hd
              · exact ih.invIds_spec
              · exact ih.sentIds_bound
              · exact ih.recvdIds_bound
              · exact ih.sendQueue_spec
              · exact ih.sendQueue_nodup
              · exact ih.pendingKSA_spec
              · exact ih.pendingKSA_nodup
              · exact ih.ksaDec_sub
              · intro r hr; obtain ⟨ha, ti, hti, hi⟩ := ih.past_invoked r hr
                exact ⟨ha, ti, Nat.lt_succ_of_lt hti, hi⟩
              · intro r hr; exact hlt_lt (ih.past_delivered r hr)
              · intro r hr; exact hlt_lt (ih.past_returned r hr)
              · intro hi; exact hlt_lt (ih.cur_invoked hi)
              · intro hd; simp at hd
              · intro _; exact ⟨t, Nat.lt_succ_self t, hretStep⟩

private theorem soloBStep_proc_only {n : Nat} {p q : Fin n} {B : BImpl n} {limit : Option Nat}
    {pay : Nat → Nat} {t : Nat} {act : CAMPAction n}
    (hs : soloBTrace n p B limit pay t = some ⟨q, act⟩) : q = p := by
  dsimp only [soloBTrace, soloBStep] at hs
  by_cases h0 : t % 3 = 0
  · simp only [h0, ↓reduceIte] at hs
    cases hsq : (soloBRun n p B limit pay t).sendQueue with
    | nil => simp only [hsq] at hs; cases hs
    | cons _ _ =>
      simp only [hsq, Option.some.injEq, CAMPStep.mk.injEq] at hs
      exact hs.1.symm
  · by_cases h1 : t % 3 = 1
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hs
      cases hpk : (soloBRun n p B limit pay t).pendingKSA with
      | nil => simp only [hpk] at hs; cases hs
      | cons _ _ =>
        simp only [hpk, Option.some.injEq, CAMPStep.mk.injEq] at hs
        exact hs.1.symm
    · simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hs
      dsimp only [soloBProcStep] at hs
      by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
          soloLimitActive limit (soloBRun n p B limit pay t).round) = true
      · simp only [hc, ↓reduceIte, CAMPStep.mk.injEq] at hs
        exact hs.1.symm
      · have hcf : (!(soloBRun n p B limit pay t).invoked &&
            soloLimitActive limit (soloBRun n p B limit pay t).round) = false :=
          Bool.eq_false_iff.2 hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hs
        cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
        | idle | internal _ | send _ _ _ | ksaPropose _ _ _ =>
          simp only [hns, CAMPStep.mk.injEq] at hs; exact hs.1.symm
        | bcastDeliver sender' m' nxt =>
          simp only [hns, soloBDeliverStep] at hs
          by_cases hm : ((soloBRun n p B limit pay t).invoked &&
              !(soloBRun n p B limit pay t).delivered && sender' == p &&
              m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
          · simp only [hm, ↓reduceIte] at hs
            cases hr : (soloBRun n p B limit pay t).returned
            · simp only [hr, Bool.false_eq_true, ↓reduceIte, CAMPStep.mk.injEq] at hs
              exact hs.1.symm
            · simp only [hr, ↓reduceIte, CAMPStep.mk.injEq] at hs; exact hs.1.symm
          · have hmf : ((soloBRun n p B limit pay t).invoked &&
                !(soloBRun n p B limit pay t).delivered && sender' == p &&
                m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = false :=
              Bool.eq_false_iff.2 hm
            simp only [hmf, Bool.false_eq_true, ↓reduceIte, CAMPStep.mk.injEq] at hs
            exact hs.1.symm
        | bcastReturn m' nxt =>
          simp only [hns, soloBReturnStep] at hs
          cases hd : (soloBRun n p B limit pay t).delivered
          · simp only [hd, Bool.false_eq_true, ↓reduceIte, CAMPStep.mk.injEq] at hs
            exact hs.1.symm
          · simp only [hd, ↓reduceIte, CAMPStep.mk.injEq] at hs; exact hs.1.symm

private theorem soloBTrace_nonFaulty_iff {n : Nat} (p : Fin n) (B : BImpl n)
    (limit : Option Nat) (pay : Nat → Nat) (q : Fin n) :
    NonFaulty (soloBTrace n p B limit pay) q ↔ q = p := by
  constructor
  · intro hnf
    obtain ⟨t', _, ⟨q', act⟩, hs, hsq⟩ := hnf 0
    have hqp := soloBStep_proc_only hs
    exact hsq.symm.trans hqp
  · intro hqp t
    rw [hqp]
    let t' := 3 * (t / 3 + 1) + 2
    have hge : t ≤ t' := by dsimp only [t']; omega
    have h0 : ¬ (t' % 3 = 0) := by dsimp only [t']; omega
    have h1 : ¬ (t' % 3 = 1) := by dsimp only [t']; omega
    let r := soloBProcStep p B limit pay (soloBRun n p B limit pay t')
    have hs : soloBTrace n p B limit pay t' = some r.2 := by
      dsimp only [soloBTrace, soloBStep]; simp only [h0, h1, ↓reduceIte]; rfl
    have hproc : r.2.proc = p := soloBStep_proc_only (act := r.2.act) hs
    exact ⟨t', hge, r.2, hs, hproc⟩

private theorem soloBTrace_procTurn {n : Nat} {p : Fin n} {B : BImpl n} {limit : Option Nat}
    {pay : Nat → Nat} {t : Nat} {act : CAMPAction n}
    (ht0 : t % 3 ≠ 0) (ht1 : t % 3 ≠ 1)
    (h : soloBTrace n p B limit pay t = some ⟨p, act⟩) :
    soloBProcStep p B limit pay (soloBRun n p B limit pay t) =
      (soloBRun n p B limit pay (t + 1), ⟨p, act⟩) := by
  have h1 : soloBRun n p B limit pay (t + 1) =
      (soloBStep p B limit pay t (soloBRun n p B limit pay t)).1 := rfl
  have h2 : (soloBStep p B limit pay t (soloBRun n p B limit pay t)).2 = some ⟨p, act⟩ := h
  dsimp only [soloBStep] at h1 h2
  simp only [ht0, ht1, ↓reduceIte, Option.some.injEq] at h1 h2
  exact Prod.ext h1.symm h2

/-- Strong induction on natural numbers without Mathlib dependencies. -/
theorem natStrongInd {P : Nat → Prop}
    (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  intro n
  have hle : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro _ hm; exact absurd hm (Nat.not_lt_zero _)
    | succ k ih =>
      intro m hm
      exact h m fun l hl => ih l (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hm))
  exact hle (n + 1) n (Nat.lt_succ_self n)

private theorem soloBTrace_toProc {n : Nat} {p q : Fin n} {B : BImpl n} {limit : Option Nat}
    {pay : Nat → Nat} {t : Nat} {act : CAMPAction n}
    (hno01 : (match act with | .receive _ _ => False | .ksaDecide _ _ => False | _ => True))
    (hs : soloBTrace n p B limit pay t = some ⟨q, act⟩) :
    q = p ∧ t % 3 ≠ 0 ∧ t % 3 ≠ 1 ∧
    soloBProcStep p B limit pay (soloBRun n p B limit pay t) =
      (soloBRun n p B limit pay (t + 1), ⟨p, act⟩) := by
  have hqp := soloBStep_proc_only hs
  rw [hqp] at hs
  by_cases h0 : t % 3 = 0
  · exfalso
    have hs' := hs
    dsimp only [soloBTrace, soloBStep] at hs'
    simp only [h0, ↓reduceIte] at hs'
    cases hsq : (soloBRun n p B limit pay t).sendQueue with
    | nil => simp only [hsq] at hs'; cases hs'
    | cons _ _ =>
      simp only [hsq, Option.some.injEq, CAMPStep.mk.injEq] at hs'
      rw [← hs'.2] at hno01; exact hno01
  · by_cases h1 : t % 3 = 1
    · exfalso
      have hs' := hs
      dsimp only [soloBTrace, soloBStep] at hs'
      simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hs'
      cases hpk : (soloBRun n p B limit pay t).pendingKSA with
      | nil => simp only [hpk] at hs'; cases hs'
      | cons _ _ =>
        simp only [hpk, Option.some.injEq, CAMPStep.mk.injEq] at hs'
        rw [← hs'.2] at hno01; exact hno01
    · exact ⟨hqp, h0, h1, soloBTrace_procTurn h0 h1 hs⟩

private theorem soloBTrace_sendQueue_drains {n : Nat} (p : Fin n) (B : BImpl n)
    (limit : Option Nat) (pay : Nat → Nat) :
    ∀ (idx t : Nat) (msg : P2PMsg),
      listIdx? (soloBRun n p B limit pay t).sendQueue idx = some msg →
      ∃ t' ≥ t, soloBTrace n p B limit pay t' = some ⟨p, .receive p msg⟩ := by
  refine natStrongInd (P := fun idx => ∀ (t : Nat) (msg : P2PMsg),
    listIdx? (soloBRun n p B limit pay t).sendQueue idx = some msg →
    ∃ t' ≥ t, soloBTrace n p B limit pay t' = some ⟨p, .receive p msg⟩) ?_
  intro idx ih
  intro t msg hidx
  let t0 := 3 * ((t + 2) / 3)
  have ht_le_t0 : t ≤ t0 := by dsimp only [t0]; omega
  have hmono_q : ∀ {u}, t ≤ u → u ≤ t0 →
      ∃ suf, (soloBRun n p B limit pay u).sendQueue =
        (soloBRun n p B limit pay t).sendQueue ++ suf := by
    intro u htu hut0
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu
    induction d with
    | zero => exact ⟨[], by simp⟩
    | succ d ihd =>
      obtain ⟨suf, hsuf⟩ := ihd (by omega) (by omega)
      have hlt : t + d < t0 := by omega
      have hn0 : (t + d) % 3 ≠ 0 := by
        have h0 : t0 % 3 = 0 := by dsimp only [t0]; omega
        omega
      change ∃ suf', (soloBStep p B limit pay (t + d)
        (soloBRun n p B limit pay (t + d))).1.sendQueue =
          (soloBRun n p B limit pay t).sendQueue ++ suf'
      dsimp only [soloBStep]
      by_cases h1 : (t + d) % 3 = 1
      · simp only [h1, ↓reduceIte]
        cases (soloBRun n p B limit pay (t + d)).pendingKSA <;> exact ⟨suf, hsuf⟩
      · simp only [hn0, h1, ↓reduceIte]
        dsimp only [soloBProcStep]
        by_cases hc : (!(soloBRun n p B limit pay (t + d)).invoked &&
            soloLimitActive limit (soloBRun n p B limit pay (t + d)).round) = true
        · simp only [hc, ↓reduceIte]; exact ⟨suf, hsuf⟩
        · have hcf : (!(soloBRun n p B limit pay (t + d)).invoked &&
              soloLimitActive limit (soloBRun n p B limit pay (t + d)).round) = false :=
            Bool.eq_false_iff.2 hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          cases B.nextStep p (soloBRun n p B limit pay (t + d)).st with
          | idle | internal _ | ksaPropose _ _ _ => exact ⟨suf, hsuf⟩
          | bcastDeliver sender m nxt =>
            dsimp only [soloBDeliverStep]
            by_cases hm : ((soloBRun n p B limit pay (t + d)).invoked &&
                !(soloBRun n p B limit pay (t + d)).delivered && sender == p &&
                m == soloMsg n p pay (soloBRun n p B limit pay (t + d)).round) = true
            · simp only [hm, ↓reduceIte]
              cases (soloBRun n p B limit pay (t + d)).returned <;> exact ⟨suf, hsuf⟩
            · have hmf : ((soloBRun n p B limit pay (t + d)).invoked &&
                  !(soloBRun n p B limit pay (t + d)).delivered && sender == p &&
                  m == soloMsg n p pay (soloBRun n p B limit pay (t + d)).round) = false :=
                Bool.eq_false_iff.2 hm
              simp only [hmf, Bool.false_eq_true, ↓reduceIte]; exact ⟨suf, hsuf⟩
          | bcastReturn m nxt =>
            dsimp only [soloBReturnStep]
            cases (soloBRun n p B limit pay (t + d)).delivered <;> exact ⟨suf, hsuf⟩
          | send to payload nxt =>
            dsimp only
            by_cases htop : to = p
            · refine ⟨suf ++ [⟨(soloBRun n p B limit pay (t + d)).sendSeq, payload⟩], ?_⟩
              simp [htop, hsuf, List.append_assoc]
            · exact ⟨suf, by simpa [htop] using hsuf⟩
  obtain ⟨suf, hsuf⟩ := hmono_q ht_le_t0 (Nat.le_refl t0)
  have hlt_len : idx < (soloBRun n p B limit pay t).sendQueue.length := listIdx_lt_len hidx
  have hidx_t0 : listIdx? (soloBRun n p B limit pay t0).sendQueue idx = some msg := by
    rw [hsuf, listIdx_append_left hlt_len]; exact hidx
  have hmod0 : t0 % 3 = 0 := by dsimp only [t0]; omega
  cases hq : (soloBRun n p B limit pay t0).sendQueue with
  | nil => rw [hq] at hidx_t0; cases hidx_t0
  | cons head tail =>
    cases idx with
    | zero =>
      rw [hq] at hidx_t0
      simp only [listIdx?, Option.some.injEq] at hidx_t0
      refine ⟨t0, ht_le_t0, ?_⟩
      dsimp only [soloBTrace, soloBStep]; simp only [hmod0, ↓reduceIte, hq, hidx_t0]
    | succ idx' =>
      rw [hq] at hidx_t0
      simp only [listIdx?] at hidx_t0
      have ht1 : (soloBRun n p B limit pay (t0 + 1)).sendQueue = tail := by
        change (soloBStep p B limit pay t0 (soloBRun n p B limit pay t0)).1.sendQueue = tail
        dsimp only [soloBStep]; simp only [hmod0, ↓reduceIte, hq]
      obtain ⟨t', ht', hrec⟩ := ih idx' (Nat.lt_succ_self idx') (t0 + 1) msg
        (by rwa [ht1])
      exact ⟨t', Nat.le_trans ht_le_t0 (Nat.le_trans (Nat.le_succ t0) ht'), hrec⟩

private theorem soloBTrace_pendingKSA_drains {n : Nat} (p : Fin n) (B : BImpl n)
    (limit : Option Nat) (pay : Nat → Nat) :
    ∀ (idx t ksa w : Nat),
      listIdx? (soloBRun n p B limit pay t).pendingKSA idx = some (ksa, w) →
      ∃ t' ≥ t, soloBTrace n p B limit pay t' = some ⟨p, .ksaDecide ksa w⟩ := by
  refine natStrongInd (P := fun idx => ∀ (t ksa w : Nat),
    listIdx? (soloBRun n p B limit pay t).pendingKSA idx = some (ksa, w) →
    ∃ t' ≥ t, soloBTrace n p B limit pay t' = some ⟨p, .ksaDecide ksa w⟩) ?_
  intro idx ih
  intro t ksa w hidx
  let t0 := 3 * ((t + 1) / 3) + 1
  have ht_le_t0 : t ≤ t0 := by dsimp only [t0]; omega
  have hmono_k : ∀ {u}, t ≤ u → u ≤ t0 →
      ∃ suf, (soloBRun n p B limit pay u).pendingKSA =
        (soloBRun n p B limit pay t).pendingKSA ++ suf := by
    intro u htu hut0
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu
    induction d with
    | zero => exact ⟨[], by simp⟩
    | succ d ihd =>
      obtain ⟨suf, hsuf⟩ := ihd (by omega) (by omega)
      have hlt : t + d < t0 := by omega
      have hn1 : (t + d) % 3 ≠ 1 := by
        have h1 : t0 % 3 = 1 := by dsimp only [t0]; omega
        omega
      change ∃ suf', (soloBStep p B limit pay (t + d)
        (soloBRun n p B limit pay (t + d))).1.pendingKSA =
          (soloBRun n p B limit pay t).pendingKSA ++ suf'
      dsimp only [soloBStep]
      by_cases h0 : (t + d) % 3 = 0
      · simp only [h0, ↓reduceIte]
        cases (soloBRun n p B limit pay (t + d)).sendQueue <;> exact ⟨suf, hsuf⟩
      · simp only [h0, hn1, ↓reduceIte]
        dsimp only [soloBProcStep]
        by_cases hc : (!(soloBRun n p B limit pay (t + d)).invoked &&
            soloLimitActive limit (soloBRun n p B limit pay (t + d)).round) = true
        · simp only [hc, ↓reduceIte]; exact ⟨suf, hsuf⟩
        · have hcf : (!(soloBRun n p B limit pay (t + d)).invoked &&
              soloLimitActive limit (soloBRun n p B limit pay (t + d)).round) = false :=
            Bool.eq_false_iff.2 hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          cases B.nextStep p (soloBRun n p B limit pay (t + d)).st with
          | idle | internal _ | send _ _ _ => exact ⟨suf, hsuf⟩
          | bcastDeliver sender m nxt =>
            dsimp only [soloBDeliverStep]
            by_cases hm : ((soloBRun n p B limit pay (t + d)).invoked &&
                !(soloBRun n p B limit pay (t + d)).delivered && sender == p &&
                m == soloMsg n p pay (soloBRun n p B limit pay (t + d)).round) = true
            · simp only [hm, ↓reduceIte]
              cases (soloBRun n p B limit pay (t + d)).returned <;> exact ⟨suf, hsuf⟩
            · have hmf : ((soloBRun n p B limit pay (t + d)).invoked &&
                  !(soloBRun n p B limit pay (t + d)).delivered && sender == p &&
                  m == soloMsg n p pay (soloBRun n p B limit pay (t + d)).round) = false :=
                Bool.eq_false_iff.2 hm
              simp only [hmf, Bool.false_eq_true, ↓reduceIte]; exact ⟨suf, hsuf⟩
          | bcastReturn m nxt =>
            dsimp only [soloBReturnStep]
            cases (soloBRun n p B limit pay (t + d)).delivered <;> exact ⟨suf, hsuf⟩
          | ksaPropose ksa' val' nxt =>
            refine ⟨suf ++ [(ksa', val')], ?_⟩
            simp [hsuf, List.append_assoc]
  obtain ⟨suf, hsuf⟩ := hmono_k ht_le_t0 (Nat.le_refl t0)
  have hlt_len : idx < (soloBRun n p B limit pay t).pendingKSA.length := listIdx_lt_len hidx
  have hidx_t0 : listIdx? (soloBRun n p B limit pay t0).pendingKSA idx = some (ksa, w) := by
    rw [hsuf, listIdx_append_left hlt_len]; exact hidx
  have hn0 : ¬ (t0 % 3 = 0) := by dsimp only [t0]; omega
  have hmod1 : t0 % 3 = 1 := by dsimp only [t0]; omega
  cases hpk : (soloBRun n p B limit pay t0).pendingKSA with
  | nil => rw [hpk] at hidx_t0; cases hidx_t0
  | cons head tail =>
    cases idx with
    | zero =>
      rw [hpk] at hidx_t0
      simp only [listIdx?, Option.some.injEq] at hidx_t0
      refine ⟨t0, ht_le_t0, ?_⟩
      dsimp only [soloBTrace, soloBStep]
      simp only [hmod1, Nat.one_ne_zero, ↓reduceIte, hpk, hidx_t0]
    | succ idx' =>
      rw [hpk] at hidx_t0
      simp only [listIdx?] at hidx_t0
      have ht1 : (soloBRun n p B limit pay (t0 + 1)).pendingKSA = tail := by
        change (soloBStep p B limit pay t0 (soloBRun n p B limit pay t0)).1.pendingKSA = tail
        dsimp only [soloBStep]; simp only [hmod1, Nat.one_ne_zero, ↓reduceIte, hpk]
      obtain ⟨t', ht', hrec⟩ := ih idx' (Nat.lt_succ_self idx') (t0 + 1) ksa w
        (by rwa [ht1])
      exact ⟨t', Nat.le_trans ht_le_t0 (Nat.le_trans (Nat.le_succ t0) ht'), hrec⟩

private theorem soloBTrace_inv_send {n : Nat} {p q : Fin n} {B : BImpl n} {limit : Option Nat}
    {pay : Nat → Nat} {t : Nat} {to : Fin n} {m : P2PMsg}
    (hs : soloBTrace n p B limit pay t = some ⟨q, .send to m⟩) :
    q = p ∧ m.id = (soloBRun n p B limit pay t).sendSeq ∧
    (soloBRun n p B limit pay (t + 1)).sendSeq = (soloBRun n p B limit pay t).sendSeq + 1 ∧
    (to = p → (soloBRun n p B limit pay (t + 1)).sendQueue =
      (soloBRun n p B limit pay t).sendQueue ++ [m]) := by
  obtain ⟨hqp, _, _, hproc⟩ := soloBTrace_toProc trivial hs
  dsimp only [soloBProcStep] at hproc
  by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
      soloLimitActive limit (soloBRun n p B limit pay t).round) = true
  · simp only [hc, ↓reduceIte, Prod.mk.injEq, CAMPStep.mk.injEq] at hproc; cases hproc.2.2
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hproc
    cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
    | idle | internal _ | ksaPropose _ _ _ =>
      simp only [hns, Prod.mk.injEq, CAMPStep.mk.injEq] at hproc; cases hproc.2.2
    | bcastDeliver sender' m' nxt =>
      simp only [hns, soloBDeliverStep] at hproc
      by_cases hm : ((soloBRun n p B limit pay t).invoked &&
          !(soloBRun n p B limit pay t).delivered && sender' == p &&
          m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
      · simp only [hm, ↓reduceIte] at hproc
        by_cases hr : (soloBRun n p B limit pay t).returned = true <;>
          simp [hr] at hproc
      · simp [hm] at hproc
    | bcastReturn _ _ =>
      simp only [hns, soloBReturnStep] at hproc
      by_cases hd : (soloBRun n p B limit pay t).delivered = true <;> simp [hd] at hproc
    | send to' pay' nxt =>
      simp only [hns, Prod.mk.injEq, CAMPStep.mk.injEq, CAMPAction.send.injEq] at hproc
      obtain ⟨hnext, _, hto, hm⟩ := hproc
      rw [← hnext, ← hm, hto]
      exact ⟨hqp, rfl, rfl, fun htp => by simp [htp]⟩

private theorem soloBTrace_inv_receive {n : Nat} {p q : Fin n} {B : BImpl n} {limit : Option Nat}
    {pay : Nat → Nat} {t : Nat} {ps : Fin n} {m : P2PMsg}
    (hs : soloBTrace n p B limit pay t = some ⟨q, .receive ps m⟩) :
    q = p ∧ ps = p ∧ m ∈ (soloBRun n p B limit pay t).sendQueue ∧
    m.id ∈ (soloBRun n p B limit pay (t + 1)).recvdIds := by
  have hqp := soloBStep_proc_only hs
  rw [hqp] at hs
  have hnext : soloBRun n p B limit pay (t + 1) =
      (soloBStep p B limit pay t (soloBRun n p B limit pay t)).1 := rfl
  change (soloBStep p B limit pay t (soloBRun n p B limit pay t)).2 =
    some ⟨p, .receive ps m⟩ at hs
  dsimp only [soloBStep] at hs hnext
  by_cases h0 : t % 3 = 0
  · simp only [h0, ↓reduceIte] at hs hnext
    cases hsq : (soloBRun n p B limit pay t).sendQueue with
    | nil => simp [hsq] at hs
    | cons hd tl =>
      simp only [hsq, Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.receive.injEq] at hs hnext
      obtain ⟨_, hps, hm⟩ := hs
      rw [← hm]
      exact ⟨hqp, hps.symm, List.mem_cons_self,
        by rw [hnext]; exact List.mem_cons_self⟩
  · exfalso
    by_cases h1 : t % 3 = 1
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hs
      cases hpk : (soloBRun n p B limit pay t).pendingKSA <;> simp [hpk] at hs
    · simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hs
      dsimp only [soloBProcStep] at hs
      by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
          soloLimitActive limit (soloBRun n p B limit pay t).round) = true
      · simp [hc] at hs
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
        cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
        | idle | internal _ | send _ _ _ | ksaPropose _ _ _ => simp [hns] at hs
        | bcastDeliver sender' m' nxt =>
          simp only [hns, soloBDeliverStep] at hs
          by_cases hm : ((soloBRun n p B limit pay t).invoked &&
              !(soloBRun n p B limit pay t).delivered && sender' == p &&
              m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
          · simp only [hm, ↓reduceIte] at hs
            by_cases hr : (soloBRun n p B limit pay t).returned = true <;> simp [hr] at hs
          · simp [hm] at hs
        | bcastReturn m' nxt =>
          simp only [hns, soloBReturnStep] at hs
          by_cases hd : (soloBRun n p B limit pay t).delivered = true <;> simp [hd] at hs

private theorem soloBTrace_inv_ksaDecide {n : Nat} {p q : Fin n} {B : BImpl n}
    {limit : Option Nat} {pay : Nat → Nat} {t ksa w : Nat}
    (hs : soloBTrace n p B limit pay t = some ⟨q, .ksaDecide ksa w⟩) :
    q = p ∧ (ksa, w) ∈ (soloBRun n p B limit pay t).pendingKSA ∧
    (ksa, w) ∈ (soloBRun n p B limit pay (t + 1)).ksaDec := by
  have hqp := soloBStep_proc_only hs
  rw [hqp] at hs
  have hnext : soloBRun n p B limit pay (t + 1) =
      (soloBStep p B limit pay t (soloBRun n p B limit pay t)).1 := rfl
  change (soloBStep p B limit pay t (soloBRun n p B limit pay t)).2 =
    some ⟨p, .ksaDecide ksa w⟩ at hs
  dsimp only [soloBStep] at hs hnext
  by_cases h0 : t % 3 = 0
  · simp only [h0, ↓reduceIte] at hs
    cases hsq : (soloBRun n p B limit pay t).sendQueue <;> simp [hsq] at hs
  · by_cases h1 : t % 3 = 1
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hs hnext
      cases hpk : (soloBRun n p B limit pay t).pendingKSA with
      | nil => simp [hpk] at hs
      | cons kw rest =>
        rcases kw with ⟨ksa', w'⟩
        simp only [hpk, Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.ksaDecide.injEq]
          at hs hnext
        obtain ⟨_, hkEq, hwEq⟩ := hs
        exact ⟨hqp, by rw [hkEq, hwEq]; exact List.mem_cons_self,
          by rw [hnext, hkEq, hwEq]; exact List.mem_cons_self⟩
    · exfalso
      simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hs
      dsimp only [soloBProcStep] at hs
      by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
          soloLimitActive limit (soloBRun n p B limit pay t).round) = true
      · simp [hc] at hs
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
        cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
        | idle | internal _ | send _ _ _ | ksaPropose _ _ _ => simp [hns] at hs
        | bcastDeliver sender' m' nxt =>
          simp only [hns, soloBDeliverStep] at hs
          by_cases hm : ((soloBRun n p B limit pay t).invoked &&
              !(soloBRun n p B limit pay t).delivered && sender' == p &&
              m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
          · simp only [hm, ↓reduceIte] at hs
            by_cases hr : (soloBRun n p B limit pay t).returned = true <;> simp [hr] at hs
          · simp [hm] at hs
        | bcastReturn m' nxt =>
          simp only [hns, soloBReturnStep] at hs
          by_cases hd : (soloBRun n p B limit pay t).delivered = true <;> simp [hd] at hs

private theorem soloBTrace_inv_ksaPropose {n : Nat} {p q : Fin n} {B : BImpl n}
    {limit : Option Nat} {pay : Nat → Nat} {t ksa v : Nat}
    (hs : soloBTrace n p B limit pay t = some ⟨q, .ksaPropose ksa v⟩) :
    q = p ∧ (∃ nxt, B.nextStep p (soloBRun n p B limit pay t).st = .ksaPropose ksa v nxt) ∧
    (ksa, v) ∈ (soloBRun n p B limit pay (t + 1)).ksaProp ∧
    (ksa, v) ∈ (soloBRun n p B limit pay (t + 1)).pendingKSA := by
  obtain ⟨hqp, _, _, hproc⟩ := soloBTrace_toProc trivial hs
  dsimp only [soloBProcStep] at hproc
  by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
      soloLimitActive limit (soloBRun n p B limit pay t).round) = true
  · simp only [hc, ↓reduceIte, Prod.mk.injEq, CAMPStep.mk.injEq] at hproc; cases hproc.2.2
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hproc
    cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
    | idle | internal _ | send _ _ _ =>
      simp only [hns, Prod.mk.injEq, CAMPStep.mk.injEq] at hproc; cases hproc.2.2
    | bcastDeliver sender' m' nxt =>
      simp only [hns, soloBDeliverStep] at hproc
      by_cases hm : ((soloBRun n p B limit pay t).invoked &&
          !(soloBRun n p B limit pay t).delivered && sender' == p &&
          m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
      · simp only [hm, ↓reduceIte] at hproc
        by_cases hr : (soloBRun n p B limit pay t).returned = true <;> simp [hr] at hproc
      · simp [hm] at hproc
    | bcastReturn m' nxt =>
      simp only [hns, soloBReturnStep] at hproc
      by_cases hd : (soloBRun n p B limit pay t).delivered = true <;> simp [hd] at hproc
    | ksaPropose ksa' val' nxt =>
      simp only [hns, Prod.mk.injEq, CAMPStep.mk.injEq, CAMPAction.ksaPropose.injEq] at hproc
      obtain ⟨hnext, _, hkEq, hvEq⟩ := hproc
      refine ⟨hqp, ⟨nxt, by rw [hkEq, hvEq]⟩, ?_, ?_⟩
      · rw [← hnext, hkEq, hvEq]; exact List.mem_cons_self
      · rw [← hnext, hkEq, hvEq]; simp

private theorem soloBTrace_inv_bcastInvoke {n : Nat} {p q : Fin n} {B : BImpl n}
    {limit : Option Nat} {pay : Nat → Nat} {t : Nat} {m : BMsg}
    (hs : soloBTrace n p B limit pay t = some ⟨q, .bcastInvoke m⟩) :
    q = p ∧ (soloBRun n p B limit pay t).invoked = false ∧
    soloLimitActive limit (soloBRun n p B limit pay t).round = true ∧
    m = soloMsg n p pay (soloBRun n p B limit pay t).round ∧
    (soloBRun n p B limit pay (t + 1)).invoked = true := by
  obtain ⟨hqp, _, _, hproc⟩ := soloBTrace_toProc trivial hs
  dsimp only [soloBProcStep] at hproc
  by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
      soloLimitActive limit (soloBRun n p B limit pay t).round) = true
  · simp only [hc, ↓reduceIte, Prod.mk.injEq, CAMPStep.mk.injEq, CAMPAction.bcastInvoke.injEq]
      at hproc
    obtain ⟨hnext, _, hm⟩ := hproc
    have hni : (soloBRun n p B limit pay t).invoked = false := by
      cases hi : (soloBRun n p B limit pay t).invoked <;> simp_all
    have ha : soloLimitActive limit (soloBRun n p B limit pay t).round = true := by
      simpa [hni] using hc
    exact ⟨hqp, hni, ha, hm.symm, by rw [← hnext]⟩
  · exfalso
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hproc
    cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
    | idle | internal _ | send _ _ _ | ksaPropose _ _ _ => simp [hns] at hproc
    | bcastReturn _ _ =>
      simp only [hns, soloBReturnStep] at hproc
      by_cases hd : (soloBRun n p B limit pay t).delivered = true <;> simp [hd] at hproc
    | bcastDeliver sender' m' nxt =>
      simp only [hns, soloBDeliverStep] at hproc
      by_cases hm : ((soloBRun n p B limit pay t).invoked &&
          !(soloBRun n p B limit pay t).delivered && sender' == p &&
          m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
      · simp only [hm, ↓reduceIte] at hproc
        by_cases hr : (soloBRun n p B limit pay t).returned = true <;> simp [hr] at hproc
      · simp [hm] at hproc

private theorem soloBTrace_inv_bcastInvoke_round {n : Nat} {p q : Fin n} {B : BImpl n}
    {limit : Option Nat} {pay : Nat → Nat} {t : Nat} {m : BMsg}
    (hs : soloBTrace n p B limit pay t = some ⟨q, .bcastInvoke m⟩) :
    (soloBRun n p B limit pay (t + 1)).round = (soloBRun n p B limit pay t).round := by
  obtain ⟨_, _, _, hproc⟩ := soloBTrace_toProc trivial hs
  dsimp only [soloBProcStep] at hproc
  by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
      soloLimitActive limit (soloBRun n p B limit pay t).round) = true
  · simp only [hc, ↓reduceIte, Prod.mk.injEq] at hproc
    rw [← hproc.1]
  · exfalso
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hproc
    cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
    | idle | internal _ | send _ _ _ | ksaPropose _ _ _ => simp [hns] at hproc
    | bcastReturn _ _ =>
      simp only [hns, soloBReturnStep] at hproc
      by_cases hd : (soloBRun n p B limit pay t).delivered = true <;> simp [hd] at hproc
    | bcastDeliver sender' m' nxt =>
      simp only [hns, soloBDeliverStep] at hproc
      by_cases hm : ((soloBRun n p B limit pay t).invoked &&
          !(soloBRun n p B limit pay t).delivered && sender' == p &&
          m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
      · simp only [hm, ↓reduceIte] at hproc
        by_cases hr : (soloBRun n p B limit pay t).returned = true <;> simp [hr] at hproc
      · simp [hm] at hproc

private theorem soloBTrace_inv_bcastReturn {n k : Nat} {hk : 1 ≤ k} {p q : Fin n}
    {B : BImpl n} (hsafe : BImplClientSafe k B) {limit : Option Nat} {pay : Nat → Nat}
    {t : Nat} {m : BMsg} (hs : soloBTrace n p B limit pay t = some ⟨q, .bcastReturn m⟩) :
    q = p ∧ (soloBRun n p B limit pay t).invoked = true ∧
    (soloBRun n p B limit pay t).returned = false ∧
    m = soloMsg n p pay (soloBRun n p B limit pay t).round ∧
    soloLimitActive limit (soloBRun n p B limit pay t).round = true ∧
    soloBRun n p B limit pay (t + 1) =
      (soloBReturnStep p (soloBRun n p B limit pay t) m
        ((soloBRun n p B limit pay (t + 1)).st)).1 := by
  have hinv := soloBRun_inv hk p B hsafe limit pay t
  obtain ⟨hqp, _, _, hproc⟩ := soloBTrace_toProc trivial hs
  dsimp only [soloBProcStep] at hproc
  by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
      soloLimitActive limit (soloBRun n p B limit pay t).round) = true
  · simp only [hc, ↓reduceIte, Prod.mk.injEq, CAMPStep.mk.injEq] at hproc; cases hproc.2.2
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hproc
    cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
    | idle | internal _ | send _ _ _ | ksaPropose _ _ _ =>
      simp only [hns, Prod.mk.injEq, CAMPStep.mk.injEq] at hproc; cases hproc.2.2
    | bcastDeliver sender' m' nxt =>
      simp only [hns, soloBDeliverStep] at hproc
      by_cases hm : ((soloBRun n p B limit pay t).invoked &&
          !(soloBRun n p B limit pay t).delivered && sender' == p &&
          m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
      · simp only [hm, ↓reduceIte] at hproc
        by_cases hr : (soloBRun n p B limit pay t).returned = true <;> simp [hr] at hproc
      · simp [hm] at hproc
    | bcastReturn m' nxt =>
      simp only [hns] at hproc
      have hnext : (soloBReturnStep p (soloBRun n p B limit pay t) m' nxt).1 =
          soloBRun n p B limit pay (t + 1) := congrArg Prod.fst hproc
      have hstep : (soloBReturnStep p (soloBRun n p B limit pay t) m' nxt).2 =
          ⟨p, .bcastReturn m⟩ := congrArg Prod.snd hproc
      dsimp only [soloBReturnStep] at hnext hstep
      have hmEq' : m' = m := by
        by_cases hd : (soloBRun n p B limit pay t).delivered = true <;>
          simp only [hd, ↓reduceIte, Bool.false_eq_true, CAMPStep.mk.injEq,
            CAMPAction.bcastReturn.injEq] at hstep
        · exact hstep.2
        · exact hstep.2
      rw [hmEq'] at hns
      have hns' : B.nextStep p ((soloBToEnv p pay (soloBRun n p B limit pay t)).st p) =
          .bcastReturn m nxt := by simpa [soloBToEnv] using hns
      have hopen := (hsafe _ hinv.env_reach p).2 m nxt hns'
      have hopen0 := hopen
      simp [soloBToEnv] at hopen0
      have hsInv : (soloBRun n p B limit pay t).invoked = true := hopen0.1.1
      have hsNret : (soloBRun n p B limit pay t).returned = false := hopen0.1.2
      have hmEq : m = soloMsg n p pay (soloBRun n p B limit pay t).round := hopen0.2.symm
      have hst_eq : (soloBRun n p B limit pay (t + 1)).st = nxt := by
        rw [← hnext]
        by_cases hd : (soloBRun n p B limit pay t).delivered = true <;> simp [hd]
      refine ⟨hqp, hsInv, hsNret, hmEq, hinv.round_active hsInv, ?_⟩
      rw [hst_eq, ← hnext, hmEq']
      dsimp only [soloBReturnStep]

private theorem soloBTrace_inv_bcastDeliver {n : Nat} {p q : Fin n} {B : BImpl n}
    {limit : Option Nat} {pay : Nat → Nat} {t : Nat} {sender : Fin n} {m : BMsg}
    (hs : soloBTrace n p B limit pay t = some ⟨q, .bcastDeliver sender m⟩) :
    q = p ∧
    soloBRun n p B limit pay (t + 1) =
      (soloBDeliverStep p pay (soloBRun n p B limit pay t) sender m
        (soloBRun n p B limit pay (t + 1)).st).1 := by
  obtain ⟨hqp, _, _, hproc⟩ := soloBTrace_toProc trivial hs
  dsimp only [soloBProcStep] at hproc
  by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
      soloLimitActive limit (soloBRun n p B limit pay t).round) = true
  · simp only [hc, ↓reduceIte, Prod.mk.injEq, CAMPStep.mk.injEq] at hproc; cases hproc.2.2
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hproc
    cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
    | idle | internal _ | send _ _ _ | ksaPropose _ _ _ =>
      simp only [hns, Prod.mk.injEq, CAMPStep.mk.injEq] at hproc; cases hproc.2.2
    | bcastReturn _ _ =>
      simp only [hns, soloBReturnStep] at hproc
      by_cases hd : (soloBRun n p B limit pay t).delivered = true <;> simp [hd] at hproc
    | bcastDeliver sender' m' nxt =>
      simp only [hns] at hproc
      have hnext : (soloBDeliverStep p pay (soloBRun n p B limit pay t) sender' m' nxt).1 =
          soloBRun n p B limit pay (t + 1) := congrArg Prod.fst hproc
      have hstep : (soloBDeliverStep p pay (soloBRun n p B limit pay t) sender' m' nxt).2 =
          ⟨p, .bcastDeliver sender m⟩ := congrArg Prod.snd hproc
      have hsEq : sender' = sender ∧ m' = m := by
        dsimp only [soloBDeliverStep] at hstep
        by_cases hm : ((soloBRun n p B limit pay t).invoked &&
            !(soloBRun n p B limit pay t).delivered && sender' == p &&
            m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
        · simp only [hm, ↓reduceIte] at hstep
          by_cases hr : (soloBRun n p B limit pay t).returned = true <;>
            simp only [hr, ↓reduceIte, Bool.false_eq_true, CAMPStep.mk.injEq,
              CAMPAction.bcastDeliver.injEq] at hstep <;> exact hstep.2
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, CAMPStep.mk.injEq,
            CAMPAction.bcastDeliver.injEq] at hstep
          exact hstep.2
      obtain ⟨rfl, rfl⟩ := hsEq
      have hst_eq : (soloBRun n p B limit pay (t + 1)).st = nxt := by
        rw [← hnext]
        dsimp only [soloBDeliverStep]
        by_cases hm : ((soloBRun n p B limit pay t).invoked &&
            !(soloBRun n p B limit pay t).delivered && sender' == p &&
            m' == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
        · simp only [hm, ↓reduceIte]
          by_cases hr : (soloBRun n p B limit pay t).returned = true <;> simp [hr]
        · simp [hm]
      exact ⟨hqp, by rw [hst_eq, ← hnext]⟩

private theorem soloBTrace_admissibleRun {n k : Nat} (hk : 1 ≤ k) (p : Fin n) (B : BImpl n)
    (hsafe : BImplClientSafe k B) (limit : Option Nat) (pay : Nat → Nat) :
    AdmissibleBImplStrictRun (k := k) B (soloBTrace n p B limit pay) := by
  let ρ := soloBTrace n p B limit pay
  have hinv := soloBRun_inv hk p B hsafe limit pay
  have hsend_uniq : ∀ t₁ t₂ p₁ p₂ to₁ to₂ m,
      ρ t₁ = some ⟨p₁, .send to₁ m⟩ → ρ t₂ = some ⟨p₂, .send to₂ m⟩ → t₁ = t₂ := by
    intro t₁ t₂ p₁ p₂ to₁ to₂ m h₁ h₂
    obtain ⟨_, hm₁, hs₁, _⟩ := soloBTrace_inv_send h₁
    obtain ⟨_, hm₂, hs₂, _⟩ := soloBTrace_inv_send h₂
    rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · have hle := Nat.le_trans (Nat.le_of_eq hs₁.symm) (soloBRun_mono hlt).sendSeq_le
      rw [← hm₁, ← hm₂] at hle; omega
    · exact heq
    · have hle := Nat.le_trans (Nat.le_of_eq hs₂.symm) (soloBRun_mono hgt).sendSeq_le
      rw [← hm₁, ← hm₂] at hle; omega
  have hsrVal : SRValidity ρ := by
    intro t pr ps m hrec
    obtain ⟨hpr, hps, hmq, _⟩ := soloBTrace_inv_receive hrec
    rw [hpr, hps]
    have hmemSent := ((hinv t).sendQueue_spec m hmq).1
    have hex : ∀ u, (p, p, m) ∈ (soloBRun n p B limit pay u).sent →
        ∃ t' < u, ρ t' = some ⟨p, .send p m⟩ := by
      intro u hu
      induction u with
      | zero => simp [soloBRun, soloBInit] at hu
      | succ u ihu =>
        change (p, p, m) ∈ (soloBStep p B limit pay u (soloBRun n p B limit pay u)).1.sent at hu
        dsimp only [soloBStep] at hu
        by_cases h0 : u % 3 = 0
        · simp only [h0, ↓reduceIte] at hu
          cases hsq : (soloBRun n p B limit pay u).sendQueue with
          | nil => simp only [hsq] at hu; obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
          | cons _ _ => simp only [hsq] at hu; obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
        · by_cases h1 : u % 3 = 1
          · simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hu
            cases hpk : (soloBRun n p B limit pay u).pendingKSA with
            | nil => simp only [hpk] at hu; obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
            | cons _ _ => simp only [hpk] at hu; obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
          · simp only [h0, h1, ↓reduceIte] at hu
            dsimp only [soloBProcStep] at hu
            by_cases hc : (!(soloBRun n p B limit pay u).invoked &&
                soloLimitActive limit (soloBRun n p B limit pay u).round) = true
            · simp only [hc, ↓reduceIte] at hu
              obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hu
              cases hns : B.nextStep p (soloBRun n p B limit pay u).st with
              | idle | internal _ | ksaPropose _ _ _ =>
                simp only [hns] at hu
                obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
              | bcastDeliver sender' m' nxt =>
                simp only [hns, soloBDeliverStep] at hu
                by_cases hm : ((soloBRun n p B limit pay u).invoked &&
                    !(soloBRun n p B limit pay u).delivered && sender' == p &&
                    m' == soloMsg n p pay (soloBRun n p B limit pay u).round) = true
                · simp only [hm, ↓reduceIte] at hu
                  by_cases hr : (soloBRun n p B limit pay u).returned = true
                  · simp only [hr, ↓reduceIte] at hu
                    obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
                  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hu
                    obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
                · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hu
                  obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
              | bcastReturn m' nxt =>
                simp only [hns, soloBReturnStep] at hu
                by_cases hd : (soloBRun n p B limit pay u).delivered = true
                · simp only [hd, ↓reduceIte] at hu
                  obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
                · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hu
                  obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
              | send to payload nxt =>
                simp only [hns, List.mem_cons] at hu
                rcases hu with heq | hu'
                · have htop : to = p := (congrArg (fun z => z.2.1) heq).symm
                  have hmEq : { id := (soloBRun n p B limit pay u).sendSeq, payload := payload } =
                      m := (congrArg (fun z => z.2.2) heq).symm
                  refine ⟨u, Nat.lt_succ_self u, ?_⟩
                  change (soloBStep p B limit pay u (soloBRun n p B limit pay u)).2 = _
                  dsimp only [soloBStep, soloBProcStep]
                  have hcf : (!(soloBRun n p B limit pay u).invoked &&
                      soloLimitActive limit (soloBRun n p B limit pay u).round) = false :=
                    Bool.eq_false_iff.2 hc
                  simp only [h0, h1, hcf, Bool.false_eq_true, ↓reduceIte, hns, htop, hmEq]
                · obtain ⟨t', ht', hs'⟩ := ihu hu'; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
    exact hex t hmemSent
  have hsrNoDup : SRNoDuplication ρ := by
    intro t₁ t₂ pr₁ ps₁ ps₂ m h₁ h₂
    obtain ⟨_, _, hmq₁, hmrec₁⟩ := soloBTrace_inv_receive h₁
    obtain ⟨_, _, hmq₂, hmrec₂⟩ := soloBTrace_inv_receive h₂
    rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exact absurd ((soloBRun_mono hlt).recvd_sub _ hmrec₁) ((hinv t₂).sendQueue_spec m hmq₂).2.2
    · exact heq
    · exact absurd ((soloBRun_mono hgt).recvd_sub _ hmrec₂) ((hinv t₁).sendQueue_spec m hmq₁).2.2
  have hsrTerm : SRTermination ρ := by
    intro t ps pr m hnf hsend
    have hpr : pr = p := (soloBTrace_nonFaulty_iff p B limit pay pr).1 hnf
    obtain ⟨hps, _, _, hq⟩ := soloBTrace_inv_send hsend
    have hmem : m ∈ (soloBRun n p B limit pay (t + 1)).sendQueue := by
      rw [hq hpr]; simp
    obtain ⟨idx, hidx⟩ := mem_listIdx hmem
    obtain ⟨t', ht', hrec⟩ := soloBTrace_sendQueue_drains p B limit pay idx (t + 1) m hidx
    rw [hpr, hps]
    exact ⟨t', by omega, hrec⟩
  have hksaProp_ex : ∀ u ksa w, (ksa, w) ∈ (soloBRun n p B limit pay u).ksaProp →
      ∃ t' < u, ρ t' = some ⟨p, .ksaPropose ksa w⟩ := by
    intro u ksa w hu
    induction u with
    | zero => simp [soloBRun, soloBInit] at hu
    | succ u ihu =>
      change (ksa, w) ∈ (soloBStep p B limit pay u (soloBRun n p B limit pay u)).1.ksaProp at hu
      dsimp only [soloBStep] at hu
      by_cases h0 : u % 3 = 0
      · simp only [h0, ↓reduceIte] at hu
        cases hsq : (soloBRun n p B limit pay u).sendQueue <;>
          exact let ⟨t', ht', hs'⟩ := ihu (by simpa [hsq] using hu); ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
      · by_cases h1 : u % 3 = 1
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hu
          cases hpk : (soloBRun n p B limit pay u).pendingKSA <;>
            exact let ⟨t', ht', hs'⟩ := ihu (by simpa [hpk] using hu); ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
        · simp only [h0, h1, ↓reduceIte] at hu
          dsimp only [soloBProcStep] at hu
          by_cases hc : (!(soloBRun n p B limit pay u).invoked &&
              soloLimitActive limit (soloBRun n p B limit pay u).round) = true
          · simp only [hc, ↓reduceIte] at hu
            obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hu
            cases hns : B.nextStep p (soloBRun n p B limit pay u).st with
            | idle | internal _ | send _ _ _ =>
              simp only [hns] at hu
              obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
            | bcastDeliver sender' m' nxt =>
              simp only [hns, soloBDeliverStep] at hu
              by_cases hm : ((soloBRun n p B limit pay u).invoked &&
                  !(soloBRun n p B limit pay u).delivered && sender' == p &&
                  m' == soloMsg n p pay (soloBRun n p B limit pay u).round) = true
              · simp only [hm, ↓reduceIte] at hu
                by_cases hr : (soloBRun n p B limit pay u).returned = true
                · simp only [hr, ↓reduceIte] at hu
                  obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
                · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hu
                  obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hu
                obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
            | bcastReturn m' nxt =>
              simp only [hns, soloBReturnStep] at hu
              by_cases hd : (soloBRun n p B limit pay u).delivered = true
              · simp only [hd, ↓reduceIte] at hu
                obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
              · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hu
                obtain ⟨t', ht', hs'⟩ := ihu hu; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
            | ksaPropose ksa' val' nxt =>
              simp only [hns, List.mem_cons] at hu
              rcases hu with heq | hu'
              · injection heq with hkEq hvEq
                refine ⟨u, Nat.lt_succ_self u, ?_⟩
                change (soloBStep p B limit pay u (soloBRun n p B limit pay u)).2 = _
                dsimp only [soloBStep, soloBProcStep]
                have hcf : (!(soloBRun n p B limit pay u).invoked &&
                    soloLimitActive limit (soloBRun n p B limit pay u).round) = false :=
                  Bool.eq_false_iff.2 hc
                simp [h0, h1, hcf, hns, hkEq, hvEq]
              · obtain ⟨t', ht', hs'⟩ := ihu hu'; exact ⟨t', Nat.lt_succ_of_lt ht', hs'⟩
  have hksaVal : KSAValidity ρ := by
    intro t q ksa w hd
    obtain ⟨hq, hpk, _⟩ := soloBTrace_inv_ksaDecide hd
    have hprop := ((hinv t).pendingKSA_spec (ksa, w) hpk).1
    simp only [soloBToEnv, List.mem_map] at hprop
    obtain ⟨⟨k', w'⟩, hmem, hEq⟩ := hprop
    have hkEq : k' = ksa := congrArg (fun z => z.2.1) hEq
    have hwEq : w' = w := congrArg (fun z => z.2.2) hEq
    rw [hkEq, hwEq] at hmem
    obtain ⟨t', ht', hpr⟩ := hksaProp_ex t ksa w hmem
    exact ⟨t', ht', p, hpr⟩
  have hprop_uniq : ∀ t₁ t₂ q₁ q₂ ksa v₁ v₂,
      ρ t₁ = some ⟨q₁, .ksaPropose ksa v₁⟩ →
      ρ t₂ = some ⟨q₂, .ksaPropose ksa v₂⟩ → t₁ = t₂ := by
    intro t₁ t₂ q₁ q₂ ksa v₁ v₂ h₁ h₂
    obtain ⟨_, ⟨nxt₁, hns₁⟩, hmem₁, _⟩ := soloBTrace_inv_ksaPropose h₁
    obtain ⟨_, ⟨nxt₂, hns₂⟩, hmem₂, _⟩ := soloBTrace_inv_ksaPropose h₂
    have hns₁' : B.nextStep p ((soloBToEnv p pay (soloBRun n p B limit pay t₁)).st p) =
        .ksaPropose ksa v₁ nxt₁ := by simpa [soloBToEnv] using hns₁
    have hns₂' : B.nextStep p ((soloBToEnv p pay (soloBRun n p B limit pay t₂)).st p) =
        .ksaPropose ksa v₂ nxt₂ := by simpa [soloBToEnv] using hns₂
    rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · have hm := (soloBRun_mono hlt).ksaProp_sub _ hmem₁
      have hfr := (hsafe _ (hinv t₂).env_reach p).1 ksa v₂ nxt₂ hns₂' v₁
      exact absurd (by simpa [soloBToEnv] using hm) hfr
    · exact heq
    · have hm := (soloBRun_mono hgt).ksaProp_sub _ hmem₂
      have hfr := (hsafe _ (hinv t₁).env_reach p).1 ksa v₁ nxt₁ hns₁' v₂
      exact absurd (by simpa [soloBToEnv] using hm) hfr
  have hksaAgree : KSAAgreement ρ k := by
    intro ksa l hnd hl
    by_cases hex : ∃ w₀, KSADecidedVal ρ ksa w₀
    · obtain ⟨w₀, t₀, q₀, hdec₀⟩ := hex
      have hsub : DistinctCountAtMost (KSADecidedVal ρ ksa) [w₀].length := by
        apply distinctCountAtMost_of_subset _ [w₀]
        intro w ⟨tw, qw, hdecw⟩
        obtain ⟨t'₀, _, q'₀, hpr₀⟩ := hksaVal t₀ q₀ ksa w₀ hdec₀
        obtain ⟨t'w, _, q'w, hprw⟩ := hksaVal tw qw ksa w hdecw
        have hteq := hprop_uniq t'₀ t'w q'₀ q'w ksa w₀ w hpr₀ hprw
        rw [hteq, hprw] at hpr₀
        injection hpr₀ with hs0
        injection hs0 with _ ha0
        injection ha0 with _ hwEq
        simp [hwEq]
      exact Nat.le_trans (hsub l hnd hl) (by simpa using hk)
    · cases l with
      | nil => exact Nat.zero_le _
      | cons w _ => exact absurd ⟨w, hl w List.mem_cons_self⟩ hex
  have hksaTerm : KSATermination ρ := by
    intro t q ksa v hnf hpr
    have hq : q = p := (soloBTrace_nonFaulty_iff p B limit pay q).1 hnf
    obtain ⟨_, _, _, hpk⟩ := soloBTrace_inv_ksaPropose hpr
    obtain ⟨idx, hidx⟩ := mem_listIdx hpk
    obtain ⟨t', ht', hdec⟩ := soloBTrace_pendingKSA_drains p B limit pay idx (t + 1) ksa v hidx
    rw [hq]
    exact ⟨t', by omega, v, hdec⟩
  have hksaDec_uniq : ∀ t₁ t₂ q₁ q₂ ksa w₁ w₂,
      ρ t₁ = some ⟨q₁, .ksaDecide ksa w₁⟩ →
      ρ t₂ = some ⟨q₂, .ksaDecide ksa w₂⟩ → t₁ = t₂ := by
    intro t₁ t₂ q₁ q₂ ksa w₁ w₂ h₁ h₂
    obtain ⟨_, _, hdec₁⟩ := soloBTrace_inv_ksaDecide h₁
    obtain ⟨_, hpk₂, hdec₂⟩ := soloBTrace_inv_ksaDecide h₂
    rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · have hm := (soloBRun_mono hlt).ksaDec_sub _ hdec₁
      have hnd := ((hinv t₂).pendingKSA_spec (ksa, w₂) hpk₂).2 w₁
      exact absurd (by simpa [soloBToEnv] using hm) hnd
    · exact heq
    · have hm := (soloBRun_mono hgt).ksaDec_sub _ hdec₂
      have hpk₁ := (soloBTrace_inv_ksaDecide h₁).2.1
      have hnd := ((hinv t₁).pendingKSA_spec (ksa, w₁) hpk₁).2 w₂
      exact absurd (by simpa [soloBToEnv] using hm) hnd
  have hksaOS : KSAOneShot ρ :=
    ⟨fun t₁ t₂ q ksa v₁ v₂ => hprop_uniq t₁ t₂ q q ksa v₁ v₂,
     fun t₁ t₂ q ksa w₁ w₂ => hksaDec_uniq t₁ t₂ q q ksa w₁ w₂,
     fun t q ksa w hd => by
      obtain ⟨hq, _⟩ := soloBTrace_inv_ksaDecide hd
      obtain ⟨t', ht', q', hpr⟩ := hksaVal t q ksa w hd
      have hq' := soloBStep_proc_only hpr
      rw [hq'] at hpr
      rw [hq]
      exact ⟨t', ht', w, hpr⟩⟩
  let st : Nat → Fin n → B.State := fun t q =>
    if q = p then (soloBRun n p B limit pay t).st else B.init q
  have hst0 : st 0 = B.init := by
    funext q; dsimp only [st]
    by_cases hq : q = p <;> simp [hq, soloBRun, soloBInit]
  have hevol : BImplStrictEvol B ρ st := by
    intro t
    have hrun1 : soloBRun n p B limit pay (t + 1) =
        (soloBStep p B limit pay t (soloBRun n p B limit pay t)).1 := rfl
    change match (soloBStep p B limit pay t (soloBRun n p B limit pay t)).2 with
      | none => st (t + 1) = st t
      | some s => _
    dsimp only [soloBStep] at hrun1 ⊢
    by_cases h0 : t % 3 = 0
    · simp only [h0, ↓reduceIte] at hrun1 ⊢
      cases hsq : (soloBRun n p B limit pay t).sendQueue with
      | nil =>
        simp only [hsq] at hrun1 ⊢
        funext q; dsimp only [st]; by_cases hq : q = p <;> simp [hq, hrun1]
      | cons msg _ =>
        simp only [hsq] at hrun1 ⊢
        refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
        dsimp only [st]; simp [hrun1]
    · by_cases h1 : t % 3 = 1
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hrun1 ⊢
        cases hpk : (soloBRun n p B limit pay t).pendingKSA with
        | nil =>
          simp only [hpk] at hrun1 ⊢
          funext q; dsimp only [st]; by_cases hq : q = p <;> simp [hq, hrun1]
        | cons kw _ =>
          rcases kw with ⟨ksa, w⟩
          simp only [hpk] at hrun1 ⊢
          refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
          dsimp only [st]; simp [hrun1]
      · simp only [h0, h1, ↓reduceIte] at hrun1 ⊢
        dsimp only [soloBProcStep] at hrun1 ⊢
        by_cases hc : (!(soloBRun n p B limit pay t).invoked &&
            soloLimitActive limit (soloBRun n p B limit pay t).round) = true
        · simp only [hc, ↓reduceIte] at hrun1 ⊢
          refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
          dsimp only [st]; simp [hrun1]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
          cases hns : B.nextStep p (soloBRun n p B limit pay t).st with
          | idle =>
            simp only [hns] at hrun1 ⊢
            refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
            dsimp only [st]; simp [hns, hrun1]
          | internal _ | send _ _ _ | ksaPropose _ _ _ =>
            simp only [hns] at hrun1 ⊢
            refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
            dsimp only [st]; simp [hns, hrun1]
          | bcastDeliver sender m nxt =>
            simp only [hns, soloBDeliverStep] at hrun1 ⊢
            by_cases hm : ((soloBRun n p B limit pay t).invoked &&
                !(soloBRun n p B limit pay t).delivered && sender == p &&
                m == soloMsg n p pay (soloBRun n p B limit pay t).round) = true
            · simp only [hm, ↓reduceIte] at hrun1 ⊢
              by_cases hr : (soloBRun n p B limit pay t).returned = true
              · simp only [hr, ↓reduceIte] at hrun1 ⊢
                refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
                dsimp only [st]; simp [hns, hrun1]
              · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
                refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
                dsimp only [st]; simp [hns, hrun1]
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
              refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
              dsimp only [st]; simp [hns, hrun1]
          | bcastReturn m nxt =>
            simp only [hns, soloBReturnStep] at hrun1 ⊢
            by_cases hd : (soloBRun n p B limit pay t).delivered = true
            · simp only [hd, ↓reduceIte] at hrun1 ⊢
              refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
              dsimp only [st]; simp [hns, hrun1]
            · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
              refine ⟨fun q hne => by dsimp only [st]; simp [hne], ?_⟩
              dsimp only [st]; simp [hns, hrun1]
  have hfair : BImplFair B ρ st := by
    intro t q hnf hni
    have hq : q = p := (soloBTrace_nonFaulty_iff p B limit pay q).1 hnf
    rw [hq] at hni ⊢
    let t₁ := 3 * (t / 3 + 1) + 2
    have ht1_ge : t ≤ t₁ := by dsimp only [t₁]; omega
    have step_nonidle_act : ∀ u, u % 3 ≠ 0 → u % 3 ≠ 1 →
        ¬ ((soloBRun n p B limit pay u).invoked = false ∧
          soloLimitActive limit (soloBRun n p B limit pay u).round = true) →
        BImplNotIdle B p (st u p) →
        ∃ s, ρ u = some s ∧ s.proc = p ∧ BImplFairAct B p (st u p) s.act := by
      intro u hu0 hu1 hnc hniu
      have hcf : (!(soloBRun n p B limit pay u).invoked &&
          soloLimitActive limit (soloBRun n p B limit pay u).round) = false := by
        cases hi : (soloBRun n p B limit pay u).invoked with
        | false =>
          cases ha : soloLimitActive limit (soloBRun n p B limit pay u).round with
          | false => rfl
          | true => exact absurd ⟨hi, ha⟩ hnc
        | true => rfl
      dsimp only [ρ, soloBTrace, soloBStep, soloBProcStep]
      simp only [hu0, hu1, hcf, Bool.false_eq_true, ↓reduceIte]
      dsimp only [st, BImplNotIdle, BImplFairAct] at hniu ⊢
      simp only [↓reduceIte] at hniu ⊢
      cases hns : B.nextStep p (soloBRun n p B limit pay u).st with
      | idle => rw [hns] at hniu; simp at hniu
      | internal _ => exact ⟨_, rfl, rfl, by simp⟩
      | send _ _ _ | ksaPropose _ _ _ => exact ⟨_, rfl, rfl, by simp⟩
      | bcastDeliver sender m nxt =>
        dsimp only [soloBDeliverStep]
        by_cases hm : ((soloBRun n p B limit pay u).invoked &&
            !(soloBRun n p B limit pay u).delivered && sender == p &&
            m == soloMsg n p pay (soloBRun n p B limit pay u).round) = true
        · simp only [hm, ↓reduceIte]
          by_cases hr : (soloBRun n p B limit pay u).returned = true <;>
            simp only [hr, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl, trivial⟩
        · have hmf : ((soloBRun n p B limit pay u).invoked &&
              !(soloBRun n p B limit pay u).delivered && sender == p &&
              m == soloMsg n p pay (soloBRun n p B limit pay u).round) = false :=
            Bool.eq_false_iff.2 hm
          simp only [hmf, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl, trivial⟩
      | bcastReturn m nxt =>
        dsimp only [soloBReturnStep]
        by_cases hd : (soloBRun n p B limit pay u).delivered = true <;>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl, trivial⟩
    have ht1_0 : ¬ (t₁ % 3 = 0) := by dsimp only [t₁]; omega
    have ht1_1 : ¬ (t₁ % 3 = 1) := by dsimp only [t₁]; omega
    by_cases hinv1 : (soloBRun n p B limit pay t₁).invoked = false ∧
        soloLimitActive limit (soloBRun n p B limit pay t₁).round = true
    · let t₂ := t₁ + 3
      have ht2_ge : t ≤ t₂ := by omega
      have ht2_0 : ¬ (t₂ % 3 = 0) := by dsimp only [t₂, t₁]; omega
      have ht2_1 : ¬ (t₂ % 3 = 1) := by dsimp only [t₂, t₁]; omega
      have hi1 : (soloBRun n p B limit pay (t₁ + 1)).invoked = true := by
        change (soloBStep p B limit pay t₁ (soloBRun n p B limit pay t₁)).1.invoked = true
        dsimp only [soloBStep, soloBProcStep]
        simp only [ht1_0, ht1_1, hinv1.1, hinv1.2, Bool.not_false, Bool.and_self, ↓reduceIte]
      have h1 := soloBRun_keep_env (p := p) (B := B) (limit := limit) (pay := pay)
        (u := t₁ + 1) (Or.inl (by dsimp only [t₁]; omega))
      have h2 := soloBRun_keep_env (p := p) (B := B) (limit := limit) (pay := pay)
        (u := t₁ + 2) (Or.inr (by dsimp only [t₁]; omega))
      have hi2 : (soloBRun n p B limit pay t₂).invoked = true := by
        dsimp only [t₂]; rw [show t₁ + 3 = (t₁ + 2) + 1 by omega, h2.2, h1.2, hi1]
      obtain ⟨s, hs, hsp, hact⟩ :=
        step_nonidle_act t₂ ht2_0 ht2_1 (fun h => by rw [hi2] at h; cases h.1) (hni t₂ ht2_ge)
      exact ⟨t₂, ht2_ge, s, hs, hsp, hact⟩
    · obtain ⟨s, hs, hsp, hact⟩ := step_nonidle_act t₁ ht1_0 ht1_1 hinv1 (hni t₁ ht1_ge)
      exact ⟨t₁, ht1_ge, s, hs, hsp, hact⟩
  let β := extractBTrace ρ
  have hinv_b : ∀ t q m, β.steps t = some ⟨q, .invoke m⟩ → ρ t = some ⟨q, .bcastInvoke m⟩ := by
    intro t q m hs
    simp only [β, extractBTrace, ρ, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨q', a'⟩, hρ, hact⟩ := hs
    cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hact
    obtain ⟨rfl, rfl⟩ := hact; exact hρ
  have hret_b : ∀ t q m, β.steps t = some ⟨q, .ret m⟩ → ρ t = some ⟨q, .bcastReturn m⟩ := by
    intro t q m hs
    simp only [β, extractBTrace, ρ, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨q', a'⟩, hρ, hact⟩ := hs
    cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hact
    obtain ⟨rfl, rfl⟩ := hact; exact hρ
  have hbwf : BWellFormed β := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ q₁ q₂ m h₁ h₂
      obtain ⟨hqp₁, hni₁, _, hm₁, hi1⟩ := soloBTrace_inv_bcastInvoke (hinv_b t₁ q₁ m h₁)
      rw [hqp₁] at h₁
      obtain ⟨_, hni₂, _, hm₂, _⟩ := soloBTrace_inv_bcastInvoke (hinv_b t₂ q₂ m h₂)
      have hrEq : (soloBRun n p B limit pay t₁).round = (soloBRun n p B limit pay t₂).round :=
        encodeProcSeq_left_inj p (congrArg TaggedMsg.id (hm₁.symm.trans hm₂))
      rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
      · have hpres := (soloBRun_mono hlt).inv_pres
          ((soloBTrace_inv_bcastInvoke_round (hinv_b t₁ p m h₁)).trans hrEq) hi1
        rw [hni₂] at hpres; cases hpres
      · exact heq
      · have hi2 := (soloBTrace_inv_bcastInvoke (hinv_b t₂ q₂ m h₂)).2.2.2.2
        have hpres := (soloBRun_mono hgt).inv_pres
          ((soloBTrace_inv_bcastInvoke_round (hinv_b t₂ q₂ m h₂)).trans hrEq.symm) hi2
        rw [hni₁] at hpres; cases hpres
    · intro t₁ t₂ q m h₁ h₂
      obtain ⟨hqp, _, hnr₁, hm₁, _, hstep₁⟩ := soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b t₁ q m h₁)
      rw [hqp] at h₁ h₂
      obtain ⟨_, _, hnr₂, hm₂, _, hstep₂⟩ := soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b t₂ p m h₂)
      have hrEq : (soloBRun n p B limit pay t₁).round = (soloBRun n p B limit pay t₂).round :=
        encodeProcSeq_left_inj p (congrArg TaggedMsg.id (hm₁.symm.trans hm₂))
      rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
      · by_cases hd1 : (soloBRun n p B limit pay t₁).delivered = true
        · have hle : (soloBRun n p B limit pay (t₁ + 1)).round ≤ (soloBRun n p B limit pay t₂).round :=
            (soloBRun_mono (n := n) (p := p) (B := B) (limit := limit) (pay := pay) hlt).round_le
          have hr1 : (soloBRun n p B limit pay (t₁ + 1)).round =
              (soloBRun n p B limit pay t₁).round + 1 := by
            rw [hstep₁]; simp only [soloBReturnStep, hd1, ↓reduceIte]
          rw [hr1] at hle; omega
        · have hnd1 : (soloBRun n p B limit pay t₁).delivered = false := Bool.eq_false_iff.2 hd1
          have hrt1 : (soloBRun n p B limit pay (t₁ + 1)).returned = true := by
            rw [hstep₁]; simp only [soloBReturnStep, hnd1, Bool.false_eq_true, ↓reduceIte]
          have hr1 : (soloBRun n p B limit pay (t₁ + 1)).round =
              (soloBRun n p B limit pay t₁).round := by
            rw [hstep₁]; simp only [soloBReturnStep, hnd1, Bool.false_eq_true, ↓reduceIte]
          have hpres := (soloBRun_mono hlt).ret_pres (hr1.trans hrEq) hrt1
          rw [hnr₂] at hpres; cases hpres
      · exact heq
      · by_cases hd2 : (soloBRun n p B limit pay t₂).delivered = true
        · have hle : (soloBRun n p B limit pay (t₂ + 1)).round ≤ (soloBRun n p B limit pay t₁).round :=
            (soloBRun_mono (n := n) (p := p) (B := B) (limit := limit) (pay := pay) hgt).round_le
          have hr2 : (soloBRun n p B limit pay (t₂ + 1)).round =
              (soloBRun n p B limit pay t₂).round + 1 := by
            rw [hstep₂]; simp only [soloBReturnStep, hd2, ↓reduceIte]
          rw [hr2] at hle; omega
        · have hnd2 : (soloBRun n p B limit pay t₂).delivered = false := Bool.eq_false_iff.2 hd2
          have hrt2 : (soloBRun n p B limit pay (t₂ + 1)).returned = true := by
            rw [hstep₂]; simp only [soloBReturnStep, hnd2, Bool.false_eq_true, ↓reduceIte]
          have hr2 : (soloBRun n p B limit pay (t₂ + 1)).round =
              (soloBRun n p B limit pay t₂).round := by
            rw [hstep₂]; simp only [soloBReturnStep, hnd2, Bool.false_eq_true, ↓reduceIte]
          have hpres := (soloBRun_mono hgt).ret_pres (hr2.trans hrEq.symm) hrt2
          rw [hnr₁] at hpres; cases hpres
    · intro t q m hr
      obtain ⟨hqp, hi, _, hm, _, _⟩ := soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b t q m hr)
      obtain ⟨ti, hti, hinvStep⟩ := (hinv t).cur_invoked hi
      exact ⟨ti, hti, by rw [hqp, hm]; exact hinvStep⟩
    · intro t₁ t₂ q m₁ m₂ hlt h₁ h₂
      obtain ⟨hqp, _, _, hm₁, hi1⟩ := soloBTrace_inv_bcastInvoke (hinv_b t₁ q m₁ h₁)
      rw [hqp] at h₁ h₂
      obtain ⟨_, hni₂, _, _, _⟩ := soloBTrace_inv_bcastInvoke (hinv_b t₂ p m₂ h₂)
      have hrne : (soloBRun n p B limit pay t₁).round ≠ (soloBRun n p B limit pay t₂).round := by
        intro heq
        have hpres := (soloBRun_mono hlt).inv_pres
          ((soloBTrace_inv_bcastInvoke_round (hinv_b t₁ p m₁ h₁)).trans heq) hi1
        rw [hni₂] at hpres; cases hpres
      have hrle : (soloBRun n p B limit pay t₁).round ≤ (soloBRun n p B limit pay t₂).round :=
        (soloBRun_mono (n := n) (p := p) (B := B) (limit := limit) (pay := pay)
          (Nat.le_of_lt hlt)).round_le
      have hrlt : (soloBRun n p B limit pay t₁).round < (soloBRun n p B limit pay t₂).round := by
        omega
      obtain ⟨tr, htrLt, hret⟩ := (hinv t₂).past_returned _ hrlt
      have hgt : t₁ < tr := by
        by_cases hle : tr ≤ t₁
        · have hrtr := (soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b tr p _ hret)).2.2.2.1
          have hreq : (soloBRun n p B limit pay tr).round = (soloBRun n p B limit pay t₁).round :=
            encodeProcSeq_left_inj p (congrArg TaggedMsg.id hrtr.symm)
          have hlt' : tr < t₁ := by
            rcases Nat.lt_or_eq_of_le hle with h | rfl
            · exact h
            · rw [h₁] at hret; cases hret
          have hitr := (soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b tr p _ hret)).2.1
          have hpres := (soloBRun_mono (Nat.le_of_lt hlt')).inv_pres hreq hitr
          rw [(soloBTrace_inv_bcastInvoke (hinv_b t₁ p m₁ h₁)).2.1] at hpres; cases hpres
        · omega
      exact ⟨tr, hgt, htrLt, by rw [hqp, hm₁]; exact hret⟩
  exact ⟨⟨hsrVal, hsrNoDup, hsrTerm⟩, ⟨hksaVal, hksaAgree, hksaTerm, hksaOS⟩,
    ⟨st, hst0, hevol, hfair, hbwf⟩, hsend_uniq⟩

private theorem soloLockstep_active_of_ne {n : Nat} {p : Fin n} {df : Bool} {limit : Option Nat}
    {pay : Nat → Nat} {u : Nat} (hne : (soloLockstepTrace n p df limit pay).steps u ≠ none) :
    soloLimitActive limit (u / 3) = true := by
  dsimp only [soloLockstepTrace] at hne
  cases hx : soloLimitActive limit (u / 3)
  · exfalso; apply hne
    dsimp only [soloLimitActive] at hx
    cases hl : limit with
    | none => simp [hl] at hx
    | some K => simp only [hl] at hx ⊢; simp [hx]
  · rfl

private theorem soloLockstepTrace_step_eq {n : Nat} (p : Fin n) (df : Bool)
    (limit : Option Nat) (pay : Nat → Nat) (u : Nat)
    (ha : soloLimitActive limit (u / 3) = true) :
    (soloLockstepTrace n p df limit pay).steps u =
      match u % 3 with
      | 0 => some ⟨p, .invoke (soloMsg n p pay (u / 3))⟩
      | 1 => if df then some ⟨p, .deliver p (soloMsg n p pay (u / 3))⟩
             else some ⟨p, .ret (soloMsg n p pay (u / 3))⟩
      | _ => if df then some ⟨p, .ret (soloMsg n p pay (u / 3))⟩
             else some ⟨p, .deliver p (soloMsg n p pay (u / 3))⟩ := by
  dsimp only [soloLockstepTrace]
  cases hl : limit with
  | none => rfl
  | some K =>
    have hK : u / 3 < K := by simpa [soloLimitActive, hl] using ha
    simp only [hK, decide_true, ↓reduceIte]; rfl

/-- **Strict Solo-Lockstep Reduction (`AdmitsSoloLockstep`):** If `B : BImpl n` implements broadcast
abstraction `Spec` in `CAMP_n[k-SA]` (`k ≥ 1`) under strict trajectory evolution, then `Spec` admits
every sequential lockstep single-process execution `soloLockstepTrace n p deliverFirst limit pay`
along with its matching `RetimeSyncCompatible` synchronization arm. -/
theorem admitsSoloLockstep_of_implementsBroadcast {n k : Nat} (hk : 1 ≤ k)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcastStrict (k := k) Spec B) :
    AdmitsSoloLockstep Spec := by
  classical
  have hproc : ∀ (deliverFirst : Bool)
      (harm : if deliverFirst then
          ∀ β, Spec.Admissible β → LockstepSelfDelivered β → Spec.Admissible (retimeSyncTrace β)
        else ∀ β, Spec.Admissible β → ReturnBeforeDeliver β)
      (p : Fin n) (limit : Option Nat) (pay : Nat → Nat),
      Spec.Admissible (soloLockstepTrace n p deliverFirst limit pay) := by
    intro deliverFirst harm p limit pay
    let ρ := soloBTrace n p B limit pay
    let β := extractBTrace ρ
    have hsafe := himpl.1
    have hadmρ : AdmissibleBImplStrictRun (k := k) B ρ :=
      soloBTrace_admissibleRun hk p B hsafe limit pay
    have hadmβ : Spec.Admissible β := himpl.2 ρ hadmρ
    have hinv := soloBRun_inv hk p B hsafe limit pay
    have hbwf := Spec.well_formed β hadmβ
    have hbcval := Spec.bc_validity β hadmβ
    have hbcnodup := Spec.bc_no_duplication β hadmβ
    have hbcloc := Spec.bc_local_termination β hadmβ
    have hbcglob := Spec.bc_global_cs_termination β hadmβ
    have hinv_b : ∀ t q m, β.steps t = some ⟨q, .invoke m⟩ → ρ t = some ⟨q, .bcastInvoke m⟩ := by
      intro t q m hs
      simp only [β, extractBTrace, ρ, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨q', a'⟩, hρ, hact⟩ := hs
      cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hact
      obtain ⟨rfl, rfl⟩ := hact; exact hρ
    have hret_b : ∀ t q m, β.steps t = some ⟨q, .ret m⟩ → ρ t = some ⟨q, .bcastReturn m⟩ := by
      intro t q m hs
      simp only [β, extractBTrace, ρ, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨q', a'⟩, hρ, hact⟩ := hs
      cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hact
      obtain ⟨rfl, rfl⟩ := hact; exact hρ
    have hdel_b : ∀ t q f m, β.steps t = some ⟨q, .deliver f m⟩ →
        ρ t = some ⟨q, .bcastDeliver f m⟩ := by
      intro t q f m hs
      simp only [β, extractBTrace, ρ, Option.bind_eq_some_iff] at hs
      obtain ⟨⟨q', a'⟩, hρ, hact⟩ := hs
      cases a' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hact
      obtain ⟨rfl, rfl, rfl⟩ := hact; exact hρ
    have hdel_char : ∀ t q f m, β.steps t = some ⟨q, .deliver f m⟩ →
        q = p ∧ f = p ∧ (soloBRun n p B limit pay t).invoked = true ∧
        (soloBRun n p B limit pay t).delivered = false ∧
        m = soloMsg n p pay (soloBRun n p B limit pay t).round ∧
        soloLimitActive limit (soloBRun n p B limit pay t).round = true := by
      intro t q f m hs
      have hqp := soloBStep_proc_only (hdel_b t q f m hs)
      rw [hqp] at hs
      obtain ⟨ti, hti, hinv_ti⟩ := hbcval t p f m hs
      obtain ⟨hfp, _, ha_i, hm_i, hinv1⟩ := soloBTrace_inv_bcastInvoke (hinv_b ti f m hinv_ti)
      rw [hfp] at hinv_ti hs
      have hti_le : ti ≤ t := Nat.le_of_lt hti
      have heq_r : (soloBRun n p B limit pay ti).round = (soloBRun n p B limit pay t).round := by
        have hle_r : (soloBRun n p B limit pay ti).round ≤ (soloBRun n p B limit pay t).round :=
          (soloBRun_mono hti_le).round_le
        by_cases hlt : (soloBRun n p B limit pay ti).round < (soloBRun n p B limit pay t).round
        · obtain ⟨td', _, hdel'⟩ := (hinv t).past_delivered _ hlt
          have heqt := hbcnodup td' t p p p (soloMsg n p pay (soloBRun n p B limit pay ti).round)
            hdel' (hm_i ▸ hs)
          omega
        · omega
      have hinv_t : (soloBRun n p B limit pay t).invoked = true :=
        (soloBRun_mono hti).inv_pres
          ((soloBTrace_inv_bcastInvoke_round (hinv_b ti p m hinv_ti)).trans heq_r) hinv1
      have hndel_t : (soloBRun n p B limit pay t).delivered = false := by
        cases hdt : (soloBRun n p B limit pay t).delivered
        · rfl
        · obtain ⟨td', _, hdel'⟩ := (hinv t).cur_delivered hdt
          have heqt := hbcnodup td' t p p p (soloMsg n p pay (soloBRun n p B limit pay t).round)
            hdel' (heq_r ▸ hm_i ▸ hs)
          omega
      exact ⟨hqp, hfp, hinv_t, hndel_t, heq_r ▸ hm_i, heq_r ▸ ha_i⟩
    have hround_reaches : ∀ s, soloLimitActive limit s = true →
        ∃ t, (soloBRun n p B limit pay t).round = s ∧
             (soloBRun n p B limit pay t).invoked = false ∧
             β.steps t = some ⟨p, .invoke (soloMsg n p pay s)⟩ := by
      intro s
      have hstart : ∀ r, (∀ u < r, soloLimitActive limit u = true) →
          ∃ t₀, (soloBRun n p B limit pay t₀).round = r ∧
                (soloBRun n p B limit pay t₀).invoked = false := by
        intro r hrall
        induction r with
        | zero => exact ⟨0, rfl, rfl⟩
        | succ r ihr =>
          obtain ⟨t₀, hr₀, hi₀⟩ := ihr (fun u hu => hrall u (Nat.lt_succ_of_lt hu))
          have hactr : soloLimitActive limit r = true := hrall r (Nat.lt_succ_self r)
          let ti := if t₀ % 3 = 2 then t₀ else if t₀ % 3 = 0 then t₀ + 2 else t₀ + 1
          have hri : (soloBRun n p B limit pay ti).round = r ∧
              (soloBRun n p B limit pay ti).invoked = false := by
            dsimp only [ti]
            by_cases hm2 : t₀ % 3 = 2
            · simp only [hm2, ↓reduceIte]; exact ⟨hr₀, hi₀⟩
            · by_cases hm0 : t₀ % 3 = 0
              · have hne02 : (0 : Nat) ≠ 2 := by decide
                simp only [hm0, hne02, ↓reduceIte]
                have h1 := soloBRun_keep_env (p := p) (B := B) (limit := limit) (pay := pay)
                  (u := t₀) (Or.inl hm0)
                have h2 := soloBRun_keep_env (p := p) (B := B) (limit := limit) (pay := pay)
                  (u := t₀ + 1) (Or.inr (by omega))
                exact ⟨by rw [h2.1, h1.1, hr₀], h2.2.trans (h1.2.trans hi₀)⟩
              · have hm1 : t₀ % 3 = 1 := by omega
                simp only [hm2, hm0, ↓reduceIte]
                have h1 := soloBRun_keep_env (p := p) (B := B) (limit := limit) (pay := pay)
                  (u := t₀) (Or.inr hm1)
                exact ⟨h1.1.trans hr₀, h1.2.trans hi₀⟩
          have hti_mod : ti % 3 ≠ 0 ∧ ti % 3 ≠ 1 := by
            dsimp only [ti]
            by_cases hm2 : t₀ % 3 = 2
            · simp [hm2]
            · by_cases hm0 : t₀ % 3 = 0 <;> simp [hm2, hm0] <;> omega
          have hinv_step : β.steps ti = some ⟨p, .invoke (soloMsg n p pay r)⟩ := by
            dsimp only [β, extractBTrace, ρ, soloBTrace, soloBStep, soloBProcStep]
            simp only [hti_mod.1, hti_mod.2, ↓reduceIte, hri.1, hri.2, hactr]
            rfl
          have hcor_p : β.correct p := (soloBTrace_nonFaulty_iff p B limit pay p).2 rfl
          obtain ⟨tr, _, hret_tr⟩ := hbcloc ti p (soloMsg n p pay r) hcor_p hinv_step
          obtain ⟨td, _, hdel_td⟩ := hbcglob ti p p (soloMsg n p pay r) hcor_p hcor_p hinv_step
          obtain ⟨_, hinv_tr, _, hm_tr, _, hstep_tr⟩ :=
            soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b tr p _ hret_tr)
          obtain ⟨_, _, hinv_td, hnd_td, hm_td, _⟩ := hdel_char td p _ _ hdel_td
          have hstep_td := (soloBTrace_inv_bcastDeliver (hdel_b td p p _ hdel_td)).2
          have hrt_tr : (soloBRun n p B limit pay tr).round = r :=
            encodeProcSeq_left_inj p (congrArg TaggedMsg.id hm_tr.symm)
          have hrt_td : (soloBRun n p B limit pay td).round = r :=
            encodeProcSeq_left_inj p (congrArg TaggedMsg.id hm_td.symm)
          have hne_tr_td : tr ≠ td := fun heq => by rw [heq, hdel_td] at hret_tr; cases hret_tr
          rcases Nat.lt_or_gt_of_ne hne_tr_td with hlt | hgt
          · have hnotd : (soloBRun n p B limit pay tr).delivered = false := by
              cases hdt : (soloBRun n p B limit pay tr).delivered
              · rfl
              · obtain ⟨td', _, hdel'⟩ := (hinv tr).cur_delivered hdt
                have := hbcnodup td' td p p p (soloMsg n p pay r) (hrt_tr ▸ hdel') hdel_td
                omega
            have hret_tr_true : (soloBRun n p B limit pay (tr + 1)).returned = true := by
              rw [hstep_tr]; simp [soloBReturnStep, hnotd]
            have hround_tr1 : (soloBRun n p B limit pay (tr + 1)).round = r := by
              have hle1 : (soloBRun n p B limit pay tr).round ≤
                  (soloBRun n p B limit pay (tr + 1)).round :=
                (soloBRun_mono (Nat.le_succ tr)).round_le
              have hle2 : (soloBRun n p B limit pay (tr + 1)).round ≤
                  (soloBRun n p B limit pay td).round :=
                (soloBRun_mono hlt).round_le
              omega
            have hr_td : (soloBRun n p B limit pay td).returned = true :=
              (soloBRun_mono hlt).ret_pres (hround_tr1.trans hrt_td.symm) hret_tr_true
            have hmc : ((soloBRun n p B limit pay td).invoked &&
                !(soloBRun n p B limit pay td).delivered && p == p &&
                soloMsg n p pay r == soloMsg n p pay (soloBRun n p B limit pay td).round) = true := by
              simp [hinv_td, hnd_td, hrt_td]
            refine ⟨td + 1, ?_, ?_⟩
            · rw [hstep_td]
              simp only [soloBDeliverStep]
              rw [hmc]
              simp only [↓reduceIte, hr_td, hrt_td]
            · rw [hstep_td]
              simp only [soloBDeliverStep]
              rw [hmc]
              simp only [↓reduceIte, hr_td]
          · have hnotr : (soloBRun n p B limit pay td).returned = false := by
              cases hrt : (soloBRun n p B limit pay td).returned
              · rfl
              · obtain ⟨tr', _, hret'⟩ := (hinv td).cur_returned hrt
                have := hbwf.2.1 tr' tr p (soloMsg n p pay r) (hrt_td ▸ hret') hret_tr
                omega
            have hmc : ((soloBRun n p B limit pay td).invoked &&
                !(soloBRun n p B limit pay td).delivered && p == p &&
                soloMsg n p pay r == soloMsg n p pay (soloBRun n p B limit pay td).round) = true := by
              simp [hinv_td, hnd_td, hrt_td]
            have hdel_td_true : (soloBRun n p B limit pay (td + 1)).delivered = true := by
              rw [hstep_td]
              simp only [soloBDeliverStep]
              rw [hmc]
              simp only [↓reduceIte, hnotr, Bool.false_eq_true]
            have hround_td1 : (soloBRun n p B limit pay (td + 1)).round = r := by
              have hle1 : (soloBRun n p B limit pay td).round ≤
                  (soloBRun n p B limit pay (td + 1)).round :=
                (soloBRun_mono (Nat.le_succ td)).round_le
              have hle2 : (soloBRun n p B limit pay (td + 1)).round ≤
                  (soloBRun n p B limit pay tr).round :=
                (soloBRun_mono hgt).round_le
              omega
            have hd_tr : (soloBRun n p B limit pay tr).delivered = true :=
              (soloBRun_mono hgt).del_pres (hround_td1.trans hrt_tr.symm) hdel_td_true
            refine ⟨tr + 1, ?_, ?_⟩
            · rw [hstep_tr]; simp [soloBReturnStep, hd_tr, hrt_tr]
            · rw [hstep_tr]; simp [soloBReturnStep, hd_tr]
      intro hs
      have hpre : ∀ u < s, soloLimitActive limit u = true := by
        intro u hu
        cases limit with
        | none => rfl
        | some K => simp only [soloLimitActive, decide_eq_true_eq] at hs ⊢; omega
      obtain ⟨t₀, hr₀, hi₀⟩ := hstart s hpre
      let ti := if t₀ % 3 = 2 then t₀ else if t₀ % 3 = 0 then t₀ + 2 else t₀ + 1
      have hri : (soloBRun n p B limit pay ti).round = s ∧
          (soloBRun n p B limit pay ti).invoked = false := by
        dsimp only [ti]
        by_cases hm2 : t₀ % 3 = 2
        · simp only [hm2, ↓reduceIte]; exact ⟨hr₀, hi₀⟩
        · by_cases hm0 : t₀ % 3 = 0
          · have hne02 : (0 : Nat) ≠ 2 := by decide
            simp only [hm0, hne02, ↓reduceIte]
            have h1 := soloBRun_keep_env (p := p) (B := B) (limit := limit) (pay := pay)
              (u := t₀) (Or.inl hm0)
            have h2 := soloBRun_keep_env (p := p) (B := B) (limit := limit) (pay := pay)
              (u := t₀ + 1) (Or.inr (by omega))
            exact ⟨by rw [h2.1, h1.1, hr₀], h2.2.trans (h1.2.trans hi₀)⟩
          · have hm1 : t₀ % 3 = 1 := by omega
            simp only [hm2, hm0, ↓reduceIte]
            have h1 := soloBRun_keep_env (p := p) (B := B) (limit := limit) (pay := pay)
              (u := t₀) (Or.inr hm1)
            exact ⟨h1.1.trans hr₀, h1.2.trans hi₀⟩
      have hti_mod : ti % 3 ≠ 0 ∧ ti % 3 ≠ 1 := by
        dsimp only [ti]
        by_cases hm2 : t₀ % 3 = 2
        · simp [hm2]
        · by_cases hm0 : t₀ % 3 = 0 <;> simp [hm2, hm0] <;> omega
      refine ⟨ti, hri.1, hri.2, ?_⟩
      dsimp only [β, extractBTrace, ρ, soloBTrace, soloBStep, soloBProcStep]
      simp only [hti_mod.1, hti_mod.2, ↓reduceIte, hri.1, hri.2, hs]
      rfl
    have hround_ex : ∀ s, soloLimitActive limit s = true →
        (∃ ti, β.steps ti = some ⟨p, .invoke (soloMsg n p pay s)⟩ ∧
               (soloBRun n p B limit pay ti).round = s) ∧
        (∃ td, β.steps td = some ⟨p, .deliver p (soloMsg n p pay s)⟩ ∧
               (soloBRun n p B limit pay td).round = s) ∧
        (∃ tr, β.steps tr = some ⟨p, .ret (soloMsg n p pay s)⟩ ∧
               (soloBRun n p B limit pay tr).round = s) := by
      intro s hs
      obtain ⟨ti, hr_ti, _, hinv_ti⟩ := hround_reaches s hs
      have hcor_p : β.correct p := (soloBTrace_nonFaulty_iff p B limit pay p).2 rfl
      obtain ⟨td, _, hdel_td⟩ := hbcglob ti p p (soloMsg n p pay s) hcor_p hcor_p hinv_ti
      obtain ⟨tr, _, hret_tr⟩ := hbcloc ti p (soloMsg n p pay s) hcor_p hinv_ti
      obtain ⟨_, _, _, _, hm_td, _⟩ := hdel_char td p _ _ hdel_td
      obtain ⟨_, _, _, hm_tr, _, _⟩ := soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b tr p _ hret_tr)
      have hr_td : (soloBRun n p B limit pay td).round = s :=
        encodeProcSeq_left_inj p (congrArg TaggedMsg.id hm_td.symm)
      have hr_tr : (soloBRun n p B limit pay tr).round = s :=
        encodeProcSeq_left_inj p (congrArg TaggedMsg.id hm_tr.symm)
      exact ⟨⟨ti, hinv_ti, hr_ti⟩, ⟨td, hdel_td, hr_td⟩, ⟨tr, hret_tr, hr_tr⟩⟩
    let invTick : Nat → Nat := fun s =>
      if h : soloLimitActive limit s = true then (hround_ex s h).1.choose else 0
    let delTick : Nat → Nat := fun s =>
      if h : soloLimitActive limit s = true then (hround_ex s h).2.1.choose else 0
    let retTick : Nat → Nat := fun s =>
      if h : soloLimitActive limit s = true then (hround_ex s h).2.2.choose else 0
    have hinvTick_spec : ∀ {s} (h : soloLimitActive limit s = true),
        β.steps (invTick s) = some ⟨p, .invoke (soloMsg n p pay s)⟩ ∧
        (soloBRun n p B limit pay (invTick s)).round = s := fun {s} h => by
      dsimp only [invTick]; simp only [h, ↓reduceDIte]; exact (hround_ex s h).1.choose_spec
    have hdelTick_spec : ∀ {s} (h : soloLimitActive limit s = true),
        β.steps (delTick s) = some ⟨p, .deliver p (soloMsg n p pay s)⟩ ∧
        (soloBRun n p B limit pay (delTick s)).round = s := fun {s} h => by
      dsimp only [delTick]; simp only [h, ↓reduceDIte]; exact (hround_ex s h).2.1.choose_spec
    have hretTick_spec : ∀ {s} (h : soloLimitActive limit s = true),
        β.steps (retTick s) = some ⟨p, .ret (soloMsg n p pay s)⟩ ∧
        (soloBRun n p B limit pay (retTick s)).round = s := fun {s} h => by
      dsimp only [retTick]; simp only [h, ↓reduceDIte]; exact (hround_ex s h).2.2.choose_spec
    have hinv_lt_del : ∀ {s} (h : soloLimitActive limit s = true), invTick s < delTick s := by
      intro s h
      obtain ⟨t', _, hinv'⟩ := hbcval (delTick s) p p (soloMsg n p pay s) (hdelTick_spec h).1
      have heqt := hbwf.1 t' (invTick s) p p (soloMsg n p pay s) hinv' (hinvTick_spec h).1
      omega
    have hinv_lt_ret : ∀ {s} (h : soloLimitActive limit s = true), invTick s < retTick s := by
      intro s h
      obtain ⟨t', _, hinv'⟩ := hbwf.2.2.1 (retTick s) p (soloMsg n p pay s) (hretTick_spec h).1
      have heqt := hbwf.1 t' (invTick s) p p (soloMsg n p pay s) hinv' (hinvTick_spec h).1
      omega
    have hdel_ne_ret : ∀ {s} (h : soloLimitActive limit s = true), delTick s ≠ retTick s := by
      intro s h heq
      have hd := (hdelTick_spec h).1
      have hr := (hretTick_spec h).1
      rw [heq, hr] at hd; cases hd
    have hdel_lt_next : ∀ {s₁ s₂}, soloLimitActive limit s₁ = true →
        soloLimitActive limit s₂ = true → s₁ < s₂ → delTick s₁ < invTick s₂ := by
      intro s₁ s₂ h₁ h₂ hlt
      by_cases hle : invTick s₂ ≤ delTick s₁
      · have hm : (soloBRun n p B limit pay (invTick s₂)).round ≤
            (soloBRun n p B limit pay (delTick s₁)).round :=
          (soloBRun_mono (n := n) (p := p) (B := B) (limit := limit) (pay := pay) hle).round_le
        rw [(hinvTick_spec h₂).2, (hdelTick_spec h₁).2] at hm; omega
      · omega
    have hret_lt_next : ∀ {s₁ s₂}, soloLimitActive limit s₁ = true →
        soloLimitActive limit s₂ = true → s₁ < s₂ → retTick s₁ < invTick s₂ := by
      intro s₁ s₂ h₁ h₂ hlt
      by_cases hle : invTick s₂ ≤ retTick s₁
      · have hm : (soloBRun n p B limit pay (invTick s₂)).round ≤
            (soloBRun n p B limit pay (retTick s₁)).round :=
          (soloBRun_mono (n := n) (p := p) (B := B) (limit := limit) (pay := pay) hle).round_le
        rw [(hinvTick_spec h₂).2, (hretTick_spec h₁).2] at hm; omega
      · omega
    have hcorr_eq : β.correct = (soloLockstepTrace n p deliverFirst limit pay).correct := by
      funext q; exact propext (soloBTrace_nonFaulty_iff p B limit pay q)
    cases deliverFirst
    · simp only [Bool.false_eq_true, ↓reduceIte] at harm
      have hrbd : ReturnBeforeDeliver β := harm β hadmβ
      have hret_lt_del : ∀ {s} (h : soloLimitActive limit s = true), retTick s < delTick s :=
        fun {s} h => hrbd (retTick s) (delTick s) p (soloMsg n p pay s)
          (hretTick_spec h).1 (hdelTick_spec h).1
      let fwd : Nat → Nat := fun u =>
        let s := u / 3
        match u % 3 with
        | 0 => invTick s
        | 1 => retTick s
        | _ => delTick s
      have heq : StutterEquiv (soloLockstepTrace n p false limit pay) β := by
        apply stutterEquivOfFwd (soloLockstepTrace n p false limit pay) β hcorr_eq.symm fwd
        · intro u₁ u₂ hu₁ hu₂ hlt
          have ha₁ := soloLockstep_active_of_ne hu₁
          have ha₂ := soloLockstep_active_of_ne hu₂
          dsimp only [fwd]
          by_cases hq : u₁ / 3 = u₂ / 3
          · rw [hq]
            have h1 := hinv_lt_ret ha₂
            have h2 := hret_lt_del ha₂
            have h3 := hinv_lt_del ha₂
            rcases Nat.lt_trichotomy (u₁ % 3) 1 with _ | h11 | _
            · have hm0 : u₁ % 3 = 0 := by omega
              rw [hm0]
              rcases Nat.lt_trichotomy (u₂ % 3) 2 with _ | h22 | _
              · have hm1 : u₂ % 3 = 1 := by omega
                rw [hm1]; exact h1
              · rw [h22]; exact h3
              · omega
            · have hm2 : u₂ % 3 = 2 := by omega
              rw [h11, hm2]; exact h2
            · omega
          · have hslt : u₁ / 3 < u₂ / 3 := by omega
            have hdel_next := hdel_lt_next ha₁ ha₂ hslt
            have hi1 := hinv_lt_ret ha₁
            have hr1 := hret_lt_del ha₁
            have hi2 := hinv_lt_ret ha₂
            have hr2 := hret_lt_del ha₂
            have hm1 : fwd u₁ ≤ delTick (u₁ / 3) := by
              dsimp only [fwd]
              rcases (by omega : u₁ % 3 = 0 ∨ u₁ % 3 = 1 ∨ u₁ % 3 = 2) with hm | hm | hm <;>
                simp only [hm]
              · exact Nat.le_of_lt (Nat.lt_trans hi1 hr1)
              · exact Nat.le_of_lt hr1
              · exact Nat.le_refl _
            have hm2 : invTick (u₂ / 3) ≤ fwd u₂ := by
              dsimp only [fwd]
              rcases (by omega : u₂ % 3 = 0 ∨ u₂ % 3 = 1 ∨ u₂ % 3 = 2) with hm | hm | hm <;>
                simp only [hm]
              · exact Nat.le_refl _
              · exact Nat.le_of_lt hi2
              · exact Nat.le_of_lt (Nat.lt_trans hi2 hr2)
            exact Nat.lt_of_le_of_lt hm1 (Nat.lt_of_lt_of_le hdel_next hm2)
        · intro u s hu
          have ha := soloLockstep_active_of_ne (fun h => by rw [hu] at h; cases h)
          rw [soloLockstepTrace_step_eq p false limit pay u ha] at hu
          dsimp only [fwd]
          have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
          rcases hmod with hm | hm | hm
          · simp only [hm, Option.some.injEq] at hu ⊢
            rw [← hu]; exact (hinvTick_spec ha).1
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu ⊢
            rw [← hu]; exact (hretTick_spec ha).1
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu ⊢
            rw [← hu]; exact (hdelTick_spec ha).1
        · intro t stp hβ
          rcases stp with ⟨q, act⟩
          cases act with
          | invoke m =>
            obtain ⟨hqp, _, ha, hm, _⟩ := soloBTrace_inv_bcastInvoke (hinv_b t q m hβ)
            rw [hqp] at hβ
            let s := (soloBRun n p B limit pay t).round
            have heqt := hbwf.1 t (invTick s) p p (soloMsg n p pay s)
              (hm ▸ hβ) (hinvTick_spec ha).1
            have h3 : (3 * s) / 3 = s := by omega
            have h3m : (3 * s) % 3 = 0 := by omega
            refine ⟨3 * s, ?_, by dsimp only [fwd]; simp [h3, h3m, heqt]⟩
            rw [soloLockstepTrace_step_eq p false limit pay (3 * s) (h3.symm ▸ ha)]
            simp only [h3, h3m]; rw [hqp, hm]
          | ret m =>
            obtain ⟨hqp, _, _, hm, ha, _⟩ := soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b t q m hβ)
            rw [hqp] at hβ
            let s := (soloBRun n p B limit pay t).round
            have heqt := hbwf.2.1 t (retTick s) p (soloMsg n p pay s)
              (hm ▸ hβ) (hretTick_spec ha).1
            have h3 : (3 * s + 1) / 3 = s := by omega
            have h3m : (3 * s + 1) % 3 = 1 := by omega
            refine ⟨3 * s + 1, ?_, by dsimp only [fwd]; simp [h3, h3m, heqt]⟩
            rw [soloLockstepTrace_step_eq p false limit pay (3 * s + 1) (h3.symm ▸ ha)]
            simp only [h3, h3m, Bool.false_eq_true, ↓reduceIte]; rw [hqp, hm]
          | deliver f m =>
            obtain ⟨hqp, hfp, _, _, hm, ha⟩ := hdel_char t q f m hβ
            rw [hqp, hfp] at hβ
            let s := (soloBRun n p B limit pay t).round
            have heqt := hbcnodup t (delTick s) p p p (soloMsg n p pay s)
              (hm ▸ hβ) (hdelTick_spec ha).1
            have h3 : (3 * s + 2) / 3 = s := by omega
            have h3m : (3 * s + 2) % 3 = 2 := by omega
            refine ⟨3 * s + 2, ?_, by dsimp only [fwd]; simp [h3, h3m, heqt]⟩
            rw [soloLockstepTrace_step_eq p false limit pay (3 * s + 2) (h3.symm ▸ ha)]
            simp only [h3, h3m, Bool.false_eq_true, ↓reduceIte]; rw [hqp, hfp, hm]
      exact Spec.stutter_inv _ _ (stutterEquiv_symm heq) hadmβ
    · simp only [↓reduceIte] at harm
      have hlock : LockstepSelfDelivered β := by
        intro t₁ t₂ q m₁ m₂ hlt h₁ h₂
        obtain ⟨hqp, _, _, hm₁, _⟩ := soloBTrace_inv_bcastInvoke (hinv_b t₁ q m₁ h₁)
        rw [hqp] at h₁ h₂
        obtain ⟨_, _, _, hm₂, _⟩ := soloBTrace_inv_bcastInvoke (hinv_b t₂ p m₂ h₂)
        let s₁ := (soloBRun n p B limit pay t₁).round
        let s₂ := (soloBRun n p B limit pay t₂).round
        have hsle : s₁ ≤ s₂ :=
          (soloBRun_mono (n := n) (p := p) (B := B) (limit := limit) (pay := pay)
            (Nat.le_of_lt hlt)).round_le
        have hsne : s₁ ≠ s₂ := fun heq => by
          dsimp only [s₁, s₂] at heq
          have hmeq : m₁ = m₂ := by rw [hm₁, hm₂, heq]
          have hteq := hbwf.1 t₁ t₂ p p m₁ h₁ (hmeq ▸ h₂)
          omega
        have hslt : s₁ < s₂ := by omega
        obtain ⟨td, htdLt, hdel⟩ := (hinv t₂).past_delivered s₁ hslt
        have hti_lt_td : t₁ < td := by
          obtain ⟨t', _, hi'⟩ := hbcval td p p (soloMsg n p pay s₁) hdel
          have heq := hbwf.1 t' t₁ p p (soloMsg n p pay s₁) hi' (hm₁ ▸ h₁)
          omega
        exact ⟨td, hti_lt_td, htdLt, by rw [hqp, hm₁]; exact hdel⟩
      have hadmR : Spec.Admissible (retimeSyncTrace β) := harm β hadmβ hlock
      let retTime : Nat → Nat := fun s =>
        if delTick s < retTick s then 2 * retTick s else 2 * delTick s + 1
      let fwd : Nat → Nat := fun u =>
        let s := u / 3
        match u % 3 with
        | 0 => 2 * invTick s
        | 1 => 2 * delTick s
        | _ => retTime s
      have hcorr_eqR : (retimeSyncTrace β).correct =
          (soloLockstepTrace n p true limit pay).correct := by
        simpa [retimeSyncTrace] using hcorr_eq
      have heq : StutterEquiv (soloLockstepTrace n p true limit pay) (retimeSyncTrace β) := by
        apply stutterEquivOfFwd (soloLockstepTrace n p true limit pay) (retimeSyncTrace β)
          hcorr_eqR.symm fwd
        · intro u₁ u₂ hu₁ hu₂ hlt
          have ha₁ := soloLockstep_active_of_ne hu₁
          have ha₂ := soloLockstep_active_of_ne hu₂
          dsimp only [fwd]
          by_cases hq : u₁ / 3 = u₂ / 3
          · rw [hq]
            have h1 := hinv_lt_del ha₂
            have h2 : 2 * delTick (u₂ / 3) < retTime (u₂ / 3) := by
              dsimp only [retTime]
              by_cases hdr : delTick (u₂ / 3) < retTick (u₂ / 3)
              · simp only [hdr, ↓reduceIte]; omega
              · simp only [hdr, ↓reduceIte]; omega
            rcases Nat.lt_trichotomy (u₁ % 3) 1 with _ | h11 | _
            · have hm0 : u₁ % 3 = 0 := by omega
              rcases Nat.lt_trichotomy (u₂ % 3) 2 with _ | h22 | _
              · have hm1 : u₂ % 3 = 1 := by omega
                simp only [hm0, hm1]; omega
              · simp only [hm0, h22]; exact Nat.lt_trans (by omega) h2
              · omega
            · have hm2 : u₂ % 3 = 2 := by omega
              simp only [h11, hm2]; exact h2
            · omega
          · have hslt : u₁ / 3 < u₂ / 3 := by omega
            have hd_n := hdel_lt_next ha₁ ha₂ hslt
            have hr_n := hret_lt_next ha₁ ha₂ hslt
            have hret_bound : retTime (u₁ / 3) < 2 * invTick (u₂ / 3) := by
              dsimp only [retTime]
              by_cases hdr : delTick (u₁ / 3) < retTick (u₁ / 3)
              · simp only [hdr, ↓reduceIte]; omega
              · simp only [hdr, ↓reduceIte]; omega
            have hle1 : fwd u₁ ≤ retTime (u₁ / 3) := by
              dsimp only [fwd]
              have h1 := hinv_lt_del ha₁
              have h2 : 2 * delTick (u₁ / 3) < retTime (u₁ / 3) := by
                dsimp only [retTime]
                by_cases hdr : delTick (u₁ / 3) < retTick (u₁ / 3)
                · simp only [hdr, ↓reduceIte]; omega
                · simp only [hdr, ↓reduceIte]; omega
              rcases (by omega : u₁ % 3 = 0 ∨ u₁ % 3 = 1 ∨ u₁ % 3 = 2) with hm | hm | hm <;>
                simp only [hm]
              · exact Nat.le_of_lt (Nat.lt_trans (by omega) h2)
              · exact Nat.le_of_lt h2
              · exact Nat.le_refl _
            have hle2 : 2 * invTick (u₂ / 3) ≤ fwd u₂ := by
              dsimp only [fwd]
              have h1 := hinv_lt_del ha₂
              have h2 : 2 * delTick (u₂ / 3) < retTime (u₂ / 3) := by
                dsimp only [retTime]
                by_cases hdr : delTick (u₂ / 3) < retTick (u₂ / 3)
                · simp only [hdr, ↓reduceIte]; omega
                · simp only [hdr, ↓reduceIte]; omega
              rcases (by omega : u₂ % 3 = 0 ∨ u₂ % 3 = 1 ∨ u₂ % 3 = 2) with hm | hm | hm <;>
                simp only [hm]
              · exact Nat.le_refl _
              · exact (by omega : 2 * invTick (u₂ / 3) ≤ 2 * delTick (u₂ / 3))
              · exact Nat.le_of_lt (Nat.lt_trans (by omega) h2)
            exact Nat.lt_of_le_of_lt hle1 (Nat.lt_of_lt_of_le hret_bound hle2)
        · intro u s hu
          have ha := soloLockstep_active_of_ne (fun h => by rw [hu] at h; cases h)
          rw [soloLockstepTrace_step_eq p true limit pay u ha] at hu
          dsimp only [fwd]
          have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
          rcases hmod with hm | hm | hm
          · simp only [hm, Option.some.injEq] at hu ⊢
            rw [← hu]
            exact retimeSyncTrace_invoke_iff.2 ⟨by omega, by simpa using (hinvTick_spec ha).1⟩
          · simp only [hm, ↓reduceIte, Option.some.injEq] at hu ⊢
            rw [← hu]
            exact retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using (hdelTick_spec ha).1⟩
          · simp only [hm, ↓reduceIte, Option.some.injEq] at hu ⊢
            rw [← hu]
            dsimp only [retTime, retimeSyncTrace]
            by_cases hdr : delTick (u / 3) < retTick (u / 3)
            · simp only [hdr, ↓reduceIte, Nat.mul_mod_right,
                Nat.mul_div_right _ (by decide : 0 < 2), (hretTick_spec ha).1]
              have hnodel : ¬ ∃ td, retTick (u / 3) < td ∧
                  β.steps td = some ⟨p, .deliver p (soloMsg n p pay (u / 3))⟩ := by
                rintro ⟨td, htd, hdel⟩
                have heq := hbcnodup td (delTick (u / 3)) p p p _ hdel (hdelTick_spec ha).1
                omega
              simp [hnodel]
            · simp only [hdr, ↓reduceIte]
              have hev : ¬ ((2 * delTick (u / 3) + 1) % 2 = 0) := by omega
              have hdiv : (2 * delTick (u / 3) + 1) / 2 = delTick (u / 3) := by omega
              have hlt_rd : retTick (u / 3) < delTick (u / 3) := by
                have := hdel_ne_ret ha; omega
              have hcond : p = p ∧ ∃ tr, tr < delTick (u / 3) ∧
                  β.steps tr = some ⟨p, .ret (soloMsg n p pay (u / 3))⟩ :=
                ⟨rfl, retTick (u / 3), hlt_rd, (hretTick_spec ha).1⟩
              simp only [hev, ↓reduceIte, hdiv, (hdelTick_spec ha).1, hcond, and_self]
        · intro u stp hβ
          rcases stp with ⟨q, act⟩
          cases act with
          | invoke m =>
            obtain ⟨_, hu⟩ := retimeSyncTrace_invoke_iff.1 hβ
            obtain ⟨hqp, _, ha, hm, _⟩ := soloBTrace_inv_bcastInvoke (hinv_b (u / 2) q m hu)
            rw [hqp] at hu
            let s := (soloBRun n p B limit pay (u / 2)).round
            have heqt := hbwf.1 (u / 2) (invTick s) p p (soloMsg n p pay s)
              (hm ▸ hu) (hinvTick_spec ha).1
            have h3 : (3 * s) / 3 = s := by omega
            have h3m : (3 * s) % 3 = 0 := by omega
            refine ⟨3 * s, ?_, by dsimp only [fwd]; simp [h3, h3m]; omega⟩
            rw [soloLockstepTrace_step_eq p true limit pay (3 * s) (h3.symm ▸ ha)]
            simp only [h3, h3m]; rw [hqp, hm]
          | deliver f m =>
            obtain ⟨_, hu⟩ := retimeSyncTrace_deliver_iff.1 hβ
            obtain ⟨hqp, hfp, _, _, hm, ha⟩ := hdel_char (u / 2) q f m hu
            rw [hqp, hfp] at hu
            let s := (soloBRun n p B limit pay (u / 2)).round
            have heqt := hbcnodup (u / 2) (delTick s) p p p (soloMsg n p pay s)
              (hm ▸ hu) (hdelTick_spec ha).1
            have h3 : (3 * s + 1) / 3 = s := by omega
            have h3m : (3 * s + 1) % 3 = 1 := by omega
            refine ⟨3 * s + 1, ?_, by dsimp only [fwd]; simp [h3, h3m]; omega⟩
            rw [soloLockstepTrace_step_eq p true limit pay (3 * s + 1) (h3.symm ▸ ha)]
            simp only [h3, h3m, ↓reduceIte]; rw [hqp, hfp, hm]
          | ret m =>
            rcases retimeSyncTrace_ret_cases hβ with ⟨_, hu, hnodel⟩ | ⟨_, hu, tr, _, hret⟩
            · obtain ⟨hqp, _, _, hm, ha, _⟩ :=
                soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b (u / 2) q m hu)
              rw [hqp] at hu
              let s := (soloBRun n p B limit pay (u / 2)).round
              have heqt : u / 2 = retTick s := hbwf.2.1 (u / 2) (retTick s) p (soloMsg n p pay s)
                (hm ▸ hu) (hretTick_spec ha).1
              have hdl : delTick s < retTick s := by
                have hne : delTick s ≠ retTick s := hdel_ne_ret ha
                rw [hqp, hm] at hnodel
                by_cases hlt : retTick s < delTick s
                · exact absurd ⟨delTick s, by rw [heqt]; exact hlt, (hdelTick_spec ha).1⟩ hnodel
                · exact Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne
              have h3 : (3 * s + 2) / 3 = s := by omega
              have h3m : (3 * s + 2) % 3 = 2 := by omega
              refine ⟨3 * s + 2, ?_, ?_⟩
              · rw [soloLockstepTrace_step_eq p true limit pay (3 * s + 2) (h3.symm ▸ ha)]
                simp only [h3, h3m, ↓reduceIte]; rw [hqp, hm]
              · dsimp only [fwd, retTime]
                simp [h3, h3m, hdl]; omega
            · obtain ⟨hqp, _, _, hm, ha, _⟩ :=
                soloBTrace_inv_bcastReturn (hk := hk) hsafe (hret_b tr q m hret)
              rw [hqp] at hu hret
              let s := (soloBRun n p B limit pay tr).round
              have heqt_r : tr = retTick s := hbwf.2.1 tr (retTick s) p (soloMsg n p pay s)
                (hm ▸ hret) (hretTick_spec ha).1
              have heqt_d : u / 2 = delTick s := hbcnodup (u / 2) (delTick s) p p p (soloMsg n p pay s)
                (hm ▸ hu) (hdelTick_spec ha).1
              have hnd : ¬ (delTick s < retTick s) := by omega
              have h3 : (3 * s + 2) / 3 = s := by omega
              have h3m : (3 * s + 2) % 3 = 2 := by omega
              refine ⟨3 * s + 2, ?_, ?_⟩
              · rw [soloLockstepTrace_step_eq p true limit pay (3 * s + 2) (h3.symm ▸ ha)]
                simp only [h3, h3m, ↓reduceIte]; rw [hqp, hm]
              · dsimp only [fwd, retTime]
                simp [h3, h3m, hnd]; omega
      exact Spec.stutter_inv _ _ (stutterEquiv_symm heq) hadmR
  rcases Spec.sync_consistent with hleft | hright
  · exact ⟨true, (fun h => by cases h), fun _ => hleft, hproc true hleft⟩
  · exact ⟨false, fun _ => hright, (fun h => by cases h), hproc false hright⟩

/-- **Weak Solo-Lockstep Reduction:** Every broadcast implementation satisfying
`ImplementsBroadcast (k := k) Spec B` (`k ≥ 1`) also induces `AdmitsSoloLockstep Spec`. -/
theorem admitsSoloLockstep_of_implementsBroadcast_weak {n k : Nat} (hk : 1 ≤ k)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    AdmitsSoloLockstep Spec :=
  admitsSoloLockstep_of_implementsBroadcast hk Spec B (implementsBroadcast_to_strict himpl)


end PNP.GayMP24SoloLockstepReductionCore
