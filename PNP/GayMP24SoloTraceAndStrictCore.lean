/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24NSoloLemma14Theorem

/-!
# Solo-Lockstep Trace Helpers, Strict `KSAImpl` Semantics, and Injective Pair Extensions

Support core for Sections 4–5 of Gay–Mostéfaoui–Perrin (OPODIS 2024, LIPIcs Vol. 324 Art. 21,
`doi:10.4230/LIPIcs.OPODIS.2024.21`; PODC 2024 BA `doi:10.1145/3662158.3662818`):

1. **Trace Helpers & Solo-Lockstep Definitions (`Section 1`):**
   - `skipNat`, `stutterEquiv_of_fwd`, `soloLockstepTrace`, `AdmitsSoloLockstep`,
     `AdmitsSyncPrefixNSolo`, `AdmitsSyncNSolo`, `KSAQuiescentOnDecide`, `quiesceOnDecide`, and
     `ksaP2PFreeTraceEnv_spec`.
2. **Strict `KSAImpl` Semantics & Injective Extension (`Section 2a`):**
   - `KSAImplStrictEvol`, `KSAImplFair`, `WellFormedKSAImplStrict`, `AdmissibleKSAImplStrictRun`,
     `SolvesKSAStrict`, `EquivalentBroadcastKSAStrict`, `EquivalentBroadcastKSAMixed`,
     `trivialNSAImpl`, `p2_ksa_strict_vs_weak`, and `extendPairsInj`.
-/

set_option autoImplicit false

namespace PNP.GayMP24SoloTraceAndStrictCore

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24AdversarialSchedulerCore
open PNP.GayMP24NSoloExistenceCore
open PNP.GayMP24NSoloLemma14Core
open PNP.GayMP24GammaPlusAdmissibleCore
open PNP.GayMP24NSoloLemma14Theorem

/-! ## Section 1: Pure `0`-Mathlib Trace Helpers, `AdmitsSoloLockstep`, and `KSAEnv` Invariants -/

section TraceHelpers

/-- Skip-one injection `Nat → Nat \ {forbidden}` used to extend partial injections into total
injective endofunctions on `BMsg`. -/
def skipNat (forbidden x : Nat) : Nat :=
  if x < forbidden then x else x + 1

/-- `skipNat forbidden x` never equals `forbidden`. -/
theorem skipNat_ne (forbidden x : Nat) : skipNat forbidden x ≠ forbidden := by
  dsimp only [skipNat]
  by_cases h : x < forbidden <;> simp only [h, ↓reduceIte] <;> omega

/-- `skipNat forbidden` is injective. -/
theorem skipNat_inj (forbidden : Nat) {x y : Nat} (h : skipNat forbidden x = skipNat forbidden y) :
    x = y := by
  dsimp only [skipNat] at h
  by_cases hx : x < forbidden <;> by_cases hy : y < forbidden <;>
    simp only [hx, hy, ↓reduceIte] at h <;> omega

/-- Build a `StutterEquiv β₁ β₂` from a strictly monotone map `fwd` on active ticks of `β₁`
covering all active ticks of `β₂`. -/
noncomputable def stutterEquiv_of_fwd {n : Nat} {M : Type} (β₁ β₂ : BTrace n M)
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

/-- `LockstepSelfDelivered` is preserved by `BTrace.restrict`. -/
theorem lockstepSelfDelivered_restrict {n : Nat} {M : Type} (Msub : M → Prop)
    [DecidablePred Msub] {β : BTrace n M} (hlock : LockstepSelfDelivered β) :
    LockstepSelfDelivered (β.restrict Msub) := by
  intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
  simp only [BTrace.restrict] at h₁ h₂
  cases hb₁ : β.steps t₁ with
  | none => rw [hb₁] at h₁; cases h₁
  | some s₁ =>
    rw [hb₁] at h₁
    by_cases hm₁ : Msub s₁.act.msg
    · simp only [hm₁, ↓reduceIte, Option.some.injEq] at h₁
      cases hb₂ : β.steps t₂ with
      | none => rw [hb₂] at h₂; cases h₂
      | some s₂ =>
        rw [hb₂] at h₂
        by_cases hm₂ : Msub s₂.act.msg
        · simp only [hm₂, ↓reduceIte, Option.some.injEq] at h₂
          subst h₁ h₂
          obtain ⟨td, hlt₁, hlt₂, hdel⟩ := hlock t₁ t₂ p m₁ m₂ hlt hb₁ hb₂
          have hm₁' : Msub m₁ := by simpa [BAction.msg] using hm₁
          exact ⟨td, hlt₁, hlt₂, by simp [BTrace.restrict, hdel, BAction.msg, hm₁']⟩
        · simp [hm₂] at h₂
    · simp [hm₁] at h₁

/-- `LockstepSelfDelivered` is preserved by `BTrace.mapMsgs`. -/
theorem lockstepSelfDelivered_mapMsgs {n : Nat} {M₁ M₂ : Type} (r : M₁ → M₂)
    {β : BTrace n M₁} (hlock : LockstepSelfDelivered β) :
    LockstepSelfDelivered (β.mapMsgs r) := by
  intro t₁ t₂ p m₁' m₂' hlt h₁ h₂
  simp only [BTrace.mapMsgs, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨⟨p₁, a₁⟩, hp₁, hs₁⟩ := h₁
  obtain ⟨⟨p₂, a₂⟩, hp₂, hs₂⟩ := h₂
  cases a₁ with
  | invoke m₁ =>
    cases a₂ with
    | invoke m₂ =>
      simp only [BStep.mapMsg, BAction.mapMsg, BStep.mk.injEq, BAction.invoke.injEq] at hs₁ hs₂
      obtain ⟨hp₁Eq, hm₁Eq⟩ := hs₁
      obtain ⟨hp₂Eq, hm₂Eq⟩ := hs₂
      rw [hp₁Eq] at hp₁; rw [hp₂Eq] at hp₂
      obtain ⟨td, hlt₁, hlt₂, hdel⟩ := hlock t₁ t₂ p m₁ m₂ hlt hp₁ hp₂
      exact ⟨td, hlt₁, hlt₂, by simp [BTrace.mapMsgs, hdel, BStep.mapMsg, BAction.mapMsg, hm₁Eq]⟩
    | deliver _ _ | ret _ => simp [BStep.mapMsg, BAction.mapMsg] at hs₂
  | deliver _ _ | ret _ => simp [BStep.mapMsg, BAction.mapMsg] at hs₁

/-- Canonical `1`-process lockstep solo broadcast trace (`3` ticks per round `s`: `invoke`, then
either `deliver`/`ret` when `deliverFirst = true` or `ret`/`deliver` when `deliverFirst = false`). -/
def soloLockstepTrace (n : Nat) (p : Fin n) (deliverFirst : Bool)
    (limit : Option Nat) (pay : Nat → Nat) : BTrace n BMsg where
  steps := fun t =>
    let s := t / 3
    let active := match limit with | none => true | some K => decide (s < K)
    if active then
      let m : BMsg := ⟨encodeProcSeq n p s, pay s⟩
      match t % 3 with
      | 0 => some ⟨p, .invoke m⟩
      | 1 => if deliverFirst then some ⟨p, .deliver p m⟩ else some ⟨p, .ret m⟩
      | _ => if deliverFirst then some ⟨p, .ret m⟩ else some ⟨p, .deliver p m⟩
    else none
  correct := fun q => q = p

/-- Clean standalone solo-lockstep admissibility property for a broadcast abstraction `Spec`,
parameterized by which `RetimeSyncCompatible` arm `Spec` realizes (`deliverFirst = true` for
`retimeSyncTrace`, `deliverFirst = false` for `ReturnBeforeDeliver`). -/
def AdmitsSoloLockstep {n : Nat} (Spec : BroadcastSpec n BMsg) : Prop :=
  ∃ deliverFirst : Bool,
    (deliverFirst = false → ∀ β, Spec.Admissible β → ReturnBeforeDeliver β) ∧
    (deliverFirst = true →
      ∀ β, Spec.Admissible β → LockstepSelfDelivered β → Spec.Admissible (retimeSyncTrace β)) ∧
    (∀ (p : Fin n) (limit : Option Nat) (pay : Nat → Nat),
      Spec.Admissible (soloLockstepTrace n p deliverFirst limit pay))

/-- Prefix `N`-solo execution with lockstep self-delivery (`B.sync-broadcast` rounds), satisfied
by `Algorithm 1`'s `betaPlusTrace` (`Lemma 14`). -/
def AdmitsSyncPrefixNSolo {n : Nat} {M : Type} (Spec : BroadcastSpec n M) (m N : Nat) : Prop :=
  ∃ β : BTrace n M, Spec.Admissible β ∧
    (∀ p : Fin n, p.val < m ↔ β.correct p) ∧
    IsPrefixNSoloTrace β m N ∧
    LockstepSelfDelivered β

/-- Full `n`-process `N`-solo execution with lockstep self-delivery (`Definition 13` + `[E4]`). -/
def AdmitsSyncNSolo {n : Nat} {M : Type} (Spec : BroadcastSpec n M) (N : Nat) : Prop :=
  ∃ β : BTrace n M, Spec.Admissible β ∧ (∀ p, β.correct p) ∧ IsNSoloTrace β N ∧
    LockstepSelfDelivered β

/-- Equivalence between `AdmitsSyncPrefixNSolo Spec n N` and `AdmitsSyncNSolo Spec N`. -/
theorem admitsSyncPrefixNSolo_full {n N : Nat} {M : Type} {Spec : BroadcastSpec n M} :
    AdmitsSyncPrefixNSolo Spec n N ↔ AdmitsSyncNSolo Spec N := by
  constructor
  · rintro ⟨β, hadm, hcorr, ⟨msg, hinj, hbc, hdel, hret, hbef⟩, hlock⟩
    refine ⟨β, hadm, fun p => (hcorr p).1 p.isLt, ⟨msg, hinj, ?_, ?_, ?_, ?_⟩, hlock⟩
    · intro i t; exact hbc i i.isLt t
    · intro i t; exact hdel i i.isLt t
    · intro i t; exact hret i i.isLt t
    · intro i t₁ j t₂ hne; exact hbef i j i.isLt t₁ t₂ hne
  · rintro ⟨β, hadm, hcorr, ⟨msg, hinj, hbc, hdel, hret, hbef⟩, hlock⟩
    refine ⟨β, hadm, fun p => ⟨fun _ => hcorr p, fun _ => p.isLt⟩, ⟨msg, hinj, ?_, ?_, ?_, ?_⟩, hlock⟩
    · intro i _ t; exact hbc i t
    · intro i _ t; exact hdel i t
    · intro i _ t; exact hret i t
    · intro i j _ t₁ t₂ hne; exact hbef i t₁ j t₂ hne

end TraceHelpers

section KSAEnvAndQuiescence

/-- Quiescence-on-decide predicate for `A : KSAImpl n`: once process `p` has emitted `.decide`,
`A.nextStep p` returns `.idle` in every reachable environment state. -/
def KSAQuiescentOnDecide {n : Nat} (A : KSAImpl n) : Prop :=
  ∀ s, KSAEnvReachable A s → ∀ p : Fin n,
    s.decided p = true → A.nextStep p (s.st p) = .idle

/-- Discipline ensuring `A` takes no local/network/broadcast/decision step while an earlier
`B.broadcast` invocation at `p` has not yet returned. -/
def KSANoActionWhileOpen {n : Nat} (A : KSAImpl n) : Prop :=
  ∀ s, KSAEnvReachable A s → ∀ p : Fin n,
    s.openInv p ≠ none → A.nextStep p (s.st p) = .idle

/-- Wrapper state for `quiesceOnDecide A`, tracking whether each process has decided. -/
structure QuiesceState (State : Type) where
  -- Underlying algorithm state.
  ast : State
  -- True once `.decide` has been emitted.
  decided : Bool

/-- Suppress all post-decision actions of `A : KSAImpl n` by transitioning to `.idle` immediately
after `.decide`. -/
def quiesceOnDecide {n : Nat} (A : KSAImpl n) : KSAImpl n where
  State := QuiesceState A.State
  init := fun p => { ast := A.init p, decided := false }
  onPropose := fun p st v => { st with ast := A.onPropose p st.ast v }
  onReceive := fun p st sender msg => { st with ast := A.onReceive p st.ast sender msg }
  onBcastReturn := fun p st m => { st with ast := A.onBcastReturn p st.ast m }
  onBcastDeliver := fun p st sender m => { st with ast := A.onBcastDeliver p st.ast sender m }
  nextStep := fun p st =>
    if st.decided then .idle
    else match A.nextStep p st.ast with
      | .idle => .idle
      | .internal nxt => .internal { st with ast := nxt }
      | .send to pay nxt => .send to pay { st with ast := nxt }
      | .bcastInvoke pay nxt => .bcastInvoke pay { st with ast := nxt }
      | .decide val nxt => .decide val { ast := nxt, decided := true }

private theorem quiesceOnDecide_env_decided {n : Nat} (A : KSAImpl n)
    {s : KSAEnvState n (QuiesceState A.State)} (hr : KSAEnvReachable (quiesceOnDecide A) s) :
    ∀ p, (s.st p).decided = s.decided p :=
  match hr with
  | .init => fun _ => rfl
  | .envPropose p _ hr' _ => fun q => by
    have ih := quiesceOnDecide_env_decided A hr' q
    by_cases hq : q = p
    · rw [hq]; simpa [quiesceOnDecide] using (by rw [← hq]; exact ih)
    · simp [hq, ih, quiesceOnDecide]
  | .envReceive _ pr _ hr' _ _ => fun q => by
    have ih := quiesceOnDecide_env_decided A hr' q
    by_cases hq : q = pr
    · rw [hq]; simpa [quiesceOnDecide] using (by rw [← hq]; exact ih)
    · simp [hq, ih, quiesceOnDecide]
  | .envBcastReturn p _ hr' _ => fun q => by
    have ih := quiesceOnDecide_env_decided A hr' q
    by_cases hq : q = p
    · rw [hq]; simpa [quiesceOnDecide] using (by rw [← hq]; exact ih)
    · simp [hq, ih, quiesceOnDecide]
  | .envBcastDeliver _ pr _ hr' _ _ => fun q => by
    have ih := quiesceOnDecide_env_decided A hr' q
    by_cases hq : q = pr
    · rw [hq]; simpa [quiesceOnDecide] using (by rw [← hq]; exact ih)
    · simp [hq, ih, quiesceOnDecide]
  | .algInternal p nxt hr' hstep => fun q => by
    have ih := quiesceOnDecide_env_decided A hr' q
    by_cases hq : q = p
    · subst hq
      dsimp only [quiesceOnDecide] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · injection hstep with hnxt; dsimp only [quiesceOnDecide]; rw [← hnxt, setAt_self]; exact ih
        · cases hstep
        · cases hstep
        · cases hstep
    · simp [hq, ih]
  | .algSend p _ _ _ nxt hr' hstep _ => fun q => by
    have ih := quiesceOnDecide_env_decided A hr' q
    by_cases hq : q = p
    · subst hq
      dsimp only [quiesceOnDecide] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep
        · injection hstep with _ _ hnxt
          dsimp only [quiesceOnDecide]; rw [← hnxt, setAt_self]; exact ih
        · cases hstep
        · cases hstep
    · simp [hq, ih]
  | .algBcastInvoke p _ nxt hr' hstep _ => fun q => by
    have ih := quiesceOnDecide_env_decided A hr' q
    by_cases hq : q = p
    · subst hq
      dsimp only [quiesceOnDecide] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep
        · cases hstep
        · injection hstep with _ hnxt; dsimp only [quiesceOnDecide]; rw [← hnxt, setAt_self]; exact ih
        · cases hstep
    · simp [hq, ih]
  | .algDecide p _ nxt hr' hstep _ _ => fun q => by
    have ih := quiesceOnDecide_env_decided A hr' q
    by_cases hq : q = p
    · subst hq
      dsimp only [quiesceOnDecide] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep
        · cases hstep
        · cases hstep
        · injection hstep with _ hnxt
          dsimp only [quiesceOnDecide]; rw [← hnxt, setAt_self, setAt_self]
    · simp [hq, ih]

/-- `quiesceOnDecide A` always satisfies `KSAQuiescentOnDecide`. -/
theorem quiesceOnDecide_quiescent {n : Nat} (A : KSAImpl n) :
    KSAQuiescentOnDecide (quiesceOnDecide A) := by
  intro s hr p hdec
  have hst := quiesceOnDecide_env_decided A hr p
  rw [hdec] at hst
  simp [quiesceOnDecide, hst]

/-- Deterministic prefix environment state along a P2P-free strict `WellFormedKSAImpl` trajectory. -/
def ksaP2PFreeTraceEnv {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n)
    (st : Nat → Fin n → A.State) : Nat → KSAEnvState n A.State
  | 0 =>
    { st := A.init, bseq := fun _ => 0, proposed := fun _ => false,
      decided := fun _ => false, openInv := fun _ => none,
      bInvoked := [], bDelivered := [], sent := [], sentIds := [], recvdIds := [] }
  | t + 1 =>
    let s := ksaP2PFreeTraceEnv A ρ st t
    match ρ t with
    | none => s
    | some step =>
      let p := step.proc
      match step.act with
      | .ksaPropose _ val =>
        { s with
          st := setAt s.st p (A.onPropose p (s.st p) val)
          proposed := setAt s.proposed p true }
      | .bcastReturn m =>
        { s with
          st := setAt s.st p (A.onBcastReturn p (s.st p) m)
          openInv := setAt s.openInv p none }
      | .bcastDeliver sender m =>
        { s with
          st := setAt s.st p (A.onBcastDeliver p (s.st p) sender m)
          bDelivered := (p, m.id) :: s.bDelivered }
      | .localStep =>
        match A.nextStep p (s.st p) with
        | .internal nxt => { s with st := setAt s.st p nxt }
        | _ => s
      | .bcastInvoke msg =>
        match A.nextStep p (s.st p) with
        | .bcastInvoke _ nxt =>
          { s with
            st := setAt s.st p nxt
            bseq := setAt s.bseq p (s.bseq p + 1)
            openInv := setAt s.openInv p (some msg)
            bInvoked := (p, msg) :: s.bInvoked }
        | _ => s
      | .ksaDecide _ _ =>
        match A.nextStep p (s.st p) with
        | .decide _ nxt =>
          { s with
            st := setAt s.st p nxt
            decided := setAt s.decided p true }
        | _ => s
      | .send _ _ | .receive _ _ => s

/-- A `P2PFree` admissible strict trajectory yields `KSAEnvReachable` at every tick `t`. -/
theorem ksaP2PFreeTraceEnv_spec {n : Nat} {Spec : BroadcastSpec n BMsg}
    {A : KSAImpl n} (hp2p : A.P2PFree) {ρ : CAMPTrace n}
    (hadm : AdmissibleKSAImplRun Spec A ρ)
    (st : Nat → Fin n → A.State) (bseq : Nat → Fin n → Nat)
    (hst0 : st 0 = A.init) (hbseq0 : bseq 0 = fun _ => 0)
    (hevol : ∀ t, match ρ t with
      | none => st (t + 1) = st t ∧ bseq (t + 1) = bseq t
      | some s =>
        (∀ q, q ≠ s.proc → st (t + 1) q = st t q ∧ bseq (t + 1) q = bseq t q) ∧
        match s.act with
        | .ksaPropose ksa val =>
          ksa = 0 ∧ st (t + 1) s.proc = A.onPropose s.proc (st t s.proc) val ∧
            bseq (t + 1) s.proc = bseq t s.proc
        | .receive sender msg =>
          st (t + 1) s.proc = A.onReceive s.proc (st t s.proc) sender msg ∧
            bseq (t + 1) s.proc = bseq t s.proc
        | .bcastReturn msg =>
          st (t + 1) s.proc = A.onBcastReturn s.proc (st t s.proc) msg ∧
            bseq (t + 1) s.proc = bseq t s.proc
        | .bcastDeliver sender msg =>
          st (t + 1) s.proc = A.onBcastDeliver s.proc (st t s.proc) sender msg ∧
            bseq (t + 1) s.proc = bseq t s.proc
        | .localStep =>
          bseq (t + 1) s.proc = bseq t s.proc ∧
          match A.nextStep s.proc (st t s.proc) with
          | .internal next => st (t + 1) s.proc = next
          | _ => st (t + 1) s.proc = st t s.proc
        | .send to msg =>
          bseq (t + 1) s.proc = bseq t s.proc ∧
          ∃ next, A.nextStep s.proc (st t s.proc) = .send to msg.payload next ∧
            st (t + 1) s.proc = next
        | .bcastInvoke msg =>
          msg.id = encodeProcSeq n s.proc (bseq t s.proc) ∧
          bseq (t + 1) s.proc = bseq t s.proc + 1 ∧
          ∃ next, A.nextStep s.proc (st t s.proc) = .bcastInvoke msg.payload next ∧
            st (t + 1) s.proc = next
        | .ksaDecide ksa val =>
          ksa = 0 ∧ bseq (t + 1) s.proc = bseq t s.proc ∧
          ∃ next, A.nextStep s.proc (st t s.proc) = .decide val next ∧
            st (t + 1) s.proc = next)
    (hone : KSAOneShot ρ) :
    ∀ t,
      KSAEnvReachable A (ksaP2PFreeTraceEnv A ρ st t) ∧
      (ksaP2PFreeTraceEnv A ρ st t).st = st t ∧
      (ksaP2PFreeTraceEnv A ρ st t).bseq = bseq t ∧
      (∀ p, (ksaP2PFreeTraceEnv A ρ st t).proposed p = true ↔
        ∃ t' < t, ∃ v, ρ t' = some ⟨p, .ksaPropose 0 v⟩) ∧
      (∀ p, (ksaP2PFreeTraceEnv A ρ st t).decided p = true ↔
        ∃ t' < t, ∃ w, ρ t' = some ⟨p, .ksaDecide 0 w⟩) ∧
      (∀ p m, (ksaP2PFreeTraceEnv A ρ st t).openInv p = some m ↔
        ∃ t_inv < t, ρ t_inv = some ⟨p, .bcastInvoke m⟩ ∧
          ∀ tr, t_inv < tr → tr < t → ρ tr ≠ some ⟨p, .bcastReturn m⟩) ∧
      (∀ p m, (p, m) ∈ (ksaP2PFreeTraceEnv A ρ st t).bInvoked ↔
        ∃ t' < t, ρ t' = some ⟨p, .bcastInvoke m⟩) ∧
      (∀ pr mid, (pr, mid) ∈ (ksaP2PFreeTraceEnv A ρ st t).bDelivered ↔
        ∃ t' < t, ∃ ps pay, ρ t' = some ⟨pr, .bcastDeliver ps ⟨mid, pay⟩⟩) := by
  have hsr := hadm.1
  have hspec := hadm.2.1
  have hbcVal := Spec.bc_validity _ hspec
  have hbcNoDup := Spec.bc_no_duplication _ hspec
  have hbwf := Spec.well_formed _ hspec
  have hbseq_mono : ∀ p t₁ t₂, t₁ ≤ t₂ → bseq t₁ p ≤ bseq t₂ p := by
    intro p t₁ t₂ hle
    induction t₂ with
    | zero =>
      have : t₁ = 0 := by omega
      subst this
      exact Nat.le_refl _
    | succ t ih =>
      by_cases hlt : t₁ ≤ t
      · have hs := hevol t
        have hstep : bseq t p ≤ bseq (t + 1) p := by
          cases hρ : ρ t with
          | none => rw [hρ] at hs; rw [hs.2]; exact Nat.le_refl _
          | some s =>
            rw [hρ] at hs
            rcases s with ⟨q, act⟩
            dsimp only at hs
            by_cases hp : q = p
            · subst hp
              cases act with
              | ksaPropose _ _ => rw [hs.2.2.2]; exact Nat.le_refl _
              | receive _ _ | bcastReturn _ | bcastDeliver _ _ =>
                rw [hs.2.2]; exact Nat.le_refl _
              | localStep => rw [hs.2.1]; exact Nat.le_refl _
              | send _ _ =>
                obtain ⟨_, nxt, hns, _⟩ := hs.2
                exact absurd hns (hp2p _ _ _ _ _)
              | bcastInvoke _ => rw [hs.2.2.1]; omega
              | ksaDecide _ _ => rw [hs.2.2.1]; exact Nat.le_refl _
            · rw [(hs.1 p (Ne.symm hp)).2]; exact Nat.le_refl _
        exact Nat.le_trans (ih hlt) hstep
      · have : t₁ = t + 1 := by omega
        subst this
        exact Nat.le_refl _
  have hinv_id_uniq : ∀ t₁ t₂ p₁ p₂ m₁ m₂,
      ρ t₁ = some ⟨p₁, .bcastInvoke m₁⟩ →
      ρ t₂ = some ⟨p₂, .bcastInvoke m₂⟩ →
      m₁.id = m₂.id → t₁ = t₂ := by
    intro t₁ t₂ p₁ p₂ m₁ m₂ h₁ h₂ heq
    have s₁ := hevol t₁; rw [h₁] at s₁; dsimp only at s₁
    have s₂ := hevol t₂; rw [h₂] at s₂; dsimp only at s₂
    have hid : encodeProcSeq n p₁ (bseq t₁ p₁) = encodeProcSeq n p₂ (bseq t₂ p₂) := by
      rw [← s₁.2.1, ← s₂.2.1, heq]
    obtain ⟨hp, _⟩ := encodeProcSeq_inj hid
    subst hp
    by_cases hlt : t₁ < t₂
    · have hm := hbseq_mono p₁ (t₁ + 1) t₂ (by omega)
      have hb1 := s₁.2.2.1
      omega
    · by_cases hgt : t₂ < t₁
      · have hm := hbseq_mono p₁ (t₂ + 1) t₁ (by omega)
        have hb2 := s₂.2.2.1
        omega
      · omega
  intro t
  induction t with
  | zero =>
    refine ⟨KSAEnvReachable.init, hst0.symm, hbseq0.symm, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; simp [ksaP2PFreeTraceEnv]
    · intro p; simp [ksaP2PFreeTraceEnv]
    · intro p m; simp [ksaP2PFreeTraceEnv]
    · intro p m; simp [ksaP2PFreeTraceEnv]
    · intro pr mid; simp [ksaP2PFreeTraceEnv]
  | succ t ih =>
    obtain ⟨ihR, ihSt, ihBq, ihProp, ihDec, ihOpen, ihBInv, ihBDel⟩ := ih
    have hstep := hevol t
    have hnone_pres : ∀ (P : Nat → Prop), ¬ P t →
        ((∃ t' < t + 1, P t') ↔ (∃ t' < t, P t')) := by
      intro P hn
      constructor
      · rintro ⟨t', ht', hp'⟩
        have hne : t' ≠ t := fun heq => hn (heq ▸ hp')
        exact ⟨t', by omega, hp'⟩
      · rintro ⟨t', ht', hp'⟩; exact ⟨t', by omega, hp'⟩
    have hopen_pres : ∀ p m, ρ t ≠ some ⟨p, .bcastInvoke m⟩ → ρ t ≠ some ⟨p, .bcastReturn m⟩ →
        ((∃ t_inv < t + 1, ρ t_inv = some ⟨p, .bcastInvoke m⟩ ∧
            ∀ tr, t_inv < tr → tr < t + 1 → ρ tr ≠ some ⟨p, .bcastReturn m⟩) ↔
          (∃ t_inv < t, ρ t_inv = some ⟨p, .bcastInvoke m⟩ ∧
            ∀ tr, t_inv < tr → tr < t → ρ tr ≠ some ⟨p, .bcastReturn m⟩)) := by
      intro p m hni hnr
      constructor
      · rintro ⟨ti, hti, hi, hno⟩
        have hne : ti ≠ t := fun heq => hni (heq ▸ hi)
        exact ⟨ti, by omega, hi, fun tr h1 h2 => hno tr h1 (by omega)⟩
      · rintro ⟨ti, hti, hi, hno⟩
        refine ⟨ti, by omega, hi, fun tr h1 h2 => ?_⟩
        by_cases htrt : tr = t
        · subst htrt; exact hnr
        · exact hno tr h1 (by omega)
    cases hρt : ρ t with
    | none =>
      rw [hρt] at hstep
      have hsame : ksaP2PFreeTraceEnv A ρ st (t + 1) = ksaP2PFreeTraceEnv A ρ st t := by
        simp [ksaP2PFreeTraceEnv, hρt]
      rw [hsame]
      refine ⟨ihR, ihSt.trans hstep.1.symm, ihBq.trans hstep.2.symm, ?_, ?_, ?_, ?_, ?_⟩
      · intro p; rw [ihProp]; exact (hnone_pres _ (by simp [hρt])).symm
      · intro p; rw [ihDec]; exact (hnone_pres _ (by simp [hρt])).symm
      · intro p m; rw [ihOpen]; exact (hopen_pres p m (by simp [hρt]) (by simp [hρt])).symm
      · intro p m; rw [ihBInv]; exact (hnone_pres _ (by simp [hρt])).symm
      · intro pr mid; rw [ihBDel]; exact (hnone_pres _ (by simp [hρt])).symm
    | some step =>
      rw [hρt] at hstep
      obtain ⟨p, act⟩ := step
      dsimp only at hstep
      cases act with
      | send to msg =>
        obtain ⟨_, nxt, hns, _⟩ := hstep.2
        exact absurd hns (hp2p _ _ _ _ _)
      | receive sender msg =>
        obtain ⟨ts, _, hsend⟩ := hsr.1 t p sender msg hρt
        have hss := hevol ts; rw [hsend] at hss; dsimp only at hss
        obtain ⟨_, nxt, hns, _⟩ := hss.2
        exact absurd hns (hp2p _ _ _ _ _)
      | ksaPropose ksa val =>
        obtain ⟨rfl, hst1, hbq1⟩ := hstep.2
        have hfresh : (ksaP2PFreeTraceEnv A ρ st t).proposed p = false := by
          cases hpr : (ksaP2PFreeTraceEnv A ρ st t).proposed p with
          | false => rfl
          | true =>
            obtain ⟨t', _, v', h'⟩ := (ihProp p).1 hpr
            have heq := hone.1 t' t p 0 v' val h' hρt
            omega
        have hR' : KSAEnvReachable A (ksaP2PFreeTraceEnv A ρ st (t + 1)) := by
          simpa [ksaP2PFreeTraceEnv, hρt] using KSAEnvReachable.envPropose p val ihR hfresh
        have hSt' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihSt, hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · rw [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp only [setAt_self, true_iff]; exact ⟨t, Nat.lt_succ_self t, val, hρt⟩
          · rw [setAt_ne _ _ hq, ihProp]
            exact (hnone_pres _ (fun ⟨v', h⟩ => by
              rw [hρt] at h; injection h with h1
              exact hq (congrArg CAMPStep.proc h1).symm)).symm
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihOpen]
          exact (hopen_pres q m (by simp [hρt]) (by simp [hρt])).symm
        · intro q m; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm
      | bcastReturn m =>
        obtain ⟨hst1, hbq1⟩ := hstep.2
        have hretB : (extractBTrace ρ).steps t = some ⟨p, .ret m⟩ := by
          simp [extractBTrace, hρt, CAMPStep.toBStep, CAMPAction.toBAction]
        obtain ⟨ti, hti, hinvB⟩ := hbwf.2.2.1 t p m hretB
        simp only [extractBTrace, Option.bind_eq_some_iff] at hinvB
        obtain ⟨⟨qi, ai⟩, hqi, hsi⟩ := hinvB
        cases ai <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hsi
        obtain ⟨hqiEq, hmEq⟩ := hsi
        rw [hqiEq, hmEq] at hqi
        have hopenM : (ksaP2PFreeTraceEnv A ρ st t).openInv p = some m := by
          apply (ihOpen p m).2
          refine ⟨ti, hti, hqi, fun tr h1 h2 hret => ?_⟩
          have hretB' : (extractBTrace ρ).steps tr = some ⟨p, .ret m⟩ := by
            simp [extractBTrace, hret, CAMPStep.toBStep, CAMPAction.toBAction]
          have hteq := hbwf.2.1 tr t p m hretB' hretB
          omega
        have hR' : KSAEnvReachable A (ksaP2PFreeTraceEnv A ρ st (t + 1)) := by
          simpa [ksaP2PFreeTraceEnv, hρt] using KSAEnvReachable.envBcastReturn p m ihR hopenM
        have hSt' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihSt, hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · rw [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt]
          by_cases hq : q = p
          · rw [hq]; simp only [setAt_self]
            constructor
            · intro h; cases h
            · rintro ⟨ti', hti', hi', hno⟩
              have hne : ti' ≠ t := fun heq => by rw [heq, hρt] at hi'; cases hi'
              by_cases hm' : m' = m
              · subst hm'; exact False.elim (hno t (by omega) (Nat.lt_succ_self t) hρt)
              · have hmOpen : (ksaP2PFreeTraceEnv A ρ st t).openInv p = some m' :=
                  (ihOpen p m').2 ⟨ti', by omega, hi', fun tr h1 h2 => hno tr h1 (by omega)⟩
                rw [hopenM] at hmOpen; cases hmOpen; exact False.elim (hm' rfl)
          · rw [setAt_ne _ _ hq, ihOpen]
            exact (hopen_pres q m' (by simp [hρt]) (fun h => by
              rw [hρt] at h; injection h with h1
              exact hq (congrArg CAMPStep.proc h1).symm)).symm
        · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm
      | bcastDeliver sender m =>
        obtain ⟨hst1, hbq1⟩ := hstep.2
        have hdelB : (extractBTrace ρ).steps t = some ⟨p, .deliver sender m⟩ := by
          simp [extractBTrace, hρt, CAMPStep.toBStep, CAMPAction.toBAction]
        obtain ⟨ti, hti, hinvB⟩ := hbcVal t p sender m hdelB
        simp only [extractBTrace, Option.bind_eq_some_iff] at hinvB
        obtain ⟨⟨qi, ai⟩, hqi, hsi⟩ := hinvB
        cases ai <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hsi
        obtain ⟨hqiEq, hmEq⟩ := hsi
        rw [hqiEq, hmEq] at hqi
        have hinvMem : (sender, m) ∈ (ksaP2PFreeTraceEnv A ρ st t).bInvoked :=
          (ihBInv sender m).2 ⟨ti, hti, hqi⟩
        have hfresh : (p, m.id) ∉ (ksaP2PFreeTraceEnv A ρ st t).bDelivered := by
          intro hmem
          obtain ⟨t', ht', ps', pay', hdel'⟩ := (ihBDel p m.id).1 hmem
          have hdelB' : (extractBTrace ρ).steps t' = some ⟨p, .deliver ps' ⟨m.id, pay'⟩⟩ := by
            simp [extractBTrace, hdel', CAMPStep.toBStep, CAMPAction.toBAction]
          obtain ⟨ti', _, hinvB'⟩ := hbcVal t' p ps' ⟨m.id, pay'⟩ hdelB'
          simp only [extractBTrace, Option.bind_eq_some_iff] at hinvB'
          obtain ⟨⟨qi', ai'⟩, hqi', hsi'⟩ := hinvB'
          cases ai' <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hsi'
          obtain ⟨hqiEq', hmEq'⟩ := hsi'
          rw [hqiEq', hmEq'] at hqi'
          have htieq := hinv_id_uniq ti ti' sender ps' m ⟨m.id, pay'⟩ hqi hqi' rfl
          subst htieq; rw [hqi] at hqi'; injection hqi' with hstepEq
          have hmEq : (⟨m.id, pay'⟩ : BMsg) = m := by
            have := congrArg CAMPStep.act hstepEq
            injection this with hmEq
            exact hmEq.symm
          rw [hmEq] at hdelB'
          have hteq := hbcNoDup t' t p ps' sender m hdelB' hdelB
          omega
        have hR' : KSAEnvReachable A (ksaP2PFreeTraceEnv A ρ st (t + 1)) := by
          simpa [ksaP2PFreeTraceEnv, hρt] using KSAEnvReachable.envBcastDeliver sender p m ihR hinvMem hfresh
        have hSt' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihSt, hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · rw [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihOpen]
          exact (hopen_pres q m' (by simp [hρt]) (by simp [hρt])).symm
        · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaP2PFreeTraceEnv, hρt, List.mem_cons]
          rw [ihBDel]
          constructor
          · rintro (hEq | ⟨t', ht', ps', pay', hd'⟩)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
              exact ⟨t, Nat.lt_succ_self t, sender, m.payload, hρt⟩
            · exact ⟨t', by omega, ps', pay', hd'⟩
          · rintro ⟨t', ht', ps', pay', hd'⟩
            by_cases hte : t' = t
            · subst hte; rw [hρt] at hd'; injection hd' with hs; obtain ⟨rfl, ha⟩ := CAMPStep.mk.inj hs
              injection ha with _ hm'; left; exact congrArg (Prod.mk p) (congrArg TaggedMsg.id hm').symm
            · right; exact ⟨t', by omega, ps', pay', hd'⟩
      | localStep =>
        obtain ⟨hbq1, hloc⟩ := hstep.2
        have hnsEq : A.nextStep p ((ksaP2PFreeTraceEnv A ρ st t).st p) = A.nextStep p (st t p) := by
          rw [ihSt]
        cases hns : A.nextStep p (st t p) with
        | internal nxt =>
          rw [hns] at hloc
          have hR' : KSAEnvReachable A (ksaP2PFreeTraceEnv A ρ st (t + 1)) := by
            simpa [ksaP2PFreeTraceEnv, hρt, hnsEq, hns] using
              KSAEnvReachable.algInternal p nxt ihR (by rw [hnsEq, hns])
          have hSt' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
            funext q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]
            by_cases hq : q = p
            · subst hq; simp [hloc]
            · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
          have hBq' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
            funext q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]
            by_cases hq : q = p
            · subst hq; simp [ihBq, hbq1]
            · rw [ihBq, (hstep.1 q hq).2]
          refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_⟩
          · intro q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihProp]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihDec]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihOpen]
            exact (hopen_pres q m' (by simp [hρt]) (by simp [hρt])).symm
          · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihBInv]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro pr mid; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihBDel]
            exact (hnone_pres _ (by simp [hρt])).symm
        | idle | send _ _ _ | bcastInvoke _ _ | decide _ _ =>
          rw [hns] at hloc
          have hR' : KSAEnvReachable A (ksaP2PFreeTraceEnv A ρ st (t + 1)) := by
            simpa [ksaP2PFreeTraceEnv, hρt, hnsEq, hns] using ihR
          have hSt' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
            funext q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]
            by_cases hq : q = p
            · subst hq; simp [ihSt, hloc]
            · simp [ihSt, (hstep.1 q hq).1]
          have hBq' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
            funext q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]
            by_cases hq : q = p
            · subst hq; simp [ihBq, hbq1]
            · rw [ihBq, (hstep.1 q hq).2]
          refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_⟩
          · intro q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihProp]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihDec]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihOpen]
            exact (hopen_pres q m' (by simp [hρt]) (by simp [hρt])).symm
          · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihBInv]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro pr mid; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, hns]; rw [ihBDel]
            exact (hnone_pres _ (by simp [hρt])).symm
      | bcastInvoke msg =>
        obtain ⟨hid, hbq1, nxt, hns, hst1⟩ := hstep.2
        have hnsEq : A.nextStep p ((ksaP2PFreeTraceEnv A ρ st t).st p) =
            .bcastInvoke msg.payload nxt := by rw [ihSt, hns]
        have hopenNone : (ksaP2PFreeTraceEnv A ρ st t).openInv p = none := by
          cases ho : (ksaP2PFreeTraceEnv A ρ st t).openInv p with
          | none => rfl
          | some m0 =>
            obtain ⟨t₁, ht₁, hi₁, hnr⟩ := (ihOpen p m0).1 ho
            have hi₁B : (extractBTrace ρ).steps t₁ = some ⟨p, .invoke m0⟩ := by
              simp [extractBTrace, hi₁, CAMPStep.toBStep, CAMPAction.toBAction]
            have hi₂B : (extractBTrace ρ).steps t = some ⟨p, .invoke msg⟩ := by
              simp [extractBTrace, hρt, CAMPStep.toBStep, CAMPAction.toBAction]
            obtain ⟨tr, hl₁, hl₂, hretB⟩ := hbwf.2.2.2 t₁ t p m0 msg ht₁ hi₁B hi₂B
            simp only [extractBTrace, Option.bind_eq_some_iff] at hretB
            obtain ⟨⟨qr, ar⟩, hqr, hsr'⟩ := hretB
            cases ar <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hsr'
            obtain ⟨rfl, rfl⟩ := hsr'
            exact absurd hqr (hnr tr hl₁ hl₂)
        have hR' : KSAEnvReachable A (ksaP2PFreeTraceEnv A ρ st (t + 1)) := by
          have hstep' := KSAEnvReachable.algBcastInvoke p msg.payload nxt ihR hnsEq hopenNone
          have hmEq : (⟨encodeProcSeq n p ((ksaP2PFreeTraceEnv A ρ st t).bseq p), msg.payload⟩ :
              BMsg) = msg := by rw [ihBq, ← hid]
          simpa [ksaP2PFreeTraceEnv, hρt, hnsEq, hmEq] using hstep'
        have hSt' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · simp [setAt_ne _ _ hq, ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · rw [hq]; simp only [setAt_self]
            constructor
            · intro h; injection h with hmEq; subst hmEq
              exact ⟨t, Nat.lt_succ_self t, hρt, fun tr h1 h2 => by omega⟩
            · rintro ⟨ti, hti, hi, hno⟩
              by_cases htit : ti = t
              · subst htit; rw [hρt] at hi; injection hi with hs
                have := congrArg CAMPStep.act hs; injection this with hm'; rw [hm']
              · have hm0 : (ksaP2PFreeTraceEnv A ρ st t).openInv p = some m' :=
                  (ihOpen p m').2 ⟨ti, by omega, hi, fun tr h1 h2 => hno tr h1 (by omega)⟩
                rw [hopenNone] at hm0; cases hm0
          · rw [setAt_ne _ _ hq, ihOpen]
            exact (hopen_pres q m' (fun h => by
              rw [hρt] at h; injection h with h1
              exact hq (congrArg CAMPStep.proc h1).symm) (by simp [hρt])).symm
        · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq, List.mem_cons]
          rw [ihBInv]
          constructor
          · rintro (hEq | ⟨t', ht', hi'⟩)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨t, Nat.lt_succ_self t, hρt⟩
            · exact ⟨t', by omega, hi'⟩
          · rintro ⟨t', ht', hi'⟩
            by_cases hte : t' = t
            · subst hte; rw [hρt] at hi'; injection hi' with hs
              obtain ⟨rfl, ha⟩ := CAMPStep.mk.inj hs; injection ha with hm'; left; rw [hm']
            · right; exact ⟨t', by omega, hi'⟩
        · intro pr mid; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm
      | ksaDecide ksa val =>
        obtain ⟨rfl, hbq1, nxt, hns, hst1⟩ := hstep.2
        have hnsEq : A.nextStep p ((ksaP2PFreeTraceEnv A ρ st t).st p) = .decide val nxt := by
          rw [ihSt, hns]
        obtain ⟨tp, htp, vp, hprop⟩ := hone.2.2 t p 0 val hρt
        have hpropT : (ksaP2PFreeTraceEnv A ρ st t).proposed p = true :=
          (ihProp p).2 ⟨tp, htp, vp, hprop⟩
        have hnodecT : (ksaP2PFreeTraceEnv A ρ st t).decided p = false := by
          cases hd : (ksaP2PFreeTraceEnv A ρ st t).decided p with
          | false => rfl
          | true =>
            obtain ⟨t', _, w', hd'⟩ := (ihDec p).1 hd
            have hteq := hone.2.1 t' t p 0 w' val hd' hρt
            omega
        have hR' : KSAEnvReachable A (ksaP2PFreeTraceEnv A ρ st (t + 1)) := by
          simpa [ksaP2PFreeTraceEnv, hρt, hnsEq] using
            KSAEnvReachable.algDecide p val nxt ihR hnsEq hpropT hnodecT
        have hSt' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaP2PFreeTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · simp [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp only [setAt_self, true_iff]; exact ⟨t, Nat.lt_succ_self t, val, hρt⟩
          · rw [setAt_ne _ _ hq, ihDec]
            exact (hnone_pres _ (fun ⟨w', h⟩ => by
              rw [hρt] at h; injection h with h1
              exact hq (congrArg CAMPStep.proc h1).symm)).symm
        · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]; rw [ihOpen]
          exact (hopen_pres q m' (by simp [hρt]) (by simp [hρt])).symm
        · intro q m'; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaP2PFreeTraceEnv, hρt, hnsEq]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm

end KSAEnvAndQuiescence

/-! ## Section 2: Strict `KSAImpl` Semantics, `syncWrap`, `elimP2P`, and Injective Remapping -/

section StrictKSASemantics

/-- Strict per-tick evolution predicate for `KSAImpl n`, matching `WellFormedKSAImpl` except
preserving `st (t + 1) p = st t p` on `.localStep` whenever `nextStep` is not `.internal`. -/
def KSAImplStrictEvol {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n)
    (st : Nat → Fin n → A.State) (bseq : Nat → Fin n → Nat) : Prop :=
  ∀ t, match ρ t with
    | none => st (t + 1) = st t ∧ bseq (t + 1) = bseq t
    | some s =>
      (∀ q, q ≠ s.proc → st (t + 1) q = st t q ∧ bseq (t + 1) q = bseq t q) ∧
      match s.act with
      | .ksaPropose ksa val =>
        ksa = 0 ∧ st (t + 1) s.proc = A.onPropose s.proc (st t s.proc) val ∧
          bseq (t + 1) s.proc = bseq t s.proc
      | .receive sender msg =>
        st (t + 1) s.proc = A.onReceive s.proc (st t s.proc) sender msg ∧
          bseq (t + 1) s.proc = bseq t s.proc
      | .bcastReturn msg =>
        st (t + 1) s.proc = A.onBcastReturn s.proc (st t s.proc) msg ∧
          bseq (t + 1) s.proc = bseq t s.proc
      | .bcastDeliver sender msg =>
        st (t + 1) s.proc = A.onBcastDeliver s.proc (st t s.proc) sender msg ∧
          bseq (t + 1) s.proc = bseq t s.proc
      | .localStep =>
        bseq (t + 1) s.proc = bseq t s.proc ∧
        match A.nextStep s.proc (st t s.proc) with
        | .internal next => st (t + 1) s.proc = next
        | _ => st (t + 1) s.proc = st t s.proc
      | .send to msg =>
        bseq (t + 1) s.proc = bseq t s.proc ∧
        ∃ next, A.nextStep s.proc (st t s.proc) = .send to msg.payload next ∧
          st (t + 1) s.proc = next
      | .bcastInvoke msg =>
        msg.id = encodeProcSeq n s.proc (bseq t s.proc) ∧
        bseq (t + 1) s.proc = bseq t s.proc + 1 ∧
        ∃ next, A.nextStep s.proc (st t s.proc) = .bcastInvoke msg.payload next ∧
          st (t + 1) s.proc = next
      | .ksaDecide ksa val =>
        ksa = 0 ∧ bseq (t + 1) s.proc = bseq t s.proc ∧
        ∃ next, A.nextStep s.proc (st t s.proc) = .decide val next ∧
          st (t + 1) s.proc = next

/-- Fairness predicate for `KSAImpl n`, identical to the fairness conjunct of `WellFormedKSAImpl`. -/
def KSAImplFair {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n)
    (st : Nat → Fin n → A.State) : Prop :=
  ∀ t (p : Fin n),
    NonFaulty ρ p →
      (∀ t₀ ≥ t, (!match A.nextStep p (st t₀ p) with
        | .idle => true
        | _ => false) = true) →
        ∃ t' ≥ t, ∃ s, ρ t' = some s ∧ s.proc = p ∧
          match s.act with
          | .localStep =>
            (match A.nextStep p (st t' p) with
              | .internal _ => true
              | _ => false) = true
          | .send _ _ | .bcastInvoke _ | .ksaDecide _ _ => True
          | _ => False

/-- Strict well-formedness predicate for `KSAImpl n` runs. -/
def WellFormedKSAImplStrict {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n) : Prop :=
  ∃ st bseq,
    st 0 = A.init ∧ bseq 0 = (fun _ => 0) ∧
    KSAImplStrictEvol A ρ st bseq ∧ KSAImplFair A ρ st ∧ KSAOneShot ρ

/-- Unique point-to-point message identifiers across `.send` steps of `ρ`. -/
def UniqueSendIds {n : Nat} (ρ : CAMPTrace n) : Prop :=
  ∀ t₁ t₂ p₁ p₂ to₁ to₂ (m : P2PMsg),
    ρ t₁ = some ⟨p₁, .send to₁ m⟩ → ρ t₂ = some ⟨p₂, .send to₂ m⟩ → t₁ = t₂

/-- Strict admissible execution predicate for `KSAImpl n`. -/
def AdmissibleKSAImplStrictRun {n : Nat} (Spec : BroadcastSpec n BMsg)
    (A : KSAImpl n) (ρ : CAMPTrace n) : Prop :=
  SRAdmissible ρ ∧ Spec.Admissible (extractBTrace ρ) ∧
    WellFormedKSAImplStrict A ρ ∧ UniqueSendIds ρ

/-- Strict `k`-set-agreement correctness predicate for `KSAImpl n`. -/
def SolvesKSAStrict {n k : Nat} (Spec : BroadcastSpec n BMsg) (A : KSAImpl n) : Prop :=
  KSAImplClientSafe A ∧
    ∀ ρ, AdmissibleKSAImplStrictRun Spec A ρ →
      KSAValidity ρ ∧ KSAAgreement ρ k ∧ KSATermination ρ

/-- Broadcast characterization under `ImplementsBroadcastStrict` and `SolvesKSAStrict`. -/
def EquivalentBroadcastKSAStrict (n k : Nat) (Spec : BroadcastSpec n BMsg) : Prop :=
  (∃ B : BImpl n, ImplementsBroadcastStrict (k := k) Spec B) ∧
    (∃ A : KSAImpl n, SolvesKSAStrict (k := k) Spec A)

/-- Mixed broadcast characterization pairing `ImplementsBroadcast` with `SolvesKSAStrict`. -/
def EquivalentBroadcastKSAMixed (n k : Nat) (Spec : BroadcastSpec n BMsg) : Prop :=
  (∃ B : BImpl n, ImplementsBroadcast (k := k) Spec B) ∧
    (∃ A : KSAImpl n, SolvesKSAStrict (k := k) Spec A)

/-- Every strict well-formed run is also weakly well-formed under `WellFormedKSAImpl`. -/
theorem wellFormedKSAImplStrict_to_weak {n : Nat} {A : KSAImpl n} {ρ : CAMPTrace n}
    (h : WellFormedKSAImplStrict A ρ) : WellFormedKSAImpl A ρ := by
  obtain ⟨st, bseq, hst0, hbseq0, hevol, hfair, hone⟩ := h
  refine ⟨st, bseq, hst0, hbseq0, fun t => ?_, hfair, hone⟩
  have ht := hevol t
  cases hρ : ρ t with
  | none => simpa [hρ] using ht
  | some s =>
    rw [hρ] at ht
    dsimp only at ht
    refine ⟨ht.1, ?_⟩
    cases ha : s.act with
    | ksaPropose _ _ | receive _ _ | bcastReturn _ | bcastDeliver _ _ | send _ _
    | bcastInvoke _ | ksaDecide _ _ =>
      rw [ha] at ht; simpa [ha] using ht.2
    | localStep =>
      rw [ha] at ht
      refine ⟨ht.2.1, fun hmatch => ?_⟩
      cases hns : A.nextStep s.proc (st t s.proc) with
      | internal nxt =>
        have h2 := ht.2.2
        rw [hns] at h2
        exact ⟨nxt, rfl, h2⟩
      | idle | send _ _ _ | bcastInvoke _ _ | decide _ _ =>
        rw [hns] at hmatch; simp at hmatch

/-- Every strict admissible run satisfies `AdmissibleKSAImplRun`. -/
theorem admissibleKSAImplStrictRun_to_weak {n : Nat} {Spec : BroadcastSpec n BMsg}
    {A : KSAImpl n} {ρ : CAMPTrace n} (h : AdmissibleKSAImplStrictRun Spec A ρ) :
    AdmissibleKSAImplRun Spec A ρ :=
  ⟨h.1, h.2.1, wellFormedKSAImplStrict_to_weak h.2.2.1, h.2.2.2⟩

/-- Weak `SolvesKSA` implies strict `SolvesKSAStrict`. -/
theorem solvesKSA_to_strict {n k : Nat} {Spec : BroadcastSpec n BMsg} {A : KSAImpl n}
    (h : SolvesKSA (k := k) Spec A) : SolvesKSAStrict (k := k) Spec A :=
  ⟨h.1, fun _ hρ => h.2 _ (admissibleKSAImplStrictRun_to_weak hρ)⟩

/-- `EquivalentBroadcastKSA` implies `EquivalentBroadcastKSAMixed`. -/
theorem equivalentBroadcastKSA_to_mixed {n k : Nat} {Spec : BroadcastSpec n BMsg}
    (h : EquivalentBroadcastKSA n k Spec) : EquivalentBroadcastKSAMixed n k Spec :=
  ⟨h.1, let ⟨A, hA⟩ := h.2; ⟨A, solvesKSA_to_strict hA⟩⟩

/-- Environment invariant specialization of `ksaP2PFreeTraceEnv_spec` for `AdmissibleKSAImplStrictRun`. -/
theorem ksaP2PFreeTraceEnv_of_strict {n : Nat} {Spec : BroadcastSpec n BMsg}
    {A : KSAImpl n} (hp2p : A.P2PFree) {ρ : CAMPTrace n}
    (hadm : AdmissibleKSAImplStrictRun Spec A ρ)
    (st : Nat → Fin n → A.State) (bseq : Nat → Fin n → Nat)
    (hst0 : st 0 = A.init) (hbseq0 : bseq 0 = fun _ => 0)
    (hevol : KSAImplStrictEvol A ρ st bseq) :
    ∀ t,
      KSAEnvReachable A (ksaP2PFreeTraceEnv A ρ st t) ∧
      (ksaP2PFreeTraceEnv A ρ st t).st = st t ∧
      (ksaP2PFreeTraceEnv A ρ st t).bseq = bseq t ∧
      (∀ p, (ksaP2PFreeTraceEnv A ρ st t).proposed p = true ↔
        ∃ t' < t, ∃ v, ρ t' = some ⟨p, .ksaPropose 0 v⟩) ∧
      (∀ p, (ksaP2PFreeTraceEnv A ρ st t).decided p = true ↔
        ∃ t' < t, ∃ w, ρ t' = some ⟨p, .ksaDecide 0 w⟩) ∧
      (∀ p m, (ksaP2PFreeTraceEnv A ρ st t).openInv p = some m ↔
        ∃ t_inv < t, ρ t_inv = some ⟨p, .bcastInvoke m⟩ ∧
          ∀ tr, t_inv < tr → tr < t → ρ tr ≠ some ⟨p, .bcastReturn m⟩) ∧
      (∀ p m, (p, m) ∈ (ksaP2PFreeTraceEnv A ρ st t).bInvoked ↔
        ∃ t' < t, ρ t' = some ⟨p, .bcastInvoke m⟩) ∧
      (∀ pr mid, (pr, mid) ∈ (ksaP2PFreeTraceEnv A ρ st t).bDelivered ↔
        ∃ t' < t, ∃ ps pay, ρ t' = some ⟨pr, .bcastDeliver ps ⟨mid, pay⟩⟩) :=
  ksaP2PFreeTraceEnv_spec hp2p (admissibleKSAImplStrictRun_to_weak hadm)
    st bseq hst0 hbseq0 hevol
    (let ⟨_, _, _, _, _, _, hone⟩ := hadm.2.2.1; hone)

/-- Trivial broadcast-free `n`-set-agreement implementation deciding each process's own input. -/
def trivialNSAImpl (n : Nat) : KSAImpl n where
  State := Option Nat
  init := fun _ => none
  onPropose := fun _ st v => match st with | none => some v | some u => some u
  onReceive := fun _ st _ _ => st
  onBcastReturn := fun _ st _ => st
  onBcastDeliver := fun _ st _ _ => st
  nextStep := fun _ st => match st with | none => .idle | some v => .decide v none

private def eraseFirstNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseFirstNat x ys

private theorem eraseFirstNat_spec (x : Nat) : ∀ {l : List Nat}, l.Nodup → x ∈ l →
    (eraseFirstNat x l).Nodup ∧ (eraseFirstNat x l).length + 1 = l.length ∧
    ∀ y ∈ eraseFirstNat x l, y ∈ l ∧ y ≠ x
  | [], _, h => by simp at h
  | a :: l, hnd, hmem => by
    have hnd' : a ∉ l ∧ l.Nodup := List.nodup_cons.1 hnd
    by_cases hxa : x = a
    · subst hxa
      simp only [eraseFirstNat, ↓reduceIte]
      refine ⟨hnd'.2, rfl, fun y hy => ⟨List.mem_cons_of_mem x hy, fun heq => hnd'.1 (heq ▸ hy)⟩⟩
    · simp only [eraseFirstNat, hxa, ↓reduceIte, List.mem_cons, List.length_cons] at hmem ⊢
      rcases hmem with hmemEq | hmemTail
      · exact False.elim hmemEq
      · obtain ⟨ihNd, ihLen, ihMem⟩ := eraseFirstNat_spec x hnd'.2 hmemTail
        refine ⟨List.nodup_cons.2 ⟨fun hIn => hnd'.1 (ihMem a hIn).1, ihNd⟩, by omega, fun y hy => ?_⟩
        rcases hy with rfl | hyTail
        · exact ⟨Or.inl rfl, fun heq => hxa heq.symm⟩
        · obtain ⟨hInL, hNe⟩ := ihMem y hyTail
          exact ⟨Or.inr hInL, hNe⟩

/-- Every duplicate-free list of naturals strictly bounded by `m` has length at most `m`. -/
theorem nodup_nat_lt_length_le : ∀ (m : Nat) (l : List Nat),
    l.Nodup → (∀ x ∈ l, x < m) → l.length ≤ m
  | 0, l, _, hlt => by
    cases l with
    | nil => simp
    | cons x _ => exact absurd (hlt x (by simp)) (Nat.not_lt_zero _)
  | m + 1, l, hnd, hlt => by
    by_cases hm : m ∈ l
    · obtain ⟨hndE, hlenE, hmemE⟩ := eraseFirstNat_spec m hnd hm
      have hltE : ∀ x ∈ eraseFirstNat m l, x < m := fun x hx => by
        have h1 := hlt x (hmemE x hx).1
        have h2 := (hmemE x hx).2
        omega
      have ih := nodup_nat_lt_length_le m (eraseFirstNat m l) hndE hltE
      omega
    · have hltM : ∀ x ∈ l, x < m := fun x hx => by
        have h1 := hlt x hx
        have h2 : x ≠ m := fun heq => hm (heq ▸ hx)
        omega
      exact Nat.le_trans (nodup_nat_lt_length_le m l hnd hltM) (Nat.le_succ m)

private theorem trivialNSAImpl_env_inv {n : Nat} {s : KSAEnvState n (Option Nat)}
    (hr : KSAEnvReachable (trivialNSAImpl n) s) :
    ∀ p : Fin n,
      (s.decided p = true → s.proposed p = true) ∧
      (∀ v, s.st p = some v → s.proposed p = true ∧ s.decided p = false) :=
  match hr with
  | .init => fun _ => ⟨(fun h => by cases h), (fun _ h => by simp [trivialNSAImpl] at h)⟩
  | .envPropose p val hr' hfresh => fun q => by
    have ih := trivialNSAImpl_env_inv hr' q
    by_cases hq : q = p
    · subst hq
      have hbool : ∀ (d pr : Bool), (d = true → pr = true) → pr = false → d = false := by
        intro d pr h1 h2; cases d <;> cases pr <;> simp_all
      have hdecB := hbool _ _ ih.1 hfresh
      refine ⟨fun _ => by simp [setAt_self], fun _ _ => ⟨by simp [setAt_self], hdecB⟩⟩
    · simp only [setAt_ne _ _ hq]
      exact ih
  | .envReceive _ pr _ hr' _ _ => fun q => by
    have ih := trivialNSAImpl_env_inv hr' q
    by_cases hq : q = pr
    · subst hq; simpa [trivialNSAImpl, setAt_self] using ih
    · simp only [setAt_ne _ _ hq]; exact ih
  | .envBcastReturn p _ hr' _ => fun q => by
    have ih := trivialNSAImpl_env_inv hr' q
    by_cases hq : q = p
    · subst hq; simpa [trivialNSAImpl, setAt_self] using ih
    · simp only [setAt_ne _ _ hq]; exact ih
  | .envBcastDeliver _ pr _ hr' _ _ => fun q => by
    have ih := trivialNSAImpl_env_inv hr' q
    by_cases hq : q = pr
    · subst hq; simpa [trivialNSAImpl, setAt_self] using ih
    · simp only [setAt_ne _ _ hq]; exact ih
  | .algInternal p _ hr' hstep => fun q => by
    dsimp only [trivialNSAImpl] at hstep
    split at hstep <;> cases hstep
  | .algSend p _ _ _ _ hr' hstep _ => fun q => by
    dsimp only [trivialNSAImpl] at hstep
    split at hstep <;> cases hstep
  | .algBcastInvoke p _ _ hr' hstep _ => fun q => by
    dsimp only [trivialNSAImpl] at hstep
    split at hstep <;> cases hstep
  | .algDecide p _ _ hr' hstep hprop _ => fun q => by
    have ih := trivialNSAImpl_env_inv hr' q
    dsimp only [trivialNSAImpl] at hstep
    split at hstep
    · cases hstep
    · injection hstep with _ hnxt
      by_cases hq : q = p
      · subst hq
        refine ⟨fun _ => hprop, fun v hst => ?_⟩
        dsimp only at hst
        rw [setAt_self, ← hnxt] at hst; cases hst
      · simp only [setAt_ne _ _ hq]; exact ih

private theorem trivialNSAImpl_trace_inv {n : Nat} {ρ : CAMPTrace n}
    {st : Nat → Fin n → Option Nat} {bseq : Nat → Fin n → Nat}
    (hst0 : st 0 = (trivialNSAImpl n).init)
    (hevol : KSAImplStrictEvol (trivialNSAImpl n) ρ st bseq)
    (hone : KSAOneShot ρ) :
    ∀ t (p : Fin n) v, st t p = some v →
      (∃ t' < t, ρ t' = some ⟨p, .ksaPropose 0 v⟩) ∧
      ∀ td < t, ∀ w, ρ td ≠ some ⟨p, .ksaDecide 0 w⟩ := by
  intro t
  induction t with
  | zero => intro p v h; rw [hst0] at h; cases h
  | succ t ih =>
    intro p v h
    have hs := hevol t
    cases hρ : ρ t with
    | none =>
      rw [hρ] at hs; rw [hs.1] at h
      obtain ⟨⟨t', ht', hp'⟩, hnd⟩ := ih p v h
      refine ⟨⟨t', by omega, hp'⟩, fun td htd w heq => ?_⟩
      by_cases htdt : td = t
      · subst htdt; rw [hρ] at heq; cases heq
      · exact hnd td (by omega) w heq
    | some step =>
      rw [hρ] at hs
      rcases step with ⟨q, act⟩
      dsimp only at hs
      by_cases hqp : q = p
      · subst hqp
        cases act with
        | ksaPropose ksa val =>
          obtain ⟨rfl, hst1, _⟩ := hs.2
          dsimp only [trivialNSAImpl] at hst1
          rw [hst1] at h
          cases hprev : st t q with
          | none =>
            rw [hprev] at h; injection h with hv; subst hv
            refine ⟨⟨t, Nat.lt_succ_self t, hρ⟩, fun td htd w heq => ?_⟩
            by_cases htdt : td = t
            · subst htdt; rw [hρ] at heq; cases heq
            · obtain ⟨tp, _, _, htp⟩ := hone.2.2 td q 0 w heq
              have := hone.1 tp t q 0 _ val htp hρ
              omega
          | some u =>
            rw [hprev] at h; injection h with hu; subst hu
            obtain ⟨⟨t', ht', hp'⟩, hnd⟩ := ih q u hprev
            refine ⟨⟨t', by omega, hp'⟩, fun td htd w heq => ?_⟩
            by_cases htdt : td = t
            · subst htdt; rw [hρ] at heq; cases heq
            · exact hnd td (by omega) w heq
        | receive _ _ | bcastReturn _ | bcastDeliver _ _ =>
          rw [hs.2.1] at h
          obtain ⟨⟨t', ht', hp'⟩, hnd⟩ := ih q v h
          refine ⟨⟨t', by omega, hp'⟩, fun td htd w heq => ?_⟩
          by_cases htdt : td = t
          · subst htdt; rw [hρ] at heq; cases heq
          · exact hnd td (by omega) w heq
        | localStep =>
          have hloc := hs.2.2
          simp only [trivialNSAImpl] at hloc
          cases hprev : st t q with
          | none => rw [hprev] at hloc; rw [hloc] at h; cases h
          | some u =>
            rw [hprev] at hloc; rw [hloc, ← hprev] at h
            obtain ⟨⟨t', ht', hp'⟩, hnd⟩ := ih q v h
            refine ⟨⟨t', by omega, hp'⟩, fun td htd w heq => ?_⟩
            by_cases htdt : td = t
            · subst htdt; rw [hρ] at heq; cases heq
            · exact hnd td (by omega) w heq
        | send _ _ =>
          obtain ⟨_, _, hns, _⟩ := hs.2
          dsimp only [trivialNSAImpl] at hns
          split at hns <;> cases hns
        | bcastInvoke _ =>
          obtain ⟨_, _, _, hns, _⟩ := hs.2
          dsimp only [trivialNSAImpl] at hns
          split at hns <;> cases hns
        | ksaDecide _ _ =>
          obtain ⟨_, _, nxt, hns, hst1⟩ := hs.2
          dsimp only [trivialNSAImpl] at hns
          cases hprev : st t q with
          | none => rw [hprev] at hns; cases hns
          | some _ => rw [hprev] at hns; injection hns with _ hnxt; rw [hst1, ← hnxt] at h; cases h
      · rw [(hs.1 p (Ne.symm hqp)).1] at h
        obtain ⟨⟨t', ht', hp'⟩, hnd⟩ := ih p v h
        refine ⟨⟨t', by omega, hp'⟩, fun td htd w heq => ?_⟩
        by_cases htdt : td = t
        · subst htdt; rw [hρ] at heq; injection heq with hsEq
          exact hqp (congrArg CAMPStep.proc hsEq)
        · exact hnd td (by omega) w heq

/-- `trivialNSAImpl n` solves `n`-set-agreement under strict `KSAImpl` execution semantics for
`sendToAllSpec n BMsg` (hence for all broadcast specs, using zero broadcasts). -/
theorem trivialNSAImpl_solves_nSA_strict (n : Nat) :
    SolvesKSAStrict (k := n) (sendToAllSpec n BMsg) (trivialNSAImpl n) := by
  constructor
  · intro s hr p
    refine ⟨fun pay nxt h => ?_, fun val nxt h => ?_⟩
    · dsimp only [trivialNSAImpl] at h; split at h <;> cases h
    · dsimp only [trivialNSAImpl] at h
      cases hs : s.st p with
      | none => rw [hs] at h; cases h
      | some v => rw [hs] at h; injection h; exact (trivialNSAImpl_env_inv hr p).2 v hs
  · intro ρ ⟨_, _, ⟨st, bseq, hst0, _, hevol, hfair, hone⟩, _⟩
    have hval : KSAValidity ρ := by
      intro t p ksa w hdec
      have hs := hevol t; rw [hdec] at hs; dsimp only at hs
      obtain ⟨rfl, _, nxt, hns, _⟩ := hs.2
      dsimp only [trivialNSAImpl] at hns
      cases hst : st t p with
      | none => rw [hst] at hns; cases hns
      | some v =>
        rw [hst] at hns; injection hns with hvw _
        obtain ⟨⟨t', ht', hprop⟩, _⟩ := trivialNSAImpl_trace_inv hst0 hevol hone t p v hst
        exact ⟨t', ht', p, hvw ▸ hprop⟩
    have hagr : KSAAgreement ρ n := by
      intro ksa l hnd hP
      have hsub : ∀ w, KSADecidedVal ρ ksa w → ∃ p : Fin n, ∃ t, ρ t = some ⟨p, .ksaDecide ksa w⟩ :=
        fun _ ⟨t, p, ht⟩ => ⟨p, t, ht⟩
      let procOf : Nat → Nat := fun w =>
        @dite Nat (KSADecidedVal ρ ksa w) (Classical.propDecidable _)
          (fun h => (Classical.choose (hsub w h)).val) (fun _ => 0)
      have hlt : ∀ x ∈ l.map procOf, x < n := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        have hwP : KSADecidedVal ρ ksa w := hP w hw
        dsimp only [procOf]
        split
        · exact (Classical.choose (hsub w hwP)).isLt
        · rename_i hneg; exact absurd hwP hneg
      have hndM : (l.map procOf).Nodup := by
        clear hlt
        induction l with
        | nil => simp
        | cons w ws ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ih hnd.2 (fun u hu => hP u (List.mem_cons_of_mem w hu))⟩
          rw [List.mem_map] at hmem
          obtain ⟨w', hw', heq⟩ := hmem
          have hwP : KSADecidedVal ρ ksa w := hP w (by simp)
          have hwP' : KSADecidedVal ρ ksa w' := hP w' (List.mem_cons_of_mem w hw')
          have hchoose : ∀ u (hu : KSADecidedVal ρ ksa u),
              ∃ t, ρ t = some ⟨Classical.choose (hsub u hu), .ksaDecide ksa u⟩ :=
            fun u hu => Classical.choose_spec (hsub u hu)
          have hpw : procOf w = (Classical.choose (hsub w hwP)).val := by
            dsimp only [procOf]; split
            · rfl
            · rename_i hneg; exact absurd hwP hneg
          have hpw' : procOf w' = (Classical.choose (hsub w' hwP')).val := by
            dsimp only [procOf]; split
            · rfl
            · rename_i hneg; exact absurd hwP' hneg
          rw [hpw', hpw] at heq
          have hpEq : Classical.choose (hsub w' hwP') = Classical.choose (hsub w hwP) := Fin.ext heq
          obtain ⟨tw, htw⟩ := hchoose w hwP
          obtain ⟨tw', htw'⟩ := hchoose w' hwP'
          rw [hpEq] at htw'
          have hteq := hone.2.1 tw tw' (Classical.choose (hsub w hwP)) ksa w w' htw htw'
          subst hteq; rw [htw] at htw'; injection htw' with hs; injection (congrArg CAMPStep.act hs) with _ hww
          exact hnd.1 (hww ▸ hw')
      have hle := nodup_nat_lt_length_le n (l.map procOf) hndM hlt
      simpa [List.length_map] using hle
    have hterm : KSATermination ρ := by
      intro t p ksa v hnf hprop
      have hs0 := hevol t; rw [hprop] at hs0; dsimp only at hs0
      obtain ⟨rfl, hst1, _⟩ := hs0.2
      have hst_prop : st (t + 1) p = some v := by
        rw [hst1]
        cases hprev : st t p with
        | none => simp [trivialNSAImpl]
        | some u =>
          obtain ⟨⟨t', _, hp'⟩, _⟩ := trivialNSAImpl_trace_inv hst0 hevol hone t p u hprev
          have hteq := hone.1 t' t p 0 u v hp' hprop
          omega
      by_cases hdec : ∃ t' > t, ∃ w, ρ t' = some ⟨p, .ksaDecide 0 w⟩
      · exact hdec
      · exfalso
        have hconst : ∀ t₀ ≥ t + 1, st t₀ p = some v := by
          intro t₀ hge
          induction t₀ with
          | zero => omega
          | succ k ih =>
            by_cases hk : k ≥ t + 1
            · have hk_st := ih hk
              have hsk := hevol k
              cases hρk : ρ k with
              | none => rw [hρk] at hsk; rw [hsk.1, hk_st]
              | some sk =>
                rw [hρk] at hsk; rcases sk with ⟨q, act⟩; dsimp only at hsk
                by_cases hqp : q = p
                · subst hqp
                  cases act with
                  | ksaPropose _ val' =>
                    obtain ⟨rfl, _, _⟩ := hsk.2
                    have hteq := hone.1 k t q 0 val' v hρk hprop
                    omega
                  | receive _ _ | bcastReturn _ | bcastDeliver _ _ =>
                    simpa [trivialNSAImpl, hk_st] using hsk.2.1
                  | localStep =>
                    have hloc := hsk.2.2
                    simp only [trivialNSAImpl] at hloc
                    rw [hk_st] at hloc; exact hloc
                  | send _ _ =>
                    obtain ⟨_, _, hns, _⟩ := hsk.2
                    dsimp only [trivialNSAImpl] at hns; rw [hk_st] at hns; cases hns
                  | bcastInvoke _ =>
                    obtain ⟨_, _, _, hns, _⟩ := hsk.2
                    dsimp only [trivialNSAImpl] at hns; rw [hk_st] at hns; cases hns
                  | ksaDecide ksa' w' =>
                    obtain ⟨rfl, _, _, _, _⟩ := hsk.2
                    exact absurd ⟨k, by omega, w', hρk⟩ hdec
                · rw [(hsk.1 p (Ne.symm hqp)).1, hk_st]
            · have : k = t := by omega
              subst this; exact hst_prop
        obtain ⟨t', ht', s', hρt', hp', hact⟩ :=
          hfair (t + 1) p hnf (fun t₀ hge => by rw [hconst t₀ hge]; rfl)
        rcases s' with ⟨q, act⟩; dsimp only at hp'; subst hp'
        cases act with
        | localStep =>
          dsimp only at hact
          rw [hconst t' ht'] at hact; cases hact
        | send _ _ =>
          have hst' := hevol t'; rw [hρt'] at hst'; obtain ⟨_, _, hns, _⟩ := hst'.2
          dsimp only [trivialNSAImpl] at hns; rw [hconst t' ht'] at hns; cases hns
        | bcastInvoke _ =>
          have hst' := hevol t'; rw [hρt'] at hst'; obtain ⟨_, _, _, hns, _⟩ := hst'.2
          dsimp only [trivialNSAImpl] at hns; rw [hconst t' ht'] at hns; cases hns
        | ksaDecide ksa' w' =>
          have hst' := hevol t'; rw [hρt'] at hst'; obtain ⟨rfl, _, _, _, _⟩ := hst'.2
          exact hdec ⟨t', by omega, w', hρt'⟩
        | ksaPropose _ _ | receive _ _ | bcastReturn _ | bcastDeliver _ _ => exact hact
    exact ⟨hval, hagr, hterm⟩

private def cheatNSATrace : CAMPTrace 1
  | 0 => some ⟨0, .localStep⟩
  | 1 => some ⟨0, .ksaPropose 0 1⟩
  | 2 => some ⟨0, .ksaDecide 0 99⟩
  | _ => some ⟨0, .localStep⟩

private def cheatNSASt : Nat → Fin 1 → Option Nat
  | 0 => fun _ => none
  | 1 => fun _ => some 99
  | 2 => fun _ => some 99
  | _ => fun _ => none

/-- Witness exposing the `.localStep` state-teleportation gap in unguarded `WellFormedKSAImpl`:
`trivialNSAImpl 1` satisfies `SolvesKSAStrict` for `sendToAllSpec 1 BMsg`, yet fails weak
`SolvesKSA` via an unproposed `.localStep` state jump at `t = 0`. -/
theorem p2_ksa_strict_vs_weak :
    SolvesKSAStrict (k := 1) (sendToAllSpec 1 BMsg) (trivialNSAImpl 1) ∧
      ¬ SolvesKSA (k := 1) (sendToAllSpec 1 BMsg) (trivialNSAImpl 1) := by
  refine ⟨trivialNSAImpl_solves_nSA_strict 1, fun hweak => ?_⟩
  have hebNone : ∀ t, (extractBTrace cheatNSATrace).steps t = none := by
    intro t
    rcases t with _ | _ | _ | t <;> rfl
  have hadm : AdmissibleKSAImplRun (sendToAllSpec 1 BMsg) (trivialNSAImpl 1) cheatNSATrace := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro t _ _ _ h; rcases t with _ | _ | _ | _ <;> cases h
    · intro t₁ t₂ _ _ _ _ h₁; rcases t₁ with _ | _ | _ | _ <;> cases h₁
    · intro t _ _ _ _ h; rcases t with _ | _ | _ | _ <;> cases h
    · refine ⟨(fun _ _ _ _ h => by rw [hebNone] at h; cases h),
        (fun _ _ _ _ _ _ h => by rw [hebNone] at h; cases h),
        (fun _ _ _ _ h => by rw [hebNone] at h; cases h),
        (fun _ _ _ _ _ _ h => by rw [hebNone] at h; cases h),
        ⟨(fun _ _ _ _ _ h => by rw [hebNone] at h; cases h),
         (fun _ _ _ _ h => by rw [hebNone] at h; cases h),
         (fun _ _ _ h => by rw [hebNone] at h; cases h),
         (fun _ _ _ _ _ _ _ h => by rw [hebNone] at h; cases h)⟩⟩
    · refine ⟨cheatNSASt, fun _ _ => 0, rfl, rfl, fun t => ?_, fun t p _ hne => ?_, ?_⟩
      · rcases t with _ | _ | _ | t
        · refine ⟨fun q hq => absurd (Fin.ext (by omega)) hq, ?_⟩
          refine ⟨rfl, fun hm => by simp [cheatNSASt, trivialNSAImpl] at hm⟩
        · refine ⟨fun q hq => absurd (Fin.ext (by omega)) hq, ?_⟩
          exact ⟨rfl, rfl, rfl⟩
        · refine ⟨fun q hq => absurd (Fin.ext (by omega)) hq, ?_⟩
          exact ⟨rfl, rfl, none, rfl, rfl⟩
        · refine ⟨fun q hq => absurd (Fin.ext (by omega)) hq, ?_⟩
          refine ⟨rfl, fun hm => by simp [cheatNSASt, trivialNSAImpl] at hm⟩
      · have hp0 : p = 0 := Fin.ext (by omega); subst hp0
        rcases t with _ | _ | _ | t
        · exact ⟨2, by omega, ⟨0, .ksaDecide 0 99⟩, rfl, rfl, trivial⟩
        · exact ⟨2, by omega, ⟨0, .ksaDecide 0 99⟩, rfl, rfl, trivial⟩
        · exact ⟨2, by omega, ⟨0, .ksaDecide 0 99⟩, rfl, rfl, trivial⟩
        · have h3 := hne (t + 3) (Nat.le_refl _)
          simp [cheatNSASt, trivialNSAImpl] at h3
      · refine ⟨fun t₁ t₂ _ _ _ _ h₁ h₂ => ?_, fun t₁ t₂ _ _ _ _ h₁ h₂ => ?_,
          fun t _ _ _ h => ?_⟩
        · rcases t₁ with _ | _ | _ | _ <;> rcases t₂ with _ | _ | _ | _ <;>
            simp [cheatNSATrace] at h₁ h₂; rfl
        · rcases t₁ with _ | _ | _ | _ <;> rcases t₂ with _ | _ | _ | _ <;>
            simp [cheatNSATrace] at h₁ h₂; rfl
        · rcases t with _ | _ | _ | _ <;> simp [cheatNSATrace] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨1, by omega, 1, rfl⟩
    · intro t₁ t₂ _ _ _ _ _ h₁; rcases t₁ with _ | _ | _ | _ <;> cases h₁
  have hval := (hweak.2 cheatNSATrace hadm).1
  obtain ⟨tp, htp, q, hprop⟩ := hval 2 0 0 99 rfl
  rcases tp with _ | _ | tp
  · cases hprop
  · simp [cheatNSATrace] at hprop
  · omega

end StrictKSASemantics

section ExtendPairsInj

/-- Look up the target message assigned to `m` in an association list `pairs`. -/
def lookupTarget (m : BMsg) : List (BMsg × BMsg) → Option BMsg
  | [] => none
  | (s, t) :: rest => if s == m then some t else lookupTarget m rest

/-- Look up the unique target message in `pairs` whose `.id` matches `mid`. -/
def lookupTargetById (mid : Nat) : List (BMsg × BMsg) → Option BMsg
  | [] => none
  | (_, t) :: rest => if t.id == mid then some t else lookupTargetById mid rest

/-- Total injective endofunction extending any partial bijection `pairs : List (BMsg × BMsg)` whose
sources are distinct and whose targets have distinct `.id` fields. -/
def extendPairsInj (pairs : List (BMsg × BMsg)) (m : BMsg) : BMsg :=
  match lookupTarget m pairs with
  | some t => t
  | none =>
    match lookupTargetById m.id pairs with
    | some t => ⟨m.id, skipNat t.payload m.payload⟩
    | none => m

private theorem lookupTarget_spec (m : BMsg) : ∀ pairs : List (BMsg × BMsg),
    (∀ t, lookupTarget m pairs = some t → (m, t) ∈ pairs) ∧
    (lookupTarget m pairs = none → ∀ t, (m, t) ∉ pairs)
  | [] => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | (s, u) :: rest => by
    have ⟨ihS, ihN⟩ := lookupTarget_spec m rest
    dsimp only [lookupTarget]
    by_cases hsm : s = m
    · subst hsm
      have hbeq : (s == s) = true := by
        cases s with | mk id pay => simp [BEq.beq]
      simp only [hbeq]
      exact ⟨(fun t ht => by injection ht with h; subst h; simp),
        (fun h _ => by cases h)⟩
    · have hbeq : (s == m) = false := by
        cases hb : s == m with
        | false => rfl
        | true =>
          exfalso; apply hsm
          cases s; cases m; simp [BEq.beq] at hb; obtain ⟨rfl, rfl⟩ := hb; rfl
      simp only [hbeq]
      refine ⟨fun t ht => List.mem_cons_of_mem _ (ihS t ht), fun hn t hmem => ?_⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | hTail
      · injection hEq with h1; exact hsm h1.symm
      · exact ihN hn t hTail

private theorem lookupTargetById_spec (mid : Nat) : ∀ pairs : List (BMsg × BMsg),
    (∀ t, lookupTargetById mid pairs = some t →
      t.id = mid ∧ ∃ s, (s, t) ∈ pairs) ∧
    (lookupTargetById mid pairs = none → ∀ s t, (s, t) ∈ pairs → t.id ≠ mid)
  | [] => ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | (s, u) :: rest => by
    have ⟨ihS, ihN⟩ := lookupTargetById_spec mid rest
    dsimp only [lookupTargetById]
    by_cases hid : u.id = mid
    · subst hid
      simp only [beq_self_eq_true]
      exact ⟨(fun t ht => by injection ht with h; subst h; exact ⟨rfl, s, by simp⟩),
        (fun h => by cases h)⟩
    · have hbeq : (u.id == mid) = false := beq_false_of_ne hid
      simp only [hbeq]
      refine ⟨fun t ht => let ⟨h1, s', h2⟩ := ihS t ht; ⟨h1, s', List.mem_cons_of_mem _ h2⟩,
        fun hn s' t' hmem heq => ?_⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | hTail
      · injection hEq with _ h2; subst h2; exact hid heq
      · exact ihN hn s' t' hTail heq

/-- `extendPairsInj pairs` agrees with `pairs` on every source message when source keys are `Nodup`. -/
theorem extendPairsInj_mem {pairs : List (BMsg × BMsg)}
    (hsrc : (pairs.map Prod.fst).Nodup) {s t : BMsg} (hmem : (s, t) ∈ pairs) :
    extendPairsInj pairs s = t := by
  dsimp only [extendPairsInj]
  cases hl : lookupTarget s pairs with
  | none => exact absurd hmem ((lookupTarget_spec s pairs).2 hl t)
  | some t' =>
    have hmem' := (lookupTarget_spec s pairs).1 t' hl
    clear hl
    induction pairs with
    | nil => cases hmem
    | cons p rest ih =>
      rcases p with ⟨s₀, t₀⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hsrc
      simp only [List.mem_cons] at hmem hmem'
      rcases hmem with h1 | h1 <;> rcases hmem' with h2 | h2
      · injection h1 with _ ht1; injection h2 with _ ht2; rw [ht2, ht1]
      · injection h1 with hs1 _; subst hs1; exact absurd ⟨(s, t'), h2, rfl⟩ hsrc.1
      · injection h2 with hs2 _; subst hs2; exact absurd ⟨(s, t), h1, rfl⟩ hsrc.1
      · exact ih hsrc.2 h1 h2

/-- `extendPairsInj pairs` is globally injective on all `BMsg` whenever target IDs are `Nodup`. -/
theorem extendPairsInj_inj {pairs : List (BMsg × BMsg)}
    (htgt : (pairs.map (fun p => p.2.id)).Nodup) :
    ∀ a b : BMsg, extendPairsInj pairs a = extendPairsInj pairs b → a = b := by
  have htgt_uniq : ∀ {s₁ t₁ s₂ t₂}, (s₁, t₁) ∈ pairs → (s₂, t₂) ∈ pairs →
      t₁.id = t₂.id → s₁ = s₂ ∧ t₁ = t₂ := by
    intro s₁ t₁ s₂ t₂ h1 h2 heq
    induction pairs with
    | nil => cases h1
    | cons p rest ih =>
      rcases p with ⟨s₀, t₀⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at htgt
      simp only [List.mem_cons] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · injection h1a with ha1 hb1; injection h2a with ha2 hb2; exact ⟨ha1.trans ha2.symm, hb1.trans hb2.symm⟩
      · injection h1a with _ hb1; subst hb1
        exact absurd ⟨(s₂, t₂), h2b, heq.symm⟩ htgt.1
      · injection h2a with _ hb2; subst hb2
        exact absurd ⟨(s₁, t₁), h1b, heq⟩ htgt.1
      · exact ih htgt.2 h1b h2b
  intro a b hab
  dsimp only [extendPairsInj] at hab
  cases hla : lookupTarget a pairs with
  | some ta =>
    have haMem := (lookupTarget_spec a pairs).1 ta hla
    rw [hla] at hab
    cases hlb : lookupTarget b pairs with
    | some tb =>
      have hbMem := (lookupTarget_spec b pairs).1 tb hlb
      rw [hlb] at hab; dsimp only at hab
      exact (htgt_uniq haMem hbMem (congrArg (fun m : BMsg => m.id) hab)).1
    | none =>
      rw [hlb] at hab; dsimp only at hab
      cases hidb : lookupTargetById b.id pairs with
      | some tb' =>
        obtain ⟨hidEq, sb', hsb'⟩ := (lookupTargetById_spec b.id pairs).1 tb' hidb
        rw [hidb] at hab; dsimp only at hab
        have hIdEq := congrArg (fun m : BMsg => m.id) hab; dsimp only at hIdEq
        have htbEq : tb' = ta := (htgt_uniq hsb' haMem (hidEq.trans hIdEq.symm)).2
        have hPay := congrArg (fun m : BMsg => m.payload) hab; dsimp only at hPay
        rw [htbEq] at hPay
        exact absurd hPay.symm (skipNat_ne _ _)
      | none =>
        rw [hidb] at hab; dsimp only at hab
        exact absurd (congrArg (fun m : BMsg => m.id) hab)
          ((lookupTargetById_spec b.id pairs).2 hidb a ta haMem)
  | none =>
    rw [hla] at hab
    cases hlb : lookupTarget b pairs with
    | some tb =>
      have hbMem := (lookupTarget_spec b pairs).1 tb hlb
      rw [hlb] at hab; dsimp only at hab
      cases hida : lookupTargetById a.id pairs with
      | some ta' =>
        obtain ⟨hidEq, sa', hsa'⟩ := (lookupTargetById_spec a.id pairs).1 ta' hida
        rw [hida] at hab; dsimp only at hab
        have hIdEq := congrArg (fun m : BMsg => m.id) hab; dsimp only at hIdEq
        have htaEq : ta' = tb := (htgt_uniq hsa' hbMem (hidEq.trans hIdEq)).2
        have hPay := congrArg (fun m : BMsg => m.payload) hab; dsimp only at hPay
        rw [htaEq] at hPay
        exact absurd hPay (skipNat_ne _ _)
      | none =>
        rw [hida] at hab; dsimp only at hab
        exact absurd (congrArg (fun m : BMsg => m.id) hab).symm
          ((lookupTargetById_spec a.id pairs).2 hida b tb hbMem)
    | none =>
      rw [hlb] at hab
      cases hida : lookupTargetById a.id pairs with
      | some ta' =>
        obtain ⟨hidEqA, sa', hsa'⟩ := (lookupTargetById_spec a.id pairs).1 ta' hida
        rw [hida] at hab
        cases hidb : lookupTargetById b.id pairs with
        | some tb' =>
          obtain ⟨hidEqB, sb', hsb'⟩ := (lookupTargetById_spec b.id pairs).1 tb' hidb
          rw [hidb] at hab; dsimp only at hab
          have hIdEq := congrArg (fun m : BMsg => m.id) hab; dsimp only at hIdEq
          have htaEq : ta' = tb' :=
            (htgt_uniq hsa' hsb' (hidEqA.trans (hIdEq.trans hidEqB.symm))).2
          subst htaEq
          have hPay0 := congrArg (fun m : BMsg => m.payload) hab; dsimp only at hPay0
          have hPay : a.payload = b.payload := skipNat_inj ta'.payload hPay0
          cases a; cases b; dsimp only at hIdEq hPay; subst hIdEq hPay; rfl
        | none =>
          rw [hidb] at hab; dsimp only at hab
          have hIdEq := congrArg (fun m : BMsg => m.id) hab; dsimp only at hIdEq
          exact absurd (hidEqA.trans hIdEq)
            ((lookupTargetById_spec b.id pairs).2 hidb sa' ta' hsa')
      | none =>
        rw [hida] at hab
        cases hidb : lookupTargetById b.id pairs with
        | some tb' =>
          obtain ⟨hidEqB, sb', hsb'⟩ := (lookupTargetById_spec b.id pairs).1 tb' hidb
          rw [hidb] at hab; dsimp only at hab
          have hIdEq := congrArg (fun m : BMsg => m.id) hab; dsimp only at hIdEq
          exact absurd (hidEqB.trans hIdEq.symm)
            ((lookupTargetById_spec a.id pairs).2 hida sb' tb' hsb')
        | none => rw [hidb] at hab; exact hab

end ExtendPairsInj

end PNP.GayMP24SoloTraceAndStrictCore
