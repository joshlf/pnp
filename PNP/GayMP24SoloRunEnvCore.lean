/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24NSoloLemma14Theorem
import PNP.GayMP24SoloTraceAndStrictCore
import PNP.GayMP24SyncWrapAndP2PFreeCore
import PNP.GayMP24SoloLockstepReductionCore

/-!
# Deterministic Solo Runs of `k`-Set-Agreement Algorithms

Helper core for Section 4.3 of Gay–Mostéfaoui–Perrin (OPODIS 2024, LIPIcs Vol. 324 Art. 21,
`doi:10.4230/LIPIcs.OPODIS.2024.21`):

1. **Per-process replay (`filterStepsRange`, `ksaProcStep`, `ksaRunProcSteps`):** recomputes the
   local state and broadcast counter of a process by folding its own steps.
2. **Environment reconstruction (`ksaTraceEnv`, `ksaTraceEnv_spec`):** builds a reachable
   `KSAEnvState` summarizing any execution prefix.
3. **Deterministic solo runs (`soloATrace`):** a single process proposes, runs `A` alone, and
   completes each broadcast in lockstep (invoke, then self-delivery and return in the order fixed
   by `deliverFirst`). Its broadcast trace is stutter-equivalent to a solo lockstep trace
   (`soloA_admissible_btrace`), so a strict `k`-set-agreement algorithm decides its own proposal
   (`soloA_terminates`).
-/

set_option autoImplicit false

namespace PNP.GayMP24SoloRunEnvCore

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24AdversarialSchedulerCore
open PNP.GayMP24NSoloExistenceCore
open PNP.GayMP24NSoloLemma14Core
open PNP.GayMP24GammaPlusAdmissibleCore
open PNP.GayMP24NSoloLemma14Theorem
open PNP.GayMP24SoloTraceAndStrictCore
open PNP.GayMP24SyncWrapAndP2PFreeCore
open PNP.GayMP24SoloLockstepReductionCore

/-! ## Section 3: Deterministic Solo `A` Runs, Trace Simulation, and Chronological Message Ordering -/

section SoloARunAndHelpers

/-- Filter the active steps of `ρ` on ticks `t` with `a ≤ t ≤ b`. -/
def filterStepsRange {n : Nat} (ρ : CAMPTrace n) (a b : Nat) : List (CAMPStep n) :=
  if b < a then []
  else (List.range (b + 1 - a)).filterMap fun d => ρ (a + d)

/-- An inverted tick range `b < a` yields no steps. -/
theorem filterStepsRange_lt {n : Nat} (ρ : CAMPTrace n) {a b : Nat} (h : b < a) :
    filterStepsRange ρ a b = [] := by
  simp [filterStepsRange, h]

/-- A singleton tick range `[a, a]` yields the step at `a`, if any. -/
theorem filterStepsRange_eq_self {n : Nat} (ρ : CAMPTrace n) (a : Nat) :
    filterStepsRange ρ a a = match ρ a with | none => [] | some s => [s] := by
  simp only [filterStepsRange, Nat.lt_irrefl, ↓reduceIte, Nat.add_sub_cancel_left,
    List.range_one, List.filterMap_cons, List.filterMap_nil, Nat.add_zero]
  cases ρ a <;> rfl

/-- Split a tick range `[a, b]` at an intermediate tick `m`. -/
theorem filterStepsRange_split {n : Nat} (ρ : CAMPTrace n) {a m b : Nat}
    (ham : a ≤ m + 1) (hmb : m ≤ b) :
    filterStepsRange ρ a b = filterStepsRange ρ a m ++ filterStepsRange ρ (m + 1) b := by
  by_cases hab : b < a
  · rw [filterStepsRange_lt ρ hab, filterStepsRange_lt ρ (by omega),
      filterStepsRange_lt ρ (by omega), List.nil_append]
  · by_cases ham' : a ≤ m
    · by_cases hmb' : m + 1 ≤ b
      · have hlen : b + 1 - a = (m + 1 - a) + (b + 1 - (m + 1)) := by omega
        simp only [filterStepsRange, hab, ↓reduceIte, show ¬ (m < a) by omega,
          show ¬ (b < m + 1) by omega]
        rw [hlen, List.range_add, List.filterMap_append, List.filterMap_map]
        congr 2; funext d
        simp [show a + (m + 1 - a + d) = m + 1 + d by omega]
      · have hbm : m = b := by omega
        rw [filterStepsRange_lt ρ (a := m + 1) (b := b) (by omega), List.append_nil, hbm]
    · have hm1 : m + 1 = a := by omega
      rw [filterStepsRange_lt ρ (a := a) (b := m) (by omega), List.nil_append, hm1]

/-- Extend a tick range `[a, b]` by the step at tick `b + 1`. -/
theorem filterStepsRange_succ_right {n : Nat} (ρ : CAMPTrace n) {a b : Nat}
    (hab : a ≤ b + 1) :
    filterStepsRange ρ a (b + 1) =
      filterStepsRange ρ a b ++ match ρ (b + 1) with | none => [] | some s => [s] := by
  rw [filterStepsRange_split ρ hab (Nat.le_succ b), filterStepsRange_eq_self]

/-- Membership in `filterStepsRange ρ a b` means occurring at some tick in `[a, b]`. -/
theorem mem_filterStepsRange_iff {n : Nat} {ρ : CAMPTrace n} {a b : Nat}
    {s : CAMPStep n} :
    s ∈ filterStepsRange ρ a b ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ ρ t = some s := by
  dsimp only [filterStepsRange]
  by_cases hlt : b < a
  · simp only [hlt, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨t, h1, h2, _⟩; omega
  · simp only [hlt, ↓reduceIte, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨d, hd, hρ⟩
      exact ⟨a + d, by omega, by omega, hρ⟩
    · rintro ⟨t, h1, h2, hρ⟩
      exact ⟨t - a, by omega, by simpa [show a + (t - a) = t by omega] using hρ⟩

/-- Single-process deterministic state and broadcast-sequence transition on one `CAMPStep n`. -/
def ksaProcStep {n : Nat} (A : KSAImpl n) (p : Fin n) (sb : A.State × Nat)
    (step : CAMPStep n) : A.State × Nat :=
  if step.proc ≠ p then sb
  else match step.act with
    | .ksaPropose _ val => (A.onPropose p sb.1 val, sb.2)
    | .receive sender msg => (A.onReceive p sb.1 sender msg, sb.2)
    | .bcastReturn m => (A.onBcastReturn p sb.1 m, sb.2)
    | .bcastDeliver sender m => (A.onBcastDeliver p sb.1 sender m, sb.2)
    | .localStep =>
      match A.nextStep p sb.1 with
      | .internal nxt => (nxt, sb.2)
      | _ => sb
    | .send _ _ =>
      match A.nextStep p sb.1 with
      | .send _ _ nxt => (nxt, sb.2)
      | _ => sb
    | .bcastInvoke _ =>
      match A.nextStep p sb.1 with
      | .bcastInvoke _ nxt => (nxt, sb.2 + 1)
      | _ => sb
    | .ksaDecide _ _ =>
      match A.nextStep p sb.1 with
      | .decide _ nxt => (nxt, sb.2)
      | _ => sb

/-- Fold `ksaProcStep` over a finite step list for process `p`. -/
def ksaRunProcSteps {n : Nat} (A : KSAImpl n) (p : Fin n)
    (steps : List (CAMPStep n)) : A.State × Nat :=
  steps.foldl (ksaProcStep A p) (A.init p, 0)

/-- `ksaRunProcSteps` over an appended list folds the suffix from the prefix result. -/
theorem ksaRunProcSteps_append {n : Nat} (A : KSAImpl n) (p : Fin n)
    (xs ys : List (CAMPStep n)) :
    ksaRunProcSteps A p (xs ++ ys) = ys.foldl (ksaProcStep A p) (ksaRunProcSteps A p xs) :=
  List.foldl_append

/-- Folding `ksaProcStep A p` ignores steps of processes other than `p`. -/
theorem ksaRunProcSteps_filter_eq {n : Nat} (A : KSAImpl n) (p : Fin n) :
    ∀ (steps : List (CAMPStep n)) (init : A.State × Nat),
      steps.foldl (ksaProcStep A p) init =
        (steps.filter fun s => decide (s.proc = p)).foldl (ksaProcStep A p) init
  | [], _ => rfl
  | s :: rest, init => by
    by_cases hp : s.proc = p
    · simp only [List.foldl_cons, List.filter_cons, hp, decide_true, ↓reduceIte]
      exact ksaRunProcSteps_filter_eq A p rest (ksaProcStep A p init s)
    · simp only [List.foldl_cons, List.filter_cons, hp, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      have hid : ksaProcStep A p init s = init := by simp [ksaProcStep, hp]
      rw [hid]
      exact ksaRunProcSteps_filter_eq A p rest init

/-- Under `KSAImplStrictEvol`, the state and broadcast counter of `p` at tick `t` equal the
fold of `ksaProcStep A p` over all steps strictly before `t`. -/
theorem ksaRunProcSteps_of_evol {n : Nat} {A : KSAImpl n} {ρ : CAMPTrace n}
    {st : Nat → Fin n → A.State} {bseq : Nat → Fin n → Nat}
    (hst0 : st 0 = A.init) (hbseq0 : bseq 0 = fun _ => 0)
    (hevol : KSAImplStrictEvol A ρ st bseq) (p : Fin n) (t : Nat) :
    (st t p, bseq t p) =
      match t with
      | 0 => (A.init p, 0)
      | u + 1 => ksaRunProcSteps A p (filterStepsRange ρ 0 u) := by
  induction t with
  | zero => rw [hst0, hbseq0]
  | succ u ih =>
    have hev := hevol u
    let prev : List (CAMPStep n) := match u with
      | 0 => []
      | v + 1 => filterStepsRange ρ 0 v
    have hpre : filterStepsRange ρ 0 u =
        prev ++ (match ρ u with | none => [] | some s => [s]) := by
      cases u with
      | zero => simp [prev, filterStepsRange_eq_self]
      | succ v => exact filterStepsRange_succ_right ρ (Nat.zero_le _)
    have hprev : (st u p, bseq u p) = prev.foldl (ksaProcStep A p) (A.init p, 0) := by
      cases u with
      | zero => simp [prev, hst0, hbseq0]
      | succ v => exact ih
    simp only [ksaRunProcSteps]
    rw [hpre, List.foldl_append, ← hprev]
    cases hρ : ρ u with
    | none =>
      rw [hρ] at hev; dsimp only at hev
      exact Prod.ext (congrFun hev.1 p) (congrFun hev.2 p)
    | some s =>
      rw [hρ] at hev; dsimp only at hev
      simp only [List.foldl_cons, List.foldl_nil, ksaProcStep]
      by_cases hqp : s.proc = p
      · have hne : ¬ (s.proc ≠ p) := fun h => h hqp
        simp only [hne, ↓reduceIte]
        subst hqp
        rcases s with ⟨q, act⟩
        cases act with
        | ksaPropose _ val => obtain ⟨_, h1, h2⟩ := hev.2; exact Prod.ext h1 h2
        | receive sender msg => obtain ⟨h1, h2⟩ := hev.2; exact Prod.ext h1 h2
        | bcastReturn m => obtain ⟨h1, h2⟩ := hev.2; exact Prod.ext h1 h2
        | bcastDeliver sender m => obtain ⟨h1, h2⟩ := hev.2; exact Prod.ext h1 h2
        | localStep =>
          obtain ⟨h2, h1⟩ := hev.2
          cases hns : A.nextStep q (st u q) <;>
            (simp [hns] at h1; exact Prod.ext h1 h2)
        | send to msg =>
          obtain ⟨h2, nxt, hns, h1⟩ := hev.2
          simp only [hns]; exact Prod.ext h1 h2
        | bcastInvoke msg =>
          obtain ⟨_, h2, nxt, hns, h1⟩ := hev.2
          simp only [hns]; exact Prod.ext h1 h2
        | ksaDecide _ val =>
          obtain ⟨_, h2, nxt, hns, h1⟩ := hev.2
          simp only [hns]; exact Prod.ext h1 h2
      · simp only [hqp, ne_eq, not_false_eq_true, ↓reduceIte]
        exact Prod.ext (hev.1 p (Ne.symm hqp)).1 (hev.1 p (Ne.symm hqp)).2

/-- General `KSAEnvState` trajectory for any `CAMPTrace` (supporting P2P `send`/`receive`). -/
def ksaTraceEnv {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n) (st : Nat → Fin n → A.State) :
    Nat → KSAEnvState n A.State
  | 0 =>
    { st := A.init, bseq := fun _ => 0, proposed := fun _ => false,
      decided := fun _ => false, openInv := fun _ => none,
      bInvoked := [], bDelivered := [], sent := [], sentIds := [], recvdIds := [] }
  | t + 1 =>
    let s := ksaTraceEnv A ρ st t
    match ρ t with
    | none => s
    | some step =>
      let p := step.proc
      match step.act with
      | .ksaPropose _ val =>
        { s with
          st := setAt s.st p (A.onPropose p (s.st p) val)
          proposed := setAt s.proposed p true }
      | .receive sender msg =>
        { s with
          st := setAt s.st p (A.onReceive p (s.st p) sender msg)
          recvdIds := msg.id :: s.recvdIds }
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
      | .send to msg =>
        match A.nextStep p (s.st p) with
        | .send _ _ nxt =>
          { s with
            st := setAt s.st p nxt
            sent := (p, to, msg) :: s.sent
            sentIds := msg.id :: s.sentIds }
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

/-- Under the stated trace discipline, `ksaTraceEnv` is a reachable environment state whose
components summarize exactly the steps of `ρ` before each tick. -/
theorem ksaTraceEnv_spec {n : Nat} {A : KSAImpl n} {ρ : CAMPTrace n}
    (hsr : SRAdmissible ρ)
    (hsendIdUniq : ∀ t₁ t₂ p₁ p₂ to₁ to₂ m₁ m₂,
      ρ t₁ = some ⟨p₁, .send to₁ m₁⟩ → ρ t₂ = some ⟨p₂, .send to₂ m₂⟩ →
      m₁.id = m₂.id → t₁ = t₂)
    (hbcVal : BCValidity (extractBTrace ρ)) (hbcNoDup : BCNoDuplication (extractBTrace ρ))
    (hbwf : BWellFormed (extractBTrace ρ))
    (honeProp : ∀ t₁ t₂ p ksa v₁ v₂,
      ρ t₁ = some ⟨p, .ksaPropose ksa v₁⟩ →
      ρ t₂ = some ⟨p, .ksaPropose ksa v₂⟩ → t₁ = t₂)
    (hpropBeforeDec : ∀ t p ksa w, ρ t = some ⟨p, .ksaDecide ksa w⟩ →
      ∃ t' < t, ∃ v, ρ t' = some ⟨p, .ksaPropose ksa v⟩)
    (hdecOrSafe : KSAImplClientSafe A ∨
      (∀ t₁ t₂ p ksa w₁ w₂,
        ρ t₁ = some ⟨p, .ksaDecide ksa w₁⟩ →
        ρ t₂ = some ⟨p, .ksaDecide ksa w₂⟩ → t₁ = t₂))
    (st : Nat → Fin n → A.State) (bseq : Nat → Fin n → Nat)
    (hst0 : st 0 = A.init) (hbseq0 : bseq 0 = fun _ => 0)
    (hevol : KSAImplStrictEvol A ρ st bseq) :
    ∀ t,
      KSAEnvReachable A (ksaTraceEnv A ρ st t) ∧
      (ksaTraceEnv A ρ st t).st = st t ∧
      (ksaTraceEnv A ρ st t).bseq = bseq t ∧
      (∀ p, (ksaTraceEnv A ρ st t).proposed p = true ↔
        ∃ t' < t, ∃ v, ρ t' = some ⟨p, .ksaPropose 0 v⟩) ∧
      (∀ p, (ksaTraceEnv A ρ st t).decided p = true ↔
        ∃ t' < t, ∃ w, ρ t' = some ⟨p, .ksaDecide 0 w⟩) ∧
      (∀ p m, (ksaTraceEnv A ρ st t).openInv p = some m ↔
        ∃ t_inv < t, ρ t_inv = some ⟨p, .bcastInvoke m⟩ ∧
          ∀ tr, t_inv < tr → tr < t → ρ tr ≠ some ⟨p, .bcastReturn m⟩) ∧
      (∀ p m, (p, m) ∈ (ksaTraceEnv A ρ st t).bInvoked ↔
        ∃ t' < t, ρ t' = some ⟨p, .bcastInvoke m⟩) ∧
      (∀ pr mid, (pr, mid) ∈ (ksaTraceEnv A ρ st t).bDelivered ↔
        ∃ t' < t, ∃ ps pay, ρ t' = some ⟨pr, .bcastDeliver ps ⟨mid, pay⟩⟩) ∧
      (∀ ps pr msg, (ps, pr, msg) ∈ (ksaTraceEnv A ρ st t).sent ↔
        ∃ t' < t, ρ t' = some ⟨ps, .send pr msg⟩) ∧
      (∀ sid, sid ∈ (ksaTraceEnv A ρ st t).sentIds ↔
        ∃ t' < t, ∃ ps pr pay, ρ t' = some ⟨ps, .send pr ⟨sid, pay⟩⟩) ∧
      (∀ rid, rid ∈ (ksaTraceEnv A ρ st t).recvdIds ↔
        ∃ t' < t, ∃ pr ps pay, ρ t' = some ⟨pr, .receive ps ⟨rid, pay⟩⟩) := by
  have hbseq_mono : ∀ p t₁ t₂, t₁ ≤ t₂ → bseq t₁ p ≤ bseq t₂ p := by
    intro p t₁ t₂ hle
    induction t₂ with
    | zero => rw [show t₁ = 0 by omega]; exact Nat.le_refl _
    | succ t ih =>
      by_cases hlt : t₁ ≤ t
      · have hs := hevol t
        have hstep : bseq t p ≤ bseq (t + 1) p := by
          cases hρ : ρ t with
          | none => rw [hρ] at hs; rw [hs.2]; exact Nat.le_refl _
          | some s =>
            rw [hρ] at hs; rcases s with ⟨q, act⟩; dsimp only at hs
            by_cases hp : q = p
            · subst hp
              cases act with
              | ksaPropose _ _ => rw [hs.2.2.2]; exact Nat.le_refl _
              | receive _ _ | bcastReturn _ | bcastDeliver _ _ =>
                rw [hs.2.2]; exact Nat.le_refl _
              | localStep | send _ _ => rw [hs.2.1]; exact Nat.le_refl _
              | bcastInvoke _ => rw [hs.2.2.1]; omega
              | ksaDecide _ _ => rw [hs.2.2.1]; exact Nat.le_refl _
            · rw [(hs.1 p (Ne.symm hp)).2]; exact Nat.le_refl _
        exact Nat.le_trans (ih hlt) hstep
      · rw [show t₁ = t + 1 by omega]; exact Nat.le_refl _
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
      have hb1 := s₁.2.2.1; omega
    · by_cases hgt : t₂ < t₁
      · have hm := hbseq_mono p₁ (t₂ + 1) t₁ (by omega)
        have hb2 := s₂.2.2.1; omega
      · omega
  intro t
  induction t with
  | zero =>
    refine ⟨KSAEnvReachable.init, hst0.symm, hbseq0.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; simp [ksaTraceEnv]
    · intro p; simp [ksaTraceEnv]
    · intro p m; simp [ksaTraceEnv]
    · intro p m; simp [ksaTraceEnv]
    · intro pr mid; simp [ksaTraceEnv]
    · intro ps pr msg; simp [ksaTraceEnv]
    · intro sid; simp [ksaTraceEnv]
    · intro rid; simp [ksaTraceEnv]
  | succ t ih =>
    obtain ⟨ihR, ihSt, ihBq, ihProp, ihDec, ihOpen, ihBInv, ihBDel,
      ihSent, ihSentIds, ihRecvdIds⟩ := ih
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
      have hsame : ksaTraceEnv A ρ st (t + 1) = ksaTraceEnv A ρ st t := by
        simp [ksaTraceEnv, hρt]
      rw [hsame]
      refine ⟨ihR, ihSt.trans hstep.1.symm, ihBq.trans hstep.2.symm,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p; rw [ihProp]; exact (hnone_pres _ (by simp [hρt])).symm
      · intro p; rw [ihDec]; exact (hnone_pres _ (by simp [hρt])).symm
      · intro p m; rw [ihOpen]; exact (hopen_pres p m (by simp [hρt]) (by simp [hρt])).symm
      · intro p m; rw [ihBInv]; exact (hnone_pres _ (by simp [hρt])).symm
      · intro pr mid; rw [ihBDel]; exact (hnone_pres _ (by simp [hρt])).symm
      · intro ps pr msg; rw [ihSent]; exact (hnone_pres _ (by simp [hρt])).symm
      · intro sid; rw [ihSentIds]; exact (hnone_pres _ (by simp [hρt])).symm
      · intro rid; rw [ihRecvdIds]; exact (hnone_pres _ (by simp [hρt])).symm
    | some step =>
      rw [hρt] at hstep
      obtain ⟨p, act⟩ := step
      dsimp only at hstep
      cases act with
      | ksaPropose ksa val =>
        obtain ⟨rfl, hst1, hbq1⟩ := hstep.2
        have hfresh : (ksaTraceEnv A ρ st t).proposed p = false := by
          cases hpr : (ksaTraceEnv A ρ st t).proposed p with
          | false => rfl
          | true =>
            obtain ⟨t', _, v', h'⟩ := (ihProp p).1 hpr
            have heq := honeProp t' t p 0 v' val h' hρt
            omega
        have hR' : KSAEnvReachable A (ksaTraceEnv A ρ st (t + 1)) := by
          simpa [ksaTraceEnv, hρt] using KSAEnvReachable.envPropose p val ihR hfresh
        have hSt' : (ksaTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihSt, hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · rw [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp only [setAt_self, true_iff]; exact ⟨t, Nat.lt_succ_self t, val, hρt⟩
          · rw [setAt_ne _ _ hq, ihProp]
            exact (hnone_pres _ (fun ⟨v', h⟩ => by
              rw [hρt] at h; injection h with h1
              exact hq (congrArg CAMPStep.proc h1).symm)).symm
        · intro q; simp only [ksaTraceEnv, hρt]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m; simp only [ksaTraceEnv, hρt]; rw [ihOpen]
          exact (hopen_pres q m (by simp [hρt]) (by simp [hρt])).symm
        · intro q m; simp only [ksaTraceEnv, hρt]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaTraceEnv, hρt]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro ps pr msg; simp only [ksaTraceEnv, hρt]; rw [ihSent]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro sid; simp only [ksaTraceEnv, hρt]; rw [ihSentIds]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro rid; simp only [ksaTraceEnv, hρt]; rw [ihRecvdIds]
          exact (hnone_pres _ (by simp [hρt])).symm
      | receive sender msg =>
        obtain ⟨hst1, hbq1⟩ := hstep.2
        obtain ⟨ts, hts, hsend⟩ := hsr.1 t p sender msg hρt
        have hsentMem : (sender, p, msg) ∈ (ksaTraceEnv A ρ st t).sent :=
          (ihSent sender p msg).2 ⟨ts, hts, hsend⟩
        have hfresh : msg.id ∉ (ksaTraceEnv A ρ st t).recvdIds := by
          intro hmem
          obtain ⟨t', ht', pr', ps', pay', hrec'⟩ := (ihRecvdIds msg.id).1 hmem
          obtain ⟨ts', _, hsend'⟩ := hsr.1 t' pr' ps' ⟨msg.id, pay'⟩ hrec'
          have htsEq := hsendIdUniq ts' ts ps' sender pr' p ⟨msg.id, pay'⟩ msg hsend' hsend rfl
          subst htsEq
          rw [hsend] at hsend'
          injection hsend' with hstepEq
          obtain ⟨hpsEq, hactEq⟩ := CAMPStep.mk.inj hstepEq
          injection hactEq with hprEq hmEq
          subst hpsEq; subst hprEq
          have hmEq' : (⟨msg.id, pay'⟩ : P2PMsg) = msg := hmEq.symm
          rw [hmEq'] at hrec'
          have hteq := hsr.2.1 t' t p sender sender msg hrec' hρt
          omega
        have hR' : KSAEnvReachable A (ksaTraceEnv A ρ st (t + 1)) := by
          simpa [ksaTraceEnv, hρt] using
            KSAEnvReachable.envReceive sender p msg ihR hsentMem hfresh
        have hSt' : (ksaTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihSt, hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · rw [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaTraceEnv, hρt]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaTraceEnv, hρt]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m; simp only [ksaTraceEnv, hρt]; rw [ihOpen]
          exact (hopen_pres q m (by simp [hρt]) (by simp [hρt])).symm
        · intro q m; simp only [ksaTraceEnv, hρt]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaTraceEnv, hρt]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro ps pr m; simp only [ksaTraceEnv, hρt]; rw [ihSent]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro sid; simp only [ksaTraceEnv, hρt]; rw [ihSentIds]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro rid; simp only [ksaTraceEnv, hρt, List.mem_cons]; rw [ihRecvdIds]
          constructor
          · rintro (hEq | ⟨t', ht', pr', ps', pay', hr'⟩)
            · subst hEq; exact ⟨t, Nat.lt_succ_self t, p, sender, msg.payload, hρt⟩
            · exact ⟨t', by omega, pr', ps', pay', hr'⟩
          · rintro ⟨t', ht', pr', ps', pay', hr'⟩
            by_cases hte : t' = t
            · subst hte; rw [hρt] at hr'; injection hr' with hs
              obtain ⟨_, ha⟩ := CAMPStep.mk.inj hs
              injection ha with _ hm'; left; exact (congrArg TaggedMsg.id hm').symm
            · right; exact ⟨t', by omega, pr', ps', pay', hr'⟩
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
        have hopenM : (ksaTraceEnv A ρ st t).openInv p = some m := by
          apply (ihOpen p m).2
          refine ⟨ti, hti, hqi, fun tr h1 h2 hret => ?_⟩
          have hretB' : (extractBTrace ρ).steps tr = some ⟨p, .ret m⟩ := by
            simp [extractBTrace, hret, CAMPStep.toBStep, CAMPAction.toBAction]
          have hteq := hbwf.2.1 tr t p m hretB' hretB
          omega
        have hR' : KSAEnvReachable A (ksaTraceEnv A ρ st (t + 1)) := by
          simpa [ksaTraceEnv, hρt] using KSAEnvReachable.envBcastReturn p m ihR hopenM
        have hSt' : (ksaTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihSt, hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · rw [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaTraceEnv, hρt]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaTraceEnv, hρt]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m'; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · rw [hq]; simp only [setAt_self]
            constructor
            · intro h; cases h
            · rintro ⟨ti', hti', hi', hno⟩
              have hne : ti' ≠ t := fun heq => by rw [heq, hρt] at hi'; cases hi'
              by_cases hm' : m' = m
              · subst hm'; exact False.elim (hno t (by omega) (Nat.lt_succ_self t) hρt)
              · have hmOpen : (ksaTraceEnv A ρ st t).openInv p = some m' :=
                  (ihOpen p m').2 ⟨ti', by omega, hi', fun tr h1 h2 => hno tr h1 (by omega)⟩
                rw [hopenM] at hmOpen; cases hmOpen; exact False.elim (hm' rfl)
          · rw [setAt_ne _ _ hq, ihOpen]
            exact (hopen_pres q m' (by simp [hρt]) (fun h => by
              rw [hρt] at h; injection h with h1
              exact hq (congrArg CAMPStep.proc h1).symm)).symm
        · intro q m'; simp only [ksaTraceEnv, hρt]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaTraceEnv, hρt]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro ps pr msg; simp only [ksaTraceEnv, hρt]; rw [ihSent]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro sid; simp only [ksaTraceEnv, hρt]; rw [ihSentIds]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro rid; simp only [ksaTraceEnv, hρt]; rw [ihRecvdIds]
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
        have hinvMem : (sender, m) ∈ (ksaTraceEnv A ρ st t).bInvoked :=
          (ihBInv sender m).2 ⟨ti, hti, hqi⟩
        have hfresh : (p, m.id) ∉ (ksaTraceEnv A ρ st t).bDelivered := by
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
        have hR' : KSAEnvReachable A (ksaTraceEnv A ρ st (t + 1)) := by
          simpa [ksaTraceEnv, hρt] using
            KSAEnvReachable.envBcastDeliver sender p m ihR hinvMem hfresh
        have hSt' : (ksaTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihSt, hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · rw [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaTraceEnv, hρt]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaTraceEnv, hρt]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m'; simp only [ksaTraceEnv, hρt]; rw [ihOpen]
          exact (hopen_pres q m' (by simp [hρt]) (by simp [hρt])).symm
        · intro q m'; simp only [ksaTraceEnv, hρt]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaTraceEnv, hρt, List.mem_cons]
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
        · intro ps pr msg; simp only [ksaTraceEnv, hρt]; rw [ihSent]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro sid; simp only [ksaTraceEnv, hρt]; rw [ihSentIds]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro rid; simp only [ksaTraceEnv, hρt]; rw [ihRecvdIds]
          exact (hnone_pres _ (by simp [hρt])).symm
      | localStep =>
        obtain ⟨hbq1, hloc⟩ := hstep.2
        have hnsEq : A.nextStep p ((ksaTraceEnv A ρ st t).st p) = A.nextStep p (st t p) := by
          rw [ihSt]
        cases hns : A.nextStep p (st t p) with
        | internal nxt =>
          rw [hns] at hloc
          have hR' : KSAEnvReachable A (ksaTraceEnv A ρ st (t + 1)) := by
            simpa [ksaTraceEnv, hρt, hnsEq, hns] using
              KSAEnvReachable.algInternal p nxt ihR (by rw [hnsEq, hns])
          have hSt' : (ksaTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
            funext q; simp only [ksaTraceEnv, hρt, hnsEq, hns]
            by_cases hq : q = p
            · subst hq; simp [hloc]
            · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
          have hBq' : (ksaTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
            funext q; simp only [ksaTraceEnv, hρt, hnsEq, hns]
            by_cases hq : q = p
            · subst hq; simp [ihBq, hbq1]
            · rw [ihBq, (hstep.1 q hq).2]
          refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro q; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihProp]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro q; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihDec]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihOpen]
            exact (hopen_pres q m' (by simp [hρt]) (by simp [hρt])).symm
          · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihBInv]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro pr mid; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihBDel]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro ps pr msg; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihSent]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro sid; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihSentIds]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro rid; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihRecvdIds]
            exact (hnone_pres _ (by simp [hρt])).symm
        | idle | send _ _ _ | bcastInvoke _ _ | decide _ _ =>
          rw [hns] at hloc
          have hR' : KSAEnvReachable A (ksaTraceEnv A ρ st (t + 1)) := by
            simpa [ksaTraceEnv, hρt, hnsEq, hns] using ihR
          have hSt' : (ksaTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
            funext q; simp only [ksaTraceEnv, hρt, hnsEq, hns]
            by_cases hq : q = p
            · subst hq; simp [ihSt, hloc]
            · simp [ihSt, (hstep.1 q hq).1]
          have hBq' : (ksaTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
            funext q; simp only [ksaTraceEnv, hρt, hnsEq, hns]
            by_cases hq : q = p
            · subst hq; simp [ihBq, hbq1]
            · rw [ihBq, (hstep.1 q hq).2]
          refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro q; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihProp]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro q; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihDec]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihOpen]
            exact (hopen_pres q m' (by simp [hρt]) (by simp [hρt])).symm
          · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihBInv]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro pr mid; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihBDel]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro ps pr msg; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihSent]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro sid; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihSentIds]
            exact (hnone_pres _ (by simp [hρt])).symm
          · intro rid; simp only [ksaTraceEnv, hρt, hnsEq, hns]; rw [ihRecvdIds]
            exact (hnone_pres _ (by simp [hρt])).symm
      | send to msg =>
        obtain ⟨hbq1, nxt, hns, hst1⟩ := hstep.2
        have hnsEq : A.nextStep p ((ksaTraceEnv A ρ st t).st p) =
            .send to msg.payload nxt := by rw [ihSt, hns]
        have hfresh : msg.id ∉ (ksaTraceEnv A ρ st t).sentIds := by
          intro hmem
          obtain ⟨t', ht', ps', pr', pay', hsend'⟩ := (ihSentIds msg.id).1 hmem
          have hteq := hsendIdUniq t' t ps' p pr' to ⟨msg.id, pay'⟩ msg hsend' hρt rfl
          omega
        have hR' : KSAEnvReachable A (ksaTraceEnv A ρ st (t + 1)) := by
          have hstep' := KSAEnvReachable.algSend p to msg.payload msg.id nxt ihR hnsEq hfresh
          have hmEq : (⟨msg.id, msg.payload⟩ : P2PMsg) = msg := rfl
          simpa [ksaTraceEnv, hρt, hnsEq, hmEq] using hstep'
        have hSt' : (ksaTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · rw [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihOpen]
          exact (hopen_pres q m' (by simp [hρt]) (by simp [hρt])).symm
        · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro ps pr m'; simp only [ksaTraceEnv, hρt, hnsEq, List.mem_cons]; rw [ihSent]
          constructor
          · rintro (hEq | ⟨t', ht', hs'⟩)
            · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨t, Nat.lt_succ_self t, hρt⟩
            · exact ⟨t', by omega, hs'⟩
          · rintro ⟨t', ht', hs'⟩
            by_cases hte : t' = t
            · subst hte; rw [hρt] at hs'; injection hs' with hs
              obtain ⟨hpEq, ha⟩ := CAMPStep.mk.inj hs
              injection ha with hprEq hmEq; subst hpEq; subst hprEq; subst hmEq; left; rfl
            · right; exact ⟨t', by omega, hs'⟩
        · intro sid; simp only [ksaTraceEnv, hρt, hnsEq, List.mem_cons]; rw [ihSentIds]
          constructor
          · rintro (hEq | ⟨t', ht', ps', pr', pay', hs'⟩)
            · subst hEq; exact ⟨t, Nat.lt_succ_self t, p, to, msg.payload, hρt⟩
            · exact ⟨t', by omega, ps', pr', pay', hs'⟩
          · rintro ⟨t', ht', ps', pr', pay', hs'⟩
            by_cases hte : t' = t
            · subst hte; rw [hρt] at hs'; injection hs' with hs
              obtain ⟨_, ha⟩ := CAMPStep.mk.inj hs
              injection ha with _ hm'; left; exact (congrArg TaggedMsg.id hm').symm
            · right; exact ⟨t', by omega, ps', pr', pay', hs'⟩
        · intro rid; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihRecvdIds]
          exact (hnone_pres _ (by simp [hρt])).symm
      | bcastInvoke msg =>
        obtain ⟨hid, hbq1, nxt, hns, hst1⟩ := hstep.2
        have hnsEq : A.nextStep p ((ksaTraceEnv A ρ st t).st p) =
            .bcastInvoke msg.payload nxt := by rw [ihSt, hns]
        have hopenNone : (ksaTraceEnv A ρ st t).openInv p = none := by
          cases ho : (ksaTraceEnv A ρ st t).openInv p with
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
        have hR' : KSAEnvReachable A (ksaTraceEnv A ρ st (t + 1)) := by
          have hstep' := KSAEnvReachable.algBcastInvoke p msg.payload nxt ihR hnsEq hopenNone
          have hmEq : (⟨encodeProcSeq n p ((ksaTraceEnv A ρ st t).bseq p), msg.payload⟩ :
              BMsg) = msg := by rw [ihBq, ← hid]
          simpa [ksaTraceEnv, hρt, hnsEq, hmEq] using hstep'
        have hSt' : (ksaTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · simp [setAt_ne _ _ hq, ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihDec]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · rw [hq]; simp only [setAt_self]
            constructor
            · intro h; injection h with hmEq; subst hmEq
              exact ⟨t, Nat.lt_succ_self t, hρt, fun tr h1 h2 => by omega⟩
            · rintro ⟨ti, hti, hi, hno⟩
              by_cases htit : ti = t
              · subst htit; rw [hρt] at hi; injection hi with hs
                have := congrArg CAMPStep.act hs; injection this with hm'; rw [hm']
              · have hm0 : (ksaTraceEnv A ρ st t).openInv p = some m' :=
                  (ihOpen p m').2 ⟨ti, by omega, hi, fun tr h1 h2 => hno tr h1 (by omega)⟩
                rw [hopenNone] at hm0; cases hm0
          · rw [setAt_ne _ _ hq, ihOpen]
            exact (hopen_pres q m' (fun h => by
              rw [hρt] at h; injection h with h1
              exact hq (congrArg CAMPStep.proc h1).symm) (by simp [hρt])).symm
        · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq, List.mem_cons]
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
        · intro pr mid; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro ps pr msg'; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihSent]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro sid; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihSentIds]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro rid; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihRecvdIds]
          exact (hnone_pres _ (by simp [hρt])).symm
      | ksaDecide ksa val =>
        obtain ⟨rfl, hbq1, nxt, hns, hst1⟩ := hstep.2
        have hnsEq : A.nextStep p ((ksaTraceEnv A ρ st t).st p) = .decide val nxt := by
          rw [ihSt, hns]
        obtain ⟨tp, htp, vp, hprop⟩ := hpropBeforeDec t p 0 val hρt
        have hpropT : (ksaTraceEnv A ρ st t).proposed p = true :=
          (ihProp p).2 ⟨tp, htp, vp, hprop⟩
        have hnodecT : (ksaTraceEnv A ρ st t).decided p = false := by
          rcases hdecOrSafe with hsafe | honeDec
          · exact ((hsafe (ksaTraceEnv A ρ st t) ihR p).2 val nxt hnsEq).2
          · cases hd : (ksaTraceEnv A ρ st t).decided p with
            | false => rfl
            | true =>
              obtain ⟨t', _, w', hd'⟩ := (ihDec p).1 hd
              have hteq := honeDec t' t p 0 w' val hd' hρt
              omega
        have hR' : KSAEnvReachable A (ksaTraceEnv A ρ st (t + 1)) := by
          simpa [ksaTraceEnv, hρt, hnsEq] using
            KSAEnvReachable.algDecide p val nxt ihR hnsEq hpropT hnodecT
        have hSt' : (ksaTraceEnv A ρ st (t + 1)).st = st (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [hst1]
          · simp [setAt_ne _ _ hq, ihSt, (hstep.1 q hq).1]
        have hBq' : (ksaTraceEnv A ρ st (t + 1)).bseq = bseq (t + 1) := by
          funext q; simp only [ksaTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · subst hq; simp [ihBq, hbq1]
          · simp [ihBq, (hstep.1 q hq).2]
        refine ⟨hR', hSt', hBq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihProp]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro q; simp only [ksaTraceEnv, hρt, hnsEq]
          by_cases hq : q = p
          · rw [hq]; simp only [setAt_self, true_iff]
            exact ⟨t, Nat.lt_succ_self t, val, hρt⟩
          · rw [setAt_ne _ _ hq, ihDec]
            exact (hnone_pres _ (fun ⟨w', h⟩ => by
              rw [hρt] at h; injection h with h1
              exact hq (congrArg CAMPStep.proc h1).symm)).symm
        · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihOpen]
          exact (hopen_pres q m' (by simp [hρt]) (by simp [hρt])).symm
        · intro q m'; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihBInv]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro pr mid; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihBDel]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro ps pr msg; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihSent]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro sid; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihSentIds]
          exact (hnone_pres _ (by simp [hρt])).symm
        · intro rid; simp only [ksaTraceEnv, hρt, hnsEq]; rw [ihRecvdIds]
          exact (hnone_pres _ (by simp [hρt])).symm

/-- Least-element principle for a satisfiable predicate on `Nat`. -/
theorem nat_least_of_ex {P : Nat → Prop} (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  classical
  obtain ⟨n₀, hn₀⟩ := hex
  have hind : ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬ P k := by
    intro n
    refine natStrongInd (P := fun x => P x → ∃ m, P m ∧ ∀ k < m, ¬ P k) ?_ n
    intro x ih hx
    by_cases hlt : ∃ y < x, P y
    · obtain ⟨y, hyx, hy⟩ := hlt; exact ih y hyx hy
    · exact ⟨x, hx, fun k hk => fun hpk => hlt ⟨k, hk, hpk⟩⟩
  exact hind n₀ hn₀

/-- Deterministic state for a solo execution of `KSAImpl` at a single process `p`. -/
structure SoloAState (S : Type) where
  -- Current local state of `A` at `p`.
  st : S
  -- Broadcast sequence counter at `p`.
  bseq : Nat
  -- Point-to-point send sequence counter at `p`.
  sendSeq : Nat
  -- Broadcast lockstep phase (`0`: ready, `1`: emit 1st self-event, `2`: emit 2nd self-event).
  bphase : Nat
  -- Currently open broadcast message while `bphase ≠ 0`.
  openMsg : BMsg
  -- Optional self-addressed point-to-point message waiting for immediate delivery.
  pendingSend : Option P2PMsg

/-- Single deterministic transition for `soloATrace`. -/
def soloAStepFn {n : Nat} (A : KSAImpl n) (deliverFirst : Bool) (p : Fin n)
    (initVal : Nat) (t : Nat) (s : SoloAState A.State) :
    CAMPStep n × SoloAState A.State :=
  if t == 0 then
    (⟨p, .ksaPropose 0 initVal⟩, { s with st := A.onPropose p s.st initVal })
  else if s.bphase == 1 then
    if deliverFirst then
      (⟨p, .bcastDeliver p s.openMsg⟩,
        { s with st := A.onBcastDeliver p s.st p s.openMsg, bphase := 2 })
    else
      (⟨p, .bcastReturn s.openMsg⟩,
        { s with st := A.onBcastReturn p s.st s.openMsg, bphase := 2 })
  else if s.bphase == 2 then
    if deliverFirst then
      (⟨p, .bcastReturn s.openMsg⟩,
        { s with st := A.onBcastReturn p s.st s.openMsg, bphase := 0 })
    else
      (⟨p, .bcastDeliver p s.openMsg⟩,
        { s with st := A.onBcastDeliver p s.st p s.openMsg, bphase := 0 })
  else
    match s.pendingSend with
    | some m =>
      (⟨p, .receive p m⟩, { s with st := A.onReceive p s.st p m, pendingSend := none })
    | none =>
      match A.nextStep p s.st with
      | .idle => (⟨p, .localStep⟩, s)
      | .internal nxt => (⟨p, .localStep⟩, { s with st := nxt })
      | .send to pay nxt =>
        let m : P2PMsg := ⟨encodeProcSeq n p s.sendSeq, pay⟩
        (⟨p, .send to m⟩,
          { s with
            st := nxt
            sendSeq := s.sendSeq + 1
            pendingSend := if to == p then some m else none })
      | .bcastInvoke pay nxt =>
        let m : BMsg := ⟨encodeProcSeq n p s.bseq, pay⟩
        (⟨p, .bcastInvoke m⟩,
          { s with
            st := nxt
            bseq := s.bseq + 1
            bphase := 1
            openMsg := m })
      | .decide val nxt =>
        (⟨p, .ksaDecide 0 val⟩, { s with st := nxt })

/-- Deterministic `SoloAState` trajectory for `soloATrace`. -/
def soloARec {n : Nat} (A : KSAImpl n) (deliverFirst : Bool) (p : Fin n)
    (initVal : Nat) : Nat → SoloAState A.State
  | 0 => { st := A.init p, bseq := 0, sendSeq := 0, bphase := 0,
           openMsg := ⟨0, 0⟩, pendingSend := none }
  | t + 1 => (soloAStepFn A deliverFirst p initVal t (soloARec A deliverFirst p initVal t)).2

/-- Deterministic solo `CAMP_n` trace of `A` at process `p` proposing `initVal`. -/
def soloATrace {n : Nat} (A : KSAImpl n) (deliverFirst : Bool) (p : Fin n)
    (initVal : Nat) : CAMPTrace n :=
  fun t => some (soloAStepFn A deliverFirst p initVal t (soloARec A deliverFirst p initVal t)).1

/-- Local-state assignment of `soloATrace`: `p` follows `soloARec`, every other process
stays in its initial state. -/
def soloSt {n : Nat} (A : KSAImpl n) (deliverFirst : Bool) (p : Fin n)
    (initVal : Nat) (t : Nat) (q : Fin n) : A.State :=
  if q = p then (soloARec A deliverFirst p initVal t).st else A.init q

/-- Broadcast-counter assignment of `soloATrace`: `p` follows `soloARec`, all others stay `0`. -/
def soloBseq {n : Nat} (A : KSAImpl n) (deliverFirst : Bool) (p : Fin n)
    (initVal : Nat) (t : Nat) (q : Fin n) : Nat :=
  if q = p then (soloARec A deliverFirst p initVal t).bseq else 0

private theorem soloA_bphase_inv {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) :
    ∀ t, (soloARec A deliverFirst p initVal t).bphase ≤ 2 ∧
      ((soloARec A deliverFirst p initVal t).pendingSend ≠ none →
        (soloARec A deliverFirst p initVal t).bphase = 0) := by
  have hstep : ∀ (u : Nat) (s : SoloAState A.State),
      s.bphase ≤ 2 → (s.pendingSend ≠ none → s.bphase = 0) →
      (soloAStepFn A deliverFirst p initVal u s).2.bphase ≤ 2 ∧
      ((soloAStepFn A deliverFirst p initVal u s).2.pendingSend ≠ none →
        (soloAStepFn A deliverFirst p initVal u s).2.bphase = 0) := by
    intro u s hbp hpend
    dsimp only [soloAStepFn]
    by_cases hu0 : u = 0
    · subst hu0; simp [hbp]; exact hpend
    · have hu0b : (u == 0) = false := beq_false_of_ne hu0
      simp only [hu0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hb1 : s.bphase = 1
      · have hps0 : s.pendingSend = none := by
          cases h0 : s.pendingSend with
          | none => rfl
          | some _ => exact absurd (hpend (by simp [h0])) (by omega)
        cases deliverFirst <;> simp [hb1, hps0]
      · have hb1b : (s.bphase == 1) = false := beq_false_of_ne hb1
        simp only [hb1b, Bool.false_eq_true, ↓reduceIte]
        by_cases hb2 : s.bphase = 2
        · have hps0 : s.pendingSend = none := by
            cases h0 : s.pendingSend with
            | none => rfl
            | some _ => exact absurd (hpend (by simp [h0])) (by omega)
          cases deliverFirst <;> simp [hb2, hps0]
        · have hb2b : (s.bphase == 2) = false := beq_false_of_ne hb2
          simp only [hb2b, Bool.false_eq_true, ↓reduceIte]
          have hb0 : s.bphase = 0 := by omega
          cases hps : s.pendingSend with
          | some _ => simp [hb0]
          | none =>
            cases hns : A.nextStep p s.st with
            | idle => simp [hb0]
            | internal _ => simp [hb0]
            | send to _ _ => cases to == p <;> simp [hb0]
            | bcastInvoke _ _ => simp
            | decide _ _ => simp [hb0]
  intro t
  induction t with
  | zero => simp [soloARec]
  | succ u ih => exact hstep u _ ih.1 ih.2

/-- Case split of one `soloATrace` tick into its six possible transition shapes. -/
theorem soloA_branch {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) (t : Nat) :
    let stRec := soloARec A deliverFirst p initVal
    let ρ := soloATrace A deliverFirst p initVal
    (t = 0 ∧ ρ 0 = some ⟨p, .ksaPropose 0 initVal⟩ ∧
      stRec 1 = { stRec 0 with st := A.onPropose p (A.init p) initVal }) ∨
    (t > 0 ∧ (stRec t).bphase = 1 ∧
      ρ t = some ⟨p, if deliverFirst then .bcastDeliver p (stRec t).openMsg
        else .bcastReturn (stRec t).openMsg⟩ ∧
      stRec (t + 1) = { stRec t with
        st := if deliverFirst then A.onBcastDeliver p (stRec t).st p (stRec t).openMsg
          else A.onBcastReturn p (stRec t).st (stRec t).openMsg
        bphase := 2 }) ∨
    (t > 0 ∧ (stRec t).bphase = 2 ∧
      ρ t = some ⟨p, if deliverFirst then .bcastReturn (stRec t).openMsg
        else .bcastDeliver p (stRec t).openMsg⟩ ∧
      stRec (t + 1) = { stRec t with
        st := if deliverFirst then A.onBcastReturn p (stRec t).st (stRec t).openMsg
          else A.onBcastDeliver p (stRec t).st p (stRec t).openMsg
        bphase := 0 }) ∨
    (t > 0 ∧ (stRec t).bphase = 0 ∧ (∃ m, (stRec t).pendingSend = some m ∧
      ρ t = some ⟨p, .receive p m⟩ ∧
      stRec (t + 1) = { stRec t with
        st := A.onReceive p (stRec t).st p m
        pendingSend := none })) ∨
    (t > 0 ∧ (stRec t).bphase = 0 ∧ (stRec t).pendingSend = none ∧
      ((A.nextStep p (stRec t).st = .idle ∧ ρ t = some ⟨p, .localStep⟩ ∧
          stRec (t + 1) = stRec t) ∨
        (∃ nxt, A.nextStep p (stRec t).st = .internal nxt ∧ ρ t = some ⟨p, .localStep⟩ ∧
          stRec (t + 1) = { stRec t with st := nxt }) ∨
        (∃ to pay nxt, A.nextStep p (stRec t).st = .send to pay nxt ∧
          let m : P2PMsg := ⟨encodeProcSeq n p (stRec t).sendSeq, pay⟩
          ρ t = some ⟨p, .send to m⟩ ∧
          stRec (t + 1) = { stRec t with
            st := nxt, sendSeq := (stRec t).sendSeq + 1,
            pendingSend := if to == p then some m else none }) ∨
        (∃ pay nxt, A.nextStep p (stRec t).st = .bcastInvoke pay nxt ∧
          let m : BMsg := ⟨encodeProcSeq n p (stRec t).bseq, pay⟩
          ρ t = some ⟨p, .bcastInvoke m⟩ ∧
          stRec (t + 1) = { stRec t with
            st := nxt, bseq := (stRec t).bseq + 1, bphase := 1, openMsg := m }) ∨
        (∃ val nxt, A.nextStep p (stRec t).st = .decide val nxt ∧
          ρ t = some ⟨p, .ksaDecide 0 val⟩ ∧
          stRec (t + 1) = { stRec t with st := nxt }))) := by
  intro stRec ρ
  cases t with
  | zero =>
    left; refine ⟨rfl, ?_, ?_⟩ <;> simp [ρ, stRec, soloATrace, soloARec, soloAStepFn]
  | succ u =>
    have hpos : u + 1 > 0 := Nat.zero_lt_succ u
    have hne : ((u + 1) == 0) = false := beq_false_of_ne (Nat.add_one_ne_zero u)
    by_cases hb1 : (stRec (u + 1)).bphase = 1
    · right; left; refine ⟨hpos, hb1, ?_, ?_⟩
      · change some (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).1 = _
        dsimp only [soloAStepFn]; cases deliverFirst <;> simp [hne, hb1]
      · change (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).2 = _
        dsimp only [soloAStepFn]; cases deliverFirst <;> simp [hne, hb1]
    · have hb1b : ((stRec (u + 1)).bphase == 1) = false := beq_false_of_ne hb1
      by_cases hb2 : (stRec (u + 1)).bphase = 2
      · right; right; left; refine ⟨hpos, hb2, ?_, ?_⟩
        · change some (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).1 = _
          dsimp only [soloAStepFn]; cases deliverFirst <;> simp [hne, hb2]
        · change (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).2 = _
          dsimp only [soloAStepFn]; cases deliverFirst <;> simp [hne, hb2]
      · have hb2b : ((stRec (u + 1)).bphase == 2) = false := beq_false_of_ne hb2
        have hb0 : (stRec (u + 1)).bphase = 0 := by
          have hinv0 := (soloA_bphase_inv A deliverFirst p initVal (u + 1)).1
          change (stRec (u + 1)).bphase ≤ 2 at hinv0; omega
        cases hps : (stRec (u + 1)).pendingSend with
        | some m =>
          right; right; right; left
          refine ⟨hpos, hb0, m, rfl, ?_, ?_⟩
          · change some (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).1 = _
            dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps]
          · change (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).2 = _
            dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps]
        | none =>
          right; right; right; right
          refine ⟨hpos, hb0, rfl, ?_⟩
          cases hns : A.nextStep p (stRec (u + 1)).st with
          | idle =>
            left; refine ⟨rfl, ?_, ?_⟩
            · change some (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).1 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]
            · change (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).2 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]
          | internal nxt =>
            right; left; refine ⟨nxt, rfl, ?_, ?_⟩
            · change some (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).1 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]
            · change (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).2 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]
          | send to pay nxt =>
            right; right; left; refine ⟨to, pay, nxt, rfl, ?_, ?_⟩
            · change some (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).1 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]
            · change (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).2 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]
          | bcastInvoke pay nxt =>
            right; right; right; left; refine ⟨pay, nxt, rfl, ?_, ?_⟩
            · change some (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).1 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]
            · change (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).2 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]
          | decide val nxt =>
            right; right; right; right; refine ⟨val, nxt, rfl, ?_, ?_⟩
            · change some (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).1 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]
            · change (soloAStepFn A deliverFirst p initVal (u + 1) (stRec (u + 1))).2 = _
              dsimp only [soloAStepFn]; simp [hne, hb1b, hb2b, hps, hns]

/-- Per-tick invariants of `soloATrace` relating emitted steps to `soloARec` counters
and broadcast phases. -/
theorem soloA_step_invariants {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) :
    let stRec := soloARec A deliverFirst p initVal
    let ρ := soloATrace A deliverFirst p initVal
    (∀ t, ∃ act, ρ t = some ⟨p, act⟩) ∧
    (∀ t, (stRec t).bphase ≤ 2) ∧
    (∀ t, (stRec t).pendingSend ≠ none → (stRec t).bphase = 0) ∧
    (∀ t q ksa v, ρ t = some ⟨q, .ksaPropose ksa v⟩ →
      t = 0 ∧ q = p ∧ ksa = 0 ∧ v = initVal) ∧
    (ρ 0 = some ⟨p, .ksaPropose 0 initVal⟩) ∧
    (∀ t m, (stRec t).pendingSend = some m →
      t > 0 ∧ ρ (t - 1) = some ⟨p, .send p m⟩ ∧
      m.id = encodeProcSeq n p ((stRec t).sendSeq - 1) ∧ 0 < (stRec t).sendSeq) ∧
    (∀ t to m, ρ t = some ⟨p, .send to m⟩ →
      t > 0 ∧ (stRec t).bphase = 0 ∧ (stRec t).pendingSend = none ∧
      m.id = encodeProcSeq n p (stRec t).sendSeq ∧
      (stRec (t + 1)).sendSeq = (stRec t).sendSeq + 1) ∧
    (∀ t, (∀ to m, ρ t ≠ some ⟨p, .send to m⟩) →
      (stRec (t + 1)).sendSeq = (stRec t).sendSeq) ∧
    (∀ t m, ρ t = some ⟨p, .bcastInvoke m⟩ →
      t > 0 ∧ (stRec t).bphase = 0 ∧ (stRec t).pendingSend = none ∧
      m.id = encodeProcSeq n p (stRec t).bseq ∧
      (stRec (t + 1)).bseq = (stRec t).bseq + 1 ∧
      (stRec (t + 1)).bphase = 1 ∧ (stRec (t + 1)).openMsg = m ∧
      (stRec (t + 1)).pendingSend = none ∧
      ρ (t + 1) = some ⟨p, if deliverFirst then .bcastDeliver p m else .bcastReturn m⟩ ∧
      (stRec (t + 2)).bseq = (stRec t).bseq + 1 ∧ (stRec (t + 2)).bphase = 2 ∧
      (stRec (t + 2)).openMsg = m ∧ (stRec (t + 2)).pendingSend = none ∧
      ρ (t + 2) = some ⟨p, if deliverFirst then .bcastReturn m else .bcastDeliver p m⟩ ∧
      (stRec (t + 3)).bseq = (stRec t).bseq + 1 ∧ (stRec (t + 3)).bphase = 0 ∧
      (stRec (t + 3)).pendingSend = none) ∧
    (∀ t, (∀ m, ρ t ≠ some ⟨p, .bcastInvoke m⟩) → (stRec (t + 1)).bseq = (stRec t).bseq) ∧
    (∀ t, (stRec t).bphase = 1 →
      t > 0 ∧ ∃ m, ρ (t - 1) = some ⟨p, .bcastInvoke m⟩ ∧ (stRec t).openMsg = m) ∧
    (∀ t, (stRec t).bphase = 2 →
      t > 1 ∧ ∃ m, ρ (t - 2) = some ⟨p, .bcastInvoke m⟩ ∧ (stRec t).openMsg = m) := by
  intro stRec ρ
  have hbp := soloA_bphase_inv A deliverFirst p initVal
  have hact : ∀ t, ∃ act, ρ t = some ⟨p, act⟩ := by
    intro t
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, hρ, _⟩ | ⟨_, _, hρ, _⟩ |
        ⟨_, _, hρ, _⟩ | ⟨_, _, m, _, hρ, _⟩ | ⟨_, _, _, hns⟩
    · subst ht0; exact ⟨_, hρ⟩
    · exact ⟨_, hρ⟩
    · exact ⟨_, hρ⟩
    · exact ⟨_, hρ⟩
    · rcases hns with ⟨_, hρ, _⟩ | ⟨_, _, hρ, _⟩ | ⟨_, _, _, _, hρ, _⟩ |
          ⟨_, _, _, hρ, _⟩ | ⟨_, _, _, hρ, _⟩ <;> exact ⟨_, hρ⟩
  have hprop_only0 : ∀ t q ksa v, ρ t = some ⟨q, .ksaPropose ksa v⟩ →
      t = 0 ∧ q = p ∧ ksa = 0 ∧ v = initVal := by
    intro t q ksa v hρ
    dsimp only [ρ] at hρ
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, hρ', _⟩ |
        ⟨_, _, hρ', _⟩ | ⟨_, _, hρ', _⟩ | ⟨_, _, m, _, hρ', _⟩ | ⟨_, _, _, hns⟩
    · subst ht0; rw [hρ'] at hρ; injection hρ with hs
      obtain ⟨hq, ha⟩ := CAMPStep.mk.inj hs; injection ha with hk hv
      exact ⟨rfl, hq.symm, hk.symm, hv.symm⟩
    · rw [hρ'] at hρ; cases deliverFirst <;> simp at hρ
    · rw [hρ'] at hρ; cases deliverFirst <;> simp at hρ
    · rw [hρ'] at hρ; cases hρ
    · rcases hns with ⟨_, hρ', _⟩ | ⟨_, _, hρ', _⟩ | ⟨_, _, _, _, hρ', _⟩ |
          ⟨_, _, _, hρ', _⟩ | ⟨_, _, _, hρ', _⟩ <;> (rw [hρ'] at hρ; cases hρ)
  have hρ0 : ρ 0 = some ⟨p, .ksaPropose 0 initVal⟩ :=
    (soloA_branch A deliverFirst p initVal 0).elim (fun h => h.2.1) (fun h => by
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega)
  have hpend : ∀ t m, (stRec t).pendingSend = some m →
      t > 0 ∧ ρ (t - 1) = some ⟨p, .send p m⟩ ∧
      m.id = encodeProcSeq n p ((stRec t).sendSeq - 1) ∧ 0 < (stRec t).sendSeq := by
    intro t m hm
    cases t with
    | zero => simp [stRec, soloARec] at hm
    | succ u =>
      dsimp only [stRec] at hm
      rcases soloA_branch A deliverFirst p initVal u with ⟨hu0, _, hrec⟩ |
          ⟨_, hb1', _, hrec⟩ | ⟨_, hb2', _, hrec⟩ | ⟨_, _, m', _, _, hrec⟩ |
          ⟨_, _, hps, hns⟩
      · subst hu0; rw [hrec] at hm; simp [soloARec] at hm
      · have hps0 : (soloARec A deliverFirst p initVal u).pendingSend = none := by
          cases hp0 : (soloARec A deliverFirst p initVal u).pendingSend with
          | none => rfl
          | some _ => exact absurd ((hbp u).2 (by simp [hp0])) (by omega)
        rw [hrec] at hm; simp [hps0] at hm
      · have hps0 : (soloARec A deliverFirst p initVal u).pendingSend = none := by
          cases hp0 : (soloARec A deliverFirst p initVal u).pendingSend with
          | none => rfl
          | some _ => exact absurd ((hbp u).2 (by simp [hp0])) (by omega)
        rw [hrec] at hm; simp [hps0] at hm
      · rw [hrec] at hm; cases hm
      · rcases hns with ⟨_, _, hrec⟩ | ⟨_, _, _, hrec⟩ |
            ⟨to, pay, nxt, _, hρ', hrec⟩ | ⟨_, _, _, _, hrec⟩ | ⟨_, _, _, _, hrec⟩
        · rw [hrec] at hm; simp [hps] at hm
        · rw [hrec] at hm; simp [hps] at hm
        · rw [hrec] at hm; dsimp only at hm
          by_cases htp : to = p
          · subst htp; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm
            rw [← hm]; refine ⟨Nat.zero_lt_succ u, hρ', ?_, ?_⟩
            · dsimp only [stRec]; rw [hrec]; simp
            · dsimp only [stRec]; rw [hrec]; simp
          · have htpb : (to == p) = false := beq_false_of_ne htp
            simp [htpb] at hm
        · rw [hrec] at hm; simp [hps] at hm
        · rw [hrec] at hm; simp [hps] at hm
  have hsend : ∀ t to m, ρ t = some ⟨p, .send to m⟩ →
      t > 0 ∧ (stRec t).bphase = 0 ∧ (stRec t).pendingSend = none ∧
      m.id = encodeProcSeq n p (stRec t).sendSeq ∧
      (stRec (t + 1)).sendSeq = (stRec t).sendSeq + 1 := by
    intro t to m hρ
    dsimp only [ρ] at hρ
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, hρ', _⟩ |
        ⟨_, _, hρ', _⟩ | ⟨_, _, hρ', _⟩ | ⟨_, _, m', _, hρ', _⟩ |
        ⟨hpos, hb0, hps, hns⟩
    · subst ht0; rw [hρ'] at hρ; cases hρ
    · rw [hρ'] at hρ; cases deliverFirst <;> simp at hρ
    · rw [hρ'] at hρ; cases deliverFirst <;> simp at hρ
    · rw [hρ'] at hρ; cases hρ
    · rcases hns with ⟨_, hρ', _⟩ | ⟨_, _, hρ', _⟩ |
          ⟨to', pay, nxt, _, hρ', hrec⟩ | ⟨_, _, _, hρ', _⟩ | ⟨_, _, _, hρ', _⟩
      · rw [hρ'] at hρ; cases hρ
      · rw [hρ'] at hρ; cases hρ
      · rw [hρ'] at hρ; injection hρ with hs; obtain ⟨_, ha⟩ := CAMPStep.mk.inj hs
        injection ha with hto hm
        have hmid : m.id = encodeProcSeq n p (stRec t).sendSeq := by rw [← hm]
        refine ⟨hpos, hb0, hps, hmid, ?_⟩
        dsimp only [stRec]; rw [hrec]
      · rw [hρ'] at hρ; cases hρ
      · rw [hρ'] at hρ; cases hρ
  have hnosend : ∀ t, (∀ to m, ρ t ≠ some ⟨p, .send to m⟩) →
      (stRec (t + 1)).sendSeq = (stRec t).sendSeq := by
    intro t hno
    dsimp only [stRec, ρ] at hno ⊢
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, _, hrec⟩ |
        ⟨_, _, _, hrec⟩ | ⟨_, _, _, hrec⟩ | ⟨_, _, _, _, _, hrec⟩ | ⟨_, _, _, hns⟩
    · subst ht0; rw [hrec]
    · rw [hrec]
    · rw [hrec]
    · rw [hrec]
    · rcases hns with ⟨_, _, hrec⟩ | ⟨_, _, _, hrec⟩ |
          ⟨to, pay, nxt, _, hρ', _⟩ | ⟨_, _, _, _, hrec⟩ | ⟨_, _, _, _, hrec⟩
      · rw [hrec]
      · rw [hrec]
      · exact absurd hρ' (hno to _)
      · rw [hrec]
      · rw [hrec]
  have hbcast : ∀ t m, ρ t = some ⟨p, .bcastInvoke m⟩ →
      t > 0 ∧ (stRec t).bphase = 0 ∧ (stRec t).pendingSend = none ∧
      m.id = encodeProcSeq n p (stRec t).bseq ∧
      (stRec (t + 1)).bseq = (stRec t).bseq + 1 ∧
      (stRec (t + 1)).bphase = 1 ∧ (stRec (t + 1)).openMsg = m ∧
      (stRec (t + 1)).pendingSend = none ∧
      ρ (t + 1) = some ⟨p, if deliverFirst then .bcastDeliver p m else .bcastReturn m⟩ ∧
      (stRec (t + 2)).bseq = (stRec t).bseq + 1 ∧ (stRec (t + 2)).bphase = 2 ∧
      (stRec (t + 2)).openMsg = m ∧ (stRec (t + 2)).pendingSend = none ∧
      ρ (t + 2) = some ⟨p, if deliverFirst then .bcastReturn m else .bcastDeliver p m⟩ ∧
      (stRec (t + 3)).bseq = (stRec t).bseq + 1 ∧ (stRec (t + 3)).bphase = 0 ∧
      (stRec (t + 3)).pendingSend = none := by
    intro t m hρ
    dsimp only [stRec, ρ] at hρ ⊢
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, hρ', _⟩ |
        ⟨_, _, hρ', _⟩ | ⟨_, _, hρ', _⟩ | ⟨_, _, _, _, hρ', _⟩ |
        ⟨hpos, hb0, hps, hns⟩
    · subst ht0; rw [hρ'] at hρ; cases hρ
    · rw [hρ'] at hρ; cases deliverFirst <;> simp at hρ
    · rw [hρ'] at hρ; cases deliverFirst <;> simp at hρ
    · rw [hρ'] at hρ; cases hρ
    · rcases hns with ⟨_, hρ', _⟩ | ⟨_, _, hρ', _⟩ | ⟨_, _, _, _, hρ', _⟩ |
          ⟨pay, nxt, _, hρ', hrec1⟩ | ⟨_, _, _, hρ', _⟩
      · rw [hρ'] at hρ; cases hρ
      · rw [hρ'] at hρ; cases hρ
      · rw [hρ'] at hρ; cases hρ
      · rw [hρ'] at hρ; injection hρ with hs; obtain ⟨_, ha⟩ := CAMPStep.mk.inj hs
        injection ha with hm
        have hm' : ⟨encodeProcSeq n p (soloARec A deliverFirst p initVal t).bseq, pay⟩ = m := hm
        have hmid : m.id = encodeProcSeq n p (soloARec A deliverFirst p initVal t).bseq := by
          rw [← hm']
        have hb1 : (soloARec A deliverFirst p initVal (t + 1)).bphase = 1 := by rw [hrec1]
        have hom1 : (soloARec A deliverFirst p initVal (t + 1)).openMsg = m := by
          rw [hrec1, hm']
        have hbq1 : (soloARec A deliverFirst p initVal (t + 1)).bseq =
            (soloARec A deliverFirst p initVal t).bseq + 1 := by rw [hrec1]
        have hps1 : (soloARec A deliverFirst p initVal (t + 1)).pendingSend = none := by
          rw [hrec1]; exact hps
        have hbr1 :
            soloATrace A deliverFirst p initVal (t + 1) =
              some ⟨p, if deliverFirst then .bcastDeliver p m else .bcastReturn m⟩ ∧
            (soloARec A deliverFirst p initVal (t + 2)).bseq =
              (soloARec A deliverFirst p initVal t).bseq + 1 ∧
            (soloARec A deliverFirst p initVal (t + 2)).bphase = 2 ∧
            (soloARec A deliverFirst p initVal (t + 2)).openMsg = m ∧
            (soloARec A deliverFirst p initVal (t + 2)).pendingSend = none := by
          rcases soloA_branch A deliverFirst p initVal (t + 1) with ⟨h0, _⟩ |
              ⟨_, _, hρ1, hrec2⟩ | ⟨_, hb2, _⟩ | ⟨_, hb0', _⟩ | ⟨_, hb0', _⟩
          · omega
          · exact ⟨by rw [hρ1, hom1], by rw [hrec2, hbq1], by rw [hrec2],
              by rw [hrec2, hom1], by rw [hrec2]; exact hps1⟩
          · omega
          · omega
          · omega
        obtain ⟨hρ1, hbq2, hb2, hom2, hps2⟩ := hbr1
        rcases soloA_branch A deliverFirst p initVal (t + 2) with ⟨h0, _⟩ |
            ⟨_, hb1', _⟩ | ⟨_, _, hρ2, hrec3⟩ | ⟨_, hb0', _⟩ | ⟨_, hb0', _⟩
        · omega
        · omega
        · exact ⟨hpos, hb0, hps, hmid, hbq1, hb1, hom1, hps1, hρ1, hbq2, hb2, hom2, hps2,
            by rw [hρ2, hom2], by rw [hrec3, hbq2], by rw [hrec3], by rw [hrec3]; exact hps2⟩
        · omega
        · omega
      · rw [hρ'] at hρ; cases hρ
  have hnobcast : ∀ t, (∀ m, ρ t ≠ some ⟨p, .bcastInvoke m⟩) →
      (stRec (t + 1)).bseq = (stRec t).bseq := by
    intro t hno
    dsimp only [stRec, ρ] at hno ⊢
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, _, hrec⟩ |
        ⟨_, _, _, hrec⟩ | ⟨_, _, _, hrec⟩ | ⟨_, _, _, _, _, hrec⟩ | ⟨_, _, _, hns⟩
    · subst ht0; rw [hrec]
    · rw [hrec]
    · rw [hrec]
    · rw [hrec]
    · rcases hns with ⟨_, _, hrec⟩ | ⟨_, _, _, hrec⟩ | ⟨_, _, _, _, _, hrec⟩ |
          ⟨pay, nxt, _, hρ', _⟩ | ⟨_, _, _, _, hrec⟩
      · rw [hrec]
      · rw [hrec]
      · rw [hrec]
      · exact absurd hρ' (hno _)
      · rw [hrec]
  have hbp1 : ∀ t, (stRec t).bphase = 1 →
      t > 0 ∧ ∃ m, ρ (t - 1) = some ⟨p, .bcastInvoke m⟩ ∧ (stRec t).openMsg = m := by
    intro t hb
    dsimp only [stRec, ρ] at hb ⊢
    cases t with
    | zero => simp [soloARec] at hb
    | succ u =>
      rcases soloA_branch A deliverFirst p initVal u with ⟨hu0, _, hrec⟩ |
          ⟨_, _, _, hrec⟩ | ⟨_, _, _, hrec⟩ | ⟨_, hb0, m', hps', _, hrec⟩ | ⟨_, hb0, _, hns⟩
      · subst hu0; rw [hrec] at hb; simp [soloARec] at hb
      · rw [hrec] at hb; cases hb
      · rw [hrec] at hb; cases hb
      · rw [hrec] at hb; simp [hb0] at hb
      · rcases hns with ⟨_, _, hrec⟩ | ⟨_, _, _, hrec⟩ | ⟨_, _, _, _, _, hrec⟩ |
            ⟨pay, nxt, _, hρ', hrec⟩ | ⟨_, _, _, _, hrec⟩
        · rw [hrec] at hb; omega
        · rw [hrec] at hb; simp at hb; omega
        · rw [hrec] at hb; simp at hb; omega
        · refine ⟨Nat.zero_lt_succ u, _, hρ', by rw [hrec]⟩
        · rw [hrec] at hb; simp at hb; omega
  have hbp2 : ∀ t, (stRec t).bphase = 2 →
      t > 1 ∧ ∃ m, ρ (t - 2) = some ⟨p, .bcastInvoke m⟩ ∧ (stRec t).openMsg = m := by
    intro t hb
    dsimp only [stRec, ρ] at hb ⊢
    cases t with
    | zero => simp [soloARec] at hb
    | succ u =>
      rcases soloA_branch A deliverFirst p initVal u with ⟨hu0, _, hrec⟩ |
          ⟨hu, hb1', _, hrec⟩ | ⟨_, _, _, hrec⟩ | ⟨_, hb0, m', hps', _, hrec⟩ | ⟨_, hb0, _, hns⟩
      · subst hu0; rw [hrec] at hb; simp [soloARec] at hb
      · obtain ⟨_, m, hm, hom⟩ := hbp1 u hb1'
        have hom' : (soloARec A deliverFirst p initVal (u + 1)).openMsg = m := by
          rw [hrec]; exact hom
        exact ⟨by omega, m, hm, hom'⟩
      · rw [hrec] at hb; cases hb
      · rw [hrec] at hb; simp [hb0] at hb
      · rcases hns with ⟨_, _, hrec⟩ | ⟨_, _, _, hrec⟩ | ⟨_, _, _, _, _, hrec⟩ |
            ⟨_, _, _, _, hrec⟩ | ⟨_, _, _, _, hrec⟩
        · rw [hrec] at hb; omega
        · rw [hrec] at hb; simp at hb; omega
        · rw [hrec] at hb; simp at hb; omega
        · rw [hrec] at hb; cases hb
        · rw [hrec] at hb; simp at hb; omega
  exact ⟨hact, fun t => (hbp t).1, fun t => (hbp t).2, hprop_only0, hρ0,
    hpend, hsend, hnosend, hbcast, hnobcast, hbp1, hbp2⟩

/-- The broadcast counter of `soloARec` is monotone in time. -/
theorem soloA_bseq_mono {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    (soloARec A deliverFirst p initVal t₁).bseq ≤
      (soloARec A deliverFirst p initVal t₂).bseq := by
  have hinv := soloA_step_invariants A deliverFirst p initVal
  induction t₂ with
  | zero => rw [show t₁ = 0 by omega]; exact Nat.le_refl _
  | succ u ih =>
    by_cases hlt : t₁ ≤ u
    · refine Nat.le_trans (ih hlt) ?_
      by_cases hbi : ∃ m, soloATrace A deliverFirst p initVal u = some ⟨p, .bcastInvoke m⟩
      · obtain ⟨m, hm⟩ := hbi
        have hstep := hinv.2.2.2.2.2.2.2.2.1 u m hm
        omega
      · rw [hinv.2.2.2.2.2.2.2.2.2.1 u (fun m h => hbi ⟨m, h⟩)]
        exact Nat.le_refl _
    · rw [show t₁ = u + 1 by omega]; exact Nat.le_refl _

private theorem soloA_sendSeq_mono {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    (soloARec A deliverFirst p initVal t₁).sendSeq ≤
      (soloARec A deliverFirst p initVal t₂).sendSeq := by
  have hinv := soloA_step_invariants A deliverFirst p initVal
  induction t₂ with
  | zero => rw [show t₁ = 0 by omega]; exact Nat.le_refl _
  | succ u ih =>
    by_cases hlt : t₁ ≤ u
    · refine Nat.le_trans (ih hlt) ?_
      by_cases hsnd : ∃ to m, soloATrace A deliverFirst p initVal u = some ⟨p, .send to m⟩
      · obtain ⟨to, m, hm⟩ := hsnd
        have hstep := hinv.2.2.2.2.2.2.1 u to m hm
        omega
      · rw [hinv.2.2.2.2.2.2.2.1 u (fun to m h => hsnd ⟨to, m, h⟩)]
        exact Nat.le_refl _
    · rw [show t₁ = u + 1 by omega]; exact Nat.le_refl _

private theorem soloA_bseq_step_le {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) (t : Nat) :
    (soloARec A deliverFirst p initVal (t + 1)).bseq ≤
      (soloARec A deliverFirst p initVal t).bseq + 1 := by
  have hinv := soloA_step_invariants A deliverFirst p initVal
  by_cases hbi : ∃ m, soloATrace A deliverFirst p initVal t = some ⟨p, .bcastInvoke m⟩
  · obtain ⟨m, hm⟩ := hbi
    rw [(hinv.2.2.2.2.2.2.2.2.1 t m hm).2.2.2.2.1]
    exact Nat.le_refl _
  · rw [hinv.2.2.2.2.2.2.2.2.2.1 t (fun m h => hbi ⟨m, h⟩)]
    omega

/-- Point-to-point messages sent in `soloATrace` carry pairwise distinct identifiers. -/
theorem soloA_send_id_uniq {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) :
    ∀ t₁ t₂ p₁ p₂ to₁ to₂ m₁ m₂,
      soloATrace A deliverFirst p initVal t₁ = some ⟨p₁, .send to₁ m₁⟩ →
      soloATrace A deliverFirst p initVal t₂ = some ⟨p₂, .send to₂ m₂⟩ →
      m₁.id = m₂.id → t₁ = t₂ := by
  intro t₁ t₂ p₁ p₂ to₁ to₂ m₁ m₂ h₁ h₂ hid
  have hinv := soloA_step_invariants A deliverFirst p initVal
  have h₁' := h₁; have h₂' := h₂
  obtain ⟨act₁, hact₁⟩ := hinv.1 t₁; rw [hact₁] at h₁
  injection h₁ with hs₁; obtain ⟨hp₁, _⟩ := CAMPStep.mk.inj hs₁; subst hp₁
  obtain ⟨act₂, hact₂⟩ := hinv.1 t₂; rw [hact₂] at h₂
  injection h₂ with hs₂; obtain ⟨hp₂, _⟩ := CAMPStep.mk.inj hs₂; subst hp₂
  have hs₁' := hinv.2.2.2.2.2.2.1 t₁ to₁ m₁ h₁'
  have hs₂' := hinv.2.2.2.2.2.2.1 t₂ to₂ m₂ h₂'
  have heq : encodeProcSeq n p (soloARec A deliverFirst p initVal t₁).sendSeq =
      encodeProcSeq n p (soloARec A deliverFirst p initVal t₂).sendSeq := by
    rw [← hs₁'.2.2.2.1, ← hs₂'.2.2.2.1, hid]
  have hseq := (encodeProcSeq_inj heq).2
  by_cases hlt : t₁ < t₂
  · have hm := soloA_sendSeq_mono A deliverFirst p initVal (show t₁ + 1 ≤ t₂ by omega)
    omega
  · by_cases hgt : t₂ < t₁
    · have hm := soloA_sendSeq_mono A deliverFirst p initVal (show t₂ + 1 ≤ t₁ by omega)
      omega
    · omega

/-- `soloATrace` evolves according to `KSAImplStrictEvol` with `soloSt` and `soloBseq`. -/
theorem soloA_evol {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) :
    KSAImplStrictEvol A (soloATrace A deliverFirst p initVal)
      (soloSt A deliverFirst p initVal) (soloBseq A deliverFirst p initVal) := by
  intro t
  have hbr := soloA_branch A deliverFirst p initVal t
  have hother : ∀ q, q ≠ p →
      soloSt A deliverFirst p initVal (t + 1) q = soloSt A deliverFirst p initVal t q ∧
      soloBseq A deliverFirst p initVal (t + 1) q = soloBseq A deliverFirst p initVal t q := by
    intro q hqp; simp [soloSt, soloBseq, hqp]
  rcases hbr with ⟨ht0, hρ, hrec⟩ | ⟨_, _, hρ, hrec⟩ | ⟨_, _, hρ, hrec⟩ |
      ⟨_, _, m, _, hρ, hrec⟩ | ⟨_, _, _, hns⟩
  · subst ht0; rw [hρ]; dsimp only
    refine ⟨hother, rfl, ?_, ?_⟩
    · simp only [soloSt, ↓reduceIte, hrec]; rfl
    · simp only [soloBseq, ↓reduceIte, hrec]
  · rw [hρ]; dsimp only
    cases deliverFirst <;> simp at hρ hrec ⊢
    · exact ⟨hother, by simp [soloSt, hrec], by simp [soloBseq, hrec]⟩
    · exact ⟨hother, by simp [soloSt, hrec], by simp [soloBseq, hrec]⟩
  · rw [hρ]; dsimp only
    cases deliverFirst <;> simp at hρ hrec ⊢
    · exact ⟨hother, by simp [soloSt, hrec], by simp [soloBseq, hrec]⟩
    · exact ⟨hother, by simp [soloSt, hrec], by simp [soloBseq, hrec]⟩
  · rw [hρ]; dsimp only
    exact ⟨hother, by simp [soloSt, hrec], by simp [soloBseq, hrec]⟩
  · rcases hns with ⟨hns, hρ, hrec⟩ | ⟨nxt, hns, hρ, hrec⟩ |
        ⟨to, pay, nxt, hns, hρ, hrec⟩ | ⟨pay, nxt, hns, hρ, hrec⟩ |
        ⟨val, nxt, hns, hρ, hrec⟩
    · rw [hρ]; dsimp only
      refine ⟨hother, by simp [soloBseq, hrec], ?_⟩
      simp [soloSt, hns, hrec]
    · rw [hρ]; dsimp only
      refine ⟨hother, by simp [soloBseq, hrec], ?_⟩
      simp [soloSt, hns, hrec]
    · rw [hρ]; dsimp only
      refine ⟨hother, by simp [soloBseq, hrec], nxt, ?_, ?_⟩
      · simpa [soloSt] using hns
      · simp [soloSt, hrec]
    · rw [hρ]; dsimp only
      refine ⟨hother, by simp [soloBseq], by simp [soloBseq, hrec], nxt, ?_, ?_⟩
      · simpa [soloSt] using hns
      · simp [soloSt, hrec]
    · rw [hρ]; dsimp only
      refine ⟨hother, rfl, by simp [soloBseq, hrec], nxt, ?_, ?_⟩
      · simpa [soloSt] using hns
      · simp [soloSt, hrec]

/-- `soloATrace` is channel-admissible, has exactly `p` correct, proposes at most once per
object, and decides only after proposing. -/
theorem soloA_sr_and_oneProp {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) :
    let ρ := soloATrace A deliverFirst p initVal
    SRAdmissible ρ ∧
    (∀ q, NonFaulty ρ q ↔ q = p) ∧
    (∀ t₁ t₂ q ksa v₁ v₂,
      ρ t₁ = some ⟨q, .ksaPropose ksa v₁⟩ →
      ρ t₂ = some ⟨q, .ksaPropose ksa v₂⟩ → t₁ = t₂) ∧
    (∀ t q ksa w, ρ t = some ⟨q, .ksaDecide ksa w⟩ →
      ∃ t' < t, ∃ v, ρ t' = some ⟨q, .ksaPropose ksa v⟩) := by
  intro ρ
  have hinv := soloA_step_invariants A deliverFirst p initVal
  have hnf : ∀ q, NonFaulty ρ q ↔ q = p := by
    intro q; constructor
    · intro h
      obtain ⟨t, _, s, hs, hsq⟩ := h 0
      obtain ⟨act, ha⟩ := hinv.1 t
      dsimp only [ρ] at hs
      rw [ha] at hs; injection hs with heq; rw [← heq] at hsq; exact hsq.symm
    · rintro hqp t; rw [hqp]
      obtain ⟨act, ha⟩ := hinv.1 t; exact ⟨t, Nat.le_refl _, ⟨p, act⟩, ha, rfl⟩
  have hrec_prev : ∀ t pr ps m, ρ t = some ⟨pr, .receive ps m⟩ →
      t > 0 ∧ pr = p ∧ ps = p ∧ ρ (t - 1) = some ⟨p, .send p m⟩ := by
    intro t pr ps m hrec
    dsimp only [ρ] at hrec ⊢
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, hρ, _⟩ | ⟨_, _, hρ, _⟩ |
        ⟨_, _, hρ, _⟩ | ⟨hpos, _, m', hps, hρ, _⟩ | ⟨_, _, _, hns⟩
    · subst ht0; rw [hρ] at hrec; cases hrec
    · rw [hρ] at hrec; cases deliverFirst <;> simp at hrec
    · rw [hρ] at hrec; cases deliverFirst <;> simp at hrec
    · rw [hρ] at hrec; injection hrec with hs
      obtain ⟨hpr, ha⟩ := CAMPStep.mk.inj hs; injection ha with hpsEq hm
      exact ⟨hpos, hpr.symm, hpsEq.symm, by
        rw [← hm]; exact (hinv.2.2.2.2.2.1 t m' hps).2.1⟩
    · rcases hns with ⟨_, hρ, _⟩ | ⟨_, _, hρ, _⟩ | ⟨_, _, _, _, hρ, _⟩ |
          ⟨_, _, _, hρ, _⟩ | ⟨_, _, _, hρ, _⟩ <;> (rw [hρ] at hrec; cases hrec)
  have hsrVal : SRValidity ρ := fun t pr ps m h =>
    let r := hrec_prev t pr ps m h
    ⟨t - 1, by omega, by rw [r.2.1, r.2.2.1]; exact r.2.2.2⟩
  have hsrNoDup : SRNoDuplication ρ := by
    intro t₁ t₂ pr ps₁ ps₂ m h₁ h₂
    have r₁ := hrec_prev t₁ pr ps₁ m h₁
    have r₂ := hrec_prev t₂ pr ps₂ m h₂
    have hteq := soloA_send_id_uniq A deliverFirst p initVal (t₁ - 1) (t₂ - 1) p p p p m m
      r₁.2.2.2 r₂.2.2.2 rfl
    omega
  have hsrTerm : SRTermination ρ := by
    intro t ps pr m hnfPr hsend
    have hpr : pr = p := (hnf pr).1 hnfPr
    dsimp only [ρ] at hsend
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, hρ, _⟩ | ⟨_, _, hρ, _⟩ |
        ⟨_, _, hρ, _⟩ | ⟨_, _, _, _, hρ, _⟩ | ⟨_, hb0, _, hns⟩
    · subst ht0; rw [hρ] at hsend; cases hsend
    · rw [hρ] at hsend; cases deliverFirst <;> simp at hsend
    · rw [hρ] at hsend; cases deliverFirst <;> simp at hsend
    · rw [hρ] at hsend; cases hsend
    · rcases hns with ⟨_, hρ, _⟩ | ⟨_, _, hρ, _⟩ |
          ⟨to, pay, nxt, _, hρ, hrec⟩ | ⟨_, _, _, hρ, _⟩ | ⟨_, _, _, hρ, _⟩
      · rw [hρ] at hsend; cases hsend
      · rw [hρ] at hsend; cases hsend
      · rw [hρ] at hsend; injection hsend with hs
        obtain ⟨hps', ha⟩ := CAMPStep.mk.inj hs
        injection ha with hto hm
        rcases soloA_branch A deliverFirst p initVal (t + 1) with ⟨h0, _⟩ |
            ⟨_, hb1, _⟩ | ⟨_, hb2, _⟩ | ⟨_, _, m', hps, hρ1, _⟩ | ⟨_, _, hps, _⟩
        · omega
        · rw [hrec] at hb1; simp [hb0] at hb1
        · rw [hrec] at hb2; simp [hb0] at hb2
        · rw [hrec] at hps
          have htoEq : to = p := by rw [hto, hpr]
          simp only [htoEq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hps
          rw [← hps, hm] at hρ1
          refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
          rw [hpr, ← hps']; exact hρ1
        · rw [hrec] at hps
          have htoEq : to = p := by rw [hto, hpr]
          simp [htoEq] at hps
      · rw [hρ] at hsend; cases hsend
      · rw [hρ] at hsend; cases hsend
  refine ⟨⟨hsrVal, hsrNoDup, hsrTerm⟩, hnf, ?_, ?_⟩
  · intro t₁ t₂ q ksa v₁ v₂ h₁ h₂
    have e₁ := hinv.2.2.2.1 t₁ q ksa v₁ h₁
    have e₂ := hinv.2.2.2.1 t₂ q ksa v₂ h₂
    omega
  · intro t q ksa w hd
    dsimp only [ρ] at hd ⊢
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, hρ, _⟩ | ⟨_, _, hρ, _⟩ |
        ⟨_, _, hρ, _⟩ | ⟨_, _, _, _, hρ, _⟩ | ⟨_, _, _, hns⟩
    · subst ht0; rw [hρ] at hd; cases hd
    · rw [hρ] at hd; cases deliverFirst <;> simp at hd
    · rw [hρ] at hd; cases deliverFirst <;> simp at hd
    · rw [hρ] at hd; cases hd
    · rcases hns with ⟨_, hρ, _⟩ | ⟨_, _, hρ, _⟩ | ⟨_, _, _, _, hρ, _⟩ |
          ⟨_, _, _, hρ, _⟩ | ⟨val, nxt, _, hρ, _⟩
      · rw [hρ] at hd; cases hd
      · rw [hρ] at hd; cases hd
      · rw [hρ] at hd; cases hd
      · rw [hρ] at hd; cases hd
      · rw [hρ] at hd; injection hd with hs; obtain ⟨hq, ha⟩ := CAMPStep.mk.inj hs
        injection ha with hksa _
        exact ⟨0, by omega, initVal, by rw [← hq, ← hksa]; exact hinv.2.2.2.2.1⟩

/-- Invocation tick in `soloATrace` where process `p`'s `s`-th broadcast starts. -/
noncomputable def soloInvTick {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) (s : Nat) : Nat :=
  letI := Classical.propDecidable
  let stRec := soloARec A deliverFirst p initVal
  if h : ∃ t, s < (stRec t).bseq then
    Classical.choose (nat_least_of_ex h) - 1
  else 0

/-- Payload of process `p`'s `s`-th broadcast in `soloATrace`. -/
noncomputable def soloPay {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) (s : Nat) : Nat :=
  match soloATrace A deliverFirst p initVal (soloInvTick A deliverFirst p initVal s) with
  | some ⟨_, .bcastInvoke m⟩ => m.payload
  | _ => 0

/-- Shape of the `s`-th lockstep broadcast round of `soloATrace` starting at `soloInvTick`. -/
theorem soloInvTick_spec {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) {s : Nat}
    (hex : ∃ t, s < (soloARec A deliverFirst p initVal t).bseq) :
    let stRec := soloARec A deliverFirst p initVal
    let ρ := soloATrace A deliverFirst p initVal
    let t₀ := soloInvTick A deliverFirst p initVal s
    let m : BMsg := ⟨encodeProcSeq n p s, soloPay A deliverFirst p initVal s⟩
    0 < t₀ ∧ (stRec t₀).bseq = s ∧ (stRec t₀).bphase = 0 ∧ (stRec t₀).pendingSend = none ∧
    ρ t₀ = some ⟨p, .bcastInvoke m⟩ ∧
    ρ (t₀ + 1) = some ⟨p, if deliverFirst then .bcastDeliver p m else .bcastReturn m⟩ ∧
    ρ (t₀ + 2) = some ⟨p, if deliverFirst then .bcastReturn m else .bcastDeliver p m⟩ ∧
    (stRec (t₀ + 1)).bseq = s + 1 ∧ (stRec (t₀ + 1)).bphase = 1 ∧
    (stRec (t₀ + 2)).bseq = s + 1 ∧ (stRec (t₀ + 2)).bphase = 2 ∧
    (stRec (t₀ + 3)).bseq = s + 1 ∧ (stRec (t₀ + 3)).bphase = 0 ∧
    (∀ t, (stRec t).bseq = s → (stRec (t + 1)).bseq = s + 1 → t = t₀) := by
  intro stRec ρ t₀ m
  dsimp only [stRec, ρ]
  have hinv := soloA_step_invariants A deliverFirst p initVal
  have ht₀ : t₀ = Classical.choose (nat_least_of_ex hex) - 1 := by
    dsimp only [t₀, soloInvTick]
    split
    · rfl
    · rename_i hn; exact absurd hex hn
  have hsp := Classical.choose_spec (nat_least_of_ex hex)
  have ht₁_pos : 0 < Classical.choose (nat_least_of_ex hex) := by
    by_cases h0 : Classical.choose (nat_least_of_ex hex) = 0
    · exfalso; have hsp0 := hsp.1; rw [h0] at hsp0
      exact absurd hsp0 (by simp [soloARec])
    · exact Nat.pos_of_ne_zero h0
  have ht01 : t₀ + 1 = Classical.choose (nat_least_of_ex hex) := by rw [ht₀]; omega
  have hle0 : (soloARec A deliverFirst p initVal t₀).bseq ≤ s := by
    have := hsp.2 t₀ (by omega); omega
  have hlt1 : s < (soloARec A deliverFirst p initVal (t₀ + 1)).bseq := by
    rw [ht01]; exact hsp.1
  have hstep_le := soloA_bseq_step_le A deliverFirst p initVal t₀
  have hbq0 : (soloARec A deliverFirst p initVal t₀).bseq = s := by omega
  have hinv_t0 : ∃ m', soloATrace A deliverFirst p initVal t₀ = some ⟨p, .bcastInvoke m'⟩ := by
    by_cases hexInv : ∃ m', soloATrace A deliverFirst p initVal t₀ = some ⟨p, .bcastInvoke m'⟩
    · exact hexInv
    · exfalso; have heq := hinv.2.2.2.2.2.2.2.2.2.1 t₀ (fun m' h => hexInv ⟨m', h⟩); omega
  obtain ⟨m', hm'⟩ := hinv_t0
  have hb := hinv.2.2.2.2.2.2.2.2.1 t₀ m' hm'
  have hm_eq' : m' = m := by
    cases m' with | mk mid mpay =>
      have hbm := hb.2.2.2.1
      dsimp only at hbm
      have hid : mid = encodeProcSeq n p s := by rw [hbm, hbq0]
      have hpay : mpay = soloPay A deliverFirst p initVal s := by
        simp [soloPay, t₀, hm']
      simp [m, hid, hpay]
  rw [hm_eq'] at hm'
  have hb' := hinv.2.2.2.2.2.2.2.2.1 t₀ m hm'
  refine ⟨hb'.1, hbq0, hb'.2.1, hb'.2.2.1, hm', hb'.2.2.2.2.2.2.2.2.1,
    hb'.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hb'.2.2.2.2.1, hbq0], hb'.2.2.2.2.2.1,
    by rw [hb'.2.2.2.2.2.2.2.2.2.1, hbq0], hb'.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hb'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbq0],
    hb'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro t hbt hbt1
  by_cases hlt : t < t₀
  · have := soloA_bseq_mono A deliverFirst p initVal (show t + 1 ≤ t₀ by omega); omega
  · by_cases hgt : t₀ < t
    · have := soloA_bseq_mono A deliverFirst p initVal (show t₀ + 1 ≤ t by omega)
      have hbq1 : (stRec (t₀ + 1)).bseq = s + 1 := by rw [hb'.2.2.2.2.1, hbq0]
      omega
    · omega

private def lockstepActive (limit : Option Nat) (s : Nat) : Bool :=
  match limit with | none => true | some K => decide (s < K)

private theorem soloLockstepTrace_active_of_some {n : Nat} {p : Fin n}
    {deliverFirst : Bool} {limit : Option Nat} {pay : Nat → Nat}
    {u : Nat} {s0 : BStep n BMsg}
    (hu : (soloLockstepTrace n p deliverFirst limit pay).steps u = some s0) :
    lockstepActive limit (u / 3) = true := by
  dsimp only [soloLockstepTrace] at hu
  cases limit with
  | none => rfl
  | some K =>
    dsimp only [lockstepActive]
    by_cases h : u / 3 < K
    · simp [h]
    · simp [h] at hu

private theorem soloLockstepTrace_steps_of_active {n : Nat} {p : Fin n}
    {deliverFirst : Bool} {limit : Option Nat} {pay : Nat → Nat}
    {u : Nat} (hact : lockstepActive limit (u / 3) = true) :
    (soloLockstepTrace n p deliverFirst limit pay).steps u =
      let m : BMsg := ⟨encodeProcSeq n p (u / 3), pay (u / 3)⟩
      match u % 3 with
      | 0 => some ⟨p, .invoke m⟩
      | 1 => if deliverFirst then some ⟨p, .deliver p m⟩ else some ⟨p, .ret m⟩
      | _ => if deliverFirst then some ⟨p, .ret m⟩ else some ⟨p, .deliver p m⟩ := by
  dsimp only [soloLockstepTrace]
  cases limit with
  | none => rfl
  | some K =>
    dsimp only [lockstepActive] at hact
    simp only [hact, ↓reduceIte]
    rfl

/-- The broadcast trace extracted from `soloATrace` is admitted by `Spec` whenever `Spec`
admits every solo lockstep trace with the same `deliverFirst` choice. -/
theorem soloA_admissible_btrace {n : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) (Spec : BroadcastSpec n BMsg)
    (hsolo : ∀ (q : Fin n) (limit : Option Nat) (pay : Nat → Nat),
      Spec.Admissible (soloLockstepTrace n q deliverFirst limit pay)) :
    Spec.Admissible (extractBTrace (soloATrace A deliverFirst p initVal)) := by
  classical
  let stRec := soloARec A deliverFirst p initVal
  let ρ := soloATrace A deliverFirst p initVal
  let limit : Option Nat :=
    if h : ∃ K, ∀ t, (stRec t).bseq ≤ K then
      some (Classical.choose (nat_least_of_ex h))
    else none
  have hactive_iff : ∀ s : Nat,
      lockstepActive limit s = true ↔ ∃ t, s < (stRec t).bseq := by
    intro s
    dsimp only [lockstepActive, limit]
    by_cases h : ∃ K, ∀ t, (stRec t).bseq ≤ K
    · simp only [h, ↓reduceDIte, decide_eq_true_eq]
      have hsp := Classical.choose_spec (nat_least_of_ex h)
      constructor
      · intro hs
        by_cases hex : ∃ t, s < (stRec t).bseq
        · exact hex
        · exfalso
          exact hsp.2 s hs (fun t => Nat.le_of_not_lt (fun hgt => hex ⟨t, hgt⟩))
      · rintro ⟨t, ht⟩; exact Nat.lt_of_lt_of_le ht (hsp.1 t)
    · simp only [h, ↓reduceDIte, true_iff]
      by_cases hex : ∃ t, s < (stRec t).bseq
      · exact hex
      · exfalso; exact h ⟨s, fun t => Nat.le_of_not_lt (fun hgt => hex ⟨t, hgt⟩)⟩
  let β₁ := soloLockstepTrace n p deliverFirst limit (soloPay A deliverFirst p initVal)
  let β₂ := extractBTrace ρ
  have hinv := soloA_step_invariants A deliverFirst p initVal
  have hsr := soloA_sr_and_oneProp A deliverFirst p initVal
  have hcorr : β₁.correct = β₂.correct := by
    funext q; apply propext
    dsimp only [β₁, β₂, soloLockstepTrace, extractBTrace]
    exact (hsr.2.1 q).symm
  let fwd : Nat → Nat := fun u => soloInvTick A deliverFirst p initVal (u / 3) + u % 3
  have hstep1 : ∀ u s0, β₁.steps u = some s0 →
      (∃ t, u / 3 < (stRec t).bseq) ∧ β₂.steps (fwd u) = some s0 := by
    intro u s0 hu
    dsimp only [β₁] at hu
    have hact := soloLockstepTrace_active_of_some hu
    have hex : ∃ t, u / 3 < (stRec t).bseq := (hactive_iff (u / 3)).1 hact
    have htik := soloInvTick_spec A deliverFirst p initVal hex
    let t₀ := soloInvTick A deliverFirst p initVal (u / 3)
    let m : BMsg := ⟨encodeProcSeq n p (u / 3), soloPay A deliverFirst p initVal (u / 3)⟩
    refine ⟨hex, ?_⟩
    rw [soloLockstepTrace_steps_of_active hact] at hu
    have hu3 : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases hu3 with hr | hr | hr
    · simp only [hr] at hu ⊢; rw [← hu]
      dsimp only [β₂, extractBTrace, fwd, ρ]; simp only [hr, Nat.add_zero]
      rw [htik.2.2.2.2.1]; rfl
    · simp only [hr] at hu ⊢; rw [← hu]
      dsimp only [β₂, extractBTrace, fwd, ρ]; rw [hr]
      rw [htik.2.2.2.2.2.1]
      cases deliverFirst <;> rfl
    · simp only [hr] at hu ⊢; rw [← hu]
      dsimp only [β₂, extractBTrace, fwd, ρ]; rw [hr]
      rw [htik.2.2.2.2.2.2.1]
      cases deliverFirst <;> rfl
  have hmono : ∀ {u₁ u₂}, β₁.steps u₁ ≠ none → β₁.steps u₂ ≠ none → u₁ < u₂ →
      fwd u₁ < fwd u₂ := by
    intro u₁ u₂ h₁ h₂ hlt
    cases hu₁ : β₁.steps u₁ with
    | none => exact absurd hu₁ h₁
    | some s₁ =>
      cases hu₂ : β₁.steps u₂ with
      | none => exact absurd hu₂ h₂
      | some s₂ =>
        have ht₁ := soloInvTick_spec A deliverFirst p initVal (hstep1 u₁ s₁ hu₁).1
        have ht₂ := soloInvTick_spec A deliverFirst p initVal (hstep1 u₂ s₂ hu₂).1
        let t₁ := soloInvTick A deliverFirst p initVal (u₁ / 3)
        let t₂ := soloInvTick A deliverFirst p initVal (u₂ / 3)
        by_cases hdiv : u₁ / 3 = u₂ / 3
        · have : u₁ % 3 < u₂ % 3 := by omega
          dsimp only [fwd]; rw [hdiv]; omega
        · have hdiv_lt : u₁ / 3 < u₂ / 3 := by omega
          have hle_t : t₁ + 3 ≤ t₂ := by
            by_cases hlt' : t₂ < t₁ + 3
            · have ht1_le_t2 : t₁ ≤ t₂ := by
                by_cases hle : t₁ ≤ t₂
                · exact hle
                · have hbm : (stRec t₂).bseq ≤ (stRec t₁).bseq :=
                    soloA_bseq_mono A deliverFirst p initVal (by omega)
                  have hbq1 : (stRec t₁).bseq = u₁ / 3 := ht₁.2.1
                  have hbq2 : (stRec t₂).bseq = u₂ / 3 := ht₂.2.1
                  dsimp only [stRec, t₁, t₂] at hbm hbq1 hbq2
                  omega
              have hle_bq : (stRec t₂).bseq ≤ (stRec (t₁ + 3)).bseq :=
                soloA_bseq_mono A deliverFirst p initVal (by omega)
              have hbq3 : (stRec (t₁ + 3)).bseq = u₁ / 3 + 1 := ht₁.2.2.2.2.2.2.2.2.2.2.2.1
              have hbq2 : (stRec t₂).bseq = u₂ / 3 := ht₂.2.1
              have hbp2 : (stRec t₂).bphase = 0 := ht₂.2.2.1
              have hdisj : t₂ = t₁ ∨ t₂ = t₁ + 1 ∨ t₂ = t₁ + 2 := by omega
              rcases hdisj with ht2eq | ht2eq | ht2eq
              · have hbq1 : (stRec t₁).bseq = u₁ / 3 := ht₁.2.1
                rw [ht2eq] at hbq2
                dsimp only [stRec, t₁] at hbq1 hbq2
                omega
              · have hbp1' : (stRec (t₁ + 1)).bphase = 1 := ht₁.2.2.2.2.2.2.2.2.1
                rw [ht2eq] at hbp2
                dsimp only [stRec, t₁] at hbp2 hbp1'
                rw [hbp1'] at hbp2
                cases hbp2
              · have hbp2' : (stRec (t₁ + 2)).bphase = 2 := ht₁.2.2.2.2.2.2.2.2.2.2.1
                rw [ht2eq] at hbp2
                dsimp only [stRec, t₁] at hbp2 hbp2'
                rw [hbp2'] at hbp2
                cases hbp2
            · omega
          have : u₁ % 3 < 3 := Nat.mod_lt _ (by omega)
          change t₁ + u₁ % 3 < t₂ + u₂ % 3
          omega
  have hbwd_of_inv : ∀ ti m0, ρ ti = some ⟨p, .bcastInvoke m0⟩ →
      ∀ r < 3, ∃ u, β₁.steps u = β₂.steps (ti + r) ∧ fwd u = ti + r := by
    intro ti m0 hinvTi r hr
    have hbi := hinv.2.2.2.2.2.2.2.2.1 ti m0 hinvTi
    have hex : ∃ t', (stRec ti).bseq < (stRec t').bseq :=
      ⟨ti + 1, by rw [hbi.2.2.2.2.1]; exact Nat.lt_succ_self _⟩
    have htik := soloInvTick_spec A deliverFirst p initVal hex
    have hteq : ti = soloInvTick A deliverFirst p initVal (stRec ti).bseq :=
      htik.2.2.2.2.2.2.2.2.2.2.2.2.2 ti rfl hbi.2.2.2.2.1
    let u := 3 * (stRec ti).bseq + r
    have hu3 : u / 3 = (stRec ti).bseq ∧ u % 3 = r := ⟨by omega, by omega⟩
    have hact : lockstepActive limit (u / 3) = true :=
      (hactive_iff (u / 3)).2 (by rw [hu3.1]; exact hex)
    have hfwd_eq : fwd u = ti + r := by dsimp only [fwd]; rw [hu3.1, hu3.2, ← hteq]
    have hsame : β₁.steps u = β₂.steps (ti + r) := by
      have hm_eq : m0 = ⟨encodeProcSeq n p (stRec ti).bseq,
          soloPay A deliverFirst p initVal (stRec ti).bseq⟩ := by
        have h1 := htik.2.2.2.2.1
        have hinvTi' : soloATrace A deliverFirst p initVal ti = some ⟨p, .bcastInvoke m0⟩ := hinvTi
        rw [← hteq, hinvTi'] at h1
        injection h1 with hs'; obtain ⟨_, ha'⟩ := CAMPStep.mk.inj hs'
        injection ha' with hm'
      dsimp only [β₁, β₂, extractBTrace]
      rw [soloLockstepTrace_steps_of_active hact, hu3.1, hu3.2]
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl
      · simp [hinvTi, hm_eq, CAMPStep.toBStep, CAMPAction.toBAction]
      · dsimp only [ρ]
        rw [hbi.2.2.2.2.2.2.2.2.1, hm_eq]
        cases deliverFirst <;> (dsimp [CAMPStep.toBStep, CAMPAction.toBAction]; simp)
      · dsimp only [ρ]
        rw [hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm_eq]
        cases deliverFirst <;> (dsimp [CAMPStep.toBStep, CAMPAction.toBAction]; simp)
    exact ⟨u, hsame, hfwd_eq⟩
  have hbwd : ∀ t s, β₂.steps t = some s → ∃ u, β₁.steps u = some s ∧ fwd u = t := by
    intro t s ht
    have ht_orig : β₂.steps t = some s := ht
    simp only [β₂, extractBTrace, Option.bind_eq_some_iff] at ht
    obtain ⟨st₀, hρt, hst₀⟩ := ht
    dsimp only [ρ] at hρt
    rcases soloA_branch A deliverFirst p initVal t with ⟨ht0, hρ, _⟩ |
        ⟨htpos, hbp1, hρ, _⟩ | ⟨htpos, hbp2, hρ, _⟩ | ⟨_, _, _, _, hρ, _⟩ | ⟨_, _, _, hns⟩
    · subst ht0; rw [hρ] at hρt; injection hρt with heq; rw [← heq] at hst₀
      simp [CAMPStep.toBStep, CAMPAction.toBAction] at hst₀
    · obtain ⟨_, m0, hinv0, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.1 t hbp1
      obtain ⟨u, h1, h2⟩ := hbwd_of_inv (t - 1) m0 hinv0 1 (by omega)
      rw [show t - 1 + 1 = t by omega] at h1 h2
      rw [ht_orig] at h1; exact ⟨u, h1, h2⟩
    · obtain ⟨_, m0, hinv0, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2 t hbp2
      obtain ⟨u, h1, h2⟩ := hbwd_of_inv (t - 2) m0 hinv0 2 (by omega)
      rw [show t - 2 + 2 = t by omega] at h1 h2
      rw [ht_orig] at h1; exact ⟨u, h1, h2⟩
    · rw [hρ] at hρt; injection hρt with heq; rw [← heq] at hst₀
      simp [CAMPStep.toBStep, CAMPAction.toBAction] at hst₀
    · rcases hns with ⟨_, hρ, _⟩ | ⟨_, _, hρ, _⟩ | ⟨_, _, _, _, hρ, _⟩ |
          ⟨pay, nxt, _, hρ, _⟩ | ⟨_, _, _, hρ, _⟩
      · rw [hρ] at hρt; injection hρt with heq; rw [← heq] at hst₀
        simp [CAMPStep.toBStep, CAMPAction.toBAction] at hst₀
      · rw [hρ] at hρt; injection hρt with heq; rw [← heq] at hst₀
        simp [CAMPStep.toBStep, CAMPAction.toBAction] at hst₀
      · rw [hρ] at hρt; injection hρt with heq; rw [← heq] at hst₀
        simp [CAMPStep.toBStep, CAMPAction.toBAction] at hst₀
      · obtain ⟨u, h1, h2⟩ :=
          hbwd_of_inv t ⟨encodeProcSeq n p (stRec t).bseq, pay⟩ hρ 0 (by omega)
        rw [Nat.add_zero] at h1 h2
        rw [ht_orig] at h1; exact ⟨u, h1, h2⟩
      · rw [hρ] at hρt; injection hρt with heq; rw [← heq] at hst₀
        simp [CAMPStep.toBStep, CAMPAction.toBAction] at hst₀
  exact Spec.stutter_inv β₁ β₂
    (stutterEquivOfFwd β₁ β₂ hcorr fwd hmono (fun t s h => (hstep1 t s h).2) hbwd)
    (hsolo p limit (soloPay A deliverFirst p initVal))

/-- A strict `k`-set-agreement algorithm decides its own proposal in `soloATrace`, at a
quiescent tick (no open broadcast and no pending self-message), and at no other tick. -/
theorem soloA_terminates {n k : Nat} (A : KSAImpl n) (deliverFirst : Bool)
    (p : Fin n) (initVal : Nat) (Spec : BroadcastSpec n BMsg)
    (hsolo : ∀ (q : Fin n) (limit : Option Nat) (pay : Nat → Nat),
      Spec.Admissible (soloLockstepTrace n q deliverFirst limit pay))
    (hA : SolvesKSAStrict (k := k) Spec A) :
    ∃ td : Nat, 0 < td ∧
      soloATrace A deliverFirst p initVal td = some ⟨p, .ksaDecide 0 initVal⟩ ∧
      (soloARec A deliverFirst p initVal td).bphase = 0 ∧
      (soloARec A deliverFirst p initVal td).pendingSend = none ∧
      ∀ t q ksa w, soloATrace A deliverFirst p initVal t = some ⟨q, .ksaDecide ksa w⟩ → t = td := by
  let stRec := soloARec A deliverFirst p initVal
  let ρ := soloATrace A deliverFirst p initVal
  have hsr := soloA_sr_and_oneProp A deliverFirst p initVal
  have hbadm := soloA_admissible_btrace A deliverFirst p initVal Spec hsolo
  have hsolo0 : soloSt A deliverFirst p initVal 0 = A.init := by
    funext q; by_cases hq : q = p <;> simp [soloSt, soloARec, hq]
  have hbq0 : soloBseq A deliverFirst p initVal 0 = fun _ => 0 := by
    funext q; by_cases hq : q = p <;> simp [soloBseq, soloARec, hq]
  have hevol := soloA_evol A deliverFirst p initVal
  have huniq : UniqueSendIds ρ := fun t₁ t₂ p₁ p₂ to₁ to₂ m h₁ h₂ =>
    soloA_send_id_uniq A deliverFirst p initVal t₁ t₂ p₁ p₂ to₁ to₂ m m h₁ h₂ rfl
  have henv := ksaTraceEnv_spec hsr.1 (soloA_send_id_uniq A deliverFirst p initVal)
    (Spec.bc_validity _ hbadm) (Spec.bc_no_duplication _ hbadm) (Spec.well_formed _ hbadm)
    hsr.2.2.1 hsr.2.2.2 (Or.inl hA.1)
    (soloSt A deliverFirst p initVal) (soloBseq A deliverFirst p initVal) hsolo0 hbq0 hevol
  have honeDec : ∀ t₁ t₂ q ksa w₁ w₂,
      ρ t₁ = some ⟨q, .ksaDecide ksa w₁⟩ →
      ρ t₂ = some ⟨q, .ksaDecide ksa w₂⟩ → t₁ = t₂ := by
    intro t₁ t₂ q ksa w₁ w₂ h₁ h₂
    dsimp only [ρ] at h₁ h₂
    have e₁ := hevol t₁; rw [h₁] at e₁; dsimp only at e₁
    have e₂ := hevol t₂; rw [h₂] at e₂; dsimp only at e₂
    obtain ⟨rfl, _, nxt₁, hns₁, _⟩ := e₁.2
    obtain ⟨_, _, nxt₂, hns₂, _⟩ := e₂.2
    by_cases hlt : t₁ < t₂
    · exfalso
      have hreach₂ := (henv t₂).1
      have hst₂ := (henv t₂).2.1
      have hdec₂ : (ksaTraceEnv A ρ (soloSt A deliverFirst p initVal) t₂).decided q = true :=
        (henv t₂).2.2.2.2.1 q |>.2 ⟨t₁, hlt, w₁, h₁⟩
      have hfalse := ((hA.1 _ hreach₂ q).2 w₂ nxt₂ (by rw [hst₂]; exact hns₂)).2
      rw [hdec₂] at hfalse; cases hfalse
    · by_cases hgt : t₂ < t₁
      · exfalso
        have hreach₁ := (henv t₁).1
        have hst₁ := (henv t₁).2.1
        have hdec₁ : (ksaTraceEnv A ρ (soloSt A deliverFirst p initVal) t₁).decided q = true :=
          (henv t₁).2.2.2.2.1 q |>.2 ⟨t₂, hgt, w₂, h₂⟩
        have hfalse := ((hA.1 _ hreach₁ q).2 w₁ nxt₁ (by rw [hst₁]; exact hns₁)).2
        rw [hdec₁] at hfalse; cases hfalse
      · omega
  have hone : KSAOneShot ρ := ⟨hsr.2.2.1, honeDec, hsr.2.2.2⟩
  have hfair : KSAImplFair A ρ (soloSt A deliverFirst p initVal) := by
    intro t q hnfQ hnoIdle
    have hqp : q = p := (hsr.2.1 q).1 hnfQ
    rw [hqp] at hnoIdle ⊢
    have hinv := soloA_step_invariants A deliverFirst p initVal
    have hex_ready :
        ∃ t' ≥ t, t' > 0 ∧ (stRec t').bphase = 0 ∧ (stRec t').pendingSend = none := by
      dsimp only [stRec]
      let t₁ := max t 1
      have ht1_ge : 1 ≤ t₁ := Nat.le_max_right t 1
      by_cases hb0 : (soloARec A deliverFirst p initVal t₁).bphase = 0
      · cases hps : (soloARec A deliverFirst p initVal t₁).pendingSend with
        | none => exact ⟨t₁, Nat.le_max_left _ _, by omega, hb0, hps⟩
        | some m =>
          rcases soloA_branch A deliverFirst p initVal t₁ with ⟨h0, _⟩ | ⟨_, hb1, _⟩ |
              ⟨_, hb2, _⟩ | ⟨_, _, m', hps', _, hrec⟩ | ⟨_, _, hps', _⟩
          · omega
          · omega
          · omega
          · exact ⟨t₁ + 1, by omega, by omega, by rw [hrec]; exact hb0, by rw [hrec]⟩
          · rw [hps] at hps'; cases hps'
      · by_cases hb1 : (soloARec A deliverFirst p initVal t₁).bphase = 1
        · obtain ⟨_, m0, hinv0, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.1 t₁ hb1
          have hbi := hinv.2.2.2.2.2.2.2.2.1 (t₁ - 1) m0 hinv0
          rw [show t₁ - 1 + 3 = t₁ + 2 by omega] at hbi
          exact ⟨t₁ + 2, by omega, by omega, hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · have hb2 : (soloARec A deliverFirst p initVal t₁).bphase = 2 := by
            have := hinv.2.1 t₁; omega
          obtain ⟨_, m0, hinv0, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2 t₁ hb2
          have hbi := hinv.2.2.2.2.2.2.2.2.1 (t₁ - 2) m0 hinv0
          have ht1_ge2 : 2 ≤ t₁ := by have := (hinv.2.2.2.2.2.2.2.2.2.2.2 t₁ hb2).1; omega
          rw [show t₁ - 2 + 3 = t₁ + 1 by omega] at hbi
          exact ⟨t₁ + 1, by omega, by omega, hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    obtain ⟨t', ht'ge, ht'pos, hb0, hps⟩ := hex_ready
    dsimp only [stRec] at hb0 hps
    have hni := hnoIdle t' ht'ge
    rcases soloA_branch A deliverFirst p initVal t' with ⟨h0, _⟩ | ⟨_, hb1, _⟩ |
        ⟨_, hb2, _⟩ | ⟨_, _, m', hps', _⟩ | ⟨_, _, _, hns⟩
    · omega
    · omega
    · omega
    · rw [hps] at hps'; cases hps'
    · rcases hns with ⟨hidle, _, _⟩ | ⟨nxt, hloc, hρ, _⟩ | ⟨to, pay, nxt, hsend, hρ, _⟩ |
          ⟨pay, nxt, hbi, hρ, _⟩ | ⟨val, nxt, hdec, hρ, _⟩
      · exfalso; simp [soloSt, hidle] at hni
      · refine ⟨t', ht'ge, ⟨p, .localStep⟩, hρ, rfl, ?_⟩
        simp [soloSt, hloc]
      · exact ⟨t', ht'ge, ⟨p, .send to ⟨encodeProcSeq n p (stRec t').sendSeq, pay⟩⟩,
          hρ, rfl, trivial⟩
      · exact ⟨t', ht'ge, ⟨p, .bcastInvoke ⟨encodeProcSeq n p (stRec t').bseq, pay⟩⟩,
          hρ, rfl, trivial⟩
      · exact ⟨t', ht'ge, ⟨p, .ksaDecide 0 val⟩, hρ, rfl, trivial⟩
  have hadmRun : AdmissibleKSAImplStrictRun Spec A ρ :=
    ⟨hsr.1, hbadm, ⟨soloSt A deliverFirst p initVal, soloBseq A deliverFirst p initVal,
      hsolo0, hbq0, hevol, hfair, hone⟩, huniq⟩
  have hkres := hA.2 ρ hadmRun
  have hinv := soloA_step_invariants A deliverFirst p initVal
  obtain ⟨td, htd, w, hdec⟩ := hkres.2.2 0 p 0 initVal ((hsr.2.1 p).2 rfl) hinv.2.2.2.2.1
  obtain ⟨tp, _, q, hprop⟩ := hkres.1 td p 0 w hdec
  have heq := hinv.2.2.2.1 tp q 0 w hprop
  have hw : w = initVal := heq.2.2.2
  rw [hw] at hdec
  dsimp only [ρ] at hdec
  rcases soloA_branch A deliverFirst p initVal td with ⟨h0, _⟩ | ⟨_, hb1, hρ, _⟩ |
      ⟨_, hb2, hρ, _⟩ | ⟨_, _, m', _, hρ, _⟩ | ⟨_, hb0, hps, hns⟩
  · omega
  · rw [hρ] at hdec; cases deliverFirst <;> simp at hdec
  · rw [hρ] at hdec; cases deliverFirst <;> simp at hdec
  · rw [hρ] at hdec; cases hdec
  · refine ⟨td, htd, hdec, hb0, hps, fun t q ksa w' ht => ?_⟩
    have hq : q = p := by
      obtain ⟨act, hact⟩ := hinv.1 t
      have ht' : soloATrace A deliverFirst p initVal t = some ⟨q, .ksaDecide ksa w'⟩ := ht
      rw [hact] at ht'; injection ht' with hs; exact (congrArg CAMPStep.proc hs).symm
    rw [hq] at ht
    have hksa : ksa = 0 := by
      have e := hevol t; rw [ht] at e; exact e.2.1
    rw [hksa] at ht
    exact honeDec t td p 0 w' initVal ht hdec

end SoloARunAndHelpers

end PNP.GayMP24SoloRunEnvCore
