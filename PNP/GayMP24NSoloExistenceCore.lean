/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24CAMPBroadcastCore
import PNP.GayMP24AdversarialSchedulerCore

/-!
# Termination, `SR-Termination`, and `N`-Solo Execution Existence (Gay–Mostéfaoui–Perrin 2024)

Formalizes Sections 4.2–4.3 and Appendix A (`Lemmas 11–12`, `γ_j^+`, and `Lemma 14`) of:
- Sylvain Gay, Achour Mostéfaoui, and Matthieu Perrin, *"No Symmetric Broadcast Abstraction
  Characterizes $k$-Set-Agreement in Message-Passing Systems"*, OPODIS 2024, LIPIcs Vol. 324,
  Art. 21, pp. 21:1–21:20 (`https://doi.org/10.4230/LIPIcs.OPODIS.2024.21`).

Specifically constructs and proves:
- `ResetStepSummary`, `ResetInv`, and `ksaDecide_lt_reset_of_allDecidedBelow`: single-step and
  inductive invariants for Line-25 `local_del` resets, `drainL23` pre-invocation delivery drains
  (`[E2]`), and decision ordering relative to resets (`[E1]`, `[P2-1]`).
- `gammaInfTrace` (`γ_i^∞`) and `sched_reaches_suffix` (**Lemma 11**): finite termination of the
  `k + 1` sequential rounds for every `k ≥ 2` and `N : Nat`.
- `alphaPlus_srTermination` (**Lemma 12**) and `alphaPlus_admissible`: full `CAMP_n[k-SA]`
  admissibility of the completed execution `α^+` (`[P2-2]`).
- `gammaPlusTrace` (`γ_j^+`) and `admitsPrefixNSolo_of_implementsBroadcast` (**Lemma 14**):
  existence of `N`-solo executions for any broadcast abstraction implemented in `CAMP_n[k-SA]`
  with `k ≥ 2`, plus concrete `[P2-1]` and `[P2-2]` separation witnesses.
-/

namespace PNP.GayMP24NSoloExistenceCore

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24AdversarialSchedulerCore

/-! ## Section 1: Reset, Drain, and Decision Ordering Invariants -/

section ResetInvariants

/-- Membership or popped-element dichotomy for `popFirst`. -/
theorem mem_or_eq_of_popFirst {α : Type} {pred : α → Bool} {xs rest : List α} {y e : α}
    (hpop : popFirst pred xs = some (y, rest)) (he : e ∈ xs) :
    e = y ∨ e ∈ rest := by
  induction xs generalizing rest y with
  | nil => cases he
  | cons x xs ih =>
    simp only [popFirst] at hpop
    by_cases hp : pred x
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
      obtain ⟨rfl, rfl⟩ := hpop
      cases List.mem_cons.1 he with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr h
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
        Prod.mk.injEq] at hpop
      obtain ⟨⟨y', rest'⟩, hrec, rfl, rfl⟩ := hpop
      cases List.mem_cons.1 he with
      | inl h => subst h; exact Or.inr List.mem_cons_self
      | inr h =>
        cases ih hrec h with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr (List.mem_cons_of_mem _ hmem)

/-- Popping strictly decreases list length. -/
theorem popFirst_length_lt {α : Type} {pred : α → Bool} {xs rest : List α} {y : α}
    (hpop : popFirst pred xs = some (y, rest)) : rest.length < xs.length := by
  induction xs generalizing rest y with
  | nil => simp [popFirst] at hpop
  | cons x xs ih =>
    simp only [popFirst] at hpop
    by_cases hp : pred x
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
      obtain ⟨_, rfl⟩ := hpop; simp
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
        Prod.mk.injEq] at hpop
      obtain ⟨⟨y', rest'⟩, hrec, _, rfl⟩ := hpop
      have := ih hrec; simp; omega

/-- Bounded universal maximum over finite `Nat` witnesses. -/
theorem exists_max_bound {α : Type} (l : List α) (P : α → Nat → Prop)
    (h : ∀ a ∈ l, ∃ t : Nat, P a t) :
    ∃ T : Nat, ∀ a ∈ l, ∃ t < T, P a t := by
  induction l with
  | nil => exact ⟨0, fun _ hm => by cases hm⟩
  | cons x xs ih =>
    obtain ⟨tx, htx⟩ := h x List.mem_cons_self
    obtain ⟨Txs, hTxs⟩ := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    refine ⟨max (tx + 1) Txs, fun a ha => ?_⟩
    cases List.mem_cons.1 ha with
    | inl hax =>
      subst hax
      exact ⟨tx, Nat.lt_of_lt_of_le (Nat.lt_succ_self tx) (Nat.le_max_left _ _), htx⟩
    | inr hxx =>
      obtain ⟨t, ht, hP⟩ := hTxs a hxx
      exact ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _), hP⟩

private def loopKSAVal {n k : Nat} {State : Type} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (s : SchedState n k State) (i : Fin (k + 1)) (ksa val : Nat) : Nat :=
  if decide (i.val = k) && allDecidedBelow k hkn s.ksaDec ksa then
    match decidedAt s.ksaDec (finInc hkn ⟨k - 1, by omega⟩) ksa with
    | some wk => wk
    | none => val
  else val

private theorem schedStep_loopKSADecide_cases {n k : Nat} {hkn : k + 1 ≤ n} {hk : 2 ≤ k} {N : Nat}
    {B : BImpl n} {s : SchedState n k B.State} {i : Fin (k + 1)} {ksa val : Nat}
    (hph : s.phase = .loopKSADecide i ksa val) :
    let w := loopKSAVal hkn hk s i ksa val
    (schedStep hkn hk N B s).2 = some ⟨finInc hkn i, .ksaDecide ksa w⟩ ∧
    ((schedStep hkn hk N B s).1.phase = .drainL23 ∨ (schedStep hkn hk N B s).1.phase = .loopStep i) ∧
    (schedStep hkn hk N B s).1.lastResetEndTick = s.lastResetEndTick ∧
    (schedStep hkn hk N B s).1.allSent = s.allSent ∧
    (schedStep hkn hk N B s).1.pendingP2P = s.pendingP2P ∧
    (schedStep hkn hk N B s).1.ksaDec = (finInc hkn i, ksa, w) :: s.ksaDec ∧
    (schedStep hkn hk N B s).1.tick = s.tick + 1 := by
  simp only [schedStep, hph]
  let P : SchedState n k B.State × Option (CAMPStep n) → Prop := fun ab =>
    ab.2 = some ⟨finInc hkn i, .ksaDecide ksa (loopKSAVal hkn hk s i ksa val)⟩ ∧
    (ab.1.phase = .drainL23 ∨ ab.1.phase = .loopStep i) ∧
    ab.1.lastResetEndTick = s.lastResetEndTick ∧
    ab.1.allSent = s.allSent ∧
    ab.1.pendingP2P = s.pendingP2P ∧
    ab.1.ksaDec = (finInc hkn i, ksa, loopKSAVal hkn hk s i ksa val) :: s.ksaDec ∧
    ab.1.tick = s.tick + 1
  have hite : ∀ (c : Bool) (a b : SchedState n k B.State × Option (CAMPStep n)),
      P a → P b → P (if c = true then a else b) := fun c _ _ ha hb => by
    cases c <;> simp [ha, hb]
  change P (if _ = true then _ else _)
  refine hite _ _ _ ?_ ?_
  · exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem schedStep_loopKSADecide_fields {n k : Nat} {hkn : k + 1 ≤ n} {hk : 2 ≤ k} {N : Nat}
    {B : BImpl n} {s : SchedState n k B.State} {i : Fin (k + 1)} {ksa val : Nat}
    (hph : s.phase = .loopKSADecide i ksa val) :
    (schedStep hkn hk N B s).1.openInv = s.openInv ∧
    (schedStep hkn hk N B s).1.curSelfDel = s.curSelfDel ∧
    ((schedStep hkn hk N B s).1.phase = .drainL23 ∧ (schedStep hkn hk N B s).1.localDel = -1 ∨
     (schedStep hkn hk N B s).1.phase = .loopStep i ∧ (schedStep hkn hk N B s).1.localDel = s.localDel) ∧
    ((schedStep hkn hk N B s).1.phase = .drainL23 →
      (decide (i.val + 1 = k) && allDecidedBelow k hkn
        ((finInc hkn i, ksa, loopKSAVal hkn hk s i ksa val) :: s.ksaDec) ksa) = true) ∧
    (schedStep hkn hk N B s).1.curMsg = s.curMsg := by
  simp only [schedStep, hph]
  let w := loopKSAVal hkn hk s i ksa val
  let cond := decide (i.val + 1 = k) &&
    allDecidedBelow k hkn ((finInc hkn i, ksa, w) :: s.ksaDec) ksa
  let P : SchedState n k B.State × Option (CAMPStep n) → Prop := fun ab =>
    ab.1.openInv = s.openInv ∧
    ab.1.curSelfDel = s.curSelfDel ∧
    (ab.1.phase = .drainL23 ∧ ab.1.localDel = -1 ∨
     ab.1.phase = .loopStep i ∧ ab.1.localDel = s.localDel) ∧
    (ab.1.phase = .drainL23 → cond = true) ∧
    ab.1.curMsg = s.curMsg
  change P (if cond = true then _ else _)
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte]
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, fun _ => hc, rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩, fun hp => (by cases hp), rfl⟩

/-- Compact single-step summary for reset, queue, and phase transitions of `schedStep`. -/
structure ResetStepSummary {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (B : BImpl n)
    (s s' : SchedState n k B.State) (step? : Option (CAMPStep n)) : Prop where
  -- Tick counter increments by 1.
  tick_succ : s'.tick = s.tick + 1
  -- `lastResetEndTick` either persists or becomes `some (s.tick + 1)` on `.drainL23` exit.
  lastReset_spec : s'.lastResetEndTick = s.lastResetEndTick ∨
    (s.phase = .drainL23 ∧ step? = none ∧ s'.lastResetEndTick = some (s.tick + 1) ∧
      s'.phase = .loopStep ⟨k - 1, by omega⟩ ∧
      ∀ e ∈ s'.pendingP2P,
        !(e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩))
  -- Any message added to `pendingP2P` comes from `.send` with `id = s.nextP2PId`.
  pending_push : ∀ e, e ∈ s'.pendingP2P → e ∉ s.pendingP2P →
    step? = some ⟨e.1, .send e.2.1 e.2.2⟩ ∧ e.2.2.id = s.nextP2PId
  -- Any message removed from `pendingP2P` was delivered by `.receive`.
  pending_pop : ∀ e, e ∈ s.pendingP2P → e ∉ s'.pendingP2P →
    step? = some ⟨e.2.1, .receive e.1 e.2.2⟩
  -- Every `.send` step either pushes onto `pendingP2P` or enters `.selfRecv`.
  send_pushed_or_selfRecv : ∀ ps pr msg, step? = some ⟨ps, .send pr msg⟩ →
    (ps, pr, msg) ∈ s'.pendingP2P ∨
    (∃ i, s'.phase = .selfRecv i msg ∧ ps = finInc hkn i ∧ pr = finInc hkn i)
  -- Exiting `.selfRecv` immediately emits `.receive` and returns to `.loopStep`.
  selfRecv_exit : ∀ i msg, s.phase = .selfRecv i msg →
    step? = some ⟨finInc hkn i, .receive (finInc hkn i) msg⟩ ∧
    s'.phase = .loopStep i ∧
    s'.pendingP2P = s.pendingP2P
  -- Exiting `.drainL23` updates `lastResetEndTick` and enters `.loopStep ⟨k - 1, _⟩`.
  drain_exit : s.phase = .drainL23 → s'.phase ≠ .drainL23 →
    step? = none ∧ s'.lastResetEndTick = some (s.tick + 1) ∧
    s'.phase = .loopStep ⟨k - 1, by omega⟩ ∧ s'.pendingP2P = s.pendingP2P
  -- Staying in `.drainL23` strictly shrinks `pendingP2P` and emits `(pk, pk1)` `.receive`.
  drain_stay : s.phase = .drainL23 → s'.phase = .drainL23 →
    s'.pendingP2P.length < s.pendingP2P.length ∧
    ∃ m, step? = some ⟨finInc hkn ⟨k, Nat.lt_succ_self k⟩,
      .receive (finInc hkn ⟨k - 1, by omega⟩) m⟩
  -- Any new `(p, ksa, w)` entry in `ksaDec` was emitted as `.ksaDecide` on this step.
  ksaDec_new : ∀ p ksa w, (p, ksa, w) ∈ s'.ksaDec → (p, ksa, w) ∉ s.ksaDec →
    step? = some ⟨p, .ksaDecide ksa w⟩

/-- Every transition `(s', step?) = schedStep hkn hk N B s` satisfies `ResetStepSummary`. -/
theorem schedStep_resetSummary {n k : Nat} {hkn : k + 1 ≤ n} {hk : 2 ≤ k} {N : Nat}
    {B : BImpl n} (s : SchedState n k B.State) :
    ResetStepSummary hkn hk B s (schedStep hkn hk N B s).1 (schedStep hkn hk N B s).2 := by
  let pk := finInc hkn ⟨k - 1, by omega⟩
  let pk1 := finInc hkn ⟨k, Nat.lt_succ_self k⟩
  cases hph : s.phase with
  | loopStep i =>
    by_cases hc : ((s.openInv (finInc hkn i)).isNone && s.curSelfDel) = true
    · by_cases hn : s.localDel < (N : Int)
      · refine ⟨by simp [schedStep, hph, hc, hn], Or.inl (by simp [schedStep, hph, hc, hn]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e h1 h2; simp [schedStep, hph, hc, hn] at h1; exact absurd h1 h2
        · intro e h1 h2; simp [schedStep, hph, hc, hn] at h2; exact absurd h1 h2
        · intro _ _ _ h; simp [schedStep, hph, hc, hn] at h
        · intro _ _ h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro p ksa w h1 h2; simp [schedStep, hph, hc, hn] at h1; exact absurd h1 h2
      · refine ⟨by simp [schedStep, hph, hc, hn], Or.inl (by simp [schedStep, hph, hc, hn]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e h1 h2; simp [schedStep, hph, hc, hn] at h1; exact absurd h1 h2
        · intro e h1 h2; simp [schedStep, hph, hc, hn] at h2; exact absurd h1 h2
        · intro _ _ _ h; simp [schedStep, hph, hc, hn] at h
        · intro _ _ h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro p ksa w h1 h2; simp [schedStep, hph, hc, hn] at h1; exact absurd h1 h2
    · cases hns : B.nextStep (finInc hkn i) (s.bState (finInc hkn i)) with
      | send to pay nxt =>
        by_cases hs : (to == finInc hkn i) = true
        · have hto : to = finInc hkn i := by simpa using hs
          refine ⟨by simp [schedStep, hph, hc, hns, hs], Or.inl (by simp [schedStep, hph, hc, hns, hs]),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro e h1 h2; simp [schedStep, hph, hc, hns, hs] at h1; exact absurd h1 h2
          · intro e h1 h2; simp [schedStep, hph, hc, hns, hs] at h2; exact absurd h1 h2
          · intro ps pr msg h
            simp only [schedStep, hph, hc, Bool.false_eq_true, ↓reduceIte, hns, hs,
              Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.send.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact Or.inr ⟨i, by simp [schedStep, hph, hc, hns, hs], rfl, hto⟩
          · intro _ _ h; rw [hph] at h; cases h
          · intro h; rw [hph] at h; cases h
          · intro h; rw [hph] at h; cases h
          · intro p ksa w h1 h2; simp [schedStep, hph, hc, hns, hs] at h1; exact absurd h1 h2
        · refine ⟨by simp [schedStep, hph, hc, hns, hs], Or.inl (by simp [schedStep, hph, hc, hns, hs]),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro e h1 h2
            simp only [schedStep, hph, hc, Bool.false_eq_true, ↓reduceIte, hns, hs,
              List.mem_append, List.mem_singleton] at h1
            cases h1 with
            | inl h => exact absurd h h2
            | inr heq => subst heq; exact ⟨by simp [schedStep, hph, hc, hns, hs], rfl⟩
          · intro e h1 h2
            simp only [schedStep, hph, hc, Bool.false_eq_true, ↓reduceIte, hns, hs,
              List.mem_append, List.mem_singleton] at h2
            exact absurd (Or.inl h1) h2
          · intro ps pr msg h
            simp only [schedStep, hph, hc, Bool.false_eq_true, ↓reduceIte, hns, hs,
              Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.send.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact Or.inl (by simp [schedStep, hph, hc, hns, hs])
          · intro _ _ h; rw [hph] at h; cases h
          · intro h; rw [hph] at h; cases h
          · intro h; rw [hph] at h; cases h
          · intro p ksa w h1 h2; simp [schedStep, hph, hc, hns, hs] at h1; exact absurd h1 h2
      | _ =>
        refine ⟨by simp [schedStep, hph, hc, hns], Or.inl (by simp [schedStep, hph, hc, hns]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e h1 h2; simp [schedStep, hph, hc, hns] at h1; exact absurd h1 h2
        · intro e h1 h2; simp [schedStep, hph, hc, hns] at h2; exact absurd h1 h2
        · intro _ _ _ h; simp [schedStep, hph, hc, hns] at h
        · intro _ _ h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro p ksa w h1 h2; simp [schedStep, hph, hc, hns] at h1; exact absurd h1 h2
  | selfRecv i msg =>
    refine ⟨by simp [schedStep, hph], Or.inl (by simp [schedStep, hph]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e h1 h2; simp [schedStep, hph] at h1; exact absurd h1 h2
    · intro e h1 h2; simp [schedStep, hph] at h2; exact absurd h1 h2
    · intro _ _ _ h; simp [schedStep, hph] at h
    · intro i' m' h
      rw [hph] at h; injection h with hi hm; subst hi; subst hm
      exact ⟨by simp [schedStep, hph], by simp [schedStep, hph], by simp [schedStep, hph]⟩
    · intro h; rw [hph] at h; cases h
    · intro h; rw [hph] at h; cases h
    · intro p ksa w h1 h2; simp [schedStep, hph] at h1; exact absurd h1 h2
  | loopKSADecide i ksa val =>
    have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hph
    refine ⟨hkc.2.2.2.2.2.2, Or.inl hkc.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e h1 h2; rw [hkc.2.2.2.2.1] at h1; exact absurd h1 h2
    · intro e h1 h2; rw [hkc.2.2.2.2.1] at h2; exact absurd h1 h2
    · intro _ _ _ h; rw [hkc.1] at h; cases h
    · intro _ _ h; rw [hph] at h; cases h
    · intro h; rw [hph] at h; cases h
    · intro h; rw [hph] at h; cases h
    · intro p ksa' w' h1 h2
      rw [hkc.2.2.2.2.2.1] at h1
      cases List.mem_cons.1 h1 with
      | inl heq =>
        injection heq with h1' h23; injection h23 with h2' h3'
        subst h1'; subst h2'; subst h3'; exact hkc.1
      | inr hmem => exact absurd hmem h2
  | drainL23 =>
    cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
        e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
        s.pendingP2P with
    | none =>
      refine ⟨by simp [schedStep, hph, hpop], Or.inr ⟨hph, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [schedStep, hph, hpop]
      · simp [schedStep, hph, hpop]
      · simp [schedStep, hph, hpop]
      · intro e he; simp [schedStep, hph, hpop] at he
        simp [(popFirst_none_iff.1 hpop) e he]
      · intro e h1 h2; simp [schedStep, hph, hpop] at h1; exact absurd h1 h2
      · intro e h1 h2; simp [schedStep, hph, hpop] at h2; exact absurd h1 h2
      · intro _ _ _ h; simp [schedStep, hph, hpop] at h
      · intro _ _ h; rw [hph] at h; cases h
      · intro _ _; exact ⟨by simp [schedStep, hph, hpop], by simp [schedStep, hph, hpop],
          by simp [schedStep, hph, hpop], by simp [schedStep, hph, hpop]⟩
      · intro _ h'; simp [schedStep, hph, hpop] at h'
      · intro p ksa w h1 h2; simp [schedStep, hph, hpop] at h1; exact absurd h1 h2
    | some yr =>
      rcases yr with ⟨⟨ps', pr', m'⟩, rest'⟩
      have hpred := (popFirst_mem hpop).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨rfl, rfl⟩ := hpred
      refine ⟨by simp [schedStep, hph, hpop], Or.inl (by simp [schedStep, hph, hpop]),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e h1 h2
        simp only [schedStep, hph, hpop] at h1
        exact absurd (popFirst_mem_rest hpop h1) h2
      · intro e h1 h2
        simp only [schedStep, hph, hpop] at h2
        cases mem_or_eq_of_popFirst hpop h1 with
        | inl heq => subst heq; simp [schedStep, hph, hpop]
        | inr hrest => exact absurd hrest h2
      · intro _ _ _ h; simp [schedStep, hph, hpop] at h
      · intro _ _ h; rw [hph] at h; cases h
      · intro _ hne; simp [schedStep, hph, hpop] at hne
      · intro _ _
        refine ⟨?_, m', by simp [schedStep, hph, hpop]⟩
        simp only [schedStep, hph, hpop]
        exact popFirst_length_lt hpop
      · intro p ksa w h1 h2; simp [schedStep, hph, hpop] at h1; exact absurd h1 h2
  | suffixStep slot =>
    by_cases hev : slot % 2 = 0
    · cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
          e.2.1 == finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
          s.pendingP2P with
      | none =>
        refine ⟨by simp [schedStep, hph, hev, hpop], Or.inl (by simp [schedStep, hph, hev, hpop]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e h1 h2; simp [schedStep, hph, hev, hpop] at h1; exact absurd h1 h2
        · intro e h1 h2; simp [schedStep, hph, hev, hpop] at h2; exact absurd h1 h2
        · intro _ _ _ h; simp [schedStep, hph, hev, hpop] at h
        · intro _ _ h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro p ksa w h1 h2; simp [schedStep, hph, hev, hpop] at h1; exact absurd h1 h2
      | some yr =>
        rcases yr with ⟨⟨ps', pr', m'⟩, rest'⟩
        have hpred := (popFirst_mem hpop).2
        simp only [beq_iff_eq] at hpred
        subst hpred
        refine ⟨by simp [schedStep, hph, hev, hpop], Or.inl (by simp [schedStep, hph, hev, hpop]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e h1 h2
          simp only [schedStep, hph, hev, hpop] at h1
          exact absurd (popFirst_mem_rest hpop h1) h2
        · intro e h1 h2
          simp only [schedStep, hph, hev, hpop] at h2
          cases mem_or_eq_of_popFirst hpop h1 with
          | inl heq => subst heq; simp [schedStep, hph, hev, hpop]
          | inr hrest => exact absurd hrest h2
        · intro _ _ _ h; simp [schedStep, hph, hev, hpop] at h
        · intro _ _ h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro p ksa w h1 h2; simp [schedStep, hph, hev, hpop] at h1; exact absurd h1 h2
    · let p := finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩
      cases hns : B.nextStep p (s.bState p) with
      | send to pay nxt =>
        refine ⟨by simp [schedStep, hph, hev, hns, p], Or.inl (by simp [schedStep, hph, hev, hns, p]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e h1 h2
          simp only [schedStep, hph, hev, ↓reduceIte, hns, p,
            List.mem_append, List.mem_singleton] at h1
          cases h1 with
          | inl h => exact absurd h h2
          | inr heq => subst heq; exact ⟨by simp [schedStep, hph, hev, hns, p], rfl⟩
        · intro e h1 h2
          simp only [schedStep, hph, hev, ↓reduceIte, hns, p,
            List.mem_append, List.mem_singleton] at h2
          exact absurd (Or.inl h1) h2
        · intro ps pr msg h
          simp only [schedStep, hph, hev, ↓reduceIte, hns, p,
            Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.send.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inl (by simp [schedStep, hph, hev, hns, p])
        · intro _ _ h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro p' ksa w h1 h2; simp [schedStep, hph, hev, hns, p] at h1; exact absurd h1 h2
      | _ =>
        refine ⟨by simp [schedStep, hph, hev, hns, p], Or.inl (by simp [schedStep, hph, hev, hns, p]),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e h1 h2; simp [schedStep, hph, hev, hns, p] at h1; exact absurd h1 h2
        · intro e h1 h2; simp [schedStep, hph, hev, hns, p] at h2; exact absurd h1 h2
        · intro _ _ _ h; simp [schedStep, hph, hev, hns, p] at h
        · intro _ _ h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro h; rw [hph] at h; cases h
        · intro p' ksa w h1 h2; simp [schedStep, hph, hev, hns, p] at h1; exact absurd h1 h2
  | suffixKSADecide i ksa val ns =>
    refine ⟨by simp [schedStep, hph], Or.inl (by simp [schedStep, hph]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e h1 h2; simp [schedStep, hph] at h1; exact absurd h1 h2
    · intro e h1 h2; simp [schedStep, hph] at h2; exact absurd h1 h2
    · intro _ _ _ h; simp [schedStep, hph] at h
    · intro _ _ h; rw [hph] at h; cases h
    · intro h; rw [hph] at h; cases h
    · intro h; rw [hph] at h; cases h
    · intro p ksa' w' h1 h2
      simp only [schedStep, hph, List.mem_cons] at h1
      cases h1 with
      | inl heq =>
        injection heq with h1' h23; injection h23 with h2' h3'
        subst h1'; subst h2'; subst h3'
        simp [schedStep, hph]
      | inr hmem => exact absurd hmem h2

/-- Tick-level instantiation of `ResetStepSummary` at `runSchedState hkn hk N B t`. -/
theorem runSchedState_resetSummary {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (t : Nat) :
    ResetStepSummary hkn hk B (runSchedState hkn hk N B t)
      (runSchedState hkn hk N B (t + 1)) (alphaPlusTrace hkn hk N B t) :=
  schedStep_resetSummary (runSchedState hkn hk N B t)

/-- Inductive invariant tracking `lastResetEndTick`, drained `(pk, pk1)` P2P messages, and
`pendingP2P` completeness along `runSchedState`. -/
structure ResetInv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    (t : Nat) (s : SchedState n k B.State) : Prop where
  -- Any `lastResetEndTick = some tR` equals `tExit + 1 ≤ s.tick` where `drainL23` finished.
  reset_lt : ∀ tR, s.lastResetEndTick = some tR →
    tR ≤ s.tick ∧
    tR > 0 ∧
    (runSchedState hkn hk N B (tR - 1)).phase = .drainL23 ∧
    alphaPlusTrace hkn hk N B (tR - 1) = none ∧
    ∀ e ∈ (runSchedState hkn hk N B tR).pendingP2P,
      !(e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
  -- Outside `.drainL23`, any `(pk, pk1)` pending message has `id ≥ nextP2PId` at `tR`.
  pk_pk1_pend_after_reset : s.phase ≠ .drainL23 → ∀ tR, s.lastResetEndTick = some tR →
    ∀ e ∈ s.pendingP2P,
      e.1 = finInc hkn ⟨k - 1, by omega⟩ →
      e.2.1 = finInc hkn ⟨k, Nat.lt_succ_self k⟩ →
      (runSchedState hkn hk N B tR).nextP2PId ≤ e.2.2.id
  -- Every sent message is pending, waiting for immediate `selfRecv`, or already received.
  allSent_pend_or_recvd : ∀ ps pr msg, (ps, pr, msg) ∈ s.allSent →
    (ps, pr, msg) ∈ s.pendingP2P ∨
    (∃ i, s.phase = .selfRecv i msg ∧ ps = finInc hkn i ∧ pr = finInc hkn i) ∨
    ∃ tr < s.tick, alphaPlusTrace hkn hk N B tr = some ⟨pr, .receive ps msg⟩

/-- `ResetInv` holds at every tick `t` of `runSchedState`. -/
theorem runSchedState_resetInv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) (t : Nat) :
    ResetInv hkn hk N B t (runSchedState hkn hk N B t) := by
  let pk := finInc hkn ⟨k - 1, by omega⟩
  let pk1 := finInc hkn ⟨k, Nat.lt_succ_self k⟩
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ h; simp [runSchedState, initSchedState] at h
    · intro _ _ h; simp [runSchedState, initSchedState] at h
    · intro _ _ _ h; simp [runSchedState, initSchedState] at h
  | succ t ih =>
    have htick : (runSchedState hkn hk N B t).tick = t :=
      (runSchedState_inv hkn hk N B hsafe t).tick_eq
    have htick1 : (runSchedState hkn hk N B (t + 1)).tick = t + 1 :=
      (runSchedState_inv hkn hk N B hsafe (t + 1)).tick_eq
    have hrs := runSchedState_resetSummary hkn hk N B t
    have hsum := runSchedState_summary hkn hk N B hsafe t
    refine ⟨?_, ?_, ?_⟩
    · intro tR' hR'
      rcases hrs.lastReset_spec with hsame | ⟨hphD, hnone, hnew, _, hclean⟩
      · rw [hsame] at hR'
        have ⟨h1, h2, h3, h4, h5⟩ := ih.reset_lt tR' hR'
        exact ⟨by omega, h2, h3, h4, h5⟩
      · rw [hnew] at hR'; injection hR' with hEq; subst hEq
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · simpa [htick] using hphD
        · simpa [htick] using hnone
        · simpa [htick] using hclean
    · intro hne tR' hR' e he hpk hpk1
      rcases hrs.lastReset_spec with hsame | ⟨_, _, hnew, _, hclean⟩
      · rw [hsame] at hR'
        by_cases hprev : e ∈ (runSchedState hkn hk N B t).pendingP2P
        · have hne0 : (runSchedState hkn hk N B t).phase ≠ .drainL23 := by
            intro hphD
            have hex := hrs.drain_exit hphD hne
            rw [hex.2.1, hR'] at hsame
            injection hsame with heq
            have ⟨hlt, _⟩ := ih.reset_lt tR' hR'
            omega
          exact ih.pk_pk1_pend_after_reset hne0 tR' hR' e hprev hpk hpk1
        · have ⟨_, hid⟩ := hrs.pending_push e he hprev
          have ⟨hlt, _⟩ := ih.reset_lt tR' hR'
          have hmono := (runSchedState_mono_all hkn hk N B hsafe (by omega : tR' ≤ t)).2.1
          omega
      · rw [hnew] at hR'; injection hR' with hEq; subst hEq
        have hf := hclean e he
        simp [hpk, hpk1] at hf
    · intro ps pr msg hm
      by_cases hprev : (ps, pr, msg) ∈ (runSchedState hkn hk N B t).allSent
      · rcases ih.allSent_pend_or_recvd ps pr msg hprev with
          hpend | ⟨i', hph', rfl, rfl⟩ | ⟨tr, htr, htrStep⟩
        · by_cases hpend' : (ps, pr, msg) ∈ (runSchedState hkn hk N B (t + 1)).pendingP2P
          · exact Or.inl hpend'
          · exact Or.inr (Or.inr ⟨t, by omega, hrs.pending_pop _ hpend hpend'⟩)
        · exact Or.inr (Or.inr ⟨t, by omega, (hrs.selfRecv_exit i' msg hph').1⟩)
        · exact Or.inr (Or.inr ⟨tr, by omega, htrStep⟩)
      · have hsend := hsum.allSent_new (ps, pr, msg) hm hprev
        rcases hrs.send_pushed_or_selfRecv ps pr msg hsend with hpend | ⟨i', hph', h1, h2⟩
        · exact Or.inl hpend
        · exact Or.inr (Or.inl ⟨i', hph', h1, h2⟩)

/-- Every `(pk, pk1, msg)` sent strictly before `tR` (`lastResetEndTick = some tR`) is
already received by `pk1` strictly before `tR`. -/
theorem reset_drains_all_pk_pk1_before {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {t tR : Nat}
    (hR : (runSchedState hkn hk N B t).lastResetEndTick = some tR)
    {t_send : Nat} {msg : P2PMsg} (hlt : t_send < tR)
    (hsend : alphaPlusTrace hkn hk N B t_send =
      some ⟨finInc hkn ⟨k - 1, by omega⟩, .send (finInc hkn ⟨k, Nat.lt_succ_self k⟩) msg⟩) :
    ∃ t_rec < tR,
      alphaPlusTrace hkn hk N B t_rec =
        some ⟨finInc hkn ⟨k, Nat.lt_succ_self k⟩, .receive (finInc hkn ⟨k - 1, by omega⟩) msg⟩ := by
  let pk := finInc hkn ⟨k - 1, by omega⟩
  let pk1 := finInc hkn ⟨k, Nat.lt_succ_self k⟩
  have hri := runSchedState_resetInv hkn hk N B hsafe t
  have ⟨_, _, _, _, hnoPend⟩ := hri.reset_lt tR hR
  have hspec := (runSchedState_summary hkn hk N B hsafe t_send).send_spec pk pk1 msg hsend
  have hmono := (runSchedState_mono_all hkn hk N B hsafe (by omega : t_send + 1 ≤ tR)).2.2.1
  have hmemR : (pk, pk1, msg) ∈ (runSchedState hkn hk N B tR).allSent := hmono _ hspec.2.2
  have hriR := runSchedState_resetInv hkn hk N B hsafe tR
  rcases hriR.allSent_pend_or_recvd pk pk1 msg hmemR with hpend | ⟨i', _, hpk1Eq, hpkEq⟩ | hrec
  · have hf := hnoPend _ hpend
    simp [pk, pk1] at hf
  · have hpkEq' : pk = pk1 := hpk1Eq.trans hpkEq.symm
    have hval := congrArg Fin.val (finInc_inj hkn hpkEq')
    dsimp at hval
    omega
  · obtain ⟨tr, htrLt, htr⟩ := hrec
    have htickR : (runSchedState hkn hk N B tR).tick = tR :=
      (runSchedState_inv hkn hk N B hsafe tR).tick_eq
    exact ⟨tr, by omega, htr⟩

/-- Multi-step monotonicity of `lastResetEndTick` across ticks `t₁ ≤ t₂`. -/
theorem runSchedState_lastResetEndTick_mono {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {t₁ t₂ tR : Nat} (hle : t₁ ≤ t₂)
    (hR : (runSchedState hkn hk N B t₁).lastResetEndTick = some tR) :
    ∃ tR' ≥ tR, (runSchedState hkn hk N B t₂).lastResetEndTick = some tR' ∧ tR' ≤ t₂ := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0
    have hle0 := (runSchedState_resetInv hkn hk N B hsafe 0).reset_lt tR hR |>.1
    have htk0 : (runSchedState hkn hk N B 0).tick = 0 :=
      (runSchedState_inv hkn hk N B hsafe 0).tick_eq
    exact ⟨tR, Nat.le_refl _, hR, by omega⟩
  | succ t ih =>
    by_cases heq : t₁ = t + 1
    · subst heq
      have hle1 := (runSchedState_resetInv hkn hk N B hsafe (t + 1)).reset_lt tR hR |>.1
      have htk1 : (runSchedState hkn hk N B (t + 1)).tick = t + 1 :=
        (runSchedState_inv hkn hk N B hsafe (t + 1)).tick_eq
      exact ⟨tR, Nat.le_refl _, hR, by omega⟩
    · obtain ⟨tR', htR', hRt, hleT⟩ := ih (by omega)
      have htk : (runSchedState hkn hk N B t).tick = t :=
        (runSchedState_inv hkn hk N B hsafe t).tick_eq
      have hrs := runSchedState_resetSummary hkn hk N B t
      rcases hrs.lastReset_spec with hsame | ⟨_, _, hnew, _, _⟩
      · exact ⟨tR', htR', hsame.trans hRt, by omega⟩
      · rw [htk] at hnew
        exact ⟨t + 1, by omega, hnew, Nat.le_refl _⟩

/-- Every `(p, ksa, w) ∈ (runSchedState hkn hk N B t).ksaDec` was emitted at some `t' < t`. -/
theorem mem_ksaDec_exists_decide {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) {t : Nat} {p : Fin n} {ksa w : Nat}
    (hm : (p, ksa, w) ∈ (runSchedState hkn hk N B t).ksaDec) :
    ∃ t' < t, alphaPlusTrace hkn hk N B t' = some ⟨p, .ksaDecide ksa w⟩ := by
  induction t with
  | zero => simp [runSchedState, initSchedState] at hm
  | succ t ih =>
    by_cases hprev : (p, ksa, w) ∈ (runSchedState hkn hk N B t).ksaDec
    · obtain ⟨t', hlt, ht'⟩ := ih hprev
      exact ⟨t', Nat.lt_trans hlt (Nat.lt_succ_self _), ht'⟩
    · exact ⟨t, Nat.lt_succ_self _,
        (runSchedState_resetSummary hkn hk N B t).ksaDec_new p ksa w hm hprev⟩

/-- Before `.suffixStep`, any `.ksaDecide` step has `p.val = phaseRank (runSchedState ... u).phase`
and `.phase = .loopKSADecide i ksa val'`. -/
theorem ksaDecide_phase_eq_before_suffix {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) {u : Nat} {p : Fin n} {ksa w : Nat}
    (hrk : phaseRank (runSchedState hkn hk N B u).phase ≤ k)
    (hdec : alphaPlusTrace hkn hk N B u = some ⟨p, .ksaDecide ksa w⟩) :
    ∃ (i : Fin (k + 1)) (val' : Nat),
      (runSchedState hkn hk N B u).phase = .loopKSADecide i ksa val' ∧
      p = finInc hkn i ∧
      p.val = phaseRank (runSchedState hkn hk N B u).phase := by
  cases hph : (runSchedState hkn hk N B u).phase with
  | loopStep i =>
    dsimp only [alphaPlusTrace] at hdec; simp only [schedStep, hph] at hdec
    by_cases hc : (((runSchedState hkn hk N B u).openInv (finInc hkn i)).isNone &&
        (runSchedState hkn hk N B u).curSelfDel) = true
    · simp only [hc, ↓reduceIte] at hdec
      by_cases hn : (runSchedState hkn hk N B u).localDel < (N : Int)
      · simp [hn] at hdec
      · simp only [hn, ↓reduceIte] at hdec; cases hdec
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdec
      cases hns : B.nextStep (finInc hkn i)
          ((runSchedState hkn hk N B u).bState (finInc hkn i)) with
      | send to _ _ =>
        simp only [hns] at hdec
        by_cases hs : (to == finInc hkn i) = true <;> simp [hs] at hdec
      | _ => simp [hns] at hdec
  | selfRecv _ _ => simp [alphaPlusTrace, schedStep, hph] at hdec
  | drainL23 =>
    simp only [alphaPlusTrace, schedStep, hph] at hdec
    split at hdec <;> cases hdec
  | suffixStep _ => simp [phaseRank, hph] at hrk; omega
  | suffixKSADecide _ _ _ _ => simp [phaseRank, hph] at hrk; omega
  | loopKSADecide i ksa' val' =>
    have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hph
    dsimp only [alphaPlusTrace] at hdec
    rw [hkc.1] at hdec
    injection hdec with hStep
    have hpEq : finInc hkn i = p := congrArg CAMPStep.proc hStep
    have hkEq : ksa' = ksa := by
      have ha := congrArg CAMPStep.act hStep; simp at ha; exact ha.1
    subst hkEq
    refine ⟨i, val', rfl, hpEq.symm, ?_⟩
    simp [← hpEq, finInc, phaseRank]

/-- Discrete IVT: if `phase = .drainL23` at `t₁` and `phase ≠ .drainL23` at `t₂ ≥ t₁`, there is an
intermediate tick exiting `.drainL23` and recording `lastResetEndTick = some (t_exit + 1)`. -/
theorem drainL23_exit_ivt {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (h1 : (runSchedState hkn hk N B t₁).phase = .drainL23)
    (h2 : (runSchedState hkn hk N B t₂).phase ≠ .drainL23) :
    ∃ t_exit, t₁ ≤ t_exit ∧ t_exit < t₂ ∧
      (runSchedState hkn hk N B t_exit).phase = .drainL23 ∧
      (runSchedState hkn hk N B (t_exit + 1)).phase ≠ .drainL23 ∧
      (runSchedState hkn hk N B (t_exit + 1)).lastResetEndTick =
        some ((runSchedState hkn hk N B t_exit).tick + 1) := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact absurd h1 h2
  | succ t ih =>
    by_cases heq : t₁ = t + 1
    · subst heq; exact absurd h1 h2
    · by_cases hpt : (runSchedState hkn hk N B t).phase = .drainL23
      · have hrs := runSchedState_resetSummary hkn hk N B t
        have hex := hrs.drain_exit hpt h2
        exact ⟨t, by omega, Nat.lt_succ_self t, hpt, h2, hex.2.1⟩
      · obtain ⟨tx, htx1, htx2, hpx, hpx1, hRx⟩ := ih (by omega) hpt
        exact ⟨tx, htx1, Nat.lt_trans htx2 (Nat.lt_succ_self _), hpx, hpx1, hRx⟩

/-- If `allDecidedBelow k hkn (runSchedState ... t).ksaDec ksa = true` at a tick `t` where
`phase ≠ .drainL23` and `phaseRank ≤ k`, then `pk`'s proposal and decision on `ksa` occurred
strictly before `tR` where `(runSchedState ... t).lastResetEndTick = some tR`. -/
theorem ksaDecide_lt_reset_of_allDecidedBelow {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {t : Nat}
    (hph : (runSchedState hkn hk N B t).phase ≠ .drainL23)
    (hrk : phaseRank (runSchedState hkn hk N B t).phase ≤ k)
    {ksa : Nat} (hall : allDecidedBelow k hkn (runSchedState hkn hk N B t).ksaDec ksa = true) :
    ∃ t_prop t_dec tR v w,
      t_prop < t_dec ∧ t_dec < tR ∧ tR ≤ t ∧
      (runSchedState hkn hk N B t).lastResetEndTick = some tR ∧
      alphaPlusTrace hkn hk N B t_prop = some ⟨finInc hkn ⟨k - 1, by omega⟩, .ksaPropose ksa v⟩ ∧
      alphaPlusTrace hkn hk N B t_dec = some ⟨finInc hkn ⟨k - 1, by omega⟩, .ksaDecide ksa w⟩ := by
  let pk := finInc hkn ⟨k - 1, by omega⟩
  obtain ⟨wk, hwk⟩ := (allDecidedBelow_true_iff k hkn _ ksa).1 hall ⟨k - 1, by omega⟩
  have hmemK : (pk, ksa, wk) ∈ (runSchedState hkn hk N B t).ksaDec := decidedAt_isSome_mem hwk
  obtain ⟨t_dec, htDecLt, hDecStep⟩ := mem_ksaDec_exists_decide hkn hk N B hmemK
  have ⟨t_prop, htPropLt, v, hPropStep⟩ :=
    (alphaPlus_ksaOneShot hkn hk N B hsafe).2.2 t_dec pk ksa wk hDecStep
  have hdecRk : phaseRank (runSchedState hkn hk N B t_dec).phase ≤ k := by
    have := runSchedState_phaseRank_mono hkn hk N B (by omega : t_dec ≤ t)
    omega
  obtain ⟨i, val', hphDec, hpEq, _⟩ := ksaDecide_phase_eq_before_suffix hkn hk N B hdecRk hDecStep
  have hiVal : i = ⟨k - 1, by omega⟩ := by
    apply Fin.ext
    have := congrArg Fin.val (finInc_inj hkn hpEq)
    simpa using this.symm
  rw [hiVal] at hphDec
  have hjBefore : ∀ j : Fin k,
      (j.val < k - 1 → ∃ tj < t_dec, ∃ wj,
        alphaPlusTrace hkn hk N B tj = some ⟨⟨j.val, by omega⟩, .ksaDecide ksa wj⟩) := by
    intro j hjlt
    obtain ⟨wj, hwj⟩ := (allDecidedBelow_true_iff k hkn _ ksa).1 hall j
    obtain ⟨tj, _, htjStep⟩ := mem_ksaDec_exists_decide hkn hk N B (decidedAt_isSome_mem hwj)
    have htjRk : phaseRank (runSchedState hkn hk N B tj).phase ≤ k := by
      have := runSchedState_phaseRank_mono hkn hk N B (by omega : tj ≤ t); omega
    obtain ⟨_, _, _, _, hjp⟩ := ksaDecide_phase_eq_before_suffix hkn hk N B htjRk htjStep
    simp only [phaseRank] at hjp
    have hmono : ¬ (t_dec ≤ tj) := fun hle => by
      have hrm := (runSchedState_phaseRank_mono hkn hk N B hle).1
      simp only [hphDec, phaseRank] at hrm
      omega
    exact ⟨tj, by omega, wj, htjStep⟩
  have hdrain1 : (runSchedState hkn hk N B (t_dec + 1)).phase = .drainL23 := by
    have hall1 : allDecidedBelow k hkn
        ((pk, ksa, loopKSAVal hkn hk (runSchedState hkn hk N B t_dec)
          ⟨k - 1, by omega⟩ ksa val') ::
          (runSchedState hkn hk N B t_dec).ksaDec) ksa = true := by
      rw [allDecidedBelow_true_iff]
      intro j
      by_cases hjk : j.val = k - 1
      · have hpkEq : (⟨j.val, by omega⟩ : Fin n) = pk := by apply Fin.ext; simpa [pk, finInc] using hjk
        rw [hpkEq]
        exact mem_decidedAt_isSome List.mem_cons_self
      · obtain ⟨tj, htjLt, wj, htjStep⟩ := hjBefore j (by omega)
        have ⟨_, hmemJ⟩ := (runSchedState_summary hkn hk N B hsafe tj).ksaDecide_spec
          ⟨j.val, by omega⟩ ksa wj htjStep
        have hmemDec := (runSchedState_mono_all hkn hk N B hsafe (by omega : tj + 1 ≤ t_dec)).2.2.2.2.2
          _ hmemJ
        exact mem_decidedAt_isSome (List.mem_cons_of_mem _ hmemDec)
    dsimp only [runSchedState]; simp only [schedStep, hphDec]
    have hkeq : decide ((⟨k - 1, by omega⟩ : Fin (k + 1)).val + 1 = k) = true := by
      simp only [decide_eq_true_eq]; omega
    have hall1' : allDecidedBelow k hkn
        ((pk, ksa, loopKSAVal hkn hk (runSchedState hkn hk N B t_dec) ⟨k - 1, by omega⟩ ksa val') ::
          (runSchedState hkn hk N B t_dec).ksaDec)
        ksa = true := by simpa [pk] using hall1
    have hnek : decide (k - 1 = k) = false := by
      simp only [decide_eq_false_iff_not]; omega
    dsimp only [loopKSAVal, pk] at hall1'
    simp only [hnek, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hall1' ⊢
    simp only [hkeq, Bool.true_and]
    rw [hall1']
    rfl
  obtain ⟨t_exit, htx1, htx2, _, _, hRx⟩ := drainL23_exit_ivt hkn hk N B
    (by omega : t_dec + 1 ≤ t) hdrain1 hph
  have htickTx : (runSchedState hkn hk N B t_exit).tick = t_exit :=
    (runSchedState_inv hkn hk N B hsafe t_exit).tick_eq
  rw [htickTx] at hRx
  obtain ⟨tR, htRge, htRt, htRle⟩ := runSchedState_lastResetEndTick_mono hkn hk N B hsafe
    (by omega : t_exit + 1 ≤ t) hRx
  exact ⟨t_prop, t_dec, tR, v, wk, htPropLt, by omega, htRle, htRt, hPropStep, hDecStep⟩

end ResetInvariants

/-! ## Section 2: Solo/Pairwise Truncation `γ_i^∞` and Termination (`Lemma 11`) -/

section Lemma11Termination

/-- Decidable prefix filter for `γ_i^∞` and `< tS` prefix of `γ_j^+`: retains only `p_i` steps
when `i < k` (or `oReset = none`), or `p_k` steps at `t < tR` together with `p_{k+1}` steps when
`i = k` and `oReset = some tR`. -/
def keepPrefixStep {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (j : Fin (k + 1))
    (oReset : Option Nat) (t : Nat) (stp : CAMPStep n) : Bool :=
  if j.val < k then
    stp.proc == finInc hkn j
  else
    match oReset with
    | none => stp.proc == finInc hkn j
    | some tR =>
      (decide (t < tR) && (stp.proc == finInc hkn ⟨k - 1, by omega⟩)) ||
      (stp.proc == finInc hkn j)

/-- `keepPrefixStep` is downward-closed in tick time on any fixed process. -/
theorem keepPrefixStep_mono_down {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (j : Fin (k + 1))
    (oReset : Option Nat) {t₁ t₂ : Nat} {s₁ s₂ : CAMPStep n}
    (hle : t₁ ≤ t₂) (hproc : s₁.proc = s₂.proc)
    (hkeep : keepPrefixStep hkn hk j oReset t₂ s₂ = true) :
    keepPrefixStep hkn hk j oReset t₁ s₁ = true := by
  simp only [keepPrefixStep] at hkeep ⊢
  rw [hproc]
  by_cases hlt : j.val < k
  · simp [hlt] at hkeep ⊢; exact hkeep
  · simp only [hlt, ↓reduceIte] at hkeep ⊢
    cases oReset with
    | none => exact hkeep
    | some tR =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkeep ⊢
      rcases hkeep with ⟨ht2, hp⟩ | hp
      · exact Or.inl ⟨Nat.lt_of_le_of_lt hle ht2, hp⟩
      · exact Or.inr hp

/-- `BWellFormed` holds for any trace obtained by filtering `alphaPlusTrace` with `keepPrefixStep`. -/
theorem keepPrefixStep_bWellFormed {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) (j : Fin (k + 1)) (oReset : Option Nat)
    (ρ : CAMPTrace n)
    (hsub : ∀ t stp, ρ t = some stp →
      alphaPlusTrace hkn hk N B t = some stp ∧ keepPrefixStep hkn hk j oReset t stp = true)
    (hback : ∀ t stp, alphaPlusTrace hkn hk N B t = some stp →
      keepPrefixStep hkn hk j oReset t stp = true → ρ t = some stp) :
    BWellFormed (extractBTrace ρ) := by
  have hbw := alphaPlus_bWellFormed hkn hk N B hsafe
  have hact_inv : ∀ t p m, (extractBTrace ρ).steps t = some ⟨p, .invoke m⟩ ↔
      ∃ stp, ρ t = some stp ∧ stp.proc = p ∧ stp.act = .bcastInvoke m := by
    intro t p m
    simp only [extractBTrace, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨q, a⟩, hq, hs⟩
      cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      exact ⟨⟨q, .bcastInvoke _⟩, hq, hs.1, by simp [hs.2]⟩
    · rintro ⟨⟨q, a⟩, hq, rfl, rfl⟩
      exact ⟨⟨q, .bcastInvoke m⟩, hq, rfl⟩
  have hact_ret : ∀ t p m, (extractBTrace ρ).steps t = some ⟨p, .ret m⟩ ↔
      ∃ stp, ρ t = some stp ∧ stp.proc = p ∧ stp.act = .bcastReturn m := by
    intro t p m
    simp only [extractBTrace, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨q, a⟩, hq, hs⟩
      cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      exact ⟨⟨q, .bcastReturn _⟩, hq, hs.1, by simp [hs.2]⟩
    · rintro ⟨⟨q, a⟩, hq, rfl, rfl⟩
      exact ⟨⟨q, .bcastReturn m⟩, hq, rfl⟩
  have hliftB : ∀ t s, ρ t = some s → (betaPlusTrace hkn hk N B).steps t = s.toBStep := by
    intro t s hs
    simp [betaPlusTrace, extractBTrace, (hsub t s hs).1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ p₁ p₂ m h₁ h₂
    obtain ⟨s₁, hs₁, hp₁, ha₁⟩ := (hact_inv t₁ p₁ m).1 h₁
    obtain ⟨s₂, hs₂, hp₂, ha₂⟩ := (hact_inv t₂ p₂ m).1 h₂
    have hs₁' : s₁.toBStep = some ⟨p₁, .invoke m⟩ := by cases s₁; simp_all [CAMPStep.toBStep, CAMPAction.toBAction]
    have hs₂' : s₂.toBStep = some ⟨p₂, .invoke m⟩ := by cases s₂; simp_all [CAMPStep.toBStep, CAMPAction.toBAction]
    exact hbw.1 t₁ t₂ p₁ p₂ m ((hliftB t₁ _ hs₁).trans hs₁') ((hliftB t₂ _ hs₂).trans hs₂')
  · intro t₁ t₂ p m h₁ h₂
    obtain ⟨s₁, hs₁, hp₁, ha₁⟩ := (hact_ret t₁ p m).1 h₁
    obtain ⟨s₂, hs₂, hp₂, ha₂⟩ := (hact_ret t₂ p m).1 h₂
    have ha₁' : s₁.toBStep = some ⟨p, .ret m⟩ := by cases s₁; simp_all [CAMPStep.toBStep, CAMPAction.toBAction]
    have ha₂' : s₂.toBStep = some ⟨p, .ret m⟩ := by cases s₂; simp_all [CAMPStep.toBStep, CAMPAction.toBAction]
    exact hbw.2.1 t₁ t₂ p m ((hliftB t₁ _ hs₁).trans ha₁') ((hliftB t₂ _ hs₂).trans ha₂')
  · intro t p m h
    obtain ⟨s, hs, hp, ha⟩ := (hact_ret t p m).1 h
    have hs' : s = ⟨p, .bcastReturn m⟩ := by cases s; cases hp; cases ha; rfl
    subst hs'
    have hretA : (betaPlusTrace hkn hk N B).steps t = some ⟨p, .ret m⟩ := by
      simp [betaPlusTrace, extractBTrace, (hsub t _ hs).1, CAMPStep.toBStep, CAMPAction.toBAction]
    obtain ⟨t', hlt, hinvA⟩ := hbw.2.2.1 t p m hretA
    simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hinvA
    obtain ⟨⟨q, a⟩, hq, hsA⟩ := hinvA
    cases a with
    | bcastInvoke m' =>
      simp [CAMPStep.toBStep, CAMPAction.toBAction] at hsA
      obtain ⟨hqEq, hmEq⟩ := hsA
      subst hqEq; subst hmEq
      have hk' := keepPrefixStep_mono_down hkn hk j oReset (Nat.le_of_lt hlt) rfl (hsub t _ hs).2
      exact ⟨t', hlt, (hact_inv t' q m').2 ⟨⟨q, .bcastInvoke m'⟩, hback t' _ hq hk', rfl, rfl⟩⟩
    | _ => simp [CAMPStep.toBStep, CAMPAction.toBAction] at hsA
  · intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
    obtain ⟨s₁, hs₁, hp₁, ha₁⟩ := (hact_inv t₁ p m₁).1 h₁
    obtain ⟨s₂, hs₂, hp₂, ha₂⟩ := (hact_inv t₂ p m₂).1 h₂
    have hs₁' : s₁ = ⟨p, .bcastInvoke m₁⟩ := by cases s₁; cases hp₁; cases ha₁; rfl
    have hs₂' : s₂ = ⟨p, .bcastInvoke m₂⟩ := by cases s₂; cases hp₂; cases ha₂; rfl
    subst hs₁'; subst hs₂'
    have h1B : (betaPlusTrace hkn hk N B).steps t₁ = some ⟨p, .invoke m₁⟩ := by
      simp [betaPlusTrace, extractBTrace, (hsub t₁ _ hs₁).1, CAMPStep.toBStep, CAMPAction.toBAction]
    have h2B : (betaPlusTrace hkn hk N B).steps t₂ = some ⟨p, .invoke m₂⟩ := by
      simp [betaPlusTrace, extractBTrace, (hsub t₂ _ hs₂).1, CAMPStep.toBStep, CAMPAction.toBAction]
    obtain ⟨tret, ht1, ht2, hretB⟩ := hbw.2.2.2 t₁ t₂ p m₁ m₂ hlt h1B h2B
    simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hretB
    obtain ⟨⟨q, a⟩, hq, hsR⟩ := hretB
    cases a with
    | bcastReturn m' =>
      simp [CAMPStep.toBStep, CAMPAction.toBAction] at hsR
      obtain ⟨hqEq, hmEq⟩ := hsR
      subst hqEq; subst hmEq
      have hkR := keepPrefixStep_mono_down hkn hk j oReset (Nat.le_of_lt ht2) rfl (hsub t₂ _ hs₂).2
      exact ⟨tret, ht1, ht2, (hact_ret tret q m').2 ⟨⟨q, .bcastReturn m'⟩, hback tret _ hq hkR, rfl, rfl⟩⟩
    | _ => simp [CAMPStep.toBStep, CAMPAction.toBAction] at hsR

/-- Infinite truncation `γ_i^∞` of `α^+` via `keepPrefixStep`, used to derive a contradiction in
`Lemma 11` when `runSchedState` fails to reach `.suffixStep 0`. -/
def gammaInfTrace {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    (i : Fin (k + 1)) (oReset : Option Nat) : CAMPTrace n :=
  fun t => match alphaPlusTrace hkn hk N B t with
    | none => none
    | some stp => if keepPrefixStep hkn hk i oReset t stp then some stp else none

/-- Process-state trajectory `st` for `gammaInfTrace`: tracks `p_i` identically with
`runSchedState`, freezes `p_k` at `tR` when `i = k` and `oReset = some tR`, and keeps all other
processes at `B.init`. -/
def gammaInfState {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    (i : Fin (k + 1)) (oReset : Option Nat) (t : Nat) (q : Fin n) : B.State :=
  if q = finInc hkn i then
    (runSchedState hkn hk N B t).bState q
  else if !(i.val < k) then
    match oReset with
    | some tR =>
      if q = finInc hkn ⟨k - 1, by omega⟩ then (runSchedState hkn hk N B (min t tR)).bState q
      else B.init q
    | none => B.init q
  else B.init q

/-- `gammaInfState` tracks the exact transitions emitted by `gammaInfTrace`. -/
theorem gammaInfState_evol {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) (iStuck : Fin (k + 1))
    (oReset : Option Nat) :
    let st := gammaInfState hkn hk N B iStuck oReset
    let ρ := gammaInfTrace hkn hk N B iStuck oReset
    st 0 = B.init ∧
    ∀ t, match ρ t with
      | none => st (t + 1) = st t
      | some s =>
        (∀ q, q ≠ s.proc → st (t + 1) q = st t q) ∧
        match s.act with
        | .bcastInvoke msg => st (t + 1) s.proc = B.onBcastInvoke s.proc (st t s.proc) msg
        | .receive sender msg => st (t + 1) s.proc = B.onReceive s.proc (st t s.proc) sender msg
        | .ksaDecide ksa val => st (t + 1) s.proc = B.onKSADecide s.proc (st t s.proc) ksa val
        | .localStep =>
          (B.nextStep s.proc (st t s.proc) matches .internal _) →
            ∃ next, B.nextStep s.proc (st t s.proc) = .internal next ∧ st (t + 1) s.proc = next
        | .send to msg =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .send to msg.payload next ∧ st (t + 1) s.proc = next
        | .ksaPropose ksa val =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .ksaPropose ksa val next ∧ st (t + 1) s.proc = next
        | .bcastDeliver sender msg =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .bcastDeliver sender msg next ∧ st (t + 1) s.proc = next
        | .bcastReturn msg =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .bcastReturn msg next ∧ st (t + 1) s.proc = next := by
  let pi := finInc hkn iStuck
  let pk := finInc hkn ⟨k - 1, by omega⟩
  have hEvol := alphaPlus_bState_evolution hkn hk N B hsafe
  refine ⟨?_, ?_⟩
  · funext q
    dsimp [gammaInfState]
    by_cases h1 : q = finInc hkn iStuck
    · simp [h1, runSchedState, initSchedState]
    · simp only [h1, ↓reduceIte]
      by_cases hni : !(iStuck.val < k)
      · simp only [hni, ↓reduceIte]
        cases oReset with
        | none => rfl
        | some tR =>
          by_cases h2 : q = finInc hkn ⟨k - 1, by omega⟩
          · simp [h2, runSchedState, initSchedState]
          · simp [h2]
      · simp [hni]
  · intro t
    have hev := hEvol.2 t
    have hSameOther : ∀ (hne : ∀ stp, alphaPlusTrace hkn hk N B t = some stp →
          (stp.proc ≠ pi ∧
            (∀ tR, !(iStuck.val < k) → oReset = some tR → t < tR → stp.proc ≠ pk))),
        gammaInfState hkn hk N B iStuck oReset (t + 1) =
          gammaInfState hkn hk N B iStuck oReset t := by
      intro hne
      funext q
      dsimp [gammaInfState]
      have hqStay : ∀ r, (∀ stp, alphaPlusTrace hkn hk N B t = some stp → stp.proc ≠ r) →
          (runSchedState hkn hk N B (t + 1)).bState r = (runSchedState hkn hk N B t).bState r := by
        intro r hr
        cases hα : alphaPlusTrace hkn hk N B t with
        | none => rw [hα] at hev; exact congrFun hev r
        | some stp => rw [hα] at hev; exact hev.1 r (hr stp hα).symm
      by_cases hq1 : q = finInc hkn iStuck
      · simp only [hq1, ↓reduceIte]; exact hqStay pi (fun stp h => (hne stp h).1)
      · simp only [hq1, ↓reduceIte]
        by_cases hni : !(iStuck.val < k)
        · simp only [hni, ↓reduceIte]
          cases ho : oReset with
          | none => rfl
          | some tR =>
            by_cases hq2 : q = finInc hkn ⟨k - 1, by omega⟩
            · simp only [hq2, ↓reduceIte]
              by_cases hltR : t < tR
              · rw [Nat.min_eq_left hltR, Nat.min_eq_left (Nat.le_of_lt hltR)]
                exact hqStay pk (fun stp h => (hne stp h).2 tR hni ho hltR)
              · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
            · simp [hq2]
        · simp [hni]
    cases hα : alphaPlusTrace hkn hk N B t with
    | none =>
      simp only [gammaInfTrace, hα]
      exact hSameOther (fun _ h => by rw [hα] at h; cases h)
    | some stp =>
      by_cases hk' : keepPrefixStep hkn hk iStuck oReset t stp = true
      · simp only [gammaInfTrace, hα, hk', ↓reduceIte]
        rw [hα] at hev
        have hstAt : ∀ w, (w = t ∨ w = t + 1) →
            gammaInfState hkn hk N B iStuck oReset w stp.proc =
              (runSchedState hkn hk N B w).bState stp.proc := by
          intro w hw
          dsimp [gammaInfState]
          by_cases h1 : stp.proc = finInc hkn iStuck
          · simp [h1]
          · simp only [h1, ↓reduceIte]
            simp only [keepPrefixStep] at hk'
            by_cases hlt : iStuck.val < k
            · simp [hlt, beq_iff_eq] at hk'; exact absurd hk' h1
            · simp only [hlt, ↓reduceIte] at hk'
              cases ho : oReset with
              | none => rw [ho] at hk'; simp [beq_iff_eq] at hk'; exact absurd hk' h1
              | some tR =>
                rw [ho] at hk'
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                  beq_iff_eq] at hk'
                rcases hk' with ⟨hltR, hpk⟩ | hpi
                · rcases hw with rfl | rfl
                  · dsimp [gammaInfState]
                    simp [hpk, hlt, Nat.min_eq_left (Nat.le_of_lt hltR)]
                  · dsimp [gammaInfState]
                    simp [hpk, hlt, Nat.min_eq_left hltR]
                · exact absurd hpi h1
        have hstP := hstAt t (Or.inl rfl)
        have hstP1 := hstAt (t + 1) (Or.inr rfl)
        have hOther : ∀ q, q ≠ stp.proc →
            gammaInfState hkn hk N B iStuck oReset (t + 1) q =
            gammaInfState hkn hk N B iStuck oReset t q := by
          intro q hne
          have hq := hev.1 q hne
          dsimp only at hq
          dsimp [gammaInfState]
          by_cases hq1 : q = finInc hkn iStuck
          · simp only [hq1, ↓reduceIte]; rw [← hq1]; exact hq
          · simp only [hq1, ↓reduceIte]
            by_cases hni : !(iStuck.val < k)
            · simp only [hni, ↓reduceIte]
              cases ho : oReset with
              | none => rfl
              | some tR =>
                by_cases hq2 : q = finInc hkn ⟨k - 1, by omega⟩
                · simp only [hq2, ↓reduceIte]
                  by_cases hltR : t < tR
                  · rw [Nat.min_eq_left (by omega : t + 1 ≤ tR),
                      Nat.min_eq_left (Nat.le_of_lt hltR), ← hq2, hq]
                  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
                · simp [hq2]
            · simp [hni]
        refine ⟨hOther, ?_⟩
        have h2 := hev.2
        rw [hstP, hstP1]
        exact h2
      · simp only [gammaInfTrace, hα, hk', Bool.false_eq_true, ↓reduceIte]
        apply hSameOther
        intro stp' hst'
        rw [hα] at hst'; injection hst' with hEq
        constructor
        · intro hpi
          have hpi' : stp.proc = pi := (congrArg CAMPStep.proc hEq).trans hpi
          have htr : keepPrefixStep hkn hk iStuck oReset t stp = true := by
            simp only [keepPrefixStep, hpi', pi, beq_self_eq_true]
            by_cases hlt : iStuck.val < k <;> simp [hlt]
            cases oReset <;> simp
          exact absurd htr hk'
        · intro tR hni ho hltR hpk
          have hpk' : stp.proc = pk := (congrArg CAMPStep.proc hEq).trans hpk
          have htr : keepPrefixStep hkn hk iStuck oReset t stp = true := by
            simp [keepPrefixStep, hni, ho, hltR, hpk', pk]
          exact absurd htr hk'

/-- Before `.suffixStep`, any step of `alphaPlusTrace` either is `.drainL23` receiving `(pk, pk1)`
or executes for `finInc hkn i` where `i.val = phaseRank s.phase`. -/
theorem step_proc_cases_before_suffix {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) {t : Nat} {stp : CAMPStep n}
    (hrk : phaseRank (runSchedState hkn hk N B t).phase ≤ k)
    (hst : alphaPlusTrace hkn hk N B t = some stp) :
    ((runSchedState hkn hk N B t).phase = .drainL23 ∧
      stp.proc = finInc hkn ⟨k, Nat.lt_succ_self k⟩ ∧
      ∃ msg, stp.act = .receive (finInc hkn ⟨k - 1, by omega⟩) msg) ∨
    (∃ i : Fin (k + 1), i.val = phaseRank (runSchedState hkn hk N B t).phase ∧
      stp.proc = finInc hkn i) := by
  cases hph : (runSchedState hkn hk N B t).phase with
  | drainL23 =>
    dsimp only [alphaPlusTrace] at hst; simp only [schedStep, hph] at hst
    cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
        e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
        (runSchedState hkn hk N B t).pendingP2P with
    | none => simp [hpop] at hst
    | some yr =>
      rcases yr with ⟨⟨_, _, msg⟩, _⟩
      simp only [hpop, Option.some.injEq] at hst
      rw [← hst]
      exact Or.inl ⟨rfl, rfl, msg, rfl⟩
  | loopStep i =>
    dsimp only [alphaPlusTrace] at hst; simp only [schedStep, hph] at hst
    by_cases hc : (((runSchedState hkn hk N B t).openInv (finInc hkn i)).isNone &&
        (runSchedState hkn hk N B t).curSelfDel) = true
    · simp only [hc, ↓reduceIte] at hst
      by_cases hn : (runSchedState hkn hk N B t).localDel < (N : Int)
      · simp only [hn, ↓reduceIte, Option.some.injEq] at hst
        rw [← hst]; exact Or.inr ⟨i, rfl, rfl⟩
      · simp only [hn, ↓reduceIte] at hst; cases hst
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hst
      cases hns : B.nextStep (finInc hkn i) ((runSchedState hkn hk N B t).bState (finInc hkn i)) with
      | send to _ _ =>
        simp only [hns] at hst
        by_cases hs : (to == finInc hkn i) = true
        · simp only [hs, ↓reduceIte, Option.some.injEq] at hst
          rw [← hst]; exact Or.inr ⟨i, rfl, rfl⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
          rw [← hst]; exact Or.inr ⟨i, rfl, rfl⟩
      | _ =>
        simp only [hns, Option.some.injEq] at hst
        rw [← hst]; exact Or.inr ⟨i, rfl, rfl⟩
  | selfRecv i _ =>
    simp only [alphaPlusTrace, schedStep, hph, Option.some.injEq] at hst
    rw [← hst]; exact Or.inr ⟨i, rfl, rfl⟩
  | loopKSADecide i ksa val =>
    have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hph
    dsimp only [alphaPlusTrace] at hst; rw [hkc.1] at hst
    injection hst with hst'
    rw [← hst']; exact Or.inr ⟨i, rfl, rfl⟩
  | suffixStep _ => simp [phaseRank, hph] at hrk; omega
  | suffixKSADecide _ _ _ _ => simp [phaseRank, hph] at hrk; omega

/-- When `phaseRank` stabilizes forever at `iStuck ≤ k` from `tEnter` onward, `gammaInfTrace`
is an `AdmissibleBImplRun` of `B` in `CAMP_n[k-SA]`. -/
theorem gammaInfTrace_admissible {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) (iStuck : Fin (k + 1)) (tEnter : Nat)
    (hAllLe : ∀ t, phaseRank (runSchedState hkn hk N B t).phase ≤ iStuck.val)
    (hStuck : ∀ t ≥ tEnter, phaseRank (runSchedState hkn hk N B t).phase = iStuck.val) :
    let oReset := if iStuck.val = k then (runSchedState hkn hk N B tEnter).lastResetEndTick else none
    AdmissibleBImplRun (k := k) B (gammaInfTrace hkn hk N B iStuck oReset) ∧
    (iStuck.val < k ∨ ∃ t_k, tEnter ≤ t_k ∧
      ∀ t ≥ t_k, (gammaInfTrace hkn hk N B iStuck oReset) t = alphaPlusTrace hkn hk N B t) := by
  let oReset : Option Nat :=
    if iStuck.val = k then (runSchedState hkn hk N B tEnter).lastResetEndTick else none
  let pk := finInc hkn ⟨k - 1, by omega⟩
  let pk1 := finInc hkn ⟨k, Nat.lt_succ_self k⟩
  let pi := finInc hkn iStuck
  let ρ := gammaInfTrace hkn hk N B iStuck oReset
  have hiLeK : iStuck.val ≤ k := Nat.le_of_lt_succ iStuck.isLt
  have hRankLeK : ∀ t, phaseRank (runSchedState hkn hk N B t).phase ≤ k :=
    fun t => Nat.le_trans (hAllLe t) hiLeK
  have hNoDrainGE : iStuck.val = k → ∀ t ≥ tEnter, (runSchedState hkn hk N B t).phase ≠ .drainL23 := by
    intro hik t hge hph
    have := hStuck t hge
    simp [phaseRank, hph] at this; omega
  have hLastStay : ∀ tR, iStuck.val = k → (runSchedState hkn hk N B tEnter).lastResetEndTick = some tR →
      ∀ u ≥ tEnter, (runSchedState hkn hk N B u).lastResetEndTick = some tR := by
    intro tR hik hR u hu
    induction u with
    | zero => have h0 : tEnter = 0 := (by omega); subst h0; exact hR
    | succ v ih =>
      by_cases heq : tEnter = v + 1
      · subst heq; exact hR
      · have hv := ih (by omega)
        have hrs := runSchedState_resetSummary hkn hk N B v
        rcases hrs.lastReset_spec with hsame | ⟨hphD, _⟩
        · exact hsame.trans hv
        · exact absurd hphD (hNoDrainGE hik v (by omega))
  have hResetCover : ∀ tR, iStuck.val = k → oReset = some tR →
      tR ≤ tEnter ∧ tR > 0 ∧
      (∀ t, (runSchedState hkn hk N B t).phase = .drainL23 → t < tR - 1 ∨ t = tR - 1) ∧
      (∀ (t : Nat) {ksa : Nat},
        phaseRank (runSchedState hkn hk N B t).phase = k →
        allDecidedBelow k hkn (runSchedState hkn hk N B t).ksaDec ksa = true →
        ∃ t_prop t_dec v w,
          t_prop < t_dec ∧ t_dec < tR ∧
          alphaPlusTrace hkn hk N B t_prop = some ⟨pk, .ksaPropose ksa v⟩ ∧
          alphaPlusTrace hkn hk N B t_dec = some ⟨pk, .ksaDecide ksa w⟩) := by
    intro tR hik ho
    have hR : (runSchedState hkn hk N B tEnter).lastResetEndTick = some tR := by
      simpa [oReset, hik] using ho
    have hri := runSchedState_resetInv hkn hk N B hsafe tEnter
    have ⟨htRle, htRpos, _, _, _⟩ := hri.reset_lt tR hR
    have htickE : (runSchedState hkn hk N B tEnter).tick = tEnter :=
      (runSchedState_inv hkn hk N B hsafe tEnter).tick_eq
    refine ⟨by omega, htRpos, ?_, ?_⟩
    · intro t hph
      have hltE : t < tEnter := by
        apply Classical.byContradiction
        intro hge
        exact hNoDrainGE hik t (Nat.le_of_not_lt hge) hph
      by_cases hgt : t > tR - 1
      · obtain ⟨tx, htx1, _, _, _, hRx⟩ := drainL23_exit_ivt hkn hk N B (by omega : t ≤ tEnter)
          hph (hNoDrainGE hik tEnter (Nat.le_refl _))
        have htickTx : (runSchedState hkn hk N B tx).tick = tx :=
          (runSchedState_inv hkn hk N B hsafe tx).tick_eq
        rw [htickTx] at hRx
        obtain ⟨tR'', htR''ge, htR''E, _⟩ := runSchedState_lastResetEndTick_mono hkn hk N B hsafe
          (by omega : tx + 1 ≤ tEnter) hRx
        rw [hR] at htR''E; injection htR''E with hEq
        omega
      · omega
    · intro t ksa hrkT hallT
      have hneDrain : (runSchedState hkn hk N B t).phase ≠ .drainL23 := by
        intro hph; simp [phaseRank, hph] at hrkT; omega
      obtain ⟨t_prop, t_dec, tR', v, w, h1, h2, _, hRt, hpS, hdS⟩ :=
        ksaDecide_lt_reset_of_allDecidedBelow hkn hk N B hsafe hneDrain (by omega) hallT
      have htR'le : tR' ≤ tR := by
        by_cases hle : tEnter ≤ t
        · rw [hLastStay tR hik hR t hle] at hRt; injection hRt with hEq; omega
        · obtain ⟨tR'', htR''ge, htR''E, _⟩ := runSchedState_lastResetEndTick_mono hkn hk N B hsafe
            (by omega : t ≤ tEnter) hRt
          rw [hR] at htR''E; injection htR''E with hEq; omega
      exact ⟨t_prop, t_dec, v, w, h1, Nat.lt_of_lt_of_le h2 htR'le, hpS, hdS⟩
  have hNoneNoDrain : iStuck.val = k → oReset = none →
      (∀ t, (runSchedState hkn hk N B t).phase ≠ .drainL23) ∧
      (∀ t ksa, phaseRank (runSchedState hkn hk N B t).phase = k →
        allDecidedBelow k hkn (runSchedState hkn hk N B t).ksaDec ksa = false) := by
    intro hik hnone
    have hRn : (runSchedState hkn hk N B tEnter).lastResetEndTick = none := by
      simpa [oReset, hik] using hnone
    have hnd : ∀ t, (runSchedState hkn hk N B t).phase ≠ .drainL23 := by
      intro t hph
      have hltE : t < tEnter := by
        apply Classical.byContradiction
        intro hge
        exact hNoDrainGE hik t (Nat.le_of_not_lt hge) hph
      obtain ⟨tx, _, _, _, _, hRx⟩ := drainL23_exit_ivt hkn hk N B (by omega : t ≤ tEnter)
        hph (hNoDrainGE hik tEnter (Nat.le_refl _))
      obtain ⟨_, _, hRtE, _⟩ := runSchedState_lastResetEndTick_mono hkn hk N B hsafe
        (by omega : tx + 1 ≤ tEnter) hRx
      rw [hRn] at hRtE; cases hRtE
    refine ⟨hnd, ?_⟩
    intro t ksa hrkT
    cases hdb : allDecidedBelow k hkn (runSchedState hkn hk N B t).ksaDec ksa with
    | false => rfl
    | true =>
      obtain ⟨_, _, tR', _, _, _, _, _, hRt, _, _⟩ :=
        ksaDecide_lt_reset_of_allDecidedBelow hkn hk N B hsafe (hnd t) (by omega) hdb
      by_cases hle : t ≤ tEnter
      · obtain ⟨_, _, hRtE, _⟩ := runSchedState_lastResetEndTick_mono hkn hk N B hsafe hle hRt
        rw [hRn] at hRtE; cases hRtE
      · have hStayNone : ∀ u, (runSchedState hkn hk N B u).lastResetEndTick = none := by
          intro u
          induction u with
          | zero => simp [runSchedState, initSchedState]
          | succ v ihv =>
            rcases (runSchedState_resetSummary hkn hk N B v).lastReset_spec with hsame | ⟨hphD, _⟩
            · exact hsame.trans ihv
            · exact absurd hphD (hnd v)
        rw [hStayNone t] at hRt; cases hRt
  have hρ_iff : ∀ t stp, ρ t = some stp ↔
      alphaPlusTrace hkn hk N B t = some stp ∧ keepPrefixStep hkn hk iStuck oReset t stp = true := by
    intro t stp
    simp only [ρ, gammaInfTrace]
    cases h : alphaPlusTrace hkn hk N B t with
    | none => simp
    | some s' =>
      cases hk' : keepPrefixStep hkn hk iStuck oReset t s' <;> simp [hk'] <;>
        · intro h; rw [← h, hk'] <;> decide
  have hPiKeep : ∀ t stp, stp.proc = pi → keepPrefixStep hkn hk iStuck oReset t stp = true := by
    intro t stp hp
    simp only [keepPrefixStep, hp, beq_self_eq_true, pi]
    by_cases hlt : iStuck.val < k <;> simp [hlt]
    cases oReset <;> simp
  have hOnlyPiOrPk : ∀ {t stp}, ρ t = some stp →
      stp.proc = pi ∨ (∃ tR, iStuck.val = k ∧ oReset = some tR ∧ t < tR ∧ stp.proc = pk) := by
    intro t stp h
    rw [hρ_iff] at h
    have hkeep := h.2
    simp only [keepPrefixStep] at hkeep
    by_cases hlt : iStuck.val < k
    · simp only [hlt, ↓reduceIte, beq_iff_eq] at hkeep
      exact Or.inl hkeep
    · have hik : iStuck.val = k := by omega
      cases ho : oReset with
      | none =>
        simp only [hlt, ho, ↓reduceIte, beq_iff_eq] at hkeep
        exact Or.inl hkeep
      | some tR =>
        simp only [hlt, ↓reduceIte, ho, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hkeep
        rcases hkeep with ⟨htLt, hpk⟩ | hpi
        · exact Or.inr ⟨tR, hik, rfl, htLt, hpk⟩
        · exact Or.inl hpi
  have hNonFaultyIsPi : ∀ {p}, NonFaulty ρ p → p = pi := by
    intro p hnf
    obtain ⟨u, hu, su, hsu, hpu⟩ := hnf (tEnter + 1)
    rcases hOnlyPiOrPk hsu with hpi | ⟨tR, hik, ho, htLt, _⟩
    · exact hpu.symm.trans hpi
    · have hleE := (hResetCover tR hik ho).1
      omega
  have hρ_sr : SRAdmissible ρ := by
    refine ⟨?_, ?_, ?_⟩
    · intro t pr ps msg hrec
      have hrecOrig := hrec
      rw [hρ_iff] at hrec
      obtain ⟨hrecA, hrecKeep⟩ := hrec
      obtain ⟨ts, htsLt, hsStep⟩ := alphaPlus_srValidity hkn hk N B hsafe t pr ps msg hrecA
      refine ⟨ts, htsLt, (hρ_iff ts ⟨ps, .send pr msg⟩).2 ⟨hsStep, ?_⟩⟩
      cases hph : (runSchedState hkn hk N B t).phase with
      | selfRecv i0 m0 =>
        simp only [alphaPlusTrace, schedStep, hph, Option.some.injEq, CAMPStep.mk.injEq,
          CAMPAction.receive.injEq] at hrecA
        obtain ⟨hpr0, hps0, _⟩ := hrecA
        have hpsPr : ps = pr := hps0.symm.trans hpr0
        rw [hpsPr]
        exact keepPrefixStep_mono_down hkn hk iStuck oReset (Nat.le_of_lt htsLt) rfl hrecKeep
      | drainL23 =>
        dsimp only [alphaPlusTrace] at hrecA; simp only [schedStep, hph] at hrecA
        split at hrecA <;> cases hrecA
        · next ps' pr' m' rest' hpop =>
          have hpred := (popFirst_mem hpop).2
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          obtain ⟨rfl, rfl⟩ := hpred
          have hik : iStuck.val = k := by
            rcases hOnlyPiOrPk hrecOrig with hpi | ⟨_, hik', _, _, hpk'⟩
            · have hv := congrArg Fin.val (finInc_inj hkn (hpi : pk1 = pi))
              exact hv.symm
            · have hv := congrArg Fin.val (finInc_inj hkn (hpk' : pk1 = pk))
              dsimp at hv; omega
          cases ho : oReset with
          | none => exact absurd hph ((hNoneNoDrain hik ho).1 t)
          | some tR =>
            have hlt : ¬ iStuck.val < k := by omega
            have hcov := (hResetCover tR hik ho).2.2.1 t hph
            have htsLtR : ts < tR := by omega
            simp [keepPrefixStep, hlt, htsLtR]
      | loopStep i0 =>
        dsimp only [alphaPlusTrace] at hrecA; simp only [schedStep, hph] at hrecA
        split at hrecA
        · split at hrecA <;> cases hrecA
        · cases hns : B.nextStep (finInc hkn i0)
              ((runSchedState hkn hk N B t).bState (finInc hkn i0)) <;>
            simp [hns] at hrecA
          split at hrecA <;> cases hrecA
      | loopKSADecide _ _ _ =>
        have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hph
        dsimp only [alphaPlusTrace] at hrecA; rw [hkc.1] at hrecA; cases hrecA
      | suffixStep _ => have := hRankLeK t; simp [phaseRank, hph] at this; omega
      | suffixKSADecide _ _ _ _ => have := hRankLeK t; simp [phaseRank, hph] at this; omega
    · intro t₁ t₂ pr ps₁ ps₂ msg h₁ h₂
      rw [hρ_iff] at h₁ h₂
      exact alphaPlus_srNoDuplication hkn hk N B hsafe t₁ t₂ pr ps₁ ps₂ msg h₁.1 h₂.1
    · intro t ps pr msg hnf hsend
      have hprPi := hNonFaultyIsPi hnf
      subst hprPi
      have hsendOrig := hsend
      rw [hρ_iff] at hsend
      obtain ⟨hsA, _⟩ := hsend
      rcases hOnlyPiOrPk hsendOrig with hpsPi | ⟨tR, hik, ho, htLtR, hpsPk⟩
      · have hpiEq : pi = pi := rfl
        subst hpsPi
        have hrs := runSchedState_resetSummary hkn hk N B t
        cases hph : (runSchedState hkn hk N B t).phase with
        | loopStep i0 =>
          have hSelf := hrs.send_pushed_or_selfRecv pi pi msg hsA
          rcases hSelf with hpend | ⟨i', hph', hpsI, _⟩
          · exfalso
            dsimp only [alphaPlusTrace] at hsA; simp only [schedStep, hph] at hsA
            by_cases hc : (((runSchedState hkn hk N B t).openInv (finInc hkn i0)).isNone &&
                (runSchedState hkn hk N B t).curSelfDel) = true
            · simp only [hc, ↓reduceIte] at hsA
              by_cases hn : (runSchedState hkn hk N B t).localDel < (N : Int)
              · simp [hn] at hsA
              · simp [hn] at hsA
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hsA
              cases hns : B.nextStep (finInc hkn i0)
                  ((runSchedState hkn hk N B t).bState (finInc hkn i0)) with
              | send to pay nxt =>
                simp only [hns] at hsA
                split at hsA
                · next hs' =>
                  injection hsA with hStep
                  have : (runSchedState hkn hk N B (t + 1)).phase = .selfRecv i0 msg := by
                    dsimp only [runSchedState]; simp only [schedStep, hph, hc, Bool.false_eq_true,
                      ↓reduceIte, hns, hs']
                    have hact := congrArg CAMPStep.act hStep; simp at hact; rw [hact.2]
                  have hne := (runSchedState_inv hkn hk N B hsafe (t + 1)).phase_inv
                  rw [this] at hne
                  exact hne.2.2.2.2.2.1 _ hpend rfl
                · next hs' =>
                  injection hsA with hStep
                  have hp0 : finInc hkn i0 = pi := congrArg CAMPStep.proc hStep
                  have hact := congrArg CAMPStep.act hStep; simp at hact
                  have : (to == finInc hkn i0) = true := by simp [hact.1, hp0]
                  exact absurd this hs'
              | _ => simp [hns] at hsA
          · have hrec : alphaPlusTrace hkn hk N B (t + 1) = some ⟨pi, .receive pi msg⟩ := by
              have hex := (runSchedState_resetSummary hkn hk N B (t + 1)).selfRecv_exit i' msg hph'
              rw [← hpsI] at hex
              simpa [alphaPlusTrace] using hex.1
            exact ⟨t + 1, Nat.lt_succ_self t, (hρ_iff (t + 1) _).2 ⟨hrec, hPiKeep (t + 1) _ rfl⟩⟩
        | selfRecv _ _ => simp [alphaPlusTrace, schedStep, hph] at hsA
        | loopKSADecide _ _ _ =>
          have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hph
          dsimp only [alphaPlusTrace] at hsA; rw [hkc.1] at hsA
          injection hsA with hs'; have hact := congrArg CAMPStep.act hs'; cases hact
        | drainL23 =>
          simp only [alphaPlusTrace, schedStep, hph] at hsA
          cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
              e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
              (runSchedState hkn hk N B t).pendingP2P with
          | none => simp [hpop] at hsA
          | some yr =>
            rcases yr with ⟨⟨_, _, _⟩, _⟩
            simp [hpop] at hsA
        | suffixStep _ => have := hRankLeK t; simp [phaseRank, hph] at this; omega
        | suffixKSADecide _ _ _ _ => have := hRankLeK t; simp [phaseRank, hph] at this; omega
      · have hpsEq : ps = pk := hpsPk
        have hpiEq : pi = pk1 := congrArg (finInc hkn) (Fin.ext hik)
        rw [hpsEq, hpiEq] at hsA ⊢
        obtain ⟨t_rec, _, hrec⟩ := reset_drains_all_pk_pk1_before hkn hk N B hsafe (t := tEnter)
          (by simpa [oReset, hik] using ho) htLtR hsA
        have hltRec : t < t_rec := by
          obtain ⟨t', _, hs'⟩ := alphaPlus_srValidity hkn hk N B hsafe t_rec pk1 pk msg hrec
          have := alphaPlus_send_id_unique hkn hk N B hsafe hs' hsA
          omega
        exact ⟨t_rec, hltRec, (hρ_iff t_rec _).2 ⟨hrec, hPiKeep t_rec _ hpiEq.symm⟩⟩
  have hρ_ksa : KSAAdmissible ρ k := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t p ksa w hdec
      rw [hρ_iff] at hdec
      obtain ⟨hdecA, hdecKeep⟩ := hdec
      have hrk := hRankLeK t
      obtain ⟨i0, val0, hphDec, hpEq, _⟩ := ksaDecide_phase_eq_before_suffix hkn hk N B hrk hdecA
      have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphDec
      dsimp only [alphaPlusTrace] at hdecA; rw [hkc.1] at hdecA
      injection hdecA with hStep
      have hwEq : loopKSAVal hkn hk (runSchedState hkn hk N B t) i0 ksa val0 = w := by
        have ha := congrArg CAMPStep.act hStep
        cases ha; rfl
      by_cases hcopy : (decide (i0.val = k) &&
          allDecidedBelow k hkn (runSchedState hkn hk N B t).ksaDec ksa) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcopy
        obtain ⟨hi0k, hall⟩ := hcopy
        have hik : iStuck.val = k := by
          have := hAllLe t; simp [phaseRank, hphDec, hi0k] at this; omega
        cases ho : oReset with
        | none =>
          have hrkEq : phaseRank (runSchedState hkn hk N B t).phase = k := by
            simp [phaseRank, hphDec, hi0k]
          exact absurd hall (by rw [(hNoneNoDrain hik ho).2 t ksa hrkEq]; intro h; cases h)
        | some tR =>
          obtain ⟨t_prop, t_dec, v_pk, w_pk, hptd, htdtR, _, hdPk⟩ :=
            (hResetCover tR hik ho).2.2.2 t (by simp [phaseRank, hphDec, hi0k]) hall
          obtain ⟨wk0, hwk0⟩ := (allDecidedBelow_true_iff k hkn _ ksa).1 hall ⟨k - 1, by omega⟩
          have hwVal : w = wk0 := by
            simp only [loopKSAVal, hi0k, decide_true, Bool.true_and, hall, ↓reduceIte] at hwEq
            have hwk0' : decidedAt (runSchedState hkn hk N B t).ksaDec pk ksa = some wk0 := hwk0
            rw [hwk0'] at hwEq; exact hwEq.symm
          obtain ⟨id_pk, vd_pk, hphD, hpEqD, _⟩ := ksaDecide_phase_eq_before_suffix hkn hk N B
            (hRankLeK t_dec) hdPk
          have hidVal : id_pk.val = k - 1 := by
            have := congrArg Fin.val (finInc_inj hkn hpEqD)
            dsimp [pk] at this; exact this.symm
          have htDecLt : t_dec < t := by
            have hnot : ¬ (t ≤ t_dec) := fun hle => by
              have := (runSchedState_phaseRank_mono hkn hk N B hle).1
              simp [hphDec, hphD, phaseRank, hi0k, hidVal] at this; omega
            omega
          have hdecS := (runSchedState_summary hkn hk N B hsafe t_dec).ksaDecide_spec pk ksa w_pk hdPk
          have hmono := (runSchedState_mono_all hkn hk N B hsafe (by omega : t_dec + 1 ≤ t)).2.2.2.2.2
          have huniq := (runSchedState_inv hkn hk N B hsafe t).ksaDec_uniq pk ksa wk0 w_pk
            (decidedAt_isSome_mem hwk0) (hmono _ hdecS.2)
          have hkcD := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphD
          dsimp only [alphaPlusTrace] at hdPk; rw [hkcD.1] at hdPk
          injection hdPk with hStepD
          have hwdEq : loopKSAVal hkn hk (runSchedState hkn hk N B t_dec) id_pk ksa vd_pk = w_pk := by
            have haD := congrArg CAMPStep.act hStepD; cases haD; rfl
          have hneK : id_pk.val ≠ k := by omega
          have hvdEq : vd_pk = w_pk := by simp [loopKSAVal, hneK] at hwdEq; exact hwdEq
          have hmemPropD : (pk, ksa, w_pk) ∈ (runSchedState hkn hk N B t_dec).ksaProp := by
            have hpiD := (runSchedState_inv hkn hk N B hsafe t_dec).phase_inv
            rw [hphD] at hpiD
            simpa [hpEqD, hvdEq] using hpiD.2.2.2.1
          obtain ⟨t_prop', htProp'Lt, hProp'Step⟩ :=
            mem_ksaProp_exists_propose hkn hk N B hsafe hmemPropD
          have hptR : t_prop' < tR := Nat.lt_trans htProp'Lt htdtR
          have hlt : ¬ iStuck.val < k := by omega
          rw [hwVal, huniq]
          refine ⟨t_prop', Nat.lt_trans htProp'Lt htDecLt, pk,
            (hρ_iff t_prop' ⟨pk, .ksaPropose ksa w_pk⟩).2 ⟨hProp'Step, ?_⟩⟩
          simp [keepPrefixStep, hlt, ho, hptR, pk]
      · have hwVal : w = val0 := by simp [loopKSAVal, hcopy] at hwEq; exact hwEq.symm
        subst hwVal
        have hmemProp : (finInc hkn i0, ksa, w) ∈ (runSchedState hkn hk N B t).ksaProp := by
          have hpi := (runSchedState_inv hkn hk N B hsafe t).phase_inv
          rw [hphDec] at hpi
          exact hpi.2.2.2.1
        obtain ⟨t_prop, htPropLt, hPropStep⟩ :=
          mem_ksaProp_exists_propose hkn hk N B hsafe hmemProp
        dsimp only at hPropStep
        refine ⟨t_prop, htPropLt, p, (hρ_iff t_prop ⟨p, .ksaPropose ksa w⟩).2
          ⟨hpEq ▸ hPropStep, ?_⟩⟩
        exact keepPrefixStep_mono_down hkn hk iStuck oReset (Nat.le_of_lt htPropLt) rfl hdecKeep
    · intro ksa l hnd hl
      have hsub : ∀ w ∈ l, ∃ q, (q = pi ∨ q = pk) ∧ ∃ t, ρ t = some ⟨q, .ksaDecide ksa w⟩ := by
        intro w hw
        obtain ⟨t, q, hq⟩ := hl w hw
        rcases hOnlyPiOrPk hq with hpi | ⟨_, _, _, _, hpk⟩
        · exact ⟨q, Or.inl hpi, t, hq⟩
        · exact ⟨q, Or.inr hpk, t, hq⟩
      have hlen2 : l.length ≤ 2 := by
        have huniq : ∀ q t₁ t₂ w₁ w₂,
            ρ t₁ = some ⟨q, .ksaDecide ksa w₁⟩ → ρ t₂ = some ⟨q, .ksaDecide ksa w₂⟩ → w₁ = w₂ := by
          intro q t₁ t₂ w₁ w₂ ha hb
          rw [hρ_iff] at ha hb
          have heq := (alphaPlus_ksaOneShot hkn hk N B hsafe).2.1 t₁ t₂ q ksa w₁ w₂ ha.1 hb.1
          subst heq; rw [ha.1] at hb; cases hb.1; rfl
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
        apply Classical.byContradiction
        intro hgt
        have h3 : 3 ≤ l.length := by omega
        classical
        let f : Fin 3 → Fin 2 := fun j =>
          let w := l[j.val]'(by omega)
          if _ : ∃ t, ρ t = some ⟨pi, .ksaDecide ksa w⟩ then ⟨0, by omega⟩ else ⟨1, by omega⟩
        obtain ⟨a, b, hab, hfab⟩ := pigeonhole_fin f
        have haLt : a.val < l.length := by omega
        have hbLt : b.val < l.length := by omega
        have hwa : l[a.val] = l[b.val] := by
          obtain ⟨qa, hqa, ta, hta⟩ := hsub _ (List.getElem_mem haLt)
          obtain ⟨qb, hqb, tb, htb⟩ := hsub _ (List.getElem_mem hbLt)
          dsimp [f] at hfab
          by_cases ha0 : ∃ t, ρ t = some ⟨pi, .ksaDecide ksa l[a.val]⟩ <;>
            by_cases hb0 : ∃ t, ρ t = some ⟨pi, .ksaDecide ksa l[b.val]⟩
          · obtain ⟨ta', hta'⟩ := ha0; obtain ⟨tb', htb'⟩ := hb0
            exact huniq pi ta' tb' _ _ hta' htb'
          · simp [ha0, hb0] at hfab
          · simp [ha0, hb0] at hfab
          · have hqa' : qa = pk := by rcases hqa with h | h; exact absurd ⟨ta, hta⟩ (h ▸ ha0); exact h
            have hqb' : qb = pk := by rcases hqb with h | h; exact absurd ⟨tb, htb⟩ (h ▸ hb0); exact h
            exact huniq pk ta tb _ _ (hqa' ▸ hta) (hqb' ▸ htb)
        exact hab (Fin.ext (congrArg (Fin.val (n := l.length))
          (hNodupInj hnd (x := ⟨a.val, haLt⟩) (y := ⟨b.val, hbLt⟩) hwa)))
      exact Nat.le_trans hlen2 hk
    · intro t p ksa v _ hprop
      have hpropOrig := hprop
      rw [hρ_iff] at hprop
      obtain ⟨w', hdecNext⟩ := schedStep_propose_next_decide (hkn := hkn) (hk := hk) (N := N) hprop.1
      refine ⟨t + 1, Nat.lt_succ_self t, w', (hρ_iff (t + 1) ⟨p, .ksaDecide ksa w'⟩).2 ⟨hdecNext, ?_⟩⟩
      rcases hOnlyPiOrPk hpropOrig with hpi | ⟨tR, hik, ho, htLtR, hpk⟩
      · exact hPiKeep (t + 1) _ hpi
      · have hpEq : p = pk := hpk
        have hnotPrev : t ≠ tR - 1 := by
          intro heq
          have hri := runSchedState_resetInv hkn hk N B hsafe tEnter
          have hR : (runSchedState hkn hk N B tEnter).lastResetEndTick = some tR := by
            simpa [oReset, hik] using ho
          have hnone := (hri.reset_lt tR hR).2.2.2.1
          rw [← heq, hprop.1] at hnone; cases hnone
        have hlt : ¬ iStuck.val < k := by omega
        have ht1R : t + 1 < tR := by omega
        simp [keepPrefixStep, hlt, ho, hpEq, ht1R, pk]
    · refine ⟨?_, ?_, ?_⟩
      · intro t₁ t₂ p ksa v₁ v₂ h₁ h₂
        rw [hρ_iff] at h₁ h₂
        exact (alphaPlus_ksaOneShot hkn hk N B hsafe).1 t₁ t₂ p ksa v₁ v₂ h₁.1 h₂.1
      · intro t₁ t₂ p ksa w₁ w₂ h₁ h₂
        rw [hρ_iff] at h₁ h₂
        exact (alphaPlus_ksaOneShot hkn hk N B hsafe).2.1 t₁ t₂ p ksa w₁ w₂ h₁.1 h₂.1
      · intro t p ksa w hdec
        rw [hρ_iff] at hdec
        obtain ⟨t', hlt', v, hprop⟩ := (alphaPlus_ksaOneShot hkn hk N B hsafe).2.2 t p ksa w hdec.1
        refine ⟨t', hlt', v, (hρ_iff t' ⟨p, .ksaPropose ksa v⟩).2 ⟨hprop, ?_⟩⟩
        exact keepPrefixStep_mono_down hkn hk iStuck oReset (Nat.le_of_lt hlt') rfl hdec.2
  -- Wait-free/weak fairness + `WellFormedBImpl`:
  have hEvol := gammaInfState_evol hkn hk N B hsafe iStuck oReset
  have hExitDrain : ∀ u ≥ tEnter, ∃ u₁ ≥ u, (runSchedState hkn hk N B u₁).phase ≠ .drainL23 := by
    intro u hu
    suffices h : ∀ len v, tEnter ≤ v → (runSchedState hkn hk N B v).pendingP2P.length ≤ len →
        ∃ u₁ ≥ v, (runSchedState hkn hk N B u₁).phase ≠ .drainL23 from
      h (runSchedState hkn hk N B u).pendingP2P.length u hu (Nat.le_refl _)
    intro len
    induction len with
    | zero =>
      intro v _ hlen
      by_cases hpd : (runSchedState hkn hk N B v).phase = .drainL23
      · refine ⟨v + 1, Nat.le_succ _, ?_⟩
        intro hpd1
        have hlt := ((runSchedState_resetSummary hkn hk N B v).drain_stay hpd hpd1).1
        omega
      · exact ⟨v, Nat.le_refl _, hpd⟩
    | succ len ih =>
      intro v hv hlen
      by_cases hpd : (runSchedState hkn hk N B v).phase = .drainL23
      · by_cases hpd1 : (runSchedState hkn hk N B (v + 1)).phase = .drainL23
        · have hlt := ((runSchedState_resetSummary hkn hk N B v).drain_stay hpd hpd1).1
          obtain ⟨u₁, hu₁, hne⟩ := ih (v + 1) (by omega) (by omega)
          exact ⟨u₁, by omega, hne⟩
        · exact ⟨v + 1, Nat.le_succ _, hpd1⟩
      · exact ⟨v, Nat.le_refl _, hpd⟩
  have hFindLoop : ∀ u ≥ tEnter, ∃ u₁ ≥ u, (runSchedState hkn hk N B u₁).phase = .loopStep iStuck := by
    intro u hu
    obtain ⟨v, hv, hvne⟩ := hExitDrain u hu
    have hrv := hStuck v (by omega)
    cases hphV : (runSchedState hkn hk N B v).phase with
    | loopStep iv =>
      have hiv : iv = iStuck := Fin.ext (by simpa [phaseRank, hphV] using hrv)
      exact ⟨v, hv, by rw [hphV, hiv]⟩
    | selfRecv iv msg =>
      have hiv : iv = iStuck := Fin.ext (by simpa [phaseRank, hphV] using hrv)
      have hex := (runSchedState_resetSummary hkn hk N B v).selfRecv_exit iv msg hphV
      exact ⟨v + 1, by omega, by rw [hex.2.1, hiv]⟩
    | loopKSADecide iv ksa val =>
      have hiv : iv = iStuck := Fin.ext (by simpa [phaseRank, hphV] using hrv)
      have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphV
      rcases hkc.2.1 with hpd1 | hlp1
      · change (runSchedState hkn hk N B (v + 1)).phase = .drainL23 at hpd1
        obtain ⟨w, hw, hwne⟩ := hExitDrain (v + 1) (by omega)
        obtain ⟨tx, htx1, _, htxD, htx1Ne, _⟩ := drainL23_exit_ivt hkn hk N B hw hpd1 hwne
        have hex := (runSchedState_resetSummary hkn hk N B tx).drain_exit htxD htx1Ne
        have hpd_rk : phaseRank (runSchedState hkn hk N B (v + 1)).phase = k - 1 := by
          rw [hpd1]; rfl
        have hrk_i : iStuck.val = k - 1 := by
          have := hStuck (v + 1) (by omega); omega
        have hik : (⟨k - 1, by omega⟩ : Fin (k + 1)) = iStuck := Fin.ext hrk_i.symm
        exact ⟨tx + 1, by omega, by rw [hex.2.2.1, hik]⟩
      · exact ⟨v + 1, by omega, by dsimp only [runSchedState]; rw [hlp1, hiv]⟩
    | drainL23 => exact absurd hphV hvne
    | suffixStep _ => simp [phaseRank, hphV] at hrv; omega
    | suffixKSADecide _ _ _ _ => simp [phaseRank, hphV] at hrv; omega
  have hρ_wf : WellFormedBImpl B ρ := by
    refine ⟨gammaInfState hkn hk N B iStuck oReset, hEvol.1, hEvol.2, ?_, ?_⟩
    · intro t p hnf hnoIdle
      have hpPi := hNonFaultyIsPi hnf
      subst hpPi
      obtain ⟨u₁, hu₁, hphU1⟩ := hFindLoop (max t tEnter) (Nat.le_max_right t tEnter)
      have hstEq : ∀ w, gammaInfState hkn hk N B iStuck oReset w pi =
          (runSchedState hkn hk N B w).bState pi := fun w => by simp [gammaInfState, pi]
      have hFire : ∀ w ≥ max t tEnter, (runSchedState hkn hk N B w).phase = .loopStep iStuck →
          ¬ (((runSchedState hkn hk N B w).openInv pi).isNone &&
              (runSchedState hkn hk N B w).curSelfDel) = true →
          ∃ s, ρ w = some s ∧ s.proc = pi ∧
            match s.act with
            | .localStep => (B.nextStep pi (gammaInfState hkn hk N B iStuck oReset w pi) matches .internal _)
            | .send _ _ => True
            | .ksaPropose _ _ => True
            | .bcastDeliver _ _ => True
            | .bcastReturn _ => True
            | _ => False := by
        intro w hw hphW hnc
        have hni : B.nextStep pi (gammaInfState hkn hk N B iStuck oReset w pi) ≠ .idle := by
          have hno := hnoIdle w (by omega)
          intro heq; simp [heq] at hno
        rw [hstEq w] at hni ⊢
        cases hns : B.nextStep pi ((runSchedState hkn hk N B w).bState pi) with
        | idle => exact absurd hns hni
        | internal _ =>
          exact ⟨⟨pi, .localStep⟩,
            (hρ_iff w _).2 ⟨by simp [alphaPlusTrace, schedStep, hphW, pi, hnc, hns], hPiKeep w _ rfl⟩,
            rfl, by simp⟩
        | send to pay _ =>
          refine ⟨⟨pi, .send to ⟨(runSchedState hkn hk N B w).nextP2PId, pay⟩⟩,
            (hρ_iff w _).2 ⟨?_, hPiKeep w _ rfl⟩, rfl, trivial⟩
          dsimp only [alphaPlusTrace]; simp only [schedStep, hphW, pi, hnc, hns, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl
        | ksaPropose ksa val _ =>
          exact ⟨⟨pi, .ksaPropose ksa val⟩,
            (hρ_iff w _).2 ⟨by simp [alphaPlusTrace, schedStep, hphW, pi, hnc, hns], hPiKeep w _ rfl⟩,
            rfl, trivial⟩
        | bcastDeliver sender m _ =>
          exact ⟨⟨pi, .bcastDeliver sender m⟩,
            (hρ_iff w _).2 ⟨by simp [alphaPlusTrace, schedStep, hphW, pi, hnc, hns], hPiKeep w _ rfl⟩,
            rfl, trivial⟩
        | bcastReturn m _ =>
          exact ⟨⟨pi, .bcastReturn m⟩,
            (hρ_iff w _).2 ⟨by simp [alphaPlusTrace, schedStep, hphW, pi, hnc, hns], hPiKeep w _ rfl⟩,
            rfl, trivial⟩
      by_cases hnc : (((runSchedState hkn hk N B u₁).openInv pi).isNone &&
          (runSchedState hkn hk N B u₁).curSelfDel) = true
      · have hn : (runSchedState hkn hk N B u₁).localDel < (N : Int) := by
          apply Classical.byContradiction
          intro hnf'
          have hrk1 := hStuck (u₁ + 1) (by omega)
          dsimp only [runSchedState] at hrk1
          simp only [schedStep, hphU1, pi, hnc, hnf', ↓reduceIte] at hrk1
          by_cases hl : iStuck.val + 1 < k + 1 <;> simp [hl, phaseRank] at hrk1 <;> omega
        have hph1 : (runSchedState hkn hk N B (u₁ + 1)).phase = .loopStep iStuck := by
          simp [runSchedState, schedStep, hphU1, pi, hnc, hn]
        have hnc1 : ¬ (((runSchedState hkn hk N B (u₁ + 1)).openInv pi).isNone &&
            (runSchedState hkn hk N B (u₁ + 1)).curSelfDel) = true := by
          simp [runSchedState, schedStep, hphU1, pi, hnc, hn]
        obtain ⟨s, hs, hsp, hsa⟩ := hFire (u₁ + 1) (by omega) hph1 hnc1
        exact ⟨u₁ + 1, by omega, s, hs, hsp, hsa⟩
      · obtain ⟨s, hs, hsp, hsa⟩ := hFire u₁ hu₁ hphU1 hnc
        exact ⟨u₁, by omega, s, hs, hsp, hsa⟩
    · exact keepPrefixStep_bWellFormed hkn hk N B hsafe iStuck oReset ρ
        (fun t s hs => (hρ_iff t s).1 hs) (fun t s h1 h2 => (hρ_iff t s).2 ⟨h1, h2⟩)
  have hSendUniq : ∀ t₁ t₂ p₁ p₂ to₁ to₂ m,
      ρ t₁ = some ⟨p₁, .send to₁ m⟩ → ρ t₂ = some ⟨p₂, .send to₂ m⟩ → t₁ = t₂ := by
    intro t₁ t₂ p₁ p₂ to₁ to₂ m h₁ h₂
    rw [hρ_iff] at h₁ h₂
    exact alphaPlus_send_id_unique hkn hk N B hsafe h₁.1 h₂.1
  refine ⟨⟨hρ_sr, hρ_ksa, hρ_wf, hSendUniq⟩, ?_⟩
  by_cases hlt : iStuck.val < k
  · exact Or.inl hlt
  · refine Or.inr ⟨tEnter, Nat.le_refl _, fun t ht => ?_⟩
    have hik : iStuck.val = k := by omega
    have hnd := hNoDrainGE hik t ht
    cases hα : alphaPlusTrace hkn hk N B t with
    | none => simp [gammaInfTrace, hα]
    | some stp =>
      rcases step_proc_cases_before_suffix hkn hk N B (hRankLeK t) hα with
        ⟨hphD, _⟩ | ⟨i0, hi0, hstp⟩
      · exact absurd hphD hnd
      · have hi0Eq : i0 = iStuck := Fin.ext (by rw [hi0, hStuck t ht])
        have hpPi : stp.proc = pi := hstp.trans (congrArg (finInc hkn) hi0Eq)
        have hkP := hPiKeep t stp hpPi
        dsimp only [oReset] at hkP
        simp [gammaInfTrace, hα, hkP]

/-- **Lemma 11 (`N = 0` Base Case):** When `N = 0`, Algorithm 1 skips every loop in `1` tick per
process and reaches `.suffixStep 0` at tick `k + 1`. -/
theorem sched_reaches_suffix_zero_N {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (B : BImpl n) :
    (runSchedState hkn hk 0 B (k + 1)).phase = .suffixStep 0 := by
  have hwalk : ∀ m (hm : m ≤ k + 1),
      (runSchedState hkn hk 0 B m).phase =
        (if h : m < k + 1 then .loopStep ⟨m, h⟩ else .suffixStep 0) ∧
      (runSchedState hkn hk 0 B m).localDel = 0 ∧
      (runSchedState hkn hk 0 B m).curSelfDel = true ∧
      (∀ q : Fin n, (runSchedState hkn hk 0 B m).openInv q = none) := by
    intro m hm
    induction m with
    | zero =>
      simp [runSchedState, initSchedState, Nat.zero_lt_succ]
    | succ m ih =>
      obtain ⟨hph, hld, hcsd, hoi⟩ := ih (Nat.le_of_succ_le hm)
      have hmlt : m < k + 1 := by omega
      simp only [hmlt, ↓reduceDIte] at hph
      have hnl : ¬ (runSchedState hkn hk 0 B m).localDel < ((0 : Nat) : Int) := by
        rw [hld]; decide
      have hcond : (((runSchedState hkn hk 0 B m).openInv (finInc hkn ⟨m, hmlt⟩)).isNone &&
          (runSchedState hkn hk 0 B m).curSelfDel) = true := by
        simp [hoi, hcsd]
      dsimp only [runSchedState]; simp only [schedStep, hph, hcond, hnl, ↓reduceIte]
      by_cases hm1 : m + 1 < k + 1
      · simp; exact hoi
      · simp; exact hoi
  simpa using (hwalk (k + 1) (Nat.le_refl _)).1

/-- **Lemma 11 (Full Termination of Algorithm 1):** For every `k ≥ 2`, `N : Nat`, and
algorithm `B : BImpl n` implementing any broadcast abstraction `Spec` in `CAMP_n[k-SA]`,
Algorithm 1 completes all `k + 1` iterations in finitely many steps and reaches `.suffixStep 0`. -/
theorem sched_reaches_suffix {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    ∃ tS : Nat, (runSchedState hkn hk N B tS).phase = .suffixStep 0 := by
  by_cases hN0 : N = 0
  · subst hN0; exact ⟨k + 1, sched_reaches_suffix_zero_N hkn hk B⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hsafe : BImplClientSafe k B := himpl.1
    apply Classical.byContradiction
    intro hNever
    -- Without reaching `.suffixStep 0`, `phaseRank` stays `≤ k` at every tick `t`.
    have hRankLeK : ∀ t, phaseRank (runSchedState hkn hk N B t).phase ≤ k := by
      intro t
      induction t with
      | zero => simp [runSchedState, initSchedState, phaseRank]
      | succ t ih =>
        cases hph : (runSchedState hkn hk N B t).phase with
        | loopStep i =>
          dsimp only [runSchedState]; simp only [schedStep, hph]
          by_cases hc : (((runSchedState hkn hk N B t).openInv (finInc hkn i)).isNone &&
              (runSchedState hkn hk N B t).curSelfDel) = true
          · simp only [hc, ↓reduceIte]
            by_cases hn : (runSchedState hkn hk N B t).localDel < (N : Int)
            · simp [hn, phaseRank, Nat.le_of_lt_succ i.isLt]
            · simp only [hn, ↓reduceIte]
              by_cases hl : i.val + 1 < k + 1
              · simp [hl, phaseRank]; omega
              · exfalso; apply hNever
                refine ⟨t + 1, ?_⟩
                dsimp only [runSchedState]; simp [schedStep, hph, hc, hn, hl]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            cases hns : B.nextStep (finInc hkn i)
                ((runSchedState hkn hk N B t).bState (finInc hkn i)) with
            | send to _ _ =>
              dsimp only
              split <;> simp [phaseRank, Nat.le_of_lt_succ i.isLt]
            | _ => simp [phaseRank, Nat.le_of_lt_succ i.isLt]
        | selfRecv i _ => simp [runSchedState, schedStep, hph, phaseRank, Nat.le_of_lt_succ i.isLt]
        | loopKSADecide i _ _ =>
          have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hph
          rcases hkc.2.1 with hp | hp <;>
            · dsimp only [runSchedState]; rw [hp]; simp [phaseRank, Nat.le_of_lt_succ i.isLt]
        | drainL23 =>
          dsimp only [runSchedState]; simp only [schedStep, hph]
          split <;> simp [phaseRank]
        | suffixStep _ => simp [phaseRank, hph] at ih; omega
        | suffixKSADecide _ _ _ _ => simp [phaseRank, hph] at ih; omega
    -- Choose the largest rank `rMax ≤ k` visited by `phaseRank (runSchedState ... t).phase`.
    have hMax : ∃ (iStuck : Fin (k + 1)) (tEnter : Nat),
        (∀ t, phaseRank (runSchedState hkn hk N B t).phase ≤ iStuck.val) ∧
        (∀ t ≥ tEnter, phaseRank (runSchedState hkn hk N B t).phase = iStuck.val) := by
      have hex : ∀ r ≤ k, (∀ m ≤ r, ∃ t, phaseRank (runSchedState hkn hk N B t).phase = m) ∨
          (∃ iStuck : Fin (k + 1), ∃ tEnter,
            (∀ t, phaseRank (runSchedState hkn hk N B t).phase ≤ iStuck.val) ∧
            (∀ t ≥ tEnter, phaseRank (runSchedState hkn hk N B t).phase = iStuck.val)) := by
        intro r
        induction r with
        | zero =>
          intro _
          by_cases hgt : ∃ t, 1 ≤ phaseRank (runSchedState hkn hk N B t).phase
          · left; intro m hm; have hm0 : m = 0 := by omega
            subst hm0; exact ⟨0, by simp [runSchedState, initSchedState, phaseRank]⟩
          · right; refine ⟨⟨0, Nat.zero_lt_succ k⟩, 0, fun t => ?_, fun t _ => ?_⟩
            · dsimp only; apply Classical.byContradiction; intro h'; exact hgt ⟨t, by omega⟩
            · dsimp only; apply Classical.byContradiction; intro h'; exact hgt ⟨t, by omega⟩
        | succ r ih =>
          intro hr
          rcases ih (by omega) with hreach | hstuck
          · by_cases hr1 : ∃ t, phaseRank (runSchedState hkn hk N B t).phase = r + 1
            · left; intro m hm
              by_cases hmeq : m = r + 1
              · subst hmeq; exact hr1
              · exact hreach m (by omega)
            · by_cases hgt : ∃ t, r + 1 ≤ phaseRank (runSchedState hkn hk N B t).phase
              · -- Track one-step continuity (`phaseRank (t + 1) ≤ phaseRank t + 1`).
                exfalso
                obtain ⟨t0, ht0⟩ := hgt
                have hstep1 : ∀ t, phaseRank (runSchedState hkn hk N B (t + 1)).phase ≤
                    phaseRank (runSchedState hkn hk N B t).phase + 1 := by
                  intro t
                  cases hph : (runSchedState hkn hk N B t).phase with
                  | loopStep i =>
                    dsimp only [runSchedState]; simp only [schedStep, hph]
                    by_cases hc : (((runSchedState hkn hk N B t).openInv (finInc hkn i)).isNone &&
                        (runSchedState hkn hk N B t).curSelfDel) = true
                    · simp only [hc, ↓reduceIte]
                      by_cases hn : (runSchedState hkn hk N B t).localDel < (N : Int)
                      · simp [hn, phaseRank]
                      · simp only [hn, ↓reduceIte]
                        by_cases hl : i.val + 1 < k + 1
                        · simp [hl, phaseRank]
                        · exfalso; apply hNever
                          exact ⟨t + 1, by simp [runSchedState, schedStep, hph, hc, hn, hl]⟩
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                      cases hns : B.nextStep (finInc hkn i)
                          ((runSchedState hkn hk N B t).bState (finInc hkn i)) with
                      | send to _ _ =>
                        dsimp only
                        split <;> simp [phaseRank]
                      | _ => simp [phaseRank]
                  | selfRecv _ _ => simp [runSchedState, schedStep, hph, phaseRank]
                  | loopKSADecide i ksa val =>
                    have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hph
                    rcases hkc.2.1 with hp | hp
                    · have hik : i.val + 1 = k := by
                        apply Classical.byContradiction
                        intro hne
                        have hloop : (schedStep hkn hk N B (runSchedState hkn hk N B t)).fst.phase = .loopStep i := by
                          simp only [schedStep, hph, decide_eq_false hne, Bool.false_and,
                            Bool.false_eq_true, ↓reduceIte]
                        rw [hp] at hloop; cases hloop
                      dsimp only [runSchedState]; rw [hp]; simp [phaseRank]; omega
                    · dsimp only [runSchedState]; rw [hp]; simp [phaseRank]
                  | drainL23 =>
                    dsimp only [runSchedState]; simp only [schedStep, hph]
                    split <;> simp [phaseRank]
                  | suffixStep _ => have := hRankLeK t; simp [phaseRank, hph] at this; omega
                  | suffixKSADecide _ _ _ _ => have := hRankLeK t; simp [phaseRank, hph] at this; omega
                have hhit : ∀ d t, phaseRank (runSchedState hkn hk N B t).phase ≥ d →
                    ∃ td ≤ t, phaseRank (runSchedState hkn hk N B td).phase = d := by
                  intro d
                  induction d with
                  | zero => intro t _; exact ⟨0, Nat.zero_le _, by simp [runSchedState, initSchedState, phaseRank]⟩
                  | succ d ihd =>
                    intro t ht
                    induction t with
                    | zero => simp [runSchedState, initSchedState, phaseRank] at ht
                    | succ u ihu =>
                      by_cases hu : phaseRank (runSchedState hkn hk N B u).phase ≥ d + 1
                      · obtain ⟨td, htd, heq⟩ := ihu hu; exact ⟨td, Nat.le_succ_of_le htd, heq⟩
                      · have := hstep1 u
                        have hu' : phaseRank (runSchedState hkn hk N B (u + 1)).phase = d + 1 := by omega
                        exact ⟨u + 1, Nat.le_refl _, hu'⟩
                obtain ⟨td, _, htd⟩ := hhit (r + 1) t0 ht0
                exact hr1 ⟨td, htd⟩
              · obtain ⟨tE, htE⟩ := hreach r (by omega)
                right
                refine ⟨⟨r, by omega⟩, tE,
                  fun t => by dsimp only; apply Classical.byContradiction; intro hc; exact hgt ⟨t, by omega⟩,
                  fun t ht => ?_⟩
                dsimp only
                have h1 := (runSchedState_phaseRank_mono hkn hk N B ht).1
                have h2 : ¬ r + 1 ≤ phaseRank (runSchedState hkn hk N B t).phase := fun hc => hgt ⟨t, hc⟩
                omega
          · exact Or.inr hstuck
      rcases hex k (Nat.le_refl k) with hreach | hstuck
      · obtain ⟨tE, htE⟩ := hreach k (Nat.le_refl k)
        exact ⟨⟨k, Nat.lt_succ_self k⟩, tE, hRankLeK, fun t ht => by
          dsimp only
          have := (runSchedState_phaseRank_mono hkn hk N B ht).1
          have := hRankLeK t
          omega⟩
      · exact hstuck
    obtain ⟨iStuck, tEnter, hAllLe, hStuck⟩ := hMax
    let oReset := if iStuck.val = k then (runSchedState hkn hk N B tEnter).lastResetEndTick else none
    have ⟨hadm, hTail⟩ := gammaInfTrace_admissible hkn hk N B hsafe iStuck tEnter hAllLe hStuck
    have hSpecAdm : Spec.Admissible (extractBTrace (gammaInfTrace hkn hk N B iStuck oReset)) :=
      himpl.2 _ hadm
    let pi := finInc hkn iStuck
    -- Establish `NonFaulty ρ pi` and infinitely many `bcastInvoke` / `bcastDeliver pi` steps.
    have hNonFaultyPi : NonFaulty (gammaInfTrace hkn hk N B iStuck oReset) pi := by
      -- At any `u ≥ tEnter`, `.drainL23` exits in finitely many steps to `.loopStep iStuck`.
      intro t
      have hExitDrain : ∀ u ≥ tEnter, ∃ u₁ ≥ u, (runSchedState hkn hk N B u₁).phase ≠ .drainL23 := by
        intro u hu
        suffices h : ∀ len v, tEnter ≤ v → (runSchedState hkn hk N B v).pendingP2P.length ≤ len →
            ∃ u₁ ≥ v, (runSchedState hkn hk N B u₁).phase ≠ .drainL23 from
          h (runSchedState hkn hk N B u).pendingP2P.length u hu (Nat.le_refl _)
        intro len
        induction len with
        | zero =>
          intro v _ hlen
          by_cases hpd : (runSchedState hkn hk N B v).phase = .drainL23
          · refine ⟨v + 1, Nat.le_succ _, fun hpd1 => ?_⟩
            have := ((runSchedState_resetSummary hkn hk N B v).drain_stay hpd hpd1).1; omega
          · exact ⟨v, Nat.le_refl _, hpd⟩
        | succ len ih =>
          intro v hv hlen
          by_cases hpd : (runSchedState hkn hk N B v).phase = .drainL23
          · by_cases hpd1 : (runSchedState hkn hk N B (v + 1)).phase = .drainL23
            · have := ((runSchedState_resetSummary hkn hk N B v).drain_stay hpd hpd1).1
              obtain ⟨u₁, hu₁, hne⟩ := ih (v + 1) (by omega) (by omega)
              exact ⟨u₁, by omega, hne⟩
            · exact ⟨v + 1, Nat.le_succ _, hpd1⟩
          · exact ⟨v, Nat.le_refl _, hpd⟩
      obtain ⟨v, hv, hvne⟩ := hExitDrain (max t tEnter) (Nat.le_max_right t tEnter)
      have hrv := hStuck v (by omega)
      have hvHasPi : ∃ s, alphaPlusTrace hkn hk N B v = some s ∧ s.proc = pi := by
        cases hphV : (runSchedState hkn hk N B v).phase with
        | drainL23 => exact absurd hphV hvne
        | selfRecv iv msg =>
          have hiv : iv = iStuck := Fin.ext (by simpa [phaseRank, hphV] using hrv)
          exact ⟨⟨pi, .receive pi msg⟩, by simp [alphaPlusTrace, schedStep, hphV, pi, hiv], rfl⟩
        | loopKSADecide iv ksa val =>
          have hiv : iv = iStuck := Fin.ext (by simpa [phaseRank, hphV] using hrv)
          have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphV
          exact ⟨⟨pi, .ksaDecide ksa _⟩, by dsimp [alphaPlusTrace]; rw [hkc.1, hiv], rfl⟩
        | loopStep iv =>
          have hiv : iv = iStuck := Fin.ext (by simpa [phaseRank, hphV] using hrv)
          simp only [hiv] at hphV
          dsimp only [alphaPlusTrace]; simp only [schedStep, hphV]
          by_cases hc : (((runSchedState hkn hk N B v).openInv (finInc hkn iStuck)).isNone &&
              (runSchedState hkn hk N B v).curSelfDel) = true
          · have hn : (runSchedState hkn hk N B v).localDel < (N : Int) := by
              apply Classical.byContradiction
              intro hnf'
              have hrk1 := hStuck (v + 1) (by omega)
              dsimp only [runSchedState] at hrk1
              simp only [schedStep, hphV, hc, hnf', ↓reduceIte] at hrk1
              by_cases hl : iStuck.val + 1 < k + 1
              · simp only [hl, ↓reduceDIte, phaseRank] at hrk1; omega
              · simp only [hl, ↓reduceDIte, phaseRank] at hrk1; omega
            exact ⟨⟨pi, .bcastInvoke ⟨(runSchedState hkn hk N B v).nextBId, 0⟩⟩,
              by simp only [hc, hn, ↓reduceIte, pi], rfl⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            cases hns : B.nextStep (finInc hkn iStuck)
                ((runSchedState hkn hk N B v).bState (finInc hkn iStuck)) with
            | idle => exact ⟨⟨pi, .localStep⟩, by simp [pi], rfl⟩
            | internal _ => exact ⟨⟨pi, .localStep⟩, by simp [pi], rfl⟩
            | send to pay _ =>
              by_cases hs : to = finInc hkn iStuck
              · exact ⟨⟨pi, .send to ⟨(runSchedState hkn hk N B v).nextP2PId, pay⟩⟩,
                  by simp [hs, pi], rfl⟩
              · exact ⟨⟨pi, .send to ⟨(runSchedState hkn hk N B v).nextP2PId, pay⟩⟩,
                  by simp [hs, pi], rfl⟩
            | ksaPropose ksa val _ =>
              exact ⟨⟨pi, .ksaPropose ksa val⟩, by simp [pi], rfl⟩
            | bcastDeliver sd m _ =>
              exact ⟨⟨pi, .bcastDeliver sd m⟩, by simp [pi], rfl⟩
            | bcastReturn m _ =>
              exact ⟨⟨pi, .bcastReturn m⟩, by simp [pi], rfl⟩
        | suffixStep _ => simp [phaseRank, hphV] at hrv; omega
        | suffixKSADecide _ _ _ _ => simp [phaseRank, hphV] at hrv; omega
      obtain ⟨s, hsA, hsp⟩ := hvHasPi
      refine ⟨v, by omega, s, ?_, hsp⟩
      simp only [gammaInfTrace, hsA, keepPrefixStep, hsp, beq_self_eq_true, pi]
      by_cases hlt : iStuck.val < k <;> simp [hlt]
      cases oReset <;> rfl
    have hCorrectPi : (extractBTrace (gammaInfTrace hkn hk N B iStuck oReset)).correct pi := hNonFaultyPi
    -- Wait: after any `.drainL23` resets end (`tStable ≥ tEnter`), `pi` performs infinitely many self-deliveries!
    -- Show `∃ T_nodrain ≥ tEnter, ∀ t ≥ T_nodrain, (runSchedState hkn hk N B t).phase ≠ .drainL23`:
    have hDrainFinite : ∃ T_nodrain ≥ tEnter,
        ∀ t ≥ T_nodrain, (runSchedState hkn hk N B t).phase ≠ .drainL23 := by
      by_cases hik1 : iStuck.val = k - 1
      · -- Notice any entry into `.drainL23` at `t ≥ tEnter` comes from `.loopKSADecide ⟨k - 1, _⟩ ksa val`
        -- where `0 < k - 1`, so `p₀ = ⟨0, _⟩` already decided `ksa` in `(runSchedState ... tEnter).ksaDec`!
        let ksas : List Nat := (runSchedState hkn hk N B tEnter).ksaDec.map (fun e => e.2.1)
        classical
        have hEach : ∀ ksa ∈ ksas, ∃ Tksa, ∀ t ≥ Tksa,
            ∀ val, (runSchedState hkn hk N B t).phase ≠ .loopKSADecide ⟨k - 1, by omega⟩ ksa val := by
          intro ksa _
          by_cases hex : ∃ t, ∃ val,
              (runSchedState hkn hk N B t).phase = .loopKSADecide ⟨k - 1, by omega⟩ ksa val
          · obtain ⟨t0, val0, hph0⟩ := hex
            refine ⟨t0 + 1, fun t ht val hph => ?_⟩
            have hkc0 := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hph0
            have hkc1 := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hph
            have heq := (alphaPlus_ksaOneShot hkn hk N B hsafe).2.1 t0 t
              (finInc hkn ⟨k - 1, by omega⟩) ksa _ _ hkc0.1 hkc1.1
            omega
          · exact ⟨0, fun t _ val hph => hex ⟨t, val, hph⟩⟩
        obtain ⟨T0, hT0⟩ := exists_max_bound ksas (fun ksa T =>
          ∀ t ≥ T, ∀ val, (runSchedState hkn hk N B t).phase ≠ .loopKSADecide ⟨k - 1, by omega⟩ ksa val)
          hEach
        -- Find bound `T_all := max T0 tEnter`, and let `u_nodrain ≥ T_all` exit any active `.drainL23`!
        let T_all := max T0 tEnter
        have hExitDrain : ∀ u ≥ tEnter, ∃ u₁ ≥ u, (runSchedState hkn hk N B u₁).phase ≠ .drainL23 := by
          intro u hu
          suffices h : ∀ len v, tEnter ≤ v → (runSchedState hkn hk N B v).pendingP2P.length ≤ len →
              ∃ u₁ ≥ v, (runSchedState hkn hk N B u₁).phase ≠ .drainL23 from
            h (runSchedState hkn hk N B u).pendingP2P.length u hu (Nat.le_refl _)
          intro len
          induction len with
          | zero =>
            intro v _ hlen
            by_cases hpd : (runSchedState hkn hk N B v).phase = .drainL23
            · refine ⟨v + 1, Nat.le_succ _, fun hpd1 => ?_⟩
              have := ((runSchedState_resetSummary hkn hk N B v).drain_stay hpd hpd1).1; omega
            · exact ⟨v, Nat.le_refl _, hpd⟩
          | succ len ih =>
            intro v hv hlen
            by_cases hpd : (runSchedState hkn hk N B v).phase = .drainL23
            · by_cases hpd1 : (runSchedState hkn hk N B (v + 1)).phase = .drainL23
              · have := ((runSchedState_resetSummary hkn hk N B v).drain_stay hpd hpd1).1
                obtain ⟨u₁, hu₁, hne⟩ := ih (v + 1) (by omega) (by omega)
                exact ⟨u₁, by omega, hne⟩
              · exact ⟨v + 1, Nat.le_succ _, hpd1⟩
            · exact ⟨v, Nat.le_refl _, hpd⟩
        obtain ⟨u_nd, hu_nd_ge, hu_nd_ne⟩ := hExitDrain T_all (Nat.le_max_right _ _)
        refine ⟨u_nd, by omega, fun t ht => ?_⟩
        induction t with
        | zero =>
          have h0 : u_nd = 0 := by omega
          subst h0; exact hu_nd_ne
        | succ v ihv =>
          by_cases heq : u_nd = v + 1
          · subst heq; exact hu_nd_ne
          · have hndV := ihv (by omega)
            intro hpd1
            -- Entering `.drainL23` from `phase ≠ .drainL23` ONLY happens in `.loopKSADecide ⟨k - 1, _⟩ ksa val`!
            cases hphV : (runSchedState hkn hk N B v).phase with
            | loopStep i =>
              dsimp only [runSchedState] at hpd1; simp only [schedStep, hphV] at hpd1
              split at hpd1
              · split at hpd1
                · cases hpd1
                · split at hpd1 <;> cases hpd1
              · cases hns : B.nextStep (finInc hkn i)
                    ((runSchedState hkn hk N B v).bState (finInc hkn i)) with
                | send to _ _ =>
                  rw [hns] at hpd1; dsimp only at hpd1
                  split at hpd1 <;> cases hpd1
                | _ => rw [hns] at hpd1; cases hpd1
            | selfRecv _ _ => simp [runSchedState, schedStep, hphV] at hpd1
            | drainL23 => exact absurd hphV hndV
            | suffixStep slot =>
              have := hRankLeK v; simp [phaseRank, hphV] at this; omega
            | suffixKSADecide _ _ _ _ => simp [runSchedState, schedStep, hphV] at hpd1
            | loopKSADecide iv ksa val =>
              have hrkV := hStuck v (by omega)
              have hiv : iv = ⟨k - 1, by omega⟩ :=
                Fin.ext (by simp [phaseRank, hphV] at hrkV; dsimp only; omega)
              subst hiv
              by_cases hgo : (decide ((⟨k - 1, by omega⟩ : Fin (k + 1)).val + 1 = k) &&
                  allDecidedBelow k hkn
                    ((finInc hkn ⟨k - 1, by omega⟩, ksa, loopKSAVal hkn hk (runSchedState hkn hk N B v)
                      ⟨k - 1, by omega⟩ ksa val) :: (runSchedState hkn hk N B v).ksaDec) ksa) = true
              · simp only [Bool.and_eq_true] at hgo
                have hall := hgo.2
                obtain ⟨w0, hw0⟩ := (allDecidedBelow_true_iff k hkn _ ksa).1 hall ⟨0, by omega⟩
                have hmem0 := decidedAt_isSome_mem hw0
                have h0ne : (⟨0, by omega⟩ : Fin n) ≠ finInc hkn ⟨k - 1, by omega⟩ := by
                  intro heq0
                  have hv0 := congrArg Fin.val heq0
                  dsimp [finInc] at hv0; omega
                have hmemPrev : (⟨0, by omega⟩, ksa, w0) ∈ (runSchedState hkn hk N B v).ksaDec := by
                  cases List.mem_cons.1 hmem0 with
                  | inl hc => injection hc with h1 _; exact absurd h1 h0ne
                  | inr hm => exact hm
                obtain ⟨t0, _, hdec0⟩ := mem_ksaDec_exists_decide hkn hk N B hmemPrev
                have hltE : t0 < tEnter := by
                  apply Classical.byContradiction
                  intro hge
                  have hge' : tEnter ≤ t0 := Nat.le_of_not_lt hge
                  have hrk0 := hStuck t0 hge'
                  obtain ⟨_, _, _, _, h0rk⟩ := ksaDecide_phase_eq_before_suffix hkn hk N B
                    (hRankLeK t0) hdec0
                  have h0val : (⟨0, by omega⟩ : Fin n).val = 0 := rfl
                  omega
                have hspec0 := (runSchedState_summary hkn hk N B hsafe t0).ksaDecide_spec
                  ⟨0, by omega⟩ ksa w0 hdec0
                have hmemE := (runSchedState_mono_all hkn hk N B hsafe (by omega : t0 + 1 ≤ tEnter)).2.2.2.2.2
                  _ hspec0.2
                have hksaIn : ksa ∈ ksas := List.mem_map_of_mem (f := fun e => e.2.1) hmemE
                obtain ⟨Tksa, hTksa, hnoKsa⟩ := hT0 ksa hksaIn
                exact hnoKsa v (by omega) val hphV
              · have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphV
                exact absurd (hf.2.2.2.1 hpd1) hgo
      · refine ⟨tEnter, Nat.le_refl _, fun t ht hpd => ?_⟩
        have := hStuck t ht; simp [phaseRank, hpd] at this; exact hik1 this.symm
    obtain ⟨T_nd, hT_nd_ge, hNoDrainTail⟩ := hDrainFinite
    -- Given `bcastInvoke m` at `t_inv < v` (`T_nd ≤ v`) with no intervening `bcastInvoke` in `(t_inv, v)`
    -- and not yet ready at `v`, reach `u' ≥ v` ready at `.loopStep iStuck` (with `t_del < u'` when `v = t_inv + 1`).
    have hAdvance : ∀ {t_inv v : Nat} {m : BMsg},
        T_nd ≤ v → t_inv < v →
        alphaPlusTrace hkn hk N B t_inv = some ⟨pi, .bcastInvoke m⟩ →
        (∀ w, t_inv < w → w < v → ∀ m',
          alphaPlusTrace hkn hk N B w ≠ some ⟨pi, .bcastInvoke m'⟩) →
        ¬ ((runSchedState hkn hk N B v).openInv pi = none ∧
            (runSchedState hkn hk N B v).curSelfDel = true) →
        ∃ t_del u', t_inv < t_del ∧ v ≤ u' ∧
          (v = t_inv + 1 → t_del < u') ∧
          (runSchedState hkn hk N B u').phase = .loopStep iStuck ∧
          (runSchedState hkn hk N B u').openInv pi = none ∧
          (runSchedState hkn hk N B u').curSelfDel = true ∧
          alphaPlusTrace hkn hk N B t_del = some ⟨pi, .bcastDeliver pi m⟩ := by
      intro t_inv v m hvNd htiv hinvStep hNoBetween hNotReadyV
      have hinvB : (extractBTrace (gammaInfTrace hkn hk N B iStuck oReset)).steps t_inv =
          some ⟨pi, .invoke m⟩ := by
        have hkP : keepPrefixStep hkn hk iStuck oReset t_inv ⟨pi, .bcastInvoke m⟩ = true := by
          simp only [keepPrefixStep, beq_self_eq_true, pi]
          by_cases hlt : iStuck.val < k <;> simp [hlt]
          cases oReset <;> rfl
        simp [extractBTrace, gammaInfTrace, hinvStep, hkP, CAMPStep.toBStep, CAMPAction.toBAction]
      obtain ⟨t_ret, hretGt, hretB⟩ :=
        Spec.bc_local_termination _ hSpecAdm t_inv pi m hCorrectPi hinvB
      obtain ⟨t_del, hdelGt, hdelB⟩ :=
        Spec.bc_global_cs_termination _ hSpecAdm t_inv pi pi m hCorrectPi hCorrectPi hinvB
      have hretA : alphaPlusTrace hkn hk N B t_ret = some ⟨pi, .bcastReturn m⟩ := by
        simp only [extractBTrace, Option.bind_eq_some_iff] at hretB
        obtain ⟨⟨q, a⟩, hq, hs⟩ := hretB
        cases a with
        | bcastReturn m' =>
          simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
          obtain ⟨hqEq, hmEq⟩ := hs; subst hqEq; subst hmEq
          simp only [gammaInfTrace] at hq
          cases hα : alphaPlusTrace hkn hk N B t_ret with
          | none => simp [hα] at hq
          | some s => simp only [hα] at hq; split at hq <;> cases hq; exact rfl
        | _ => simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      have hdelA : alphaPlusTrace hkn hk N B t_del = some ⟨pi, .bcastDeliver pi m⟩ := by
        simp only [extractBTrace, Option.bind_eq_some_iff] at hdelB
        obtain ⟨⟨q, a⟩, hq, hs⟩ := hdelB
        cases a with
        | bcastDeliver sd m' =>
          simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
          obtain ⟨hqEq, hsEq, hmEq⟩ := hs; subst hqEq; subst hsEq; subst hmEq
          simp only [gammaInfTrace] at hq
          cases hα : alphaPlusTrace hkn hk N B t_del with
          | none => simp [hα] at hq
          | some s => simp only [hα] at hq; split at hq <;> cases hq; exact rfl
        | _ => simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
      have hinvPhase : (runSchedState hkn hk N B t_inv).phase = .loopStep iStuck := by
        have hrkI := hRankLeK t_inv
        rcases step_proc_cases_before_suffix hkn hk N B hrkI hinvStep with ⟨hphD, _⟩ | ⟨i0, hi0, hp0⟩
        · cases hphI : (runSchedState hkn hk N B t_inv).phase with
          | drainL23 =>
            dsimp only [alphaPlusTrace] at hinvStep; simp only [schedStep, hphI] at hinvStep
            split at hinvStep
            · injection hinvStep with hs; cases congrArg CAMPStep.act hs
            · cases hinvStep
          | _ => rw [hphI] at hphD; cases hphD
        · have hi0Eq : i0 = iStuck := Fin.ext (congrArg Fin.val (finInc_inj hkn hp0)).symm
          cases hphI : (runSchedState hkn hk N B t_inv).phase with
          | loopStep iv =>
            have hiv : iv = iStuck := Fin.ext (by simp [phaseRank, hphI] at hi0; omega)
            rw [hiv]
          | selfRecv _ _ => simp [alphaPlusTrace, schedStep, hphI] at hinvStep
          | loopKSADecide _ _ _ =>
            have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphI
            dsimp only [alphaPlusTrace] at hinvStep; rw [hkc.1] at hinvStep
            injection hinvStep with hs; cases congrArg CAMPStep.act hs
          | drainL23 =>
            dsimp only [alphaPlusTrace] at hinvStep; simp only [schedStep, hphI] at hinvStep
            split at hinvStep
            · injection hinvStep with hs; cases congrArg CAMPStep.act hs
            · cases hinvStep
          | suffixStep _ => simp [phaseRank, hphI] at hrkI; omega
          | suffixKSADecide _ _ _ _ => simp [phaseRank, hphI] at hrkI; omega
      have hInvNoOpen : (runSchedState hkn hk N B (t_inv + 1)).openInv pi = some m ∧
          (runSchedState hkn hk N B (t_inv + 1)).curMsg = some m ∧
          (runSchedState hkn hk N B (t_inv + 1)).curSelfDel = false := by
        dsimp only [alphaPlusTrace] at hinvStep; simp only [schedStep, hinvPhase] at hinvStep
        by_cases hcI : (((runSchedState hkn hk N B t_inv).openInv pi).isNone &&
            (runSchedState hkn hk N B t_inv).curSelfDel) = true
        · by_cases hnI : (runSchedState hkn hk N B t_inv).localDel < (N : Int)
          · have hmEq : ⟨(runSchedState hkn hk N B t_inv).nextBId, 0⟩ = m := by
              simp only [pi, hcI, hnI, ↓reduceIte, Option.some.injEq, CAMPStep.mk.injEq,
                CAMPAction.bcastInvoke.injEq] at hinvStep
              exact hinvStep.2
            simp [runSchedState, schedStep, hinvPhase, pi, hcI, hnI, hmEq]
          · simp [pi, hcI, hnI] at hinvStep
        · simp only [pi, hcI, Bool.false_eq_true, ↓reduceIte] at hinvStep
          cases hns : B.nextStep (finInc hkn iStuck)
              ((runSchedState hkn hk N B t_inv).bState (finInc hkn iStuck)) with
          | send to _ _ =>
            rw [hns] at hinvStep; dsimp only at hinvStep
            split at hinvStep <;> (injection hinvStep with hs; cases congrArg CAMPStep.act hs)
          | _ => rw [hns] at hinvStep; injection hinvStep with hs; cases congrArg CAMPStep.act hs
      have hOpenStay : ∀ M,
          (∀ w, t_inv < w → w < M → ∀ m',
            alphaPlusTrace hkn hk N B w ≠ some ⟨pi, .bcastInvoke m'⟩) →
          t_ret < M → (runSchedState hkn hk N B M).openInv pi = none := by
        intro M hNo hlt
        have hRet0 := (runSchedState_summary hkn hk N B hsafe t_ret).bcastReturn_spec pi m hretA
        suffices hs : ∀ w, t_ret + 1 ≤ w → w ≤ M → (runSchedState hkn hk N B w).openInv pi = none from
          hs M (by omega) (Nat.le_refl _)
        intro w hw1 hw2
        induction w with
        | zero => omega
        | succ z ihz =>
          by_cases heq : t_ret + 1 = z + 1
          · have hzEq : z = t_ret := by omega
            subst hzEq; exact hRet0.2
          · have hz := ihz (by omega) (by omega)
            rcases (runSchedState_summary hkn hk N B hsafe z).openInv_change pi with
              hs' | ⟨m', _, _, hem⟩ | ⟨m', hs', _, _⟩
            · exact hs'.trans hz
            · exact absurd hem (hNo z (by omega) (by omega) m')
            · rw [hs'] at hz; cases hz
      have hCurTrack : ∀ M,
          (∀ w, t_inv < w → w < M → ∀ m',
            alphaPlusTrace hkn hk N B w ≠ some ⟨pi, .bcastInvoke m'⟩) →
          ∀ w, t_inv + 1 ≤ w → w ≤ M →
            ((runSchedState hkn hk N B w).curMsg = some m ∧
              (runSchedState hkn hk N B w).curSelfDel = false) ∨
            (runSchedState hkn hk N B w).curSelfDel = true := by
        intro M hNo w hw1 hw2
        induction w with
        | zero => omega
        | succ z ihz =>
          by_cases heq : t_inv + 1 = z + 1
          · have hzEq : z = t_inv := by omega
            subst hzEq; exact Or.inl ⟨hInvNoOpen.2.1, hInvNoOpen.2.2⟩
          · rcases ihz (by omega) (by omega) with ⟨hmsg, hcf⟩ | ht
            · cases hphZ : (runSchedState hkn hk N B z).phase with
              | loopStep iz =>
                have hncZ : ¬ (((runSchedState hkn hk N B z).openInv (finInc hkn iz)).isNone &&
                    (runSchedState hkn hk N B z).curSelfDel) = true := by simp [hcf]
                dsimp only [runSchedState]
                simp only [schedStep, hphZ, hncZ, Bool.false_eq_true, ↓reduceIte]
                cases B.nextStep (finInc hkn iz)
                    ((runSchedState hkn hk N B z).bState (finInc hkn iz)) with
                | bcastDeliver sd m' _ =>
                  by_cases hc' : (sd == finInc hkn iz &&
                      (runSchedState hkn hk N B z).curMsg == some m') = true
                  · right; simp [hc']
                  · left; simp only [hc', Bool.false_eq_true, ↓reduceIte]; exact ⟨hmsg, hcf⟩
                | send to _ _ => by_cases hs' : (to == finInc hkn iz) = true <;> simp [hs', hmsg, hcf]
                | _ => simp [hmsg, hcf]
              | selfRecv _ _ => exact Or.inl (by simp [runSchedState, schedStep, hphZ, hmsg, hcf])
              | loopKSADecide _ _ _ =>
                have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphZ
                refine Or.inl ⟨?_, ?_⟩
                · dsimp only [runSchedState]; rw [hf.2.2.2.2]; exact hmsg
                · dsimp only [runSchedState]; rw [hf.2.1]; exact hcf
              | drainL23 =>
                exact Or.inl (by
                  dsimp [runSchedState]; simp [schedStep, hphZ]; split <;> exact ⟨hmsg, hcf⟩)
              | suffixStep _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
              | suffixKSADecide _ _ _ _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
            · right
              cases hphZ : (runSchedState hkn hk N B z).phase with
              | loopStep iz =>
                dsimp only [runSchedState]; simp only [schedStep, hphZ]
                by_cases hcZ : (((runSchedState hkn hk N B z).openInv (finInc hkn iz)).isNone &&
                    (runSchedState hkn hk N B z).curSelfDel) = true
                · by_cases hnZ : (runSchedState hkn hk N B z).localDel < (N : Int)
                  · exfalso
                    have hizPi : finInc hkn iz = pi := by
                      have := (runSchedState_phaseRank_mono hkn hk N B (by omega : t_inv ≤ z)).1
                      have h1 := hAllLe z; simp [phaseRank, hphZ, hinvPhase] at this h1
                      exact congrArg (finInc hkn) (Fin.ext (by omega))
                    have hStp : alphaPlusTrace hkn hk N B z =
                        some ⟨finInc hkn iz, .bcastInvoke ⟨(runSchedState hkn hk N B z).nextBId, 0⟩⟩ := by
                      simp [alphaPlusTrace, schedStep, hphZ, hcZ, hnZ]
                    rw [hizPi] at hStp
                    exact hNo z (by omega) (by omega) _ hStp
                  · simp [hcZ, hnZ]
                · simp only [hcZ, Bool.false_eq_true, ↓reduceIte]
                  cases B.nextStep (finInc hkn iz)
                      ((runSchedState hkn hk N B z).bState (finInc hkn iz)) with
                  | send to _ _ =>
                    by_cases hs' : (to == finInc hkn iz) = true <;> simp [hs', ht]
                  | _ => simp [ht]
              | selfRecv _ _ => simp [runSchedState, schedStep, hphZ, ht]
              | loopKSADecide _ _ _ =>
                have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphZ
                dsimp only [runSchedState]; rw [hf.2.1]; exact ht
              | drainL23 =>
                dsimp [runSchedState]; simp [schedStep, hphZ]; split <;> exact ht
              | suffixStep _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
              | suffixKSADecide _ _ _ _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
      have hCurStay : ∀ M,
          (∀ w, t_inv < w → w < M → ∀ m',
            alphaPlusTrace hkn hk N B w ≠ some ⟨pi, .bcastInvoke m'⟩) →
          t_del < M → (runSchedState hkn hk N B M).curSelfDel = true := by
        intro M hNo hlt
        have hDelAt := hCurTrack M hNo t_del (by omega) (by omega)
        have hDel1 : (runSchedState hkn hk N B (t_del + 1)).curSelfDel = true := by
          cases hphD : (runSchedState hkn hk N B t_del).phase with
          | loopStep idel =>
            dsimp only [alphaPlusTrace] at hdelA; simp only [schedStep, hphD] at hdelA
            by_cases hcd : (((runSchedState hkn hk N B t_del).openInv (finInc hkn idel)).isNone &&
                (runSchedState hkn hk N B t_del).curSelfDel) = true
            · by_cases hnd' : (runSchedState hkn hk N B t_del).localDel < (N : Int) <;>
                simp [hcd, hnd'] at hdelA
            · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hdelA
              cases hns : B.nextStep (finInc hkn idel)
                  ((runSchedState hkn hk N B t_del).bState (finInc hkn idel)) with
              | bcastDeliver sd m' _ =>
                rw [hns] at hdelA
                simp only [Option.some.injEq, CAMPStep.mk.injEq,
                  CAMPAction.bcastDeliver.injEq] at hdelA
                obtain ⟨hpEq, rfl, rfl⟩ := hdelA
                rcases hDelAt with ⟨hmsg, _⟩ | ht
                · dsimp only [runSchedState]
                  simp only [schedStep, hphD, hcd, Bool.false_eq_true, ↓reduceIte, hns]
                  simp [hpEq, hmsg]
                · dsimp only [runSchedState]
                  simp only [schedStep, hphD, hcd, Bool.false_eq_true, ↓reduceIte, hns]
                  simp [ht]
              | send to _ _ =>
                rw [hns] at hdelA; dsimp only at hdelA
                split at hdelA <;> (injection hdelA with hs; cases congrArg CAMPStep.act hs)
              | _ => rw [hns] at hdelA; injection hdelA with hs; cases congrArg CAMPStep.act hs
          | selfRecv _ _ => simp [alphaPlusTrace, schedStep, hphD] at hdelA
          | loopKSADecide _ _ _ =>
            have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphD
            dsimp only [alphaPlusTrace] at hdelA; rw [hkc.1] at hdelA
            injection hdelA with hs; cases congrArg CAMPStep.act hs
          | drainL23 =>
            dsimp only [alphaPlusTrace] at hdelA; simp only [schedStep, hphD] at hdelA
            split at hdelA
            · injection hdelA with hs; cases congrArg CAMPStep.act hs
            · cases hdelA
          | suffixStep _ => have := hRankLeK t_del; simp [phaseRank, hphD] at this; omega
          | suffixKSADecide _ _ _ _ => have := hRankLeK t_del; simp [phaseRank, hphD] at this; omega
        suffices hs : ∀ w, t_del + 1 ≤ w → w ≤ M → (runSchedState hkn hk N B w).curSelfDel = true from
          hs M (by omega) (Nat.le_refl _)
        intro w hw1 hw2
        induction w with
        | zero => omega
        | succ z ihz =>
          by_cases heq : t_del + 1 = z + 1
          · have hzEq : z = t_del := by omega
            subst hzEq; exact hDel1
          · have hz := ihz (by omega) (by omega)
            cases hphZ : (runSchedState hkn hk N B z).phase with
            | loopStep iz =>
              dsimp only [runSchedState]; simp only [schedStep, hphZ]
              by_cases hcZ : (((runSchedState hkn hk N B z).openInv (finInc hkn iz)).isNone &&
                  (runSchedState hkn hk N B z).curSelfDel) = true
              · by_cases hnZ : (runSchedState hkn hk N B z).localDel < (N : Int)
                · exfalso
                  have hizPi : finInc hkn iz = pi := by
                    have := (runSchedState_phaseRank_mono hkn hk N B (by omega : t_inv ≤ z)).1
                    have h1 := hAllLe z; simp [phaseRank, hphZ, hinvPhase] at this h1
                    exact congrArg (finInc hkn) (Fin.ext (by omega))
                  have hStp : alphaPlusTrace hkn hk N B z =
                      some ⟨finInc hkn iz, .bcastInvoke ⟨(runSchedState hkn hk N B z).nextBId, 0⟩⟩ := by
                    simp [alphaPlusTrace, schedStep, hphZ, hcZ, hnZ]
                  rw [hizPi] at hStp
                  exact hNo z (by omega) (by omega) _ hStp
                · simp [hcZ, hnZ]
              · simp only [hcZ, Bool.false_eq_true, ↓reduceIte]
                cases B.nextStep (finInc hkn iz)
                    ((runSchedState hkn hk N B z).bState (finInc hkn iz)) with
                | send to _ _ =>
                  by_cases hs' : (to == finInc hkn iz) = true <;> simp [hs', hz]
                | _ => simp [hz]
            | selfRecv _ _ => simp [runSchedState, schedStep, hphZ, hz]
            | loopKSADecide _ _ _ =>
              have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphZ
              dsimp only [runSchedState]; rw [hf.2.1]; exact hz
            | drainL23 => dsimp [runSchedState]; simp [schedStep, hphZ]; split <;> exact hz
            | suffixStep _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
            | suffixKSADecide _ _ _ _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
      have hvLeMax : v ≤ max t_ret t_del := by
        apply Classical.byContradiction
        intro hgt
        exact hNotReadyV ⟨hOpenStay v hNoBetween (by omega), hCurStay v hNoBetween (by omega)⟩
      by_cases hNew : ∃ u', v ≤ u' ∧ u' ≤ max t_ret t_del + 1 ∧
          (runSchedState hkn hk N B u').phase = .loopStep iStuck ∧
          (runSchedState hkn hk N B u').openInv pi = none ∧
          (runSchedState hkn hk N B u').curSelfDel = true
      · obtain ⟨u', hu'1, _, hphU', hoU', hcU'⟩ := hNew
        refine ⟨t_del, u', hdelGt, hu'1, fun hvEq => ?_, hphU', hoU', hcU', hdelA⟩
        subst hvEq
        have hSelfBefore : ∃ td, t_inv < td ∧ td < u' ∧
            alphaPlusTrace hkn hk N B td = some ⟨pi, .bcastDeliver pi m⟩ := by
          suffices h : ∀ w, t_inv + 1 ≤ w → w ≤ u' →
              ((runSchedState hkn hk N B w).curMsg = some m ∧
                (runSchedState hkn hk N B w).curSelfDel = false) ∨
              (∃ td, t_inv < td ∧ td < w ∧
                alphaPlusTrace hkn hk N B td = some ⟨pi, .bcastDeliver pi m⟩) by
            rcases h u' (by omega) (Nat.le_refl _) with ⟨_, hf⟩ | htd
            · rw [hf] at hcU'; cases hcU'
            · exact htd
          intro w hw1 hw2
          induction w with
          | zero => omega
          | succ z ihz =>
            by_cases heq : t_inv + 1 = z + 1
            · have hzEq : z = t_inv := by omega
              subst hzEq; exact Or.inl ⟨hInvNoOpen.2.1, hInvNoOpen.2.2⟩
            · rcases ihz (by omega) (by omega) with ⟨hmsg, hcf⟩ | ⟨td, h1, h2, htd⟩
              · cases hphZ : (runSchedState hkn hk N B z).phase with
                | loopStep iz =>
                  have hiv : iz = iStuck := Fin.ext (by
                    have := hStuck z (by omega); simp [phaseRank, hphZ] at this; exact this)
                  have hncZ : ¬ (((runSchedState hkn hk N B z).openInv (finInc hkn iz)).isNone &&
                      (runSchedState hkn hk N B z).curSelfDel) = true := by simp [hcf]
                  cases hns : B.nextStep (finInc hkn iz)
                      ((runSchedState hkn hk N B z).bState (finInc hkn iz)) with
                  | bcastDeliver sd m' _ =>
                    by_cases hcond : (sd == finInc hkn iz &&
                        (runSchedState hkn hk N B z).curMsg == some m') = true
                    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      obtain ⟨hsd, hm'⟩ := hcond
                      rw [hmsg, Option.some.injEq] at hm'; subst hm'
                      have hzStp : alphaPlusTrace hkn hk N B z =
                          some ⟨finInc hkn iz, .bcastDeliver sd m⟩ := by
                        dsimp only [alphaPlusTrace]
                        simp only [schedStep, hphZ, hncZ, Bool.false_eq_true, ↓reduceIte, hns]
                      refine Or.inr ⟨z, by omega, Nat.lt_succ_self _, ?_⟩
                      rw [hzStp, hsd, hiv]
                    · left; dsimp only [runSchedState]
                      simp only [schedStep, hphZ, hncZ, Bool.false_eq_true, ↓reduceIte, hns]
                      simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ⟨hmsg, hcf⟩
                  | send to _ _ =>
                    left; dsimp only [runSchedState]
                    simp only [schedStep, hphZ, hncZ, Bool.false_eq_true, ↓reduceIte, hns]
                    by_cases hs' : (to == finInc hkn iz) = true
                    · simp only [hs', ↓reduceIte]; exact ⟨hmsg, hcf⟩
                    · simp only [hs', Bool.false_eq_true, ↓reduceIte]; exact ⟨hmsg, hcf⟩
                  | _ =>
                    left; dsimp only [runSchedState]
                    simp only [schedStep, hphZ, hncZ, Bool.false_eq_true, ↓reduceIte, hns]
                    exact ⟨hmsg, hcf⟩
                | selfRecv _ _ => left; simp [runSchedState, schedStep, hphZ, hmsg, hcf]
                | loopKSADecide _ _ _ =>
                  have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphZ
                  refine Or.inl ⟨?_, ?_⟩
                  · dsimp only [runSchedState]; rw [hf.2.2.2.2]; exact hmsg
                  · dsimp only [runSchedState]; rw [hf.2.1]; exact hcf
                | drainL23 => exact absurd hphZ (hNoDrainTail z (by omega))
                | suffixStep _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
                | suffixKSADecide _ _ _ _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
              · exact Or.inr ⟨td, h1, Nat.lt_trans h2 (Nat.lt_succ_self _), htd⟩
        obtain ⟨td, _, htdLt, htdA⟩ := hSelfBefore
        have htdB : (extractBTrace (gammaInfTrace hkn hk N B iStuck oReset)).steps td =
            some ⟨pi, .deliver pi m⟩ := by
          have hkP : keepPrefixStep hkn hk iStuck oReset td ⟨pi, .bcastDeliver pi m⟩ = true := by
            simp only [keepPrefixStep, beq_self_eq_true, pi]
            by_cases hlt : iStuck.val < k <;> simp [hlt]
            cases oReset <;> rfl
          simp [extractBTrace, gammaInfTrace, htdA, hkP, CAMPStep.toBStep, CAMPAction.toBAction]
        have heq := (Spec.bc_no_duplication _ hSpecAdm) td t_del pi pi pi m htdB hdelB
        omega
      · exfalso
        have hNoNewB : ∀ w, t_inv < w → w ≤ max t_ret t_del + 1 →
            ∀ m', alphaPlusTrace hkn hk N B w ≠ some ⟨pi, .bcastInvoke m'⟩ := by
          intro w hw1 hw2 m' hbi
          by_cases hwv : w < v
          · exact hNoBetween w hw1 hwv m' hbi
          · apply hNew
            cases hphW : (runSchedState hkn hk N B w).phase with
            | loopStep iw =>
              have hiv : iw = iStuck := Fin.ext (by
                have := hStuck w (by omega); simp [phaseRank, hphW] at this; exact this)
              dsimp only [alphaPlusTrace] at hbi; simp only [schedStep, hphW] at hbi
              by_cases hc : (((runSchedState hkn hk N B w).openInv (finInc hkn iw)).isNone &&
                  (runSchedState hkn hk N B w).curSelfDel) = true
              · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
                exact ⟨w, by omega, hw2, by rw [hphW, hiv], by dsimp [pi]; rw [← hiv]; exact hc.1, hc.2⟩
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbi
                cases hns : B.nextStep (finInc hkn iw)
                    ((runSchedState hkn hk N B w).bState (finInc hkn iw)) with
                | send to _ _ =>
                  rw [hns] at hbi; dsimp only at hbi
                  split at hbi <;> (injection hbi with hs; cases congrArg CAMPStep.act hs)
                | _ => rw [hns] at hbi; injection hbi with hs; cases congrArg CAMPStep.act hs
            | selfRecv _ _ => simp [alphaPlusTrace, schedStep, hphW] at hbi
            | loopKSADecide _ _ _ =>
              have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphW
              dsimp only [alphaPlusTrace] at hbi; rw [hkc.1] at hbi
              injection hbi with hs; cases congrArg CAMPStep.act hs
            | drainL23 => exact absurd hphW (hNoDrainTail w (by omega))
            | suffixStep _ => have := hRankLeK w; simp [phaseRank, hphW] at this; omega
            | suffixKSADecide _ _ _ _ => have := hRankLeK w; simp [phaseRank, hphW] at this; omega
        have hNoNewLt : ∀ w, t_inv < w → w < max t_ret t_del + 1 →
            ∀ m', alphaPlusTrace hkn hk N B w ≠ some ⟨pi, .bcastInvoke m'⟩ :=
          fun w hw1 hw2 => hNoNewB w hw1 (by omega)
        have hOpenEnd := hOpenStay (max t_ret t_del + 1) hNoNewLt (by omega)
        have hCsEnd := hCurStay (max t_ret t_del + 1) hNoNewLt (by omega)
        have hphEnd : (runSchedState hkn hk N B (max t_ret t_del + 1)).phase = .loopStep iStuck := by
          by_cases hrt : t_ret ≤ t_del
          · rw [Nat.max_eq_right hrt]
            have hrkD := hStuck t_del (by omega)
            cases hphM : (runSchedState hkn hk N B t_del).phase with
            | loopStep iv =>
              have hiv : iv = iStuck := Fin.ext (by simp [phaseRank, hphM] at hrkD; exact hrkD)
              dsimp only [alphaPlusTrace] at hdelA; simp only [schedStep, hphM] at hdelA
              by_cases hcM : (((runSchedState hkn hk N B t_del).openInv (finInc hkn iv)).isNone &&
                  (runSchedState hkn hk N B t_del).curSelfDel) = true
              · by_cases hn' : (runSchedState hkn hk N B t_del).localDel < (N : Int) <;>
                  simp [hcM, hn'] at hdelA
              · simp only [hcM, Bool.false_eq_true, ↓reduceIte] at hdelA
                cases hns : B.nextStep (finInc hkn iv)
                    ((runSchedState hkn hk N B t_del).bState (finInc hkn iv)) with
                | bcastDeliver _ _ _ =>
                  dsimp only [runSchedState]
                  simp only [schedStep, hphM, hcM, Bool.false_eq_true, ↓reduceIte, hns]
                  rw [hiv]
                | send to _ _ =>
                  rw [hns] at hdelA; dsimp only at hdelA
                  split at hdelA <;> (injection hdelA with hs; cases congrArg CAMPStep.act hs)
                | _ => rw [hns] at hdelA; injection hdelA with hs; cases congrArg CAMPStep.act hs
            | selfRecv _ _ => simp [alphaPlusTrace, schedStep, hphM] at hdelA
            | loopKSADecide _ _ _ =>
              have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphM
              dsimp only [alphaPlusTrace] at hdelA; rw [hkc.1] at hdelA
              injection hdelA with hs; cases congrArg CAMPStep.act hs
            | drainL23 => exact absurd hphM (hNoDrainTail t_del (by omega))
            | suffixStep _ => have := hRankLeK t_del; simp [phaseRank, hphM] at this; omega
            | suffixKSADecide _ _ _ _ => have := hRankLeK t_del; simp [phaseRank, hphM] at this; omega
          · rw [Nat.max_eq_left (by omega)]
            have hrkR := hStuck t_ret (by omega)
            cases hphM : (runSchedState hkn hk N B t_ret).phase with
            | loopStep iv =>
              have hiv : iv = iStuck := Fin.ext (by simp [phaseRank, hphM] at hrkR; exact hrkR)
              dsimp only [alphaPlusTrace] at hretA; simp only [schedStep, hphM] at hretA
              by_cases hcM : (((runSchedState hkn hk N B t_ret).openInv (finInc hkn iv)).isNone &&
                  (runSchedState hkn hk N B t_ret).curSelfDel) = true
              · by_cases hn' : (runSchedState hkn hk N B t_ret).localDel < (N : Int) <;>
                  simp [hcM, hn'] at hretA
              · simp only [hcM, Bool.false_eq_true, ↓reduceIte] at hretA
                cases hns : B.nextStep (finInc hkn iv)
                    ((runSchedState hkn hk N B t_ret).bState (finInc hkn iv)) with
                | bcastReturn _ _ =>
                  dsimp only [runSchedState]
                  simp only [schedStep, hphM, hcM, Bool.false_eq_true, ↓reduceIte, hns]
                  rw [hiv]
                | send to _ _ =>
                  rw [hns] at hretA; dsimp only at hretA
                  split at hretA <;> (injection hretA with hs; cases congrArg CAMPStep.act hs)
                | _ => rw [hns] at hretA; injection hretA with hs; cases congrArg CAMPStep.act hs
            | selfRecv _ _ => simp [alphaPlusTrace, schedStep, hphM] at hretA
            | loopKSADecide _ _ _ =>
              have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphM
              dsimp only [alphaPlusTrace] at hretA; rw [hkc.1] at hretA
              injection hretA with hs; cases congrArg CAMPStep.act hs
            | drainL23 => exact absurd hphM (hNoDrainTail t_ret (by omega))
            | suffixStep _ => have := hRankLeK t_ret; simp [phaseRank, hphM] at this; omega
            | suffixKSADecide _ _ _ _ => have := hRankLeK t_ret; simp [phaseRank, hphM] at this; omega
        exact hNew ⟨max t_ret t_del + 1, by omega, Nat.le_refl _, hphEnd, hOpenEnd, hCsEnd⟩
    -- Monotonicity of `localDel` for `v ≥ T_nd`.
    have hLocalMono : ∀ {v₁ v₂}, T_nd ≤ v₁ → v₁ ≤ v₂ →
        (runSchedState hkn hk N B v₁).localDel ≤ (runSchedState hkn hk N B v₂).localDel := by
      intro v₁ v₂ hv₁ hle
      induction v₂ with
      | zero => have h0 : v₁ = 0 := (by omega); subst h0; exact Int.le_refl _
      | succ z ihz =>
        by_cases heq : v₁ = z + 1
        · subst heq; exact Int.le_refl _
        · have hz := ihz (by omega)
          have hndZ := hNoDrainTail z (by omega)
          have hlv : (runSchedState hkn hk N B z).localDel ≤
              (runSchedState hkn hk N B (z + 1)).localDel := by
            cases hphZ : (runSchedState hkn hk N B z).phase with
            | drainL23 => exact absurd hphZ hndZ
            | selfRecv _ _ => simp [runSchedState, schedStep, hphZ]
            | suffixStep _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
            | suffixKSADecide _ _ _ _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
            | loopKSADecide _ _ _ =>
              have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphZ
              rcases hf.2.2.1 with ⟨hpD, _⟩ | ⟨_, hld⟩
              · exact absurd hpD (hNoDrainTail (z + 1) (by omega))
              · change _ ≤ (schedStep hkn hk N B (runSchedState hkn hk N B z)).1.localDel
                rw [hld]; exact Int.le_refl _
            | loopStep iz =>
              dsimp only [runSchedState]; simp only [schedStep, hphZ]
              by_cases hcZ : (((runSchedState hkn hk N B z).openInv (finInc hkn iz)).isNone &&
                  (runSchedState hkn hk N B z).curSelfDel) = true
              · simp only [hcZ, ↓reduceIte]
                by_cases hn' : (runSchedState hkn hk N B z).localDel < (N : Int)
                · simp [hn']
                · exfalso
                  have hiv : iz = iStuck := Fin.ext (by
                    have := hStuck z (by omega); simp [phaseRank, hphZ] at this; exact this)
                  have hrk1 := hStuck (z + 1) (by omega)
                  dsimp only [runSchedState] at hrk1
                  simp only [schedStep, hphZ, hcZ, hn', ↓reduceIte] at hrk1
                  by_cases hl : iz.val + 1 < k + 1
                  · simp only [hl, ↓reduceDIte, phaseRank] at hrk1; omega
                  · simp only [hl, ↓reduceDIte, phaseRank] at hrk1; omega
              · simp only [hcZ, Bool.false_eq_true, ↓reduceIte]
                cases B.nextStep (finInc hkn iz)
                    ((runSchedState hkn hk N B z).bState (finInc hkn iz)) with
                | send to _ _ => by_cases hs : (to == finInc hkn iz) = true <;> simp [hs]
                | bcastDeliver sd _ _ =>
                  by_cases hsd : (sd == finInc hkn iz) = true
                  · simp [hsd]; omega
                  · simp [hsd]
                | _ => simp
          exact Int.le_trans hz hlv
    have hCycle : ∀ u ≥ T_nd, (runSchedState hkn hk N B u).phase = .loopStep iStuck →
        (runSchedState hkn hk N B u).openInv pi = none →
        (runSchedState hkn hk N B u).curSelfDel = true →
        ∃ u' > u, (runSchedState hkn hk N B u').phase = .loopStep iStuck ∧
          (runSchedState hkn hk N B u').openInv pi = none ∧
          (runSchedState hkn hk N B u').curSelfDel = true ∧
          (runSchedState hkn hk N B u').localDel ≥ (runSchedState hkn hk N B u).localDel + 1 := by
      intro u hu hphU hoU hcU
      have hn : (runSchedState hkn hk N B u).localDel < (N : Int) := by
        apply Classical.byContradiction
        intro hnf'
        have hrk1 := hStuck (u + 1) (by omega)
        dsimp only [runSchedState] at hrk1
        simp only [schedStep, hphU, pi, hoU, Option.isNone_none, hcU, Bool.and_self, ↓reduceIte,
          hnf'] at hrk1
        by_cases hl : iStuck.val + 1 < k + 1 <;> simp [hl, phaseRank] at hrk1 <;> omega
      let m : BMsg := ⟨(runSchedState hkn hk N B u).nextBId, 0⟩
      have hinvStep : alphaPlusTrace hkn hk N B u = some ⟨pi, .bcastInvoke m⟩ := by
        simp [alphaPlusTrace, schedStep, hphU, pi, hoU, hcU, hn, m]
      have hnotReady1 : ¬ ((runSchedState hkn hk N B (u + 1)).openInv pi = none ∧
          (runSchedState hkn hk N B (u + 1)).curSelfDel = true) := by
        intro h
        have hfalse : (runSchedState hkn hk N B (u + 1)).curSelfDel = false := by
          simp [runSchedState, schedStep, hphU, pi, hoU, hcU, hn]
        rw [hfalse] at h; cases h.2
      obtain ⟨t_del, u', _, hu'ge, htdLt, hphU', hoU', hcU', hdelA⟩ :=
        hAdvance (by omega : T_nd ≤ u + 1) (Nat.lt_succ_self u) hinvStep
          (fun _ h1 h2 => absurd h1 (by omega)) hnotReady1
      have htdLt' : t_del < u' := htdLt rfl
      have hdelB : (extractBTrace (gammaInfTrace hkn hk N B iStuck oReset)).steps t_del =
          some ⟨pi, .deliver pi m⟩ := by
        have hkP : keepPrefixStep hkn hk iStuck oReset t_del ⟨pi, .bcastDeliver pi m⟩ = true := by
          simp only [keepPrefixStep, beq_self_eq_true, pi]
          by_cases hlt : iStuck.val < k <;> simp [hlt]
          cases oReset <;> rfl
        simp [extractBTrace, gammaInfTrace, hdelA, hkP, CAMPStep.toBStep, CAMPAction.toBAction]
      have hdelInc : (runSchedState hkn hk N B (t_del + 1)).localDel =
          (runSchedState hkn hk N B t_del).localDel + 1 := by
        have hdelPhase : (runSchedState hkn hk N B t_del).phase = .loopStep iStuck := by
          have hrkD := hStuck t_del (by omega)
          cases hphD : (runSchedState hkn hk N B t_del).phase with
          | loopStep idel =>
            have hid : idel = iStuck := Fin.ext (by simp [phaseRank, hphD] at hrkD; exact hrkD)
            rw [hid]
          | selfRecv _ _ => simp [alphaPlusTrace, schedStep, hphD] at hdelA
          | loopKSADecide _ _ _ =>
            have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphD
            dsimp only [alphaPlusTrace] at hdelA; rw [hkc.1] at hdelA
            injection hdelA with hs; cases congrArg CAMPStep.act hs
          | drainL23 => exact absurd hphD (hNoDrainTail t_del (by omega))
          | suffixStep _ => have := hRankLeK t_del; simp [phaseRank, hphD] at this; omega
          | suffixKSADecide _ _ _ _ => have := hRankLeK t_del; simp [phaseRank, hphD] at this; omega
        dsimp only [alphaPlusTrace] at hdelA; simp only [schedStep, hdelPhase] at hdelA
        by_cases hcd : (((runSchedState hkn hk N B t_del).openInv (finInc hkn iStuck)).isNone &&
            (runSchedState hkn hk N B t_del).curSelfDel) = true
        · by_cases hnd' : (runSchedState hkn hk N B t_del).localDel < (N : Int) <;>
            simp [hcd, hnd'] at hdelA
        · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hdelA
          cases hns : B.nextStep (finInc hkn iStuck)
              ((runSchedState hkn hk N B t_del).bState (finInc hkn iStuck)) with
          | bcastDeliver sd m' nxt =>
            rw [hns] at hdelA
            simp only [Option.some.injEq, CAMPStep.mk.injEq,
              CAMPAction.bcastDeliver.injEq] at hdelA
            obtain ⟨_, rfl, rfl⟩ := hdelA
            have hcm : (runSchedState hkn hk N B t_del).curMsg = some m ∧
                (runSchedState hkn hk N B t_del).curSelfDel = false := by
              suffices hs : ∀ w, u + 1 ≤ w → w ≤ t_del →
                  (runSchedState hkn hk N B w).curMsg = some m ∧
                  (runSchedState hkn hk N B w).curSelfDel = false from
                hs t_del (by omega) (Nat.le_refl _)
              intro w hw1 hw2
              induction w with
              | zero => omega
              | succ z ihz =>
                by_cases heq : u + 1 = z + 1
                · have hzEq : z = u := by omega
                  subst hzEq; simp [runSchedState, schedStep, hphU, pi, hoU, hcU, hn, m]
                · obtain ⟨hmsg, hcf⟩ := ihz (by omega) (by omega)
                  have hndZ := hNoDrainTail z (by omega)
                  cases hphZ : (runSchedState hkn hk N B z).phase with
                  | drainL23 => exact absurd hphZ hndZ
                  | selfRecv _ _ => simp [runSchedState, schedStep, hphZ, hmsg, hcf]
                  | suffixStep _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
                  | suffixKSADecide _ _ _ _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
                  | loopKSADecide _ _ _ =>
                    have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphZ
                    refine ⟨?_, ?_⟩
                    · dsimp only [runSchedState]; rw [hf.2.2.2.2]; exact hmsg
                    · dsimp only [runSchedState]; rw [hf.2.1]; exact hcf
                  | loopStep iz =>
                    have hiv : iz = iStuck := Fin.ext (by
                      have := hStuck z (by omega); simp [phaseRank, hphZ] at this; exact this)
                    have hncZ : ¬ (((runSchedState hkn hk N B z).openInv (finInc hkn iz)).isNone &&
                        (runSchedState hkn hk N B z).curSelfDel) = true := by simp [hcf]
                    cases hns' : B.nextStep (finInc hkn iz)
                        ((runSchedState hkn hk N B z).bState (finInc hkn iz)) with
                    | bcastDeliver sd' m'' _ =>
                      by_cases hcond' : (sd' == finInc hkn iz &&
                          (runSchedState hkn hk N B z).curMsg == some m'') = true
                      · exfalso
                        simp only [Bool.and_eq_true, beq_iff_eq] at hcond'
                        obtain ⟨hsd', hm''⟩ := hcond'
                        rw [hmsg, Option.some.injEq] at hm''; subst hm''
                        have hzStep0 : alphaPlusTrace hkn hk N B z =
                            some ⟨finInc hkn iz, .bcastDeliver sd' m⟩ := by
                          dsimp only [alphaPlusTrace]
                          simp only [schedStep, hphZ, hncZ, Bool.false_eq_true, ↓reduceIte, hns']
                        have hzStep : alphaPlusTrace hkn hk N B z = some ⟨pi, .bcastDeliver pi m⟩ := by
                          rw [hzStep0, hsd', hiv]
                        have hzB : (extractBTrace (gammaInfTrace hkn hk N B iStuck oReset)).steps z =
                            some ⟨pi, .deliver pi m⟩ := by
                          have hkP : keepPrefixStep hkn hk iStuck oReset z ⟨pi, .bcastDeliver pi m⟩ = true := by
                            simp only [keepPrefixStep, beq_self_eq_true, pi]
                            by_cases hlt : iStuck.val < k <;> simp [hlt]
                            cases oReset <;> rfl
                          simp [extractBTrace, gammaInfTrace, hzStep, hkP,
                            CAMPStep.toBStep, CAMPAction.toBAction]
                        have heq := (Spec.bc_no_duplication _ hSpecAdm) z t_del pi pi pi m hzB hdelB
                        omega
                      · dsimp only [runSchedState]
                        simp only [schedStep, hphZ, hncZ, Bool.false_eq_true, ↓reduceIte, hns']
                        simp only [hcond', Bool.false_eq_true, ↓reduceIte]; exact ⟨hmsg, hcf⟩
                    | send to _ _ =>
                      dsimp only [runSchedState]
                      simp only [schedStep, hphZ, hncZ, Bool.false_eq_true, ↓reduceIte, hns']
                      by_cases hs' : (to == finInc hkn iz) = true
                      · simp only [hs', ↓reduceIte]; exact ⟨hmsg, hcf⟩
                      · simp only [hs', Bool.false_eq_true, ↓reduceIte]; exact ⟨hmsg, hcf⟩
                    | _ =>
                      dsimp only [runSchedState]
                      simp only [schedStep, hphZ, hncZ, Bool.false_eq_true, ↓reduceIte, hns']
                      exact ⟨hmsg, hcf⟩
            dsimp only [runSchedState]
            simp only [schedStep, hdelPhase, hcd, Bool.false_eq_true, ↓reduceIte, hns]
            simp [pi]
          | send to _ _ =>
            rw [hns] at hdelA; dsimp only at hdelA
            split at hdelA <;> (injection hdelA with hs; cases congrArg CAMPStep.act hs)
          | _ => rw [hns] at hdelA; injection hdelA with hs; cases congrArg CAMPStep.act hs
      have h1 := hLocalMono hu (by omega : u ≤ t_del)
      have h2 := hLocalMono (by omega : T_nd ≤ t_del + 1) (by omega : t_del + 1 ≤ u')
      exact ⟨u', by omega, hphU', hoU', hcU', by omega⟩
    have hStartReady : ∃ u₀ ≥ T_nd, (runSchedState hkn hk N B u₀).phase = .loopStep iStuck ∧
        (runSchedState hkn hk N B u₀).openInv pi = none ∧
        (runSchedState hkn hk N B u₀).curSelfDel = true := by
      have hFindL : ∃ v ≥ T_nd, (runSchedState hkn hk N B v).phase = .loopStep iStuck := by
        have hrv := hStuck T_nd hT_nd_ge
        cases hphT : (runSchedState hkn hk N B T_nd).phase with
        | loopStep iv =>
          have hiv : iv = iStuck := Fin.ext (by simp [phaseRank, hphT] at hrv; exact hrv)
          exact ⟨T_nd, Nat.le_refl _, by rw [hphT, hiv]⟩
        | selfRecv iv msg =>
          have hex := (runSchedState_resetSummary hkn hk N B T_nd).selfRecv_exit iv msg hphT
          have hiv : iv = iStuck := Fin.ext (by simp [phaseRank, hphT] at hrv; exact hrv)
          exact ⟨T_nd + 1, by omega, by rw [hex.2.1, hiv]⟩
        | loopKSADecide iv ksa val =>
          have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphT
          have hiv : iv = iStuck := Fin.ext (by simp [phaseRank, hphT] at hrv; exact hrv)
          rcases hkc.2.1 with hp | hp
          · exact absurd hp (hNoDrainTail (T_nd + 1) (by omega))
          · exact ⟨T_nd + 1, by omega, by dsimp only [runSchedState]; rw [hp, hiv]⟩
        | drainL23 => exact absurd hphT (hNoDrainTail T_nd (Nat.le_refl _))
        | suffixStep _ => simp [phaseRank, hphT] at hrv; omega
        | suffixKSADecide _ _ _ _ => simp [phaseRank, hphT] at hrv; omega
      obtain ⟨v, hv, hphV⟩ := hFindL
      by_cases hready : (runSchedState hkn hk N B v).openInv pi = none ∧
          (runSchedState hkn hk N B v).curSelfDel = true
      · exact ⟨v, hv, hphV, hready.1, hready.2⟩
      · have hFirstRank : ∃ t0 ≤ v,
            iStuck.val ≤ phaseRank (runSchedState hkn hk N B t0).phase ∧
            ∀ u < t0, phaseRank (runSchedState hkn hk N B u).phase < iStuck.val := by
          suffices hs : ∀ lim, (∃ t < lim,
              iStuck.val ≤ phaseRank (runSchedState hkn hk N B t).phase) →
              ∃ t0 < lim, iStuck.val ≤ phaseRank (runSchedState hkn hk N B t0).phase ∧
                ∀ u < t0, phaseRank (runSchedState hkn hk N B u).phase < iStuck.val by
            obtain ⟨t0, ht0, hge, hmin⟩ := hs (v + 1) ⟨v, Nat.lt_succ_self v, by
              simp [phaseRank, hphV]⟩
            exact ⟨t0, by omega, hge, hmin⟩
          intro lim hex
          induction lim with
          | zero => obtain ⟨_, hlt, _⟩ := hex; omega
          | succ m ihm =>
            by_cases hm : ∃ t < m, iStuck.val ≤ phaseRank (runSchedState hkn hk N B t).phase
            · obtain ⟨t0, ht0, hge, hmin⟩ := ihm hm
              exact ⟨t0, Nat.lt_trans ht0 (Nat.lt_succ_self _), hge, hmin⟩
            · obtain ⟨t, ht, hge⟩ := hex
              have htm : t = m := by
                apply Classical.byContradiction
                intro hne
                exact hm ⟨t, by omega, hge⟩
              rw [htm] at hge
              refine ⟨m, Nat.lt_succ_self _, hge, fun u hu => ?_⟩
              apply Classical.byContradiction
              intro hnot
              exact hm ⟨u, hu, Nat.le_of_not_lt hnot⟩
        obtain ⟨t0, ht0v, ht0Ge, ht0Min⟩ := hFirstRank
        have ht0Ready : (runSchedState hkn hk N B t0).openInv pi = none ∧
            (runSchedState hkn hk N B t0).curSelfDel = true := by
          cases t0 with
          | zero => simp [runSchedState, initSchedState]
          | succ u =>
            have huLt : phaseRank (runSchedState hkn hk N B u).phase < iStuck.val :=
              ht0Min u (Nat.lt_succ_self _)
            have hu1Ge : iStuck.val ≤ phaseRank (runSchedState hkn hk N B (u + 1)).phase := ht0Ge
            have hu1Le : phaseRank (runSchedState hkn hk N B (u + 1)).phase ≤ iStuck.val :=
              hAllLe (u + 1)
            cases hphU : (runSchedState hkn hk N B u).phase with
            | loopStep iu =>
              dsimp only [runSchedState] at hu1Ge hu1Le
              simp only [schedStep, hphU] at hu1Ge hu1Le
              by_cases hcU : (((runSchedState hkn hk N B u).openInv (finInc hkn iu)).isNone &&
                  (runSchedState hkn hk N B u).curSelfDel) = true
              · simp only [hcU, ↓reduceIte] at hu1Ge hu1Le
                by_cases hnU : (runSchedState hkn hk N B u).localDel < (N : Int)
                · simp [hnU, phaseRank, hphU] at hu1Ge huLt; omega
                · simp only [hnU, ↓reduceIte] at hu1Ge hu1Le
                  by_cases hlU : iu.val + 1 < k + 1
                  · simp only [hlU, ↓reduceDIte, phaseRank] at hu1Ge hu1Le
                    simp only [phaseRank, hphU] at huLt
                    have hiuNe : pi ≠ finInc hkn iu := by
                      intro hEq; have hval := congrArg Fin.val hEq
                      dsimp [pi, finInc] at hval; omega
                    have hInvU := (runSchedState_inv hkn hk N B hsafe u).phase_inv
                    rw [hphU] at hInvU
                    have hoU := hInvU.1 pi hiuNe
                    dsimp only [runSchedState]
                    simp only [schedStep, hphU, hcU, hnU, ↓reduceIte, hoU]
                    exact ⟨trivial, trivial⟩
                  · simp [hlU, phaseRank] at hu1Le; have := iStuck.isLt; omega
              · simp only [hcU, Bool.false_eq_true, ↓reduceIte] at hu1Ge
                cases hns : B.nextStep (finInc hkn iu)
                    ((runSchedState hkn hk N B u).bState (finInc hkn iu)) with
                | send to _ _ =>
                  rw [hns] at hu1Ge; dsimp only at hu1Ge
                  split at hu1Ge <;> (simp [phaseRank, hphU] at hu1Ge huLt; omega)
                | _ => rw [hns] at hu1Ge; simp [phaseRank, hphU] at hu1Ge huLt; omega
            | selfRecv iu _ =>
              simp [runSchedState, schedStep, hphU, phaseRank] at hu1Ge huLt; omega
            | loopKSADecide iu _ _ =>
              have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphU
              dsimp only [runSchedState] at hu1Ge
              rcases hf.2.2.1 with ⟨hpD, _⟩ | ⟨hpL, _⟩
              · have hcond := hf.2.2.2.1 hpD
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                rw [hpD] at hu1Ge; simp [phaseRank, hphU] at hu1Ge huLt; omega
              · rw [hpL] at hu1Ge; simp [phaseRank, hphU] at hu1Ge huLt; omega
            | drainL23 =>
              dsimp only [runSchedState] at hu1Ge; simp only [schedStep, hphU] at hu1Ge
              split at hu1Ge <;> (simp [phaseRank, hphU] at hu1Ge huLt; omega)
            | suffixStep _ => have := iStuck.isLt; simp [phaseRank, hphU] at huLt; omega
            | suffixKSADecide _ _ _ _ => have := iStuck.isLt; simp [phaseRank, hphU] at huLt; omega
        have hInvExists : ∀ w, t0 ≤ w → ¬ ((runSchedState hkn hk N B w).openInv pi = none ∧
              (runSchedState hkn hk N B w).curSelfDel = true) →
            ∃ t_inv < w, ∃ m, alphaPlusTrace hkn hk N B t_inv = some ⟨pi, .bcastInvoke m⟩ := by
          intro w htw hnw
          induction w with
          | zero => have h0 : t0 = 0 := (by omega); rw [h0] at ht0Ready; exact absurd ht0Ready hnw
          | succ z ih =>
            by_cases heq0 : t0 = z + 1
            · rw [heq0] at ht0Ready; exact absurd ht0Ready hnw
            · by_cases hprev : (runSchedState hkn hk N B z).openInv pi = none ∧
                  (runSchedState hkn hk N B z).curSelfDel = true
              · have hRz : phaseRank (runSchedState hkn hk N B z).phase = iStuck.val := by
                  have h1 := (runSchedState_phaseRank_mono hkn hk N B (by omega : t0 ≤ z)).1
                  have h2 := hAllLe z; omega
                cases hphZ : (runSchedState hkn hk N B z).phase with
                | loopStep iz =>
                  have hiz : finInc hkn iz = pi := by
                    simp [phaseRank, hphZ] at hRz; exact congrArg (finInc hkn) (Fin.ext hRz)
                  dsimp only [runSchedState] at hnw; simp only [schedStep, hphZ, hiz] at hnw
                  by_cases hc : (((runSchedState hkn hk N B z).openInv pi).isNone &&
                      (runSchedState hkn hk N B z).curSelfDel) = true
                  · by_cases hn' : (runSchedState hkn hk N B z).localDel < (N : Int)
                    · exact ⟨z, Nat.lt_succ_self z, ⟨(runSchedState hkn hk N B z).nextBId, 0⟩,
                        by simp [alphaPlusTrace, schedStep, hphZ, hiz, hc, hn']⟩
                    · exfalso; apply hnw; simp [hn', hprev.1, hprev.2]
                  · exfalso; simp [hprev.1, hprev.2] at hc
                | selfRecv _ _ => exfalso; apply hnw; simp [runSchedState, schedStep, hphZ, hprev.1, hprev.2]
                | loopKSADecide _ _ _ =>
                  exfalso; apply hnw
                  have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphZ
                  change (schedStep hkn hk N B (runSchedState hkn hk N B z)).1.openInv pi = none ∧
                    (schedStep hkn hk N B (runSchedState hkn hk N B z)).1.curSelfDel = true
                  rw [hf.1, hf.2.1]; exact hprev
                | drainL23 =>
                  exfalso; apply hnw; dsimp only [runSchedState]; simp only [schedStep, hphZ]
                  split <;> exact hprev
                | suffixStep _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
                | suffixKSADecide _ _ _ _ => have := hRankLeK z; simp [phaseRank, hphZ] at this; omega
              · obtain ⟨ti, hti, m, hm⟩ := ih (by omega) hprev
                exact ⟨ti, Nat.lt_trans hti (Nat.lt_succ_self _), m, hm⟩
        have hLast : ∀ nLim,
            (∃ t < nLim, ∃ m, alphaPlusTrace hkn hk N B t = some ⟨pi, .bcastInvoke m⟩) →
            ∃ t < nLim, ∃ m, alphaPlusTrace hkn hk N B t = some ⟨pi, .bcastInvoke m⟩ ∧
              ∀ w, t < w → w < nLim → ∀ m',
                alphaPlusTrace hkn hk N B w ≠ some ⟨pi, .bcastInvoke m'⟩ := by
          intro nLim hex
          induction nLim with
          | zero => obtain ⟨_, hlt, _⟩ := hex; omega
          | succ z ih =>
            by_cases hz : ∃ m, alphaPlusTrace hkn hk N B z = some ⟨pi, .bcastInvoke m⟩
            · obtain ⟨m, hm⟩ := hz
              exact ⟨z, Nat.lt_succ_self _, m, hm, fun _ _ _ _ => by omega⟩
            · obtain ⟨t', ht', m', hm', hmax⟩ := ih (by
                obtain ⟨t0, ht0, m0, hm0⟩ := hex
                by_cases heq : t0 = z
                · subst heq; exact absurd ⟨m0, hm0⟩ hz
                · exact ⟨t0, by omega, m0, hm0⟩)
              refine ⟨t', Nat.lt_trans ht' (Nat.lt_succ_self _), m', hm', fun w hw1 hw2 m'' hwStep => ?_⟩
              by_cases hwz : w = z
              · subst hwz; exact hz ⟨m'', hwStep⟩
              · exact hmax w hw1 (by omega) m'' hwStep
        obtain ⟨t_inv, htiLt, m, hinvStep, hNoBetween⟩ := hLast v (hInvExists v ht0v hready)
        obtain ⟨_, u', _, hu'ge, _, hphU', hoU', hcU', _⟩ :=
          hAdvance hv htiLt hinvStep hNoBetween hready
        exact ⟨u', by omega, hphU', hoU', hcU'⟩
    -- Repeat `hCycle` `N + 1` times from `u₀` to reach `localDel ≥ N`, contradicting `hStuck`.
    obtain ⟨u₀, hu₀, hph0, ho0, hc0⟩ := hStartReady
    have hLoopIter : ∀ r : Nat, ∃ ur ≥ u₀,
        (runSchedState hkn hk N B ur).phase = .loopStep iStuck ∧
        (runSchedState hkn hk N B ur).openInv pi = none ∧
        (runSchedState hkn hk N B ur).curSelfDel = true ∧
        (runSchedState hkn hk N B ur).localDel ≥ (runSchedState hkn hk N B u₀).localDel + (r : Int) := by
      intro r
      induction r with
      | zero => exact ⟨u₀, Nat.le_refl _, hph0, ho0, hc0, by simp⟩
      | succ r ih =>
        obtain ⟨ur, hur, hphr, hor, hcr, hldr⟩ := ih
        obtain ⟨ur', hur', hphr', hor', hcr', hldr'⟩ := hCycle ur (by omega) hphr hor hcr
        refine ⟨ur', by omega, hphr', hor', hcr', ?_⟩
        omega
    obtain ⟨uF, huF, hphF, hoF, hcF, hldF⟩ := hLoopIter (N + 1)
    have hLower : (-1 : Int) ≤ (runSchedState hkn hk N B u₀).localDel := by
      -- Since `-1 ≤ localDel` ALWAYS (`init = 0`, reset `= -1`, other steps `≥ 0`)!
      have hAllGe : ∀ w, (-1 : Int) ≤ (runSchedState hkn hk N B w).localDel := by
        intro w
        induction w with
        | zero => simp [runSchedState, initSchedState]
        | succ z ihz =>
          cases hphZ : (runSchedState hkn hk N B z).phase with
          | loopStep iz =>
            dsimp only [runSchedState]; simp only [schedStep, hphZ]
            by_cases hc : (((runSchedState hkn hk N B z).openInv (finInc hkn iz)).isNone &&
                (runSchedState hkn hk N B z).curSelfDel) = true
            · simp only [hc, ↓reduceIte]
              by_cases hn' : (runSchedState hkn hk N B z).localDel < (N : Int)
              · simp [hn', ihz]
              · simp [hn']
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              cases B.nextStep (finInc hkn iz)
                  ((runSchedState hkn hk N B z).bState (finInc hkn iz)) with
              | send to _ _ => by_cases hs : (to == finInc hkn iz) = true <;> simp [hs, ihz]
              | bcastDeliver sd _ _ =>
                by_cases hsd : (sd == finInc hkn iz) = true
                · simp [hsd]; omega
                · simp [hsd, ihz]
              | _ => simp [ihz]
          | selfRecv _ _ => simp [runSchedState, schedStep, hphZ, ihz]
          | loopKSADecide _ _ _ =>
            have hf := schedStep_loopKSADecide_fields (hkn := hkn) (hk := hk) (N := N) (B := B) hphZ
            change (-1 : Int) ≤ (schedStep hkn hk N B (runSchedState hkn hk N B z)).1.localDel
            rcases hf.2.2.1 with ⟨_, hld⟩ | ⟨_, hld⟩ <;> (rw [hld]; first | omega | exact ihz)
          | drainL23 => dsimp only [runSchedState]; simp only [schedStep, hphZ]; split <;> exact ihz
          | suffixStep _ =>
            dsimp only [runSchedState]; simp only [schedStep, hphZ]
            split
            · split <;> exact ihz
            · cases B.nextStep _ _ <;> exact ihz
          | suffixKSADecide _ _ _ _ => simp [runSchedState, schedStep, hphZ, ihz]
      exact hAllGe u₀
    have hNle : (N : Int) ≤ (runSchedState hkn hk N B uF).localDel := by omega
    have hrk1 := hStuck (uF + 1) (by omega)
    dsimp only [runSchedState] at hrk1
    simp only [schedStep, hphF, pi, hoF, Option.isNone_none, hcF, Bool.and_self, ↓reduceIte] at hrk1
    by_cases hn' : (runSchedState hkn hk N B uF).localDel < (N : Int)
    · omega
    · simp only [hn', ↓reduceIte] at hrk1
      by_cases hl : iStuck.val + 1 < k + 1
      · simp only [hl, ↓reduceDIte, phaseRank] at hrk1; omega
      · simp only [hl, ↓reduceDIte, phaseRank] at hrk1; omega

end Lemma11Termination

/-! ## Section 3: `SR-Termination` (`Lemma 12`) and Full `CAMP_n[k-SA]` Admissibility (`[P2-2]`) -/

section Lemma12Admissibility

/-- Well-ordering on `Nat` for `0`-Mathlib choice of earliest suffix tick. -/
private theorem exists_min_nat (P : Nat → Prop) [DecidablePred P] (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ u < m, ¬ P u := by
  suffices hs : ∀ n, (∃ k ≤ n, P k) → ∃ m, P m ∧ ∀ u < m, ¬ P u by
    obtain ⟨n, hn⟩ := h; exact hs n ⟨n, Nat.le_refl _, hn⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨k, hk, hpk⟩
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨0, hpk, fun _ hu => by omega⟩
  | succ n ih =>
    rintro ⟨k, hk, hpk⟩
    by_cases hex : ∃ k' ≤ n, P k'
    · exact ih hex
    · have hk' : k = n + 1 := by
        apply Classical.byContradiction
        intro hne; exact hex ⟨k, by omega, hpk⟩
      subst hk'
      exact ⟨n + 1, hpk, fun u hu hpu => hex ⟨u, by omega, hpu⟩⟩

/-- First tick `tS` at which `runSchedState hkn hk N B` enters `.suffixStep 0` (guaranteed by
Lemma 11). -/
noncomputable def firstSuffixTick {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) : Nat :=
  letI := Classical.propDecidable
  Classical.choose (exists_min_nat (fun t => (runSchedState hkn hk N B t).phase = .suffixStep 0)
    (sched_reaches_suffix hkn hk N Spec B himpl))

/-- `firstSuffixTick` reaches `.suffixStep 0`. -/
theorem firstSuffixTick_spec {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    (runSchedState hkn hk N B (firstSuffixTick hkn hk N Spec B himpl)).phase = .suffixStep 0 := by
  letI := Classical.propDecidable
  exact (Classical.choose_spec (exists_min_nat
    (fun t => (runSchedState hkn hk N B t).phase = .suffixStep 0)
    (sched_reaches_suffix hkn hk N Spec B himpl))).1

private theorem firstSuffixTick_min {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) {u : Nat}
    (hlt : u < firstSuffixTick hkn hk N Spec B himpl) :
    (runSchedState hkn hk N B u).phase ≠ .suffixStep 0 := by
  letI := Classical.propDecidable
  exact (Classical.choose_spec (exists_min_nat
    (fun t => (runSchedState hkn hk N B t).phase = .suffixStep 0)
    (sched_reaches_suffix hkn hk N Spec B himpl))).2 u hlt

/-- Strictly before `firstSuffixTick`, `phaseRank` never reaches `k + 1`. -/
theorem phaseRank_le_k_before_firstSuffixTick {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) {t : Nat}
    (hlt : t < firstSuffixTick hkn hk N Spec B himpl) :
    phaseRank (runSchedState hkn hk N B t).phase ≤ k := by
  apply Classical.byContradiction
  intro hgt
  have hbound := (runSchedState_phaseRank_mono hkn hk N B (Nat.le_refl t)).2
  have heq : phaseRank (runSchedState hkn hk N B t).phase = k + 1 := by omega
  have hex : ∃ u ≤ t, (runSchedState hkn hk N B u).phase = .suffixStep 0 := by
    clear hlt
    induction t with
    | zero => simp [runSchedState, initSchedState, phaseRank] at heq
    | succ v ih =>
      by_cases hv : phaseRank (runSchedState hkn hk N B v).phase = k + 1
      · have hbv := (runSchedState_phaseRank_mono hkn hk N B (Nat.le_refl v)).2
        obtain ⟨u, hu, hpu⟩ := ih (by omega) hbv hv
        exact ⟨u, Nat.le_succ_of_le hu, hpu⟩
      · cases hphV : (runSchedState hkn hk N B v).phase with
        | loopStep i =>
          dsimp only [runSchedState] at heq; simp only [schedStep, hphV] at heq
          by_cases hc : (((runSchedState hkn hk N B v).openInv (finInc hkn i)).isNone &&
              (runSchedState hkn hk N B v).curSelfDel) = true
          · simp only [hc, ↓reduceIte] at heq
            by_cases hn' : (runSchedState hkn hk N B v).localDel < (N : Int)
            · simp [hn', phaseRank] at heq; omega
            · simp only [hn', ↓reduceIte] at heq
              by_cases hl : i.val + 1 < k + 1
              · simp [hl, phaseRank] at heq; omega
              · exact ⟨v + 1, Nat.le_refl _, by simp [runSchedState, schedStep, hphV, hc, hn', hl]⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at heq
            cases hns : B.nextStep (finInc hkn i)
                ((runSchedState hkn hk N B v).bState (finInc hkn i)) with
            | send to _ _ =>
              rw [hns] at heq
              dsimp only at heq
              split at heq <;> simp [phaseRank] at heq <;> omega
            | _ =>
              rw [hns] at heq
              simp [phaseRank] at heq
              omega
        | selfRecv _ _ => simp [runSchedState, schedStep, hphV, phaseRank] at heq; omega
        | loopKSADecide _ _ _ =>
          have hkc := schedStep_loopKSADecide_cases (hkn := hkn) (hk := hk) (N := N) (B := B) hphV
          rcases hkc.2.1 with hp | hp <;>
            · dsimp only [runSchedState] at heq; rw [hp] at heq; simp [phaseRank] at heq; try omega
        | drainL23 =>
          dsimp only [runSchedState] at heq; simp only [schedStep, hphV] at heq
          split at heq <;> simp [phaseRank] at heq <;> omega
        | suffixStep _ => simp [phaseRank, hphV] at hv
        | suffixKSADecide _ _ _ _ => simp [phaseRank, hphV] at hv
  obtain ⟨u, hu, hpu⟩ := hex
  exact firstSuffixTick_min hkn hk N Spec B himpl (by omega) hpu

/-- During `.suffixStep` (for `t ≥ tS`), any pending triple `e = (ps, pr, msg)` at queue index
`j` is either popped at tick `t` (emitting `receive`) or persists at an index `j' ≤ j` (`j' < j`
strictly when `t` is at even slot `2 * pr.val`). -/
theorem suffix_pendingP2P_idx_step {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) {tS t : Nat}
    (hsuf : (runSchedState hkn hk N B tS).phase = .suffixStep 0)
    (hle : tS ≤ t) {j : Nat} {ps pr : Fin n} {msg : P2PMsg}
    (hget : (runSchedState hkn hk N B t).pendingP2P[j]? = some (ps, pr, msg))
    (hpr : pr.val < k + 1) :
    alphaPlusTrace hkn hk N B t = some ⟨pr, .receive ps msg⟩ ∨
    ∃ j', (j' ≤ j) ∧
      ((runSchedState hkn hk N B t).phase = .suffixStep (2 * pr.val) → j' < j) ∧
      (runSchedState hkn hk N B (t + 1)).pendingP2P[j']? = some (ps, pr, msg) := by
  rcases suffix_phase_stays_suffix hkn hk N B hsuf (Nat.zero_lt_succ _) hle with
    ⟨slot, hslt, hph⟩ | ⟨i, ksa, val, ns, _, hph⟩
  · by_cases hev : slot % 2 = 0
    · let p := finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩
      cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg => e.2.1 == p)
          (runSchedState hkn hk N B t).pendingP2P with
      | none =>
        have h1 : (runSchedState hkn hk N B (t + 1)).pendingP2P =
            (runSchedState hkn hk N B t).pendingP2P := by
          simp [runSchedState, schedStep, hph, hev, hpop, p]
        right
        refine ⟨j, Nat.le_refl _, fun htarget => ?_, h1 ▸ hget⟩
        rw [hph] at htarget; injection htarget with hsEq
        have hpEq : p = pr := by
          apply Fin.ext
          have hdiv : (2 * pr.val) / 2 = pr.val := by omega
          have hmod : pr.val % (k + 1) = pr.val := Nat.mod_eq_of_lt hpr
          simp [p, finInc, hsEq, hdiv, hmod]
        have hf := (popFirst_none_iff.1 hpop) (ps, pr, msg) (List.mem_of_getElem? hget)
        simp [hpEq] at hf
      | some yr =>
        rcases yr with ⟨⟨ps', pr', msg'⟩, rest'⟩
        have hpred := (popFirst_mem hpop).2
        simp only [beq_iff_eq] at hpred
        subst hpred
        have hpend1 : (runSchedState hkn hk N B (t + 1)).pendingP2P = rest' := by
          simp [runSchedState, schedStep, hph, hev, hpop, p]
        by_cases htarget : (runSchedState hkn hk N B t).phase = .suffixStep (2 * pr.val)
        · rw [hph] at htarget; injection htarget with hsEq
          have hpEq : p = pr := by
            apply Fin.ext
            have hdiv : (2 * pr.val) / 2 = pr.val := by omega
            have hmod : pr.val % (k + 1) = pr.val := Nat.mod_eq_of_lt hpr
            simp [p, finInc, hsEq, hdiv, hmod]
          cases popFirst_idx_lt_of_pred hpop hget (by simp [hpEq]) with
          | inl heq =>
            injection heq with h1 h23; injection h23 with h2 h3
            subst h1; subst h2; subst h3
            left; simp [alphaPlusTrace, schedStep, hph, hev, hpop, p, ← hpEq]
          | inr hrest =>
            obtain ⟨j', hj', hget'⟩ := hrest
            right; exact ⟨j', Nat.le_of_lt hj', fun _ => hj', hpend1 ▸ hget'⟩
        · cases popFirst_idx_step hpop hget with
          | inl heq =>
            injection heq with h1 h23; injection h23 with h2 h3
            subst h1; subst h2; subst h3
            left; simp [alphaPlusTrace, schedStep, hph, hev, hpop, p]
          | inr hrest =>
            obtain ⟨j', hj', hget'⟩ := hrest
            right; exact ⟨j', hj', fun ht => absurd ht htarget, hpend1 ▸ hget'⟩
    · have hneTarget : (runSchedState hkn hk N B t).phase ≠ .suffixStep (2 * pr.val) := by
        intro ht; rw [hph] at ht; injection ht with hsEq; omega
      let p := finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩
      cases hns : B.nextStep p ((runSchedState hkn hk N B t).bState p) with
      | send to pay nxt =>
        have h1 : (runSchedState hkn hk N B (t + 1)).pendingP2P =
            (runSchedState hkn hk N B t).pendingP2P ++
              [(p, to, ⟨(runSchedState hkn hk N B t).nextP2PId, pay⟩)] := by
          simp [runSchedState, schedStep, hph, hev, hns, p]
        right
        exact ⟨j, Nat.le_refl _, fun ht => absurd ht hneTarget, h1 ▸ getElem?_append_of_some hget _⟩
      | _ =>
        have h1 : (runSchedState hkn hk N B (t + 1)).pendingP2P =
            (runSchedState hkn hk N B t).pendingP2P := by
          simp [runSchedState, schedStep, hph, hev, hns, p]
        right
        exact ⟨j, Nat.le_refl _, fun ht => absurd ht hneTarget, h1 ▸ hget⟩
  · have hneTarget : (runSchedState hkn hk N B t).phase ≠ .suffixStep (2 * pr.val) := by
      rw [hph]; intro h; cases h
    have h1 : (runSchedState hkn hk N B (t + 1)).pendingP2P =
        (runSchedState hkn hk N B t).pendingP2P := by
      simp [runSchedState, schedStep, hph]
    right
    exact ⟨j, Nat.le_refl _, fun ht => absurd ht hneTarget, h1 ▸ hget⟩

/-- Any pending P2P message destined for `pr` (`pr.val < k + 1`) present at tick `t ≥ tS` is
eventually received by `pr` at some tick `t_rec ≥ t`. -/
theorem suffix_pendingP2P_eventual_receive {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) {tS : Nat}
    (hsuf : (runSchedState hkn hk N B tS).phase = .suffixStep 0)
    {ps : Fin n} (pr : Fin n) {msg : P2PMsg} (hpr : pr.val < k + 1) :
    ∀ (idx t : Nat), tS ≤ t →
      (runSchedState hkn hk N B t).pendingP2P[idx]? = some (ps, pr, msg) →
      ∃ t_rec ≥ t, alphaPlusTrace hkn hk N B t_rec = some ⟨pr, .receive ps msg⟩ := by
  have hReach : ∀ (idx t t₁ : Nat), tS ≤ t → t ≤ t₁ →
      (runSchedState hkn hk N B t).pendingP2P[idx]? = some (ps, pr, msg) →
      (∃ tr, t ≤ tr ∧ tr < t₁ ∧ alphaPlusTrace hkn hk N B tr = some ⟨pr, .receive ps msg⟩) ∨
      ∃ j ≤ idx, (runSchedState hkn hk N B t₁).pendingP2P[j]? = some (ps, pr, msg) := by
    intro idx t t₁ ht hu hget
    induction t₁ with
    | zero => have h0 : t = 0 := (by omega); subst h0; exact Or.inr ⟨idx, Nat.le_refl _, hget⟩
    | succ v ihv =>
      by_cases heq : t = v + 1
      · subst heq; exact Or.inr ⟨idx, Nat.le_refl _, hget⟩
      · rcases ihv (by omega) with ⟨tr, h1, h2, htr⟩ | ⟨j, hjle, hgetV⟩
        · exact Or.inl ⟨tr, h1, Nat.lt_trans h2 (Nat.lt_succ_self _), htr⟩
        · rcases suffix_pendingP2P_idx_step hkn hk N B hsuf (by omega) hgetV hpr with
            hrec | ⟨j', hj', _, hgetV1⟩
          · exact Or.inl ⟨v, by omega, Nat.lt_succ_self _, hrec⟩
          · exact Or.inr ⟨j', Nat.le_trans hj' hjle, hgetV1⟩
  intro idx t ht hget
  suffices h : ∀ bound idx t, idx ≤ bound → tS ≤ t →
      (runSchedState hkn hk N B t).pendingP2P[idx]? = some (ps, pr, msg) →
      ∃ t_rec ≥ t, alphaPlusTrace hkn hk N B t_rec = some ⟨pr, .receive ps msg⟩ from
    h idx idx t (Nat.le_refl _) ht hget
  intro bound
  induction bound with
  | zero =>
    intro idx t hle ht hget
    have h0 : idx = 0 := by omega
    subst h0
    obtain ⟨t₁, ht₁, hph₁⟩ := suffix_visits_slot hkn hk N B hsuf (by omega : 0 < 2 * (k + 1))
      (2 * pr.val) (by omega) t ht
    rcases hReach 0 t t₁ ht ht₁ hget with ⟨tr, h1, _, htr⟩ | ⟨j, hjle, hget1⟩
    · exact ⟨tr, h1, htr⟩
    · rcases suffix_pendingP2P_idx_step hkn hk N B hsuf (by omega) hget1 hpr with
        hrec | ⟨j', _, hjlt, _⟩
      · exact ⟨t₁, ht₁, hrec⟩
      · have := hjlt hph₁; omega
  | succ b ih =>
    intro idx t hle ht hget
    obtain ⟨t₁, ht₁, hph₁⟩ := suffix_visits_slot hkn hk N B hsuf (by omega : 0 < 2 * (k + 1))
      (2 * pr.val) (by omega) t ht
    rcases hReach idx t t₁ ht ht₁ hget with ⟨tr, h1, _, htr⟩ | ⟨j, hjle, hget1⟩
    · exact ⟨tr, h1, htr⟩
    · rcases suffix_pendingP2P_idx_step hkn hk N B hsuf (by omega) hget1 hpr with
        hrec | ⟨j', _, hjlt, hgetNext⟩
      · exact ⟨t₁, ht₁, hrec⟩
      · have hjlt' : j' ≤ b := by have := hjlt hph₁; omega
        obtain ⟨tr, htrGe, htr⟩ := ih j' (t₁ + 1) hjlt' (by omega) hgetNext
        exact ⟨tr, by omega, htr⟩

/-- **Lemma 12 (`SR-Termination` for `α^+`):** In `alphaPlusTrace`, every message sent to a
non-faulty process `pr` is eventually received. -/
theorem alphaPlus_srTermination {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    SRTermination (alphaPlusTrace hkn hk N B) := by
  have hsafe := himpl.1
  let tS := firstSuffixTick hkn hk N Spec B himpl
  have hsuf : (runSchedState hkn hk N B tS).phase = .suffixStep 0 :=
    firstSuffixTick_spec hkn hk N Spec B himpl
  intro t ps pr msg hnf hsend
  have hprLt : pr.val < k + 1 := by
    obtain ⟨u, _, su, hsu, hpu⟩ := hnf 0
    have := (step_proc_bound_before_suffix hkn hk N B hsu).1
    omega
  have hspec := (runSchedState_summary hkn hk N B hsafe t).send_spec ps pr msg hsend
  let u₀ := max (t + 1) tS
  have hsentU : (ps, pr, msg) ∈ (runSchedState hkn hk N B u₀).allSent :=
    (runSchedState_mono_all hkn hk N B hsafe (Nat.le_max_left (t + 1) tS)).2.2.1 _ hspec.2.2
  have hriU := runSchedState_resetInv hkn hk N B hsafe u₀
  have htickU : (runSchedState hkn hk N B u₀).tick = u₀ :=
    (runSchedState_inv hkn hk N B hsafe u₀).tick_eq
  rcases hriU.allSent_pend_or_recvd ps pr msg hsentU with
    hpend | ⟨i', hph', _, _⟩ | ⟨tr, _, htrStep⟩
  · obtain ⟨idx, hidx⟩ := getElem?_of_mem hpend
    obtain ⟨tr, htrGe, htr⟩ := suffix_pendingP2P_eventual_receive hkn hk N B hsuf pr hprLt
      idx u₀ (Nat.le_max_right (t + 1) tS) hidx
    exact ⟨tr, by omega, htr⟩
  · -- Impossible: at `u₀ ≥ tS`, `phase` is in suffix (`phaseRank = k + 1`), not `.selfRecv`!
    rcases suffix_phase_stays_suffix hkn hk N B hsuf (by omega : 0 < 2 * (k + 1))
        (Nat.le_max_right (t + 1) tS) with ⟨_, _, hph⟩ | ⟨_, _, _, _, _, hph⟩ <;>
      rw [hph] at hph' <;> cases hph'
  · have hltT : t < tr := by
      obtain ⟨t', _, hs'⟩ := alphaPlus_srValidity hkn hk N B hsafe tr pr ps msg htrStep
      have heq := alphaPlus_send_id_unique hkn hk N B hsafe hs' hsend
      omega
    exact ⟨tr, hltT, htrStep⟩

/-- Active processes (`p.val < k + 1`) are non-faulty in `alphaPlusTrace`, while processes
`p.val ≥ k + 1` crash initially (`0` steps). -/
theorem alphaPlus_nonFaulty_iff {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (p : Fin n) :
    NonFaulty (alphaPlusTrace hkn hk N B) p ↔ p.val < k + 1 := by
  let tS := firstSuffixTick hkn hk N Spec B himpl
  have hsuf : (runSchedState hkn hk N B tS).phase = .suffixStep 0 :=
    firstSuffixTick_spec hkn hk N Spec B himpl
  constructor
  · intro hnf
    obtain ⟨u, _, su, hsu, hpu⟩ := hnf 0
    have := (step_proc_bound_before_suffix hkn hk N B hsu).1
    omega
  · intro hplt t
    obtain ⟨u, hu, hphU⟩ := suffix_visits_slot hkn hk N B hsuf (by omega : 0 < 2 * (k + 1))
      (2 * p.val + 1) (by omega) (max t tS) (Nat.le_max_right t tS)
    have hodd : (2 * p.val + 1) % 2 ≠ 0 := by omega
    have hpIdx : finInc hkn ⟨((2 * p.val + 1) / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩ = p := by
      apply Fin.ext
      have hdiv : (2 * p.val + 1) / 2 = p.val := by omega
      have hmod : p.val % (k + 1) = p.val := Nat.mod_eq_of_lt hplt
      simp [finInc, hdiv, hmod]
    have hex : ∃ s, alphaPlusTrace hkn hk N B u = some s ∧ s.proc = p := by
      dsimp only [alphaPlusTrace]; simp only [schedStep, hphU, hodd, ↓reduceIte, hpIdx]
      cases B.nextStep p ((runSchedState hkn hk N B u).bState p) <;>
        exact ⟨_, rfl, rfl⟩
    obtain ⟨s, hs, hsp⟩ := hex
    exact ⟨u, by omega, s, hs, hsp⟩

/-- Weak fairness (`WellFormedBImpl`) for `alphaPlusTrace`, completed using `firstSuffixTick`. -/
theorem alphaPlus_wellFormedBImpl {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    WellFormedBImpl B (alphaPlusTrace hkn hk N B) := by
  have hsafe := himpl.1
  let tS := firstSuffixTick hkn hk N Spec B himpl
  have hsuf : (runSchedState hkn hk N B tS).phase = .suffixStep 0 :=
    firstSuffixTick_spec hkn hk N Spec B himpl
  have hEvol := alphaPlus_bState_evolution hkn hk N B hsafe
  refine ⟨fun t => (runSchedState hkn hk N B t).bState, hEvol.1, hEvol.2, ?_,
    alphaPlus_bWellFormed hkn hk N B hsafe⟩
  intro t p hnf hnoIdle
  have hplt := (alphaPlus_nonFaulty_iff hkn hk N Spec B himpl p).1 hnf
  obtain ⟨u, hu, hphU⟩ := suffix_visits_slot hkn hk N B hsuf (by omega : 0 < 2 * (k + 1))
    (2 * p.val + 1) (by omega) (max t tS) (Nat.le_max_right t tS)
  have hodd : (2 * p.val + 1) % 2 ≠ 0 := by omega
  have hpIdx : finInc hkn ⟨((2 * p.val + 1) / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩ = p := by
    apply Fin.ext
    have hdiv : (2 * p.val + 1) / 2 = p.val := by omega
    have hmod : p.val % (k + 1) = p.val := Nat.mod_eq_of_lt hplt
    simp [finInc, hdiv, hmod]
  have hni := hnoIdle u (by omega)
  cases hns : B.nextStep p ((runSchedState hkn hk N B u).bState p) with
  | idle => simp [hns] at hni
  | internal _ =>
    exact ⟨u, by omega, ⟨p, .localStep⟩,
      by simp [alphaPlusTrace, schedStep, hphU, hpIdx, hns], rfl, by simp [hns]⟩
  | send to pay _ =>
    exact ⟨u, by omega, ⟨p, .send to ⟨(runSchedState hkn hk N B u).nextP2PId, pay⟩⟩,
      by simp [alphaPlusTrace, schedStep, hphU, hpIdx, hns], rfl, trivial⟩
  | ksaPropose ksa val _ =>
    exact ⟨u, by omega, ⟨p, .ksaPropose ksa val⟩,
      by simp [alphaPlusTrace, schedStep, hphU, hpIdx, hns], rfl, trivial⟩
  | bcastDeliver sd m _ =>
    exact ⟨u, by omega, ⟨p, .bcastDeliver sd m⟩,
      by simp [alphaPlusTrace, schedStep, hphU, hpIdx, hns], rfl, trivial⟩
  | bcastReturn m _ =>
    exact ⟨u, by omega, ⟨p, .bcastReturn m⟩,
      by simp [alphaPlusTrace, schedStep, hphU, hpIdx, hns], rfl, trivial⟩

/-- **Full Admissibility of `α^+` (`[P2-2]`):** For any `B` implementing `Spec` in `CAMP_n[k-SA]`
with `k ≥ 2`, `alphaPlusTrace` is an `AdmissibleBImplRun`, and hence `betaPlusTrace` is admitted
by `Spec`. -/
theorem alphaPlus_admissible {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    AdmissibleBImplRun (k := k) B (alphaPlusTrace hkn hk N B) ∧
    Spec.Admissible (betaPlusTrace hkn hk N B) := by
  have hsafe := himpl.1
  have hadm : AdmissibleBImplRun (k := k) B (alphaPlusTrace hkn hk N B) :=
    ⟨⟨alphaPlus_srValidity hkn hk N B hsafe,
      alphaPlus_srNoDuplication hkn hk N B hsafe,
      alphaPlus_srTermination hkn hk N Spec B himpl⟩,
     ⟨alphaPlus_ksaValidity hkn hk N B hsafe,
      alphaPlus_ksaAgreement hkn hk N B hsafe,
      alphaPlus_ksaTermination hkn hk N B hsafe,
      alphaPlus_ksaOneShot hkn hk N B hsafe⟩,
     alphaPlus_wellFormedBImpl hkn hk N Spec B himpl,
     fun t₁ t₂ p₁ p₂ to₁ to₂ m h₁ h₂ => alphaPlus_send_id_unique hkn hk N B hsafe h₁ h₂⟩
  exact ⟨hadm, himpl.2 _ hadm⟩

end Lemma12Admissibility

end PNP.GayMP24NSoloExistenceCore