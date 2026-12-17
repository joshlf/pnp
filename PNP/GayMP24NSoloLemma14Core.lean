/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24CAMPBroadcastCore
import PNP.GayMP24AdversarialSchedulerCore
import PNP.GayMP24NSoloExistenceCore

/-!
# Post-Reset Accounting, `γ_j^+`, `Lemma 14`, and Concrete Witnesses (Gay–Mostéfaoui–Perrin 2024)

Completes Section 4.3 (`Definition 4`, `Lemma 14`) of:
- Sylvain Gay, Achour Mostéfaoui, and Matthieu Perrin, *"No Symmetric Broadcast Abstraction
  Characterizes $k$-Set-Agreement in Message-Passing Systems"*, *28th OPODIS 2024*, LIPIcs
  Vol. 324, Art. 21, pp. 21:1–21:20 (`https://doi.org/10.4230/LIPIcs.OPODIS.2024.21`); PODC 2024
  Brief Announcement (`https://doi.org/10.1145/3662158.3662818`).

## Main Contents

1. **Loop Post-Reset Delivered-Message Invariant (`Section 1`):**
   - `trackDeliv`, `loopRemPre`, and `LoopPostInv`: inductive post-reset accounting unifying
     Subcase 1A (Line-25 reset after self-delivery) and Subcase 1B (Line-25 reset before
     self-delivery, `-1 → 0`) (`[E1]`).
   - `nSoloMsg` and `nSoloMsg_spec`: extracts `N` pairwise distinct, post-reset, self-delivered,
     and returned messages per active process `j < k + 1` prior to `firstSuffixTick`.
2. **`Definition 4` Trace `γ_j^+` and Full Admissibility (`Section 2`):**
   - `SoloSuffixState`, `soloStep`, `gammaPlusFrom`, and `gammaPlusTrace`: combines the repaired
     `keepPrefixStep` prefix (`< firstSuffixTick`, `[E3]`) with a fair deterministic solo
     continuation (`≥ firstSuffixTick`).
   - `gammaPlusTrace_admissible`: proves `AdmissibleBImplRun` and `Spec.Admissible` for
     `extractBTrace (gammaPlusTrace ...)` via prefix `BEnvReachable` replay (`[E2]`).
3. **`Lemma 14` (`Section 3`):**
   - `admitsPrefixNSolo_of_implementsBroadcast` and `admitsNSolo_of_implementsBroadcast`.
4. **Concrete Kernel-Checked `[P2-1]` and Non-Vacuity `[P2-2]` Witnesses (`Section 4`):**
   - Explicit `BImpl 3` witnesses exhibiting both Subcase 1A and Subcase 1B post-reset recovery
     without `openInv` deadlock (`[P2-1]`).
   - Explicit `sendToAllBImpl` implementation of `sendToAllSpec`, proving `alphaPlus_admissible`
     non-vacuity (`[P2-2]`).
-/

set_option autoImplicit false

namespace PNP.GayMP24NSoloLemma14Core

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24AdversarialSchedulerCore
open PNP.GayMP24NSoloExistenceCore

/-! ## Section 1: Loop Post-Reset Delivered-Message Invariant (`LoopPostInv`, `[E1]`) -/

section LoopPostInvariants

private def loopKSAValCopy {n k : Nat} {State : Type} (hkn : k + 1 ≤ n)
    (s : SchedState n k State) (i : Fin (k + 1)) (ksa val : Nat) : Nat :=
  if decide (i.val = k) && allDecidedBelow k hkn s.ksaDec ksa then
    match decidedAt s.ksaDec (finInc hkn ⟨k - 1, by omega⟩) ksa with
    | some wk => wk
    | none => val
  else val

private theorem schedStep_loopKSADecide_postReset {n k : Nat} {hkn : k + 1 ≤ n} {hk : 2 ≤ k}
    {N : Nat} {B : BImpl n} {s : SchedState n k B.State} {i : Fin (k + 1)} {ksa val : Nat}
    (hph : s.phase = .loopKSADecide i ksa val) :
    let w := loopKSAValCopy hkn s i ksa val
    let cond := decide (i.val + 1 = k) &&
      allDecidedBelow k hkn ((finInc hkn i, ksa, w) :: s.ksaDec) ksa
    (schedStep hkn hk N B s).2 = some ⟨finInc hkn i, .ksaDecide ksa w⟩ ∧
    (schedStep hkn hk N B s).1.curSelfDel = s.curSelfDel ∧
    (schedStep hkn hk N B s).1.curMsg = s.curMsg ∧
    (schedStep hkn hk N B s).1.lastResetEndTick = s.lastResetEndTick ∧
    (cond = true →
      (schedStep hkn hk N B s).1.phase = .drainL23 ∧
      (schedStep hkn hk N B s).1.localDel = -1 ∧
      (schedStep hkn hk N B s).1.postResetInv = setAt s.postResetInv i []) ∧
    (cond = false →
      (schedStep hkn hk N B s).1.phase = .loopStep i ∧
      (schedStep hkn hk N B s).1.localDel = s.localDel ∧
      (schedStep hkn hk N B s).1.postResetInv = s.postResetInv) := by
  simp only [schedStep, hph]
  let w := loopKSAValCopy hkn s i ksa val
  let cond := decide (i.val + 1 = k) &&
    allDecidedBelow k hkn ((finInc hkn i, ksa, w) :: s.ksaDec) ksa
  let P : SchedState n k B.State × Option (CAMPStep n) → Prop := fun ab =>
    ab.2 = some ⟨finInc hkn i, .ksaDecide ksa w⟩ ∧
    ab.1.curSelfDel = s.curSelfDel ∧
    ab.1.curMsg = s.curMsg ∧
    ab.1.lastResetEndTick = s.lastResetEndTick ∧
    (cond = true →
      ab.1.phase = .drainL23 ∧ ab.1.localDel = -1 ∧ ab.1.postResetInv = setAt s.postResetInv i []) ∧
    (cond = false →
      ab.1.phase = .loopStep i ∧ ab.1.localDel = s.localDel ∧ ab.1.postResetInv = s.postResetInv)
  change P (if cond = true then _ else _)
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun hf => absurd hc (by rw [hf]; decide)⟩
  · have hcf : cond = false := Bool.eq_false_iff.2 hc
    simp only [hc]
    exact ⟨rfl, rfl, rfl, rfl, fun ht => absurd ht hc, fun _ => ⟨rfl, rfl, rfl⟩⟩

private theorem postResetInv_step_other {n k : Nat} {hkn : k + 1 ≤ n} {hk : 2 ≤ k} {N : Nat}
    {B : BImpl n} (s : SchedState n k B.State) (j : Fin (k + 1)) :
    (schedStep hkn hk N B s).1.postResetInv j = s.postResetInv j ∨
    (∃ i m, s.phase = .loopStep i ∧ i = j ∧
      (s.openInv (finInc hkn i)).isNone = true ∧ s.curSelfDel = true ∧
      s.localDel < (N : Int) ∧
      (schedStep hkn hk N B s).2 = some ⟨finInc hkn i, .bcastInvoke m⟩ ∧
      (schedStep hkn hk N B s).1.postResetInv j = s.postResetInv j ++ [m]) ∨
    (∃ i ksa val, s.phase = .loopKSADecide i ksa val ∧ i = j ∧ i.val + 1 = k ∧
      (schedStep hkn hk N B s).1.phase = .drainL23 ∧
      (schedStep hkn hk N B s).1.postResetInv j = []) := by
  cases hph : s.phase with
  | loopStep i =>
    by_cases hc : ((s.openInv (finInc hkn i)).isNone && s.curSelfDel) = true
    · by_cases hn : s.localDel < (N : Int)
      · by_cases hij : i = j
        · subst hij
          right; left
          simp only [Bool.and_eq_true] at hc
          refine ⟨i, ⟨s.nextBId, 0⟩, rfl, rfl, hc.1, hc.2, hn, ?_, ?_⟩
          · simp [schedStep, hph, hc, hn]
          · simp [schedStep, hph, hc, hn, setAt_self]
        · left
          simp [schedStep, hph, hc, hn, setAt_ne _ _ (fun h => hij h.symm)]
      · left
        simp only [schedStep, hph, hc, ↓reduceIte, hn]
    · left
      simp only [schedStep, hph, hc, Bool.false_eq_true, ↓reduceIte]
      cases B.nextStep (finInc hkn i) (s.bState (finInc hkn i)) with
      | send to _ _ =>
        dsimp only
        split <;> rfl
      | _ => rfl
  | selfRecv _ _ => left; simp [schedStep, hph]
  | loopKSADecide i ksa val =>
    have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
    dsimp only at hkc
    by_cases hc : (decide (i.val + 1 = k) &&
        allDecidedBelow k hkn ((finInc hkn i, ksa, loopKSAValCopy hkn s i ksa val) :: s.ksaDec) ksa) = true
    · have htr := hkc.2.2.2.2.1 hc
      by_cases hij : i = j
      · subst hij
        right; right
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨i, ksa, val, rfl, rfl, hc.1, htr.1, by rw [htr.2.2, setAt_self]⟩
      · left; rw [htr.2.2, setAt_ne _ _ (fun h => hij h.symm)]
    · have hfl := hkc.2.2.2.2.2 (Bool.eq_false_iff.2 hc)
      left; exact congrFun hfl.2.2 j
  | drainL23 =>
    left
    simp only [schedStep, hph]
    split <;> rfl
  | suffixStep slot =>
    left
    simp only [schedStep, hph]
    by_cases he : slot % 2 = 0
    · simp only [he, ↓reduceIte]; split <;> rfl
    · simp only [he, ↓reduceIte]; cases B.nextStep _ _ <;> rfl
  | suffixKSADecide _ _ _ _ => left; simp [schedStep, hph]

/-- Single-step update of the tracked list of self-delivered messages in `postResetInv`. -/
def trackDelivStep {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (B : BImpl n)
    (s : SchedState n k B.State) (prev : Fin (k + 1) → List BMsg) :
    Fin (k + 1) → List BMsg :=
  match s.phase with
  | .loopStep i =>
    let pi := finInc hkn i
    if (s.openInv pi).isNone && s.curSelfDel then prev
    else match B.nextStep pi (s.bState pi) with
      | .bcastDeliver sender m _ =>
        if sender == pi && m ∈ s.postResetInv i then setAt prev i (m :: prev i) else prev
      | _ => prev
  | .loopKSADecide i ksa val =>
    let pi := finInc hkn i
    let pk := finInc hkn ⟨k - 1, by omega⟩
    let w : Nat :=
      if i.val = k && allDecidedBelow k hkn s.ksaDec ksa then
        match decidedAt s.ksaDec pk ksa with
        | some wk => wk
        | none => val
      else val
    if i.val + 1 = k && allDecidedBelow k hkn ((pi, ksa, w) :: s.ksaDec) ksa then
      setAt prev i []
    else prev
  | _ => prev

/-- Recursive sequence tracking self-delivered messages belonging to `postResetInv i` at tick `t`. -/
def trackDeliv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n) :
    Nat → Fin (k + 1) → List BMsg
  | 0 => fun _ => []
  | t + 1 => trackDelivStep hkn hk B (runSchedState hkn hk N B t) (trackDeliv hkn hk N B t)

/-- Remaining pre-reset self-delivery adjustment (`1` in Subcase 1B before `curMsg` self-delivers,
`0` otherwise). -/
def loopRemPre {n k : Nat} {State : Type} (s : SchedState n k State) (i : Fin (k + 1)) : Int :=
  if s.curSelfDel then 0
  else match s.curMsg with
    | none => 0
    | some cm => if cm ∈ s.postResetInv i then 0 else 1

/-- Inductive invariant relating `localDel`, `postResetInv`, `lastResetEndTick`, `curMsg`, and
`trackDeliv` at tick `t` of `runSchedState`. -/
structure LoopPostInv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    (t : Nat) : Prop where
  -- During `.drainL23`, `postResetInv` for `p_k` has just been reset to empty.
  drain_postReset_empty :
    (runSchedState hkn hk N B t).phase = .drainL23 →
    (runSchedState hkn hk N B t).postResetInv ⟨k - 1, by omega⟩ = []
  -- Every `m ∈ postResetInv i` was invoked in `.loopStep i` before `t` (and after `tR` for `p_k`).
  postReset_inv_spec : ∀ (i : Fin (k + 1)) (m : BMsg),
    m ∈ (runSchedState hkn hk N B t).postResetInv i →
    ∃ t_inv < t,
      (runSchedState hkn hk N B t_inv).phase = .loopStep i ∧
      alphaPlusTrace hkn hk N B t_inv = some ⟨finInc hkn i, .bcastInvoke m⟩ ∧
      (i.val = k - 1 → ∀ tR, (runSchedState hkn hk N B t).lastResetEndTick = some tR → tR ≤ t_inv)
  -- `postResetInv i` contains no duplicate messages.
  postReset_nodup : ∀ i : Fin (k + 1), ((runSchedState hkn hk N B t).postResetInv i).Nodup
  -- Whenever `curSelfDel = false`, `curMsg` holds an active message before the suffix.
  curSelfDel_false_some :
    (runSchedState hkn hk N B t).curSelfDel = false →
    ∃ cm, (runSchedState hkn hk N B t).curMsg = some cm ∧
      phaseRank (runSchedState hkn hk N B t).phase ≤ k
  -- Every `bcastInvoke` by `p_i` before `t` is either the active `curMsg` or already self-delivered.
  invoked_selfDel_cover : ∀ (i : Fin (k + 1)) (t_inv : Nat) (m : BMsg),
    t_inv < t →
    alphaPlusTrace hkn hk N B t_inv = some ⟨finInc hkn i, .bcastInvoke m⟩ →
    (phaseRank (runSchedState hkn hk N B t).phase = i.val ∧
      (runSchedState hkn hk N B t).curSelfDel = false ∧
      (runSchedState hkn hk N B t).curMsg = some m) ∨
    ∃ td < t,
      alphaPlusTrace hkn hk N B td = some ⟨finInc hkn i, .bcastDeliver (finInc hkn i) m⟩
  -- `trackDeliv` contains no duplicate messages.
  deliv_nodup : ∀ i : Fin (k + 1), (trackDeliv hkn hk N B t i).Nodup
  -- Every message in `trackDeliv` belongs to `postResetInv`.
  deliv_sub_postReset : ∀ (i : Fin (k + 1)) (m : BMsg),
    m ∈ trackDeliv hkn hk N B t i → m ∈ (runSchedState hkn hk N B t).postResetInv i
  -- Every message in `trackDeliv` was self-delivered before `t`.
  deliv_selfDel : ∀ (i : Fin (k + 1)) (m : BMsg),
    m ∈ trackDeliv hkn hk N B t i →
    ∃ td < t, alphaPlusTrace hkn hk N B td = some ⟨finInc hkn i, .bcastDeliver (finInc hkn i) m⟩
  -- In active round `i`, `localDel + loopRemPre` never exceeds `(trackDeliv t i).length`.
  localDel_bound : ∀ i : Fin (k + 1),
    phaseRank (runSchedState hkn hk N B t).phase = i.val →
    (runSchedState hkn hk N B t).localDel + loopRemPre (runSchedState hkn hk N B t) i ≤
      ((trackDeliv hkn hk N B t i).length : Int)
  -- Once execution advances past round `i`, at least `N` post-reset messages were self-delivered.
  finished_deliv_ge : ∀ i : Fin (k + 1),
    i.val < phaseRank (runSchedState hkn hk N B t).phase →
    N ≤ (trackDeliv hkn hk N B t i).length

private theorem loopPostInv_zero {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) : LoopPostInv hkn hk N B 0 where
  drain_postReset_empty := fun h => by simp [runSchedState, initSchedState] at h
  postReset_inv_spec := fun _ _ h => by simp [runSchedState, initSchedState] at h
  postReset_nodup := fun _ => List.nodup_nil
  curSelfDel_false_some := fun h => by simp [runSchedState, initSchedState] at h
  invoked_selfDel_cover := fun _ _ _ h => by omega
  deliv_nodup := fun _ => List.nodup_nil
  deliv_sub_postReset := fun _ _ h => by simp [trackDeliv] at h
  deliv_selfDel := fun _ _ h => by simp [trackDeliv] at h
  localDel_bound := fun _ _ => by simp [runSchedState, initSchedState, loopRemPre, trackDeliv]
  finished_deliv_ge := fun _ h => by simp [runSchedState, initSchedState, phaseRank] at h

/-- `LoopPostInv` holds at every tick `t` of `runSchedState` when `betaPlusTrace` satisfies
`BCValidity` and `BCNoDuplication`. -/
theorem runSchedState_loopPostInv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B)
    (hbcVal : BCValidity (betaPlusTrace hkn hk N B))
    (hbcNodup : BCNoDuplication (betaPlusTrace hkn hk N B)) (t : Nat) :
    LoopPostInv hkn hk N B t := by
  induction t with
  | zero => exact loopPostInv_zero hkn hk N B
  | succ t ih =>
    let s := runSchedState hkn hk N B t
    let s' := runSchedState hkn hk N B (t + 1)
    have hs'def : s' = (schedStep hkn hk N B s).1 := rfl
    let deliv := trackDeliv hkn hk N B t
    let deliv' := trackDeliv hkn hk N B (t + 1)
    have hdeliv'def : deliv' = trackDelivStep hkn hk B s deliv := rfl
    have halphaDef : alphaPlusTrace hkn hk N B t = (schedStep hkn hk N B s).2 := rfl
    have hphRun : (runSchedState hkn hk N B t).phase = s.phase := rfl
    have hrs := runSchedState_resetSummary hkn hk N B t
    have hnoDrain_inv_lt : ∀ i m, m ∈ s'.postResetInv i →
        ∃ t_inv < t + 1,
          (runSchedState hkn hk N B t_inv).phase = .loopStep i ∧
          alphaPlusTrace hkn hk N B t_inv = some ⟨finInc hkn i, .bcastInvoke m⟩ ∧
          (i.val = k - 1 → ∀ tR, s'.lastResetEndTick = some tR → tR ≤ t_inv) := by
      intro i m hm
      rw [hs'def] at hm ⊢
      rcases postResetInv_step_other (hkn := hkn) (hk := hk) (N := N) (B := B)
          (runSchedState hkn hk N B t) i with
        hsame | ⟨i0, m0, hph0, rfl, _, _, _, hemit, happ⟩ | ⟨i0, ksa, val, hph0, rfl, _, _, hemp⟩
      · rw [hsame] at hm
        obtain ⟨ti, hti, hphi, hstepi, htr⟩ := ih.postReset_inv_spec i m hm
        refine ⟨ti, Nat.lt_trans hti (Nat.lt_succ_self _), hphi, hstepi, fun hik tR hR' => ?_⟩
        rcases hrs.lastReset_spec with hls | ⟨hphD, _, _, _, _⟩
        · rw [← hs'def] at hR'; exact htr hik tR (hls ▸ hR')
        · have hem := ih.drain_postReset_empty hphD
          have hik' : i = ⟨k - 1, by omega⟩ := Fin.ext hik
          rw [hik', hem] at hm
          cases hm
      · rw [happ] at hm
        cases List.mem_append.1 hm with
        | inl hm0 =>
          obtain ⟨ti, hti, hphi, hstepi, htr⟩ := ih.postReset_inv_spec i0 m hm0
          refine ⟨ti, Nat.lt_trans hti (Nat.lt_succ_self _), hphi, hstepi, fun hik tR hR' => ?_⟩
          rcases hrs.lastReset_spec with hls | ⟨hphD, _, _, _, _⟩
          · rw [← hs'def] at hR'; exact htr hik tR (hls ▸ hR')
          · rw [hphD] at hph0; cases hph0
        | inr hm1 =>
          simp only [List.mem_singleton] at hm1
          subst hm1
          refine ⟨t, Nat.lt_succ_self _, hph0, hemit, fun _ tR hR' => ?_⟩
          rcases hrs.lastReset_spec with hls | ⟨hphD, _, _, _, _⟩
          · rw [← hs'def] at hR'
            have hri := runSchedState_resetInv hkn hk N B hsafe t
            have ⟨hle, _⟩ := hri.reset_lt tR (hls ▸ hR')
            have htick := (runSchedState_inv hkn hk N B hsafe t).tick_eq
            omega
          · rw [hphD] at hph0; cases hph0
      · rw [hemp] at hm; cases hm
    have hdrEmpty : s'.phase = .drainL23 → s'.postResetInv ⟨k - 1, by omega⟩ = [] := by
      intro hph'
      cases hph : s.phase with
      | loopStep i =>
        rw [hs'def] at hph'
        simp only [schedStep, hph] at hph'
        by_cases hc : ((s.openInv (finInc hkn i)).isNone && s.curSelfDel) = true
        · simp only [hc, ↓reduceIte] at hph'
          by_cases hn : s.localDel < (N : Int)
          · simp [hn] at hph'
          · simp only [hn, ↓reduceIte] at hph'
            split at hph' <;> cases hph'
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hph'
          cases hns : B.nextStep (finInc hkn i) (s.bState (finInc hkn i)) with
          | send to _ _ => rw [hns] at hph'; dsimp only at hph'; split at hph' <;> cases hph'
          | _ => rw [hns] at hph'; cases hph'
      | selfRecv _ _ => rw [hs'def] at hph'; simp [schedStep, hph] at hph'
      | loopKSADecide i ksa val =>
        have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
        dsimp only at hkc
        by_cases hc : (decide (i.val + 1 = k) &&
            allDecidedBelow k hkn ((finInc hkn i, ksa, loopKSAValCopy hkn s i ksa val) :: s.ksaDec) ksa) = true
        · have htr := hkc.2.2.2.2.1 hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hik : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hs'def, htr.2.2, ← hik, setAt_self]
        · have hfl := hkc.2.2.2.2.2 (Bool.eq_false_iff.2 hc)
          rw [hs'def] at hph'; rw [hfl.1] at hph'; cases hph'
      | drainL23 =>
        have hne : s'.postResetInv ⟨k - 1, by omega⟩ = s.postResetInv ⟨k - 1, by omega⟩ := by
          rw [hs'def]; simp only [schedStep, hph]
          split <;> rfl
        rw [hne]; exact ih.drain_postReset_empty hph
      | suffixStep slot =>
        rw [hs'def] at hph'; simp only [schedStep, hph] at hph'
        by_cases he : slot % 2 = 0
        · simp only [he, ↓reduceIte] at hph'; split at hph' <;> cases hph'
        · simp only [he, ↓reduceIte] at hph'
          cases hns : B.nextStep (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
              (s.bState (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)) with
          | _ => simp only [hns] at hph'; cases hph'
      | suffixKSADecide _ _ _ _ => rw [hs'def] at hph'; simp [schedStep, hph] at hph'
    have hprNodup : ∀ i : Fin (k + 1), (s'.postResetInv i).Nodup := by
      intro i
      rw [hs'def]
      rcases postResetInv_step_other (hkn := hkn) (hk := hk) (N := N) (B := B)
          (runSchedState hkn hk N B t) i with
        hsame | ⟨i0, m0, _, rfl, _, _, _, hemit, happ⟩ | ⟨_, _, _, _, _, _, _, hemp⟩
      · rw [hsame]; exact ih.postReset_nodup i
      · rw [happ]
        refine List.nodup_append.2 ⟨ih.postReset_nodup i0, by simp, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        obtain ⟨t_inv, _, _, hstep, _⟩ := ih.postReset_inv_spec i0 a ha
        have hu := alphaPlus_bcastInvoke_unique hkn hk N B hsafe hstep hemit
        omega
      · rw [hemp]; exact List.nodup_nil
    have hFalseSome : s'.curSelfDel = false → ∃ cm, s'.curMsg = some cm ∧ phaseRank s'.phase ≤ k := by
      intro hcf
      cases hph : s.phase with
      | loopStep i =>
        rw [hs'def] at hcf ⊢; simp only [schedStep, hph] at hcf ⊢
        by_cases hc : ((s.openInv (finInc hkn i)).isNone && s.curSelfDel) = true
        · simp only [hc, ↓reduceIte] at hcf ⊢
          by_cases hn : s.localDel < (N : Int)
          · simp only [hn, ↓reduceIte] at hcf ⊢
            exact ⟨⟨s.nextBId, 0⟩, rfl, by simp [phaseRank]; exact Nat.le_of_lt_succ i.isLt⟩
          · simp only [hn, ↓reduceIte] at hcf
            cases hcf
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcf ⊢
          have hfalse : s.curSelfDel = false := by
            cases hns : B.nextStep (finInc hkn i) (s.bState (finInc hkn i)) with
            | send to _ _ =>
              rw [hns] at hcf; dsimp only at hcf
              by_cases hs : (to == finInc hkn i) = true
              · simp [hs] at hcf; exact hcf
              · simp [hs] at hcf; exact hcf
            | bcastDeliver sd m _ =>
              rw [hns] at hcf; dsimp only at hcf
              by_cases hcond : (sd == finInc hkn i && s.curMsg == some m) = true
              · simp [hcond] at hcf
              · simp [hcond] at hcf; exact hcf
            | _ => rw [hns] at hcf; exact hcf
          obtain ⟨cm, hcm, _⟩ := ih.curSelfDel_false_some hfalse
          cases hns : B.nextStep (finInc hkn i) (s.bState (finInc hkn i)) with
          | send to _ _ =>
            simp only [hns] at hcf; dsimp only at ⊢
            by_cases hs : (to == finInc hkn i) = true
            · simp only [hs, ↓reduceIte] at ⊢
              exact ⟨cm, hcm, by simp [phaseRank]; exact Nat.le_of_lt_succ i.isLt⟩
            · simp only [hs, Bool.false_eq_true, ↓reduceIte] at ⊢
              exact ⟨cm, hcm, by simp [phaseRank]; exact Nat.le_of_lt_succ i.isLt⟩
          | bcastDeliver sd m _ =>
            simp only [hns] at hcf; dsimp only at hcf ⊢
            by_cases hcond : (sd == finInc hkn i && s.curMsg == some m) = true
            · simp [hcond] at hcf
            · exact ⟨cm, hcm, by simp [phaseRank]; exact Nat.le_of_lt_succ i.isLt⟩
          | ksaPropose _ _ _ =>
            exact ⟨cm, hcm, by simp [phaseRank]; exact Nat.le_of_lt_succ i.isLt⟩
          | _ =>
            exact ⟨cm, hcm, by simp [phaseRank]; exact Nat.le_of_lt_succ i.isLt⟩
      | selfRecv i msg =>
        rw [hs'def] at hcf ⊢; simp only [schedStep, hph] at hcf ⊢
        obtain ⟨cm, hcm, _⟩ := ih.curSelfDel_false_some hcf
        exact ⟨cm, hcm, by simp [phaseRank]; exact Nat.le_of_lt_succ i.isLt⟩
      | loopKSADecide i ksa val =>
        have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
        dsimp only at hkc
        have hcf0 : s.curSelfDel = false := by
          rw [hs'def] at hcf; rwa [hkc.2.1] at hcf
        obtain ⟨cm, hcm, _⟩ := ih.curSelfDel_false_some hcf0
        refine ⟨cm, ?_, ?_⟩
        · rw [hs'def]; rw [hkc.2.2.1]; exact hcm
        · by_cases hc : (decide (i.val + 1 = k) &&
              allDecidedBelow k hkn ((finInc hkn i, ksa, loopKSAValCopy hkn s i ksa val) :: s.ksaDec) ksa) = true
          · have htr := hkc.2.2.2.2.1 hc
            rw [hs'def]; rw [htr.1]; simp [phaseRank]
          · have hfl := hkc.2.2.2.2.2 (Bool.eq_false_iff.2 hc)
            rw [hs'def]; rw [hfl.1]; simp [phaseRank]; exact Nat.le_of_lt_succ i.isLt
      | drainL23 =>
        rw [hs'def] at hcf ⊢; simp only [schedStep, hph] at hcf ⊢
        cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
            e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
            s.pendingP2P with
        | none =>
          simp only [hpop] at hcf ⊢
          obtain ⟨cm, hcm, _⟩ := ih.curSelfDel_false_some hcf
          exact ⟨cm, hcm, by simp [phaseRank]⟩
        | some yr =>
          rcases yr with ⟨⟨_, _, _⟩, _⟩
          simp only [hpop] at hcf ⊢
          obtain ⟨cm, hcm, _⟩ := ih.curSelfDel_false_some hcf
          exact ⟨cm, hcm, by simp [phaseRank]⟩
      | suffixStep slot =>
        have hfalse : s.curSelfDel = false := by
          rw [hs'def] at hcf; simp only [schedStep, hph] at hcf
          by_cases he : slot % 2 = 0
          · simp only [he, ↓reduceIte] at hcf; split at hcf <;> exact hcf
          · simp only [he, ↓reduceIte] at hcf
            cases hns : B.nextStep (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
                (s.bState (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)) with
            | _ => simp only [hns] at hcf; exact hcf
        obtain ⟨_, _, hrk⟩ := ih.curSelfDel_false_some hfalse
        rw [hphRun, hph] at hrk; simp [phaseRank] at hrk; omega
      | suffixKSADecide _ _ _ _ =>
        have hfalse : s.curSelfDel = false := by
          rw [hs'def] at hcf; simp only [schedStep, hph] at hcf; exact hcf
        obtain ⟨_, _, hrk⟩ := ih.curSelfDel_false_some hfalse
        rw [hphRun, hph] at hrk; simp [phaseRank] at hrk; omega
    have hInvCover : ∀ (i : Fin (k + 1)) (t_inv : Nat) (m : BMsg),
        t_inv < t + 1 →
        alphaPlusTrace hkn hk N B t_inv = some ⟨finInc hkn i, .bcastInvoke m⟩ →
        (phaseRank s'.phase = i.val ∧ s'.curSelfDel = false ∧ s'.curMsg = some m) ∨
        ∃ td < t + 1, alphaPlusTrace hkn hk N B td = some ⟨finInc hkn i, .bcastDeliver (finInc hkn i) m⟩ := by
      intro i t_inv m hlt hinv
      by_cases hnow : t_inv = t
      · subst hnow
        cases hph : s.phase with
        | loopStep i0 =>
          rw [halphaDef] at hinv; simp only [schedStep, hph] at hinv
          by_cases hc : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = true
          · simp only [hc, ↓reduceIte] at hinv
            by_cases hn : s.localDel < (N : Int)
            · simp only [hn, ↓reduceIte, Option.some.injEq] at hinv
              have hpEq : finInc hkn i0 = finInc hkn i := congrArg CAMPStep.proc hinv
              have hiEq : i0 = i := finInc_inj hkn hpEq
              have hmEq : ⟨s.nextBId, 0⟩ = m := by
                have ha := congrArg CAMPStep.act hinv; injection ha
              subst hiEq; subst hmEq
              left
              rw [hs'def]; simp [schedStep, hph, hc, hn, phaseRank]
            · simp only [hn, ↓reduceIte] at hinv
              simp at hinv
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hinv
            cases hns : B.nextStep (finInc hkn i0) (s.bState (finInc hkn i0)) with
            | send to _ _ =>
              rw [hns] at hinv; dsimp only at hinv
              split at hinv <;> (injection hinv with hs; cases congrArg CAMPStep.act hs)
            | _ => rw [hns] at hinv; injection hinv with hs; cases congrArg CAMPStep.act hs
        | selfRecv _ _ => rw [halphaDef] at hinv; simp [schedStep, hph] at hinv
        | loopKSADecide _ _ _ =>
          have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
          rw [halphaDef] at hinv; rw [hkc.1] at hinv
          injection hinv with hs; cases congrArg CAMPStep.act hs
        | drainL23 =>
          rw [halphaDef] at hinv; simp only [schedStep, hph] at hinv
          cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
              e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
              s.pendingP2P with
          | none => simp [hpop] at hinv
          | some yr =>
            rcases yr with ⟨⟨_, _, _⟩, _⟩
            simp only [hpop] at hinv
            injection hinv with hs; cases congrArg CAMPStep.act hs
        | suffixStep slot =>
          rw [halphaDef] at hinv; simp only [schedStep, hph] at hinv
          by_cases he : slot % 2 = 0
          · simp only [he, ↓reduceIte] at hinv
            cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
                e.2.1 == finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
                s.pendingP2P with
            | none => simp [hpop] at hinv
            | some yr =>
              rcases yr with ⟨⟨_, _, _⟩, _⟩
              simp only [hpop] at hinv
              injection hinv with hs; cases congrArg CAMPStep.act hs
          · simp only [he, ↓reduceIte] at hinv
            cases hns : B.nextStep (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
                (s.bState (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)) with
            | _ => simp only [hns] at hinv; injection hinv with hs; cases congrArg CAMPStep.act hs
        | suffixKSADecide _ _ _ _ =>
          rw [halphaDef] at hinv; simp only [schedStep, hph] at hinv
          injection hinv with hs; cases congrArg CAMPStep.act hs
      · have hlt' : t_inv < t := by omega
        rcases ih.invoked_selfDel_cover i t_inv m hlt' hinv with
          ⟨hrk0, hcf0, hcm0⟩ | ⟨td, htd, hdel⟩
        · have hrk : phaseRank s.phase = i.val := hrk0
          have hcf : s.curSelfDel = false := hcf0
          have hcm : s.curMsg = some m := hcm0
          have hnotSuffix : phaseRank s.phase ≤ k := by rw [hrk]; omega
          cases hph : s.phase with
          | suffixStep _ => simp [phaseRank, hph] at hnotSuffix; omega
          | suffixKSADecide _ _ _ _ => simp [phaseRank, hph] at hnotSuffix; omega
          | selfRecv i0 msg =>
            have hi0 : i0 = i := Fin.ext (by rw [hphRun, hph] at hrk; simp [phaseRank] at hrk; exact hrk)
            subst hi0
            left; refine ⟨?_, ?_, ?_⟩
            · rw [hs'def]; simp [schedStep, hph, phaseRank]
            · rw [hs'def]; simp [schedStep, hph, hcf]
            · rw [hs'def]; simp [schedStep, hph, hcm]
          | loopKSADecide i0 ksa val =>
            have hi0 : i0 = i := Fin.ext (by rw [hphRun, hph] at hrk; simp [phaseRank] at hrk; exact hrk)
            subst hi0
            have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
            dsimp only at hkc
            left
            refine ⟨?_, ?_, ?_⟩
            · by_cases hc : (decide (i0.val + 1 = k) &&
                  allDecidedBelow k hkn ((finInc hkn i0, ksa, loopKSAValCopy hkn s i0 ksa val) :: s.ksaDec) ksa) = true
              · have htr := hkc.2.2.2.2.1 hc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                rw [hs'def]; rw [htr.1]; simp [phaseRank]; omega
              · have hfl := hkc.2.2.2.2.2 (Bool.eq_false_iff.2 hc)
                rw [hs'def]; rw [hfl.1]; simp [phaseRank]
            · rw [hs'def]; rw [hkc.2.1]; exact hcf
            · rw [hs'def]; rw [hkc.2.2.1]; exact hcm
          | drainL23 =>
            have hik : i.val = k - 1 := by rw [hphRun, hph] at hrk; simp [phaseRank] at hrk; exact hrk.symm
            left
            rw [hs'def]; simp only [schedStep, hph]
            cases popFirst _ s.pendingP2P with
            | none => simp [phaseRank, hik, hcf, hcm]
            | some yr => rcases yr with ⟨⟨_, _, _⟩, _⟩; simp [phaseRank, hik, hcf, hcm]
          | loopStep i0 =>
            have hi0 : i0 = i := Fin.ext (by rw [hphRun, hph] at hrk; simp [phaseRank] at hrk; exact hrk)
            subst hi0
            have hnc : ¬ (((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = true) := by
              simp [hcf]
            cases hns : B.nextStep (finInc hkn i0) (s.bState (finInc hkn i0)) with
            | bcastDeliver sender m' nxt =>
              by_cases hself : sender = finInc hkn i0
              · subst hself
                have hstepT : alphaPlusTrace hkn hk N B t =
                    some ⟨finInc hkn i0, .bcastDeliver (finInc hkn i0) m'⟩ := by
                  rw [halphaDef]
                  simp [schedStep, hph, hnc, hns]
                have hm'm : m' = m := by
                  have hdelB : (betaPlusTrace hkn hk N B).steps t =
                      some ⟨finInc hkn i0, .deliver (finInc hkn i0) m'⟩ := by
                    simp [betaPlusTrace, extractBTrace, hstepT, CAMPStep.toBStep, CAMPAction.toBAction]
                  obtain ⟨t_inv', hlt', hinvB'⟩ := hbcVal t (finInc hkn i0) (finInc hkn i0) m' hdelB
                  simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hinvB'
                  obtain ⟨⟨q', a'⟩, hq', hs'⟩ := hinvB'
                  cases a' with
                  | bcastInvoke m'' =>
                    simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
                    obtain ⟨rfl, hmEq⟩ := hs'
                    rw [hmEq] at hq'
                    rcases ih.invoked_selfDel_cover i0 t_inv' m' hlt' hq' with
                      ⟨_, _, hcm'⟩ | ⟨td', htd', hdel'⟩
                    · rw [hcm] at hcm'; injection hcm' with hmEq2; exact hmEq2.symm
                    · have hdB' : (betaPlusTrace hkn hk N B).steps td' =
                          some ⟨finInc hkn i0, .deliver (finInc hkn i0) m'⟩ := by
                        simp [betaPlusTrace, extractBTrace, hdel', CAMPStep.toBStep, CAMPAction.toBAction]
                      have heq := hbcNodup td' t (finInc hkn i0) (finInc hkn i0) (finInc hkn i0) m' hdB' hdelB
                      omega
                  | _ => simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
                subst hm'm
                right; exact ⟨t, Nat.lt_succ_self _, hstepT⟩
              · left
                have hneBeq : (sender == finInc hkn i0) = false := beq_false_of_ne hself
                refine ⟨?_, ?_, ?_⟩
                · rw [hs'def]; simp [schedStep, hph, hcf, hns, hneBeq, phaseRank]
                · rw [hs'def]; simp [schedStep, hph, hcf, hns, hneBeq]
                · rw [hs'def]; simp [schedStep, hph, hcf, hns, hneBeq, hcm]
            | send to _ _ =>
              left
              rw [hs'def]; simp only [schedStep, hph, hcf, hns]
              by_cases hs : (to == finInc hkn i0) = true <;>
                simp [hs, phaseRank, hcm]
            | _ =>
              left
              refine ⟨?_, ?_, ?_⟩
              · rw [hs'def]; simp [schedStep, hph, hcf, hns, phaseRank]
              · rw [hs'def]; simp [schedStep, hph, hcf, hns]
              · rw [hs'def]; simp [schedStep, hph, hcf, hns, hcm]
        · right; exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
    have hDelivAux :
        (∀ i : Fin (k + 1), (deliv' i).Nodup) ∧
        (∀ (i : Fin (k + 1)) (m : BMsg), m ∈ deliv' i → m ∈ s'.postResetInv i) ∧
        (∀ (i : Fin (k + 1)) (m : BMsg), m ∈ deliv' i →
          ∃ td < t + 1, alphaPlusTrace hkn hk N B td = some ⟨finInc hkn i, .bcastDeliver (finInc hkn i) m⟩) ∧
        (∀ i : Fin (k + 1), phaseRank s'.phase = i.val →
          s'.localDel + loopRemPre s' i ≤ ((deliv' i).length : Int)) ∧
        (∀ i : Fin (k + 1), i.val < phaseRank s'.phase → N ≤ (deliv' i).length) := by
      cases hph : s.phase with
      | selfRecv i0 msg =>
        have hdelEq : deliv' = deliv := by rw [hdeliv'def]; simp [trackDelivStep, hph]
        have hs'Spec : s'.phase = .loopStep i0 ∧ s'.localDel = s.localDel ∧
            s'.curSelfDel = s.curSelfDel ∧ s'.curMsg = s.curMsg ∧
            s'.postResetInv = s.postResetInv := by
          rw [hs'def]; simp [schedStep, hph]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i; rw [hdelEq]; exact ih.deliv_nodup i
        · intro i m hm; rw [hdelEq] at hm; rw [hs'Spec.2.2.2.2]; exact ih.deliv_sub_postReset i m hm
        · intro i m hm
          rw [hdelEq] at hm
          obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
          exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
        · intro i hrk
          rw [hs'Spec.1] at hrk
          have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
          subst hi0
          have hrk0 : phaseRank s.phase = i.val := by rw [hph]; rfl
          have hrem : loopRemPre s' i = loopRemPre s i := by
            simp [loopRemPre, hs'Spec.2.2.1, hs'Spec.2.2.2.1, hs'Spec.2.2.2.2]
          rw [hdelEq, hs'Spec.2.1, hrem]
          exact ih.localDel_bound i hrk0
        · intro i hlt
          rw [hs'Spec.1] at hlt
          rw [hdelEq]
          exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
      | drainL23 =>
        have hdelEq : deliv' = deliv := by rw [hdeliv'def]; simp [trackDelivStep, hph]
        have hs'Spec : phaseRank s'.phase = k - 1 ∧ s'.localDel = s.localDel ∧
            s'.curSelfDel = s.curSelfDel ∧ s'.curMsg = s.curMsg ∧
            s'.postResetInv = s.postResetInv := by
          rw [hs'def]; simp only [schedStep, hph]
          cases popFirst _ s.pendingP2P with
          | none => exact ⟨by simp [phaseRank], rfl, rfl, rfl, rfl⟩
          | some yr => rcases yr with ⟨⟨_, _, _⟩, _⟩; exact ⟨by simp [phaseRank], rfl, rfl, rfl, rfl⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i; rw [hdelEq]; exact ih.deliv_nodup i
        · intro i m hm; rw [hdelEq] at hm; rw [hs'Spec.2.2.2.2]; exact ih.deliv_sub_postReset i m hm
        · intro i m hm
          rw [hdelEq] at hm
          obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
          exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
        · intro i hrk
          have hrem : loopRemPre s' i = loopRemPre s i := by
            simp [loopRemPre, hs'Spec.2.2.1, hs'Spec.2.2.2.1, hs'Spec.2.2.2.2]
          rw [hdelEq, hs'Spec.2.1, hrem]
          exact ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank]; rw [hs'Spec.1] at hrk; exact hrk)
        · intro i hlt
          rw [hdelEq]
          exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; rw [hs'Spec.1] at hlt; exact hlt)
      | suffixStep slot =>
        have hdelEq : deliv' = deliv := by rw [hdeliv'def]; simp [trackDelivStep, hph]
        have hrk' : phaseRank s'.phase = k + 1 := by
          rw [hs'def]; simp only [schedStep, hph]
          by_cases he : slot % 2 = 0
          · simp only [he, ↓reduceIte]; split <;> simp [phaseRank]
          · simp only [he, ↓reduceIte]; cases B.nextStep _ _ <;> simp [phaseRank]
        have hprSame : s'.postResetInv = s.postResetInv := by
          rw [hs'def]; simp only [schedStep, hph]
          by_cases he : slot % 2 = 0
          · simp only [he, ↓reduceIte]; split <;> rfl
          · simp only [he, ↓reduceIte]; cases B.nextStep _ _ <;> rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i; rw [hdelEq]; exact ih.deliv_nodup i
        · intro i m hm; rw [hdelEq] at hm; rw [hprSame]; exact ih.deliv_sub_postReset i m hm
        · intro i m hm
          rw [hdelEq] at hm
          obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
          exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
        · intro i hrk; rw [hrk'] at hrk; have := i.isLt; omega
        · intro i _
          rw [hdelEq]
          exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank])
      | suffixKSADecide i0 ksa val ns =>
        have hdelEq : deliv' = deliv := by rw [hdeliv'def]; simp [trackDelivStep, hph]
        have hs'Spec : s'.phase = .suffixStep ns ∧ s'.postResetInv = s.postResetInv := by
          rw [hs'def]; simp [schedStep, hph]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i; rw [hdelEq]; exact ih.deliv_nodup i
        · intro i m hm; rw [hdelEq] at hm; rw [hs'Spec.2]; exact ih.deliv_sub_postReset i m hm
        · intro i m hm
          rw [hdelEq] at hm
          obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
          exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
        · intro i hrk; rw [hs'Spec.1] at hrk; simp [phaseRank] at hrk; have := i.isLt; omega
        · intro i _
          rw [hdelEq]
          exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank])
      | loopKSADecide i0 ksa val =>
        have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
        dsimp only at hkc
        let w := loopKSAValCopy hkn s i0 ksa val
        let cond := decide (i0.val + 1 = k) &&
          allDecidedBelow k hkn ((finInc hkn i0, ksa, w) :: s.ksaDec) ksa
        have hdelEq : deliv' = if cond = true then setAt deliv i0 [] else deliv := by
          rw [hdeliv'def]; dsimp only [trackDelivStep]
          rw [hph]
          rfl
        by_cases hc : cond = true
        · have htr := hkc.2.2.2.2.1 hc
          simp only [hc, ↓reduceIte] at hdelEq
          dsimp only [cond] at hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i
            rw [hdelEq]
            by_cases hij : i = i0
            · subst hij; simp [setAt_self]
            · simp only [setAt_ne _ _ hij]; exact ih.deliv_nodup i
          · intro i m hm
            rw [hdelEq] at hm
            rw [hs'def, htr.2.2]
            by_cases hij : i = i0
            · subst hij; simp [setAt_self] at hm
            · simp only [setAt_ne _ _ hij] at hm ⊢
              exact ih.deliv_sub_postReset i m hm
          · intro i m hm
            rw [hdelEq] at hm
            by_cases hij : i = i0
            · subst hij; simp [setAt_self] at hm
            · simp only [setAt_ne _ _ hij] at hm
              obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
              exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
          · intro i hrk
            rw [hs'def, htr.1] at hrk
            simp only [phaseRank] at hrk
            have hij : i = i0 := Fin.ext (by omega)
            subst hij
            rw [hdelEq, setAt_self, hs'def, htr.2.1]
            simp only [List.length_nil]
            dsimp only [loopRemPre]
            rw [hkc.2.1, hkc.2.2.1]
            cases hcf : s.curSelfDel
            · obtain ⟨cm, hcm, _⟩ := ih.curSelfDel_false_some hcf
              rw [hcm, htr.2.2, setAt_self]
              simp
            · simp
          · intro i hlt
            rw [hs'def, htr.1] at hlt
            simp only [phaseRank] at hlt
            have hne : i ≠ i0 := fun he => by subst he; omega
            rw [hdelEq, setAt_ne _ _ hne]
            exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; omega)
        · have hcf : cond = false := Bool.eq_false_iff.2 hc
          have hfl := hkc.2.2.2.2.2 hcf
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hdelEq
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i; rw [hdelEq]; exact ih.deliv_nodup i
          · intro i m hm; rw [hdelEq] at hm; rw [hs'def, hfl.2.2]; exact ih.deliv_sub_postReset i m hm
          · intro i m hm
            rw [hdelEq] at hm
            obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
            exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
          · intro i hrk
            rw [hs'def, hfl.1] at hrk
            have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
            subst hi0
            have hrem : loopRemPre s' i = loopRemPre s i := by
              rw [hs'def]; simp [loopRemPre, hkc.2.1, hkc.2.2.1, hfl.2.2]
            have hl_eq : s'.localDel = s.localDel := by rw [hs'def]; exact hfl.2.1
            rw [hdelEq, hl_eq, hrem]
            exact ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
          · intro i hlt
            rw [hs'def, hfl.1] at hlt
            rw [hdelEq]
            exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
      | loopStep i0 =>
        by_cases hc : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = true
        · have hdelEq : deliv' = deliv := by
            rw [hdeliv'def]; simp [trackDelivStep, hph, hc]
          have hc' := hc
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc'
          by_cases hn : s.localDel < (N : Int)
          · have hs'Spec : s'.phase = .loopStep i0 ∧ s'.localDel = s.localDel ∧
                s'.curSelfDel = false ∧ s'.curMsg = some ⟨s.nextBId, 0⟩ ∧
                s'.postResetInv = setAt s.postResetInv i0 (s.postResetInv i0 ++ [⟨s.nextBId, 0⟩]) := by
              rw [hs'def]; simp [schedStep, hph, hc, hn]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i; rw [hdelEq]; exact ih.deliv_nodup i
            · intro i m hm
              rw [hdelEq] at hm
              rw [hs'Spec.2.2.2.2]
              by_cases hij : i = i0
              · subst hij; rw [setAt_self]
                exact List.mem_append.2 (Or.inl (ih.deliv_sub_postReset i m hm))
              · rw [setAt_ne _ _ hij]; exact ih.deliv_sub_postReset i m hm
            · intro i m hm
              rw [hdelEq] at hm
              obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
              exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
            · intro i hrk
              rw [hs'Spec.1] at hrk
              have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
              subst hi0
              have hrem' : loopRemPre s' i = 0 := by
                simp [loopRemPre, hs'Spec.2.2.1, hs'Spec.2.2.2.1, hs'Spec.2.2.2.2, setAt_self]
              have hrem : loopRemPre s i = 0 := by simp [loopRemPre, hc'.2]
              rw [hdelEq, hs'Spec.2.1, hrem']
              have hb := ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
              rwa [hrem] at hb
            · intro i hlt
              rw [hs'Spec.1] at hlt
              rw [hdelEq]
              exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
          · have hs'Spec : ((∃ i1, i1.val = i0.val + 1 ∧ s'.phase = .loopStep i1) ∨
                  s'.phase = .suffixStep 0) ∧
                s'.localDel = 0 ∧ s'.curSelfDel = true ∧ s'.curMsg = none ∧
                s'.postResetInv = s.postResetInv := by
              rw [hs'def]; simp only [schedStep, hph, hc, ↓reduceIte, hn]
              by_cases hl : i0.val + 1 < k + 1
              · simp [hl]
              · simp [hl]
            have hgeN : N ≤ (deliv i0).length := by
              have hb := ih.localDel_bound i0 (by rw [hphRun, hph]; simp [phaseRank])
              have hrem : loopRemPre s i0 = 0 := by simp [loopRemPre, hc'.2]
              rw [hrem] at hb
              have hloc : (runSchedState hkn hk N B t).localDel = s.localDel := rfl
              rw [hloc] at hb
              dsimp only [deliv] at hb ⊢
              omega
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i; rw [hdelEq]; exact ih.deliv_nodup i
            · intro i m hm; rw [hdelEq] at hm; rw [hs'Spec.2.2.2.2]; exact ih.deliv_sub_postReset i m hm
            · intro i m hm
              rw [hdelEq] at hm
              obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
              exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
            · intro i _
              have hrem' : loopRemPre s' i = 0 := by simp [loopRemPre, hs'Spec.2.2.1]
              rw [hdelEq, hs'Spec.2.1, hrem']; omega
            · intro i hlt
              rw [hdelEq]
              by_cases hlt0 : i.val < i0.val
              · exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; exact hlt0)
              · by_cases heq0 : i.val = i0.val
                · have hii : i = i0 := Fin.ext heq0
                  subst hii; exact hgeN
                · rcases hs'Spec.1 with ⟨i1, hi1, hph1⟩ | hphS
                  · rw [hph1] at hlt; simp [phaseRank] at hlt; omega
                  · rw [hphS] at hlt; simp [phaseRank] at hlt
                    have := i0.isLt; have := i.isLt
                    rw [hs'def] at hphS
                    simp only [schedStep, hph, hc, ↓reduceIte, hn] at hphS
                    by_cases hl : i0.val + 1 < k + 1
                    · simp [hl] at hphS
                    · omega
        · have hcF : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = false :=
            Bool.eq_false_iff.2 hc
          cases hns : B.nextStep (finInc hkn i0) (s.bState (finInc hkn i0)) with
          | idle =>
            have hdelEq : deliv' = deliv := by
              rw [hdeliv'def]; simp [trackDelivStep, hph, hcF, hns]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i; rw [hdelEq]; exact ih.deliv_nodup i
            · intro i m hm
              rw [hdelEq] at hm
              have hpr : s'.postResetInv = s.postResetInv := by rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hpr]; exact ih.deliv_sub_postReset i m hm
            · intro i m hm
              rw [hdelEq] at hm
              obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
              exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
            · intro i hrk
              have hs'Spec : s'.phase = .loopStep i0 ∧ s'.localDel = s.localDel ∧
                  s'.curSelfDel = s.curSelfDel ∧ s'.curMsg = s.curMsg ∧
                  s'.postResetInv = s.postResetInv := by
                rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hs'Spec.1] at hrk
              have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
              subst hi0
              have hrem : loopRemPre s' i = loopRemPre s i := by
                simp [loopRemPre, hs'Spec.2.2.1, hs'Spec.2.2.2.1, hs'Spec.2.2.2.2]
              rw [hdelEq, hs'Spec.2.1, hrem]
              exact ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
            · intro i hlt
              have hph' : s'.phase = .loopStep i0 := by rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hph'] at hlt; rw [hdelEq]
              exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
          | internal _ =>
            have hdelEq : deliv' = deliv := by
              rw [hdeliv'def]; simp [trackDelivStep, hph, hcF, hns]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i; rw [hdelEq]; exact ih.deliv_nodup i
            · intro i m hm
              rw [hdelEq] at hm
              have hpr : s'.postResetInv = s.postResetInv := by rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hpr]; exact ih.deliv_sub_postReset i m hm
            · intro i m hm
              rw [hdelEq] at hm
              obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
              exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
            · intro i hrk
              have hs'Spec : s'.phase = .loopStep i0 ∧ s'.localDel = s.localDel ∧
                  s'.curSelfDel = s.curSelfDel ∧ s'.curMsg = s.curMsg ∧
                  s'.postResetInv = s.postResetInv := by
                rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hs'Spec.1] at hrk
              have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
              subst hi0
              have hrem : loopRemPre s' i = loopRemPre s i := by
                simp [loopRemPre, hs'Spec.2.2.1, hs'Spec.2.2.2.1, hs'Spec.2.2.2.2]
              rw [hdelEq, hs'Spec.2.1, hrem]
              exact ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
            · intro i hlt
              have hph' : s'.phase = .loopStep i0 := by rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hph'] at hlt; rw [hdelEq]
              exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
          | bcastReturn _ _ =>
            have hdelEq : deliv' = deliv := by
              rw [hdeliv'def]; simp [trackDelivStep, hph, hcF, hns]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i; rw [hdelEq]; exact ih.deliv_nodup i
            · intro i m hm
              rw [hdelEq] at hm
              have hpr : s'.postResetInv = s.postResetInv := by rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hpr]; exact ih.deliv_sub_postReset i m hm
            · intro i m hm
              rw [hdelEq] at hm
              obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
              exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
            · intro i hrk
              have hs'Spec : s'.phase = .loopStep i0 ∧ s'.localDel = s.localDel ∧
                  s'.curSelfDel = s.curSelfDel ∧ s'.curMsg = s.curMsg ∧
                  s'.postResetInv = s.postResetInv := by
                rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hs'Spec.1] at hrk
              have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
              subst hi0
              have hrem : loopRemPre s' i = loopRemPre s i := by
                simp [loopRemPre, hs'Spec.2.2.1, hs'Spec.2.2.2.1, hs'Spec.2.2.2.2]
              rw [hdelEq, hs'Spec.2.1, hrem]
              exact ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
            · intro i hlt
              have hph' : s'.phase = .loopStep i0 := by rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hph'] at hlt; rw [hdelEq]
              exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
          | ksaPropose ksa val _ =>
            have hdelEq : deliv' = deliv := by
              rw [hdeliv'def]; simp [trackDelivStep, hph, hcF, hns]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i; rw [hdelEq]; exact ih.deliv_nodup i
            · intro i m hm
              rw [hdelEq] at hm
              have hpr : s'.postResetInv = s.postResetInv := by rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hpr]; exact ih.deliv_sub_postReset i m hm
            · intro i m hm
              rw [hdelEq] at hm
              obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
              exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
            · intro i hrk
              have hs'Spec : s'.phase = .loopKSADecide i0 ksa val ∧ s'.localDel = s.localDel ∧
                  s'.curSelfDel = s.curSelfDel ∧ s'.curMsg = s.curMsg ∧
                  s'.postResetInv = s.postResetInv := by
                rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hs'Spec.1] at hrk
              have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
              subst hi0
              have hrem : loopRemPre s' i = loopRemPre s i := by
                simp [loopRemPre, hs'Spec.2.2.1, hs'Spec.2.2.2.1, hs'Spec.2.2.2.2]
              rw [hdelEq, hs'Spec.2.1, hrem]
              exact ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
            · intro i hlt
              have hph' : s'.phase = .loopKSADecide i0 ksa val := by
                rw [hs'def]; simp [schedStep, hph, hcF, hns]
              rw [hph'] at hlt; rw [hdelEq]
              exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
          | send to pay _ =>
            have hdelEq : deliv' = deliv := by
              rw [hdeliv'def]; simp [trackDelivStep, hph, hcF, hns]
            have hs'Spec : (s'.phase = .selfRecv i0 ⟨s.nextP2PId, pay⟩ ∨ s'.phase = .loopStep i0) ∧
                s'.localDel = s.localDel ∧ s'.curSelfDel = s.curSelfDel ∧
                s'.curMsg = s.curMsg ∧ s'.postResetInv = s.postResetInv := by
              rw [hs'def]; simp only [schedStep, hph, hcF, Bool.false_eq_true, ↓reduceIte, hns]
              by_cases hs : (to == finInc hkn i0) = true
              · simp [hs]
              · simp [hs]
            have hrkEq : phaseRank s'.phase = i0.val := by
              rcases hs'Spec.1 with h1 | h1 <;> simp [h1, phaseRank]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i; rw [hdelEq]; exact ih.deliv_nodup i
            · intro i m hm; rw [hdelEq] at hm; rw [hs'Spec.2.2.2.2]; exact ih.deliv_sub_postReset i m hm
            · intro i m hm
              rw [hdelEq] at hm
              obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m hm
              exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
            · intro i hrk
              rw [hrkEq] at hrk
              have hi0 : i = i0 := Fin.ext hrk.symm
              subst hi0
              have hrem : loopRemPre s' i = loopRemPre s i := by
                simp [loopRemPre, hs'Spec.2.2.1, hs'Spec.2.2.2.1, hs'Spec.2.2.2.2]
              rw [hdelEq, hs'Spec.2.1, hrem]
              exact ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
            · intro i hlt
              rw [hrkEq] at hlt; rw [hdelEq]
              exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; exact hlt)
          | bcastDeliver sender m _ =>
            by_cases hself : sender = finInc hkn i0
            · subst hself
              have hstepT : alphaPlusTrace hkn hk N B t =
                  some ⟨finInc hkn i0, .bcastDeliver (finInc hkn i0) m⟩ := by
                rw [halphaDef]; simp [schedStep, hph, hcF, hns]
              have hdelB : (betaPlusTrace hkn hk N B).steps t =
                  some ⟨finInc hkn i0, .deliver (finInc hkn i0) m⟩ := by
                simp [betaPlusTrace, extractBTrace, hstepT, CAMPStep.toBStep, CAMPAction.toBAction]
              obtain ⟨t_inv, hltInv, hinvB⟩ := hbcVal t (finInc hkn i0) (finInc hkn i0) m hdelB
              simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at hinvB
              have hinvOrig : alphaPlusTrace hkn hk N B t_inv = some ⟨finInc hkn i0, .bcastInvoke m⟩ := by
                obtain ⟨⟨q', a'⟩, hq', hs'⟩ := hinvB
                cases a' with
                | bcastInvoke m'' =>
                  simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
                  obtain ⟨rfl, hmEq⟩ := hs'
                  simpa [hmEq] using hq'
                | _ => simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs'
              have hcurFalse : s.curSelfDel = false := by
                by_cases hcs : s.curSelfDel = false
                · exact hcs
                · exfalso
                  have hct : s.curSelfDel = true := match hcs' : s.curSelfDel with
                    | true => rfl
                    | false => absurd hcs' hcs
                  rcases ih.invoked_selfDel_cover i0 t_inv m hltInv hinvOrig with
                    ⟨_, hcf', _⟩ | ⟨td', htd', hdel'⟩
                  · rw [hct] at hcf'; cases hcf'
                  · have hdB' : (betaPlusTrace hkn hk N B).steps td' =
                        some ⟨finInc hkn i0, .deliver (finInc hkn i0) m⟩ := by
                      simp [betaPlusTrace, extractBTrace, hdel', CAMPStep.toBStep, CAMPAction.toBAction]
                    have heq := hbcNodup td' t (finInc hkn i0) (finInc hkn i0) (finInc hkn i0) m hdB' hdelB
                    omega
              have hcurMsg : s.curMsg = some m := by
                rcases ih.invoked_selfDel_cover i0 t_inv m hltInv hinvOrig with
                  ⟨_, _, hcm'⟩ | ⟨td', htd', hdel'⟩
                · exact hcm'
                · have hdB' : (betaPlusTrace hkn hk N B).steps td' =
                      some ⟨finInc hkn i0, .deliver (finInc hkn i0) m⟩ := by
                    simp [betaPlusTrace, extractBTrace, hdel', CAMPStep.toBStep, CAMPAction.toBAction]
                  have heq := hbcNodup td' t (finInc hkn i0) (finInc hkn i0) (finInc hkn i0) m hdB' hdelB
                  omega
              have hs'Spec : s'.phase = .loopStep i0 ∧ s'.localDel = s.localDel + 1 ∧
                  s'.curSelfDel = true ∧ s'.curMsg = s.curMsg ∧ s'.postResetInv = s.postResetInv := by
                rw [hs'def]; simp [schedStep, hph, hcF, hns, hcurMsg]
              by_cases hmMem : m ∈ s.postResetInv i0
              · have hdelEq : deliv' = setAt deliv i0 (m :: deliv i0) := by
                  rw [hdeliv'def]; simp [trackDelivStep, hph, hcF, hns, hmMem]
                have hmNotIn : m ∉ deliv i0 := by
                  intro hmem
                  obtain ⟨td', htd', hdel'⟩ := ih.deliv_selfDel i0 m hmem
                  have hdB' : (betaPlusTrace hkn hk N B).steps td' =
                      some ⟨finInc hkn i0, .deliver (finInc hkn i0) m⟩ := by
                    simp [betaPlusTrace, extractBTrace, hdel', CAMPStep.toBStep, CAMPAction.toBAction]
                  have heq := hbcNodup td' t (finInc hkn i0) (finInc hkn i0) (finInc hkn i0) m hdB' hdelB
                  omega
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · intro i
                  rw [hdelEq]
                  by_cases hij : i = i0
                  · subst hij; rw [setAt_self]; exact List.nodup_cons.2 ⟨hmNotIn, ih.deliv_nodup _⟩
                  · rw [setAt_ne _ _ hij]; exact ih.deliv_nodup i
                · intro i x hx
                  rw [hdelEq] at hx; rw [hs'Spec.2.2.2.2]
                  by_cases hij : i = i0
                  · subst hij; rw [setAt_self] at hx
                    cases List.mem_cons.1 hx with
                    | inl h => subst h; exact hmMem
                    | inr h => exact ih.deliv_sub_postReset i x h
                  · rw [setAt_ne _ _ hij] at hx; exact ih.deliv_sub_postReset i x hx
                · intro i x hx
                  rw [hdelEq] at hx
                  by_cases hij : i = i0
                  · subst hij; rw [setAt_self] at hx
                    cases List.mem_cons.1 hx with
                    | inl h => subst h; exact ⟨t, Nat.lt_succ_self _, hstepT⟩
                    | inr h =>
                      obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i x h
                      exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
                  · rw [setAt_ne _ _ hij] at hx
                    obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i x hx
                    exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
                · intro i hrk
                  rw [hs'Spec.1] at hrk
                  have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
                  subst hi0
                  have hb := ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
                  have hrem : loopRemPre s i = 0 := by simp [loopRemPre, hcurFalse, hcurMsg, hmMem]
                  have hrem' : loopRemPre s' i = 0 := by simp [loopRemPre, hs'Spec.2.2.1]
                  rw [hrem] at hb
                  rw [hdelEq, setAt_self, hs'Spec.2.1, hrem', List.length_cons]
                  have hloc : (runSchedState hkn hk N B t).localDel = s.localDel := rfl
                  rw [hloc] at hb
                  dsimp only [deliv] at hb ⊢
                  omega
                · intro i hlt
                  rw [hs'Spec.1] at hlt
                  have hne : i ≠ i0 := fun he => by subst he; simp [phaseRank] at hlt
                  rw [hdelEq, setAt_ne _ _ hne]
                  exact ih.finished_deliv_ge i (by
                    rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
              · have hdelEq : deliv' = deliv := by
                  rw [hdeliv'def]; simp [trackDelivStep, hph, hcF, hns, hmMem]
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · intro i; rw [hdelEq]; exact ih.deliv_nodup i
                · intro i x hx; rw [hdelEq] at hx; rw [hs'Spec.2.2.2.2]; exact ih.deliv_sub_postReset i x hx
                · intro i x hx
                  rw [hdelEq] at hx
                  obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i x hx
                  exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
                · intro i hrk
                  rw [hs'Spec.1] at hrk
                  have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
                  subst hi0
                  have hb := ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
                  have hrem : loopRemPre s i = 1 := by simp [loopRemPre, hcurFalse, hcurMsg, hmMem]
                  have hrem' : loopRemPre s' i = 0 := by simp [loopRemPre, hs'Spec.2.2.1]
                  rw [hrem] at hb
                  rw [hdelEq, hs'Spec.2.1, hrem']
                  have hloc : (runSchedState hkn hk N B t).localDel = s.localDel := rfl
                  rw [hloc] at hb
                  dsimp only [deliv] at hb ⊢
                  omega
                · intro i hlt
                  rw [hs'Spec.1] at hlt
                  rw [hdelEq]
                  exact ih.finished_deliv_ge i (by
                    rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
            · have hneBeq : (sender == finInc hkn i0) = false := beq_false_of_ne hself
              have hdelEq : deliv' = deliv := by
                rw [hdeliv'def]; simp [trackDelivStep, hph, hcF, hns, hneBeq]
              have hs'Spec : s'.phase = .loopStep i0 ∧ s'.localDel = s.localDel ∧
                  s'.curSelfDel = s.curSelfDel ∧ s'.curMsg = s.curMsg ∧
                  s'.postResetInv = s.postResetInv := by
                rw [hs'def]; simp [schedStep, hph, hcF, hns, hneBeq]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro i; rw [hdelEq]; exact ih.deliv_nodup i
              · intro i m' hm'; rw [hdelEq] at hm'; rw [hs'Spec.2.2.2.2]; exact ih.deliv_sub_postReset i m' hm'
              · intro i m' hm'
                rw [hdelEq] at hm'
                obtain ⟨td, htd, hdel⟩ := ih.deliv_selfDel i m' hm'
                exact ⟨td, Nat.lt_trans htd (Nat.lt_succ_self _), hdel⟩
              · intro i hrk
                rw [hs'Spec.1] at hrk
                have hi0 : i = i0 := Fin.ext (by simp [phaseRank] at hrk; exact hrk.symm)
                subst hi0
                have hrem : loopRemPre s' i = loopRemPre s i := by
                  simp [loopRemPre, hs'Spec.2.2.1, hs'Spec.2.2.2.1, hs'Spec.2.2.2.2]
                rw [hdelEq, hs'Spec.2.1, hrem]
                exact ih.localDel_bound i (by rw [hphRun, hph]; simp [phaseRank])
              · intro i hlt
                rw [hs'Spec.1] at hlt
                rw [hdelEq]
                exact ih.finished_deliv_ge i (by rw [hphRun, hph]; simp [phaseRank]; simp [phaseRank] at hlt; exact hlt)
    exact ⟨hdrEmpty, hnoDrain_inv_lt, hprNodup, hFalseSome, hInvCover,
      hDelivAux.1, hDelivAux.2.1, hDelivAux.2.2.1, hDelivAux.2.2.2.1, hDelivAux.2.2.2.2⟩

/-- Selected post-reset message `(j, s) ↦ (trackDeliv ... tS j)[s]` at `firstSuffixTick`, guaranteed to
exist in `postResetInv`, invoked after the last reset, self-delivered, and returned prior to
`firstSuffixTick`. -/
noncomputable def nSoloMsg {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B)
    (j : Fin (k + 1)) (s : Fin N) : BMsg :=
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let l := trackDeliv hkn hk N B tS j
  have hlen : N ≤ l.length := by
    have hadm := alphaPlus_admissible hkn hk N Spec B himpl
    have hinv := runSchedState_loopPostInv hkn hk N B himpl.1
      (Spec.bc_validity _ hadm.2) (Spec.bc_no_duplication _ hadm.2) tS
    have hphS := firstSuffixTick_spec hkn hk N Spec B himpl
    exact hinv.finished_deliv_ge j (by simp [tS, hphS, phaseRank])
  l[s.val]'(Nat.lt_of_lt_of_le s.isLt hlen)

private theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    exfalso
    have hmem : (x :: xs)[j + 1]'hj ∈ xs := List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    rw [← heq] at hmem
    exact (List.nodup_cons.1 hnd).1 hmem
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    exfalso
    have hmem : (x :: xs)[i + 1]'hi ∈ xs := List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
    rw [heq] at hmem
    exact (List.nodup_cons.1 hnd).1 hmem
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq =>
    congrArg Nat.succ (nodup_getElem_inj (List.nodup_cons.1 hnd).2
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/-- Comprehensive properties of `nSoloMsg`: pairwise distinctness across `(j, s)`, invocation in
`.loopStep j` (after `tR` when `j = k - 1`), self-delivery before `firstSuffixTick`, and return
before `firstSuffixTick`. -/
theorem nSoloMsg_spec {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) :
    let tS := firstSuffixTick hkn hk N Spec B himpl
    (∀ j₁ s₁ j₂ s₂, nSoloMsg hkn hk N Spec B himpl j₁ s₁ = nSoloMsg hkn hk N Spec B himpl j₂ s₂ →
      j₁ = j₂ ∧ s₁ = s₂) ∧
    (∀ (j : Fin (k + 1)) (s : Fin N),
      ∃ t_inv < tS,
        (runSchedState hkn hk N B t_inv).phase = .loopStep j ∧
        alphaPlusTrace hkn hk N B t_inv =
          some ⟨finInc hkn j, .bcastInvoke (nSoloMsg hkn hk N Spec B himpl j s)⟩ ∧
        (j.val = k - 1 → ∀ tR, (runSchedState hkn hk N B tS).lastResetEndTick = some tR → tR ≤ t_inv)) ∧
    (∀ (j : Fin (k + 1)) (s : Fin N),
      ∃ td < tS,
        phaseRank (runSchedState hkn hk N B td).phase ≤ j.val ∧
        alphaPlusTrace hkn hk N B td =
          some ⟨finInc hkn j, .bcastDeliver (finInc hkn j) (nSoloMsg hkn hk N Spec B himpl j s)⟩) ∧
    (∀ (j : Fin (k + 1)) (s : Fin N),
      ∃ t_ret < tS,
        alphaPlusTrace hkn hk N B t_ret =
          some ⟨finInc hkn j, .bcastReturn (nSoloMsg hkn hk N Spec B himpl j s)⟩) := by
  have hsafe := himpl.1
  have hadm := alphaPlus_admissible hkn hk N Spec B himpl
  let tS := firstSuffixTick hkn hk N Spec B himpl
  have hphS : (runSchedState hkn hk N B tS).phase = .suffixStep 0 :=
    firstSuffixTick_spec hkn hk N Spec B himpl
  have hinv := runSchedState_loopPostInv hkn hk N B hsafe
    (Spec.bc_validity _ hadm.2) (Spec.bc_no_duplication _ hadm.2) tS
  have hmem : ∀ (j : Fin (k + 1)) (s : Fin N),
      nSoloMsg hkn hk N Spec B himpl j s ∈ trackDeliv hkn hk N B tS j := by
    intro j s
    dsimp only [nSoloMsg]
    exact List.getElem_mem _
  have hInvAll : ∀ (j : Fin (k + 1)) (s : Fin N),
      ∃ t_inv < tS,
        (runSchedState hkn hk N B t_inv).phase = .loopStep j ∧
        alphaPlusTrace hkn hk N B t_inv =
          some ⟨finInc hkn j, .bcastInvoke (nSoloMsg hkn hk N Spec B himpl j s)⟩ ∧
        (j.val = k - 1 → ∀ tR, (runSchedState hkn hk N B tS).lastResetEndTick = some tR → tR ≤ t_inv) := by
    intro j s
    exact hinv.postReset_inv_spec j _ (hinv.deliv_sub_postReset j _ (hmem j s))
  have hInj : ∀ j₁ s₁ j₂ s₂,
      nSoloMsg hkn hk N Spec B himpl j₁ s₁ = nSoloMsg hkn hk N Spec B himpl j₂ s₂ →
      j₁ = j₂ ∧ s₁ = s₂ := by
    intro j₁ s₁ j₂ s₂ heq
    obtain ⟨t₁, _, hph₁, hi₁, _⟩ := hInvAll j₁ s₁
    obtain ⟨t₂, _, hph₂, hi₂, _⟩ := hInvAll j₂ s₂
    rw [heq] at hi₁
    have hteq : t₁ = t₂ := alphaPlus_bcastInvoke_unique hkn hk N B hsafe hi₁ hi₂
    subst hteq
    rw [hph₁] at hph₂; injection hph₂ with hj
    subst hj
    have hnd := hinv.deliv_nodup j₁
    have hlen₁ : N ≤ (trackDeliv hkn hk N B tS j₁).length :=
      hinv.finished_deliv_ge j₁ (by simp [tS, hphS, phaseRank])
    have hget : (trackDeliv hkn hk N B tS j₁)[s₁.val]'(Nat.lt_of_lt_of_le s₁.isLt hlen₁) =
        (trackDeliv hkn hk N B tS j₁)[s₂.val]'(Nat.lt_of_lt_of_le s₂.isLt hlen₁) := heq
    have hsval : s₁.val = s₂.val := nodup_getElem_inj hnd _ _ hget
    exact ⟨rfl, Fin.ext hsval⟩
  have hDelAll : ∀ (j : Fin (k + 1)) (s : Fin N),
      ∃ td < tS,
        phaseRank (runSchedState hkn hk N B td).phase ≤ j.val ∧
        alphaPlusTrace hkn hk N B td =
          some ⟨finInc hkn j, .bcastDeliver (finInc hkn j) (nSoloMsg hkn hk N Spec B himpl j s)⟩ := by
    intro j s
    obtain ⟨td, htd, hdel⟩ := hinv.deliv_selfDel j _ (hmem j s)
    have hrk := phaseRank_le_k_before_firstSuffixTick hkn hk N Spec B himpl htd
    have hbd := step_proc_cases_before_suffix hkn hk N B hrk hdel
    have hrkLe : phaseRank (runSchedState hkn hk N B td).phase ≤ j.val := by
      rcases hbd with ⟨_, _, _, hact⟩ | ⟨i, hi, hp⟩
      · cases hact
      · have hij := finInc_inj hkn hp; subst hij; omega
    exact ⟨td, htd, hrkLe, hdel⟩
  have hRetAll : ∀ (j : Fin (k + 1)) (s : Fin N),
      ∃ t_ret < tS,
        alphaPlusTrace hkn hk N B t_ret =
          some ⟨finInc hkn j, .bcastReturn (nSoloMsg hkn hk N Spec B himpl j s)⟩ := by
    intro j s
    obtain ⟨t_inv, hlt, _, hi, _⟩ := hInvAll j s
    have c1 := (runSchedState_summary hkn hk N B hsafe t_inv).bcastInvoke_spec
      (finInc hkn j) (nSoloMsg hkn hk N Spec B himpl j s) hi
    have hopenS : (runSchedState hkn hk N B tS).openInv (finInc hkn j) = none := by
      have hpv := (runSchedState_inv hkn hk N B hsafe tS).phase_inv
      rw [hphS] at hpv
      exact hpv (finInc hkn j)
    have hne : (runSchedState hkn hk N B tS).openInv (finInc hkn j) ≠
        some (nSoloMsg hkn hk N Spec B himpl j s) := by rw [hopenS]; simp
    obtain ⟨t_ret, _, hretLt, hret⟩ :=
      openInv_ivt_ret hkn hk N B hsafe (by omega : t_inv + 1 ≤ tS) c1.2.2.2 hne
    exact ⟨t_ret, hretLt, hret⟩
  exact ⟨hInj, hInvAll, hDelAll, hRetAll⟩

end LoopPostInvariants

/-! ## Section 2: `Definition 4` Trace `γ_j^+` and Full Admissibility (`[E2]`, `[E3]`) -/

section GammaPlusTrace

/-- Local solo continuation state past `firstSuffixTick` for process `p_j` in `γ_j^+`. -/
structure SoloSuffixState (n : Nat) (State : Type) where
  -- Current `BImpl` local state of process `p_j`.
  st : State
  -- Next fresh P2P message ID strictly above `runSchedState.nextP2PId` at `tS`.
  nextP2PId : Nat
  -- FIFO queue of self-addressed P2P messages awaiting delivery at `p_j`.
  pendingSelf : List (Fin n × P2PMsg)
  -- Alternating tick parity: `false` drains `pendingSelf`, `true` executes `B.nextStep`.
  parity : Bool
  -- Pending `(ksa, val)` awaiting immediate `ksaDecide` on the next tick.
  pendingKSADec : Option (Nat × Nat)

/-- Initial `SoloSuffixState` extracted from `runSchedState` at `tS` for `p_j`. -/
def initSoloSuffix {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    (tS : Nat) (j : Fin (k + 1)) : SoloSuffixState n B.State where
  st := (runSchedState hkn hk N B tS).bState (finInc hkn j)
  nextP2PId := (runSchedState hkn hk N B tS).nextP2PId
  pendingSelf := []
  parity := false
  pendingKSADec := none

/-- Single deterministic step of the fair solo continuation for `p_j` in `γ_j^+`. -/
def soloStep (n : Nat) (B : BImpl n) (p : Fin n) (ss : SoloSuffixState n B.State) :
    SoloSuffixState n B.State × Option (CAMPStep n) :=
  match ss.pendingKSADec with
  | some (ksa, val) =>
    ({ ss with
        st := B.onKSADecide p ss.st ksa val
        pendingKSADec := none
        parity := false },
      some ⟨p, .ksaDecide ksa val⟩)
  | none =>
    if ss.parity = false then
      match ss.pendingSelf with
      | [] => ({ ss with parity := true }, none)
      | (ps, msg) :: rest =>
        ({ ss with
            st := B.onReceive p ss.st ps msg
            pendingSelf := rest
            parity := true },
          some ⟨p, .receive ps msg⟩)
    else
      match B.nextStep p ss.st with
      | .idle => ({ ss with parity := false }, some ⟨p, .localStep⟩)
      | .internal nxt => ({ ss with st := nxt, parity := false }, some ⟨p, .localStep⟩)
      | .send to pay nxt =>
        let msg : P2PMsg := ⟨ss.nextP2PId, pay⟩
        let ss1 := { ss with st := nxt, nextP2PId := ss.nextP2PId + 1, parity := false }
        if to == p then
          ({ ss1 with pendingSelf := ss.pendingSelf ++ [(p, msg)] }, some ⟨p, .send to msg⟩)
        else
          (ss1, some ⟨p, .send to msg⟩)
      | .ksaPropose ksa val nxt =>
        ({ ss with st := nxt, pendingKSADec := some (ksa, val) }, some ⟨p, .ksaPropose ksa val⟩)
      | .bcastDeliver sender m nxt =>
        ({ ss with st := nxt, parity := false }, some ⟨p, .bcastDeliver sender m⟩)
      | .bcastReturn m nxt =>
        ({ ss with st := nxt, parity := false }, some ⟨p, .bcastReturn m⟩)

/-- Execute `d` steps of `soloStep` starting from `initSoloSuffix`. -/
def runSoloSuffix {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    (tS : Nat) (j : Fin (k + 1)) : Nat → SoloSuffixState n B.State
  | 0 => initSoloSuffix hkn hk N B tS j
  | d + 1 => (soloStep n B (finInc hkn j) (runSoloSuffix hkn hk N B tS j d)).1

/-- Repaired `Definition 4` execution `γ_j^+` parameterized by `tS` and `oReset`: keeps
`keepPrefixStep` of `alphaPlusTrace` before `tS`, and continues solo on `p_j` from `tS` onward. -/
def gammaPlusFrom {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    (tS : Nat) (oReset : Option Nat) (j : Fin (k + 1)) : CAMPTrace n :=
  fun t =>
    if t < tS then
      match alphaPlusTrace hkn hk N B t with
      | none => none
      | some stp => if keepPrefixStep hkn hk j oReset t stp then some stp else none
    else
      (soloStep n B (finInc hkn j) (runSoloSuffix hkn hk N B tS j (t - tS))).2

/-- Canonical **Definition 4** execution `γ_{k,N,B,B,j}^+` at `tS := firstSuffixTick`. -/
noncomputable def gammaPlusTrace {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (Spec : BroadcastSpec n BMsg) (B : BImpl n)
    (himpl : ImplementsBroadcast (k := k) Spec B) (j : Fin (k + 1)) : CAMPTrace n :=
  let tS := firstSuffixTick hkn hk N Spec B himpl
  let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
  gammaPlusFrom hkn hk N B tS oReset j

/-- Relates `lastResetEndTick` at `.suffixStep 0` to all prior `.drainL23` phases and
post-reset `k`-SA copy decisions during ticks `< tS`. -/
theorem prefix_reset_cover {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {tS : Nat}
    (hphS : (runSchedState hkn hk N B tS).phase = .suffixStep 0)
    (hrkLe : ∀ t < tS, phaseRank (runSchedState hkn hk N B t).phase ≤ k) :
    let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
    (oReset = none →
      (∀ t ≤ tS, (runSchedState hkn hk N B t).phase ≠ .drainL23) ∧
      (∀ t < tS, ∀ ksa, allDecidedBelow k hkn (runSchedState hkn hk N B t).ksaDec ksa = false)) ∧
    (∀ tR, oReset = some tR →
      tR ≤ tS ∧ tR > 0 ∧
      (∀ t ≤ tS, (runSchedState hkn hk N B t).phase = .drainL23 → t < tR) ∧
      (∀ t < tS, ∀ ksa, phaseRank (runSchedState hkn hk N B t).phase = k →
        allDecidedBelow k hkn (runSchedState hkn hk N B t).ksaDec ksa = true →
        ∃ t_prop t_dec v w,
          t_prop < t_dec ∧ t_dec < tR ∧
          alphaPlusTrace hkn hk N B t_prop =
            some ⟨finInc hkn ⟨k - 1, by omega⟩, .ksaPropose ksa v⟩ ∧
          alphaPlusTrace hkn hk N B t_dec =
            some ⟨finInc hkn ⟨k - 1, by omega⟩, .ksaDecide ksa w⟩)) := by
  have hneDrainS : (runSchedState hkn hk N B tS).phase ≠ .drainL23 := by rw [hphS]; intro h; cases h
  refine ⟨?_, ?_⟩
  · intro hnone
    have hnd : ∀ t ≤ tS, (runSchedState hkn hk N B t).phase ≠ .drainL23 := by
      intro t hle hph
      obtain ⟨t_exit, _, _, _, _, hRx⟩ := drainL23_exit_ivt hkn hk N B hle hph hneDrainS
      have htickTx : (runSchedState hkn hk N B t_exit).tick = t_exit :=
        (runSchedState_inv hkn hk N B hsafe t_exit).tick_eq
      rw [htickTx] at hRx
      obtain ⟨tR, _, hRS, _⟩ :=
        runSchedState_lastResetEndTick_mono hkn hk N B hsafe (by omega : t_exit + 1 ≤ tS) hRx
      rw [hnone] at hRS; cases hRS
    refine ⟨hnd, fun t hlt ksa => ?_⟩
    apply Classical.byContradiction
    intro hne
    have hall : allDecidedBelow k hkn (runSchedState hkn hk N B t).ksaDec ksa = true :=
      match h : allDecidedBelow k hkn (runSchedState hkn hk N B t).ksaDec ksa with
      | true => rfl
      | false => absurd h hne
    obtain ⟨_, _, tR, _, _, _, _, _, hRt, _, _⟩ :=
      ksaDecide_lt_reset_of_allDecidedBelow hkn hk N B hsafe (hnd t (Nat.le_of_lt hlt)) (hrkLe t hlt) hall
    obtain ⟨tR', _, hRS, _⟩ :=
      runSchedState_lastResetEndTick_mono hkn hk N B hsafe (Nat.le_of_lt hlt) hRt
    rw [hnone] at hRS; cases hRS
  · intro tR hR
    have hri := runSchedState_resetInv hkn hk N B hsafe tS
    have ⟨htRle, htRpos, _, _, _⟩ := hri.reset_lt tR hR
    have htickS : (runSchedState hkn hk N B tS).tick = tS :=
      (runSchedState_inv hkn hk N B hsafe tS).tick_eq
    refine ⟨by omega, htRpos, ?_, ?_⟩
    · intro t hle hph
      by_cases hgt : t ≥ tR
      · obtain ⟨t_exit, htx1, _, _, _, hRx⟩ := drainL23_exit_ivt hkn hk N B hle hph hneDrainS
        have htickTx : (runSchedState hkn hk N B t_exit).tick = t_exit :=
          (runSchedState_inv hkn hk N B hsafe t_exit).tick_eq
        rw [htickTx] at hRx
        obtain ⟨tR', htR'ge, hRS, _⟩ :=
          runSchedState_lastResetEndTick_mono hkn hk N B hsafe (by omega : t_exit + 1 ≤ tS) hRx
        rw [hR] at hRS; injection hRS with hEq
        omega
      · omega
    · intro t hlt ksa hrkT hallT
      have hneDrain : (runSchedState hkn hk N B t).phase ≠ .drainL23 := by
        intro hph; simp [phaseRank, hph] at hrkT; omega
      obtain ⟨t_prop, t_dec, tR', v, w, h1, h2, _, hRt, hpS, hdS⟩ :=
        ksaDecide_lt_reset_of_allDecidedBelow hkn hk N B hsafe hneDrain (by omega) hallT
      obtain ⟨tR'', htR''ge, hRS, _⟩ :=
        runSchedState_lastResetEndTick_mono hkn hk N B hsafe (Nat.le_of_lt hlt) hRt
      rw [hR] at hRS; injection hRS with hEq
      exact ⟨t_prop, t_dec, v, w, h1, by omega, hpS, hdS⟩

/-- Replay environment state for `gammaPlusFrom` during ticks `0 ≤ t ≤ tS`. -/
def gammaPrefixEnv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    (oReset : Option Nat) (j : Fin (k + 1)) : Nat → BEnvState n B.State
  | 0 =>
    { st := B.init, openInv := fun _ => none, invIds := [], sent := [],
      sentIds := [], recvdIds := [], ksaProp := [], ksaDec := [] }
  | t + 1 =>
    let prev := gammaPrefixEnv hkn hk N B oReset j t
    match alphaPlusTrace hkn hk N B t with
    | none => prev
    | some stp =>
      if keepPrefixStep hkn hk j oReset t stp then
        match stp.act with
        | .bcastInvoke msg =>
          { prev with
            st := setAt prev.st stp.proc (B.onBcastInvoke stp.proc (prev.st stp.proc) msg)
            openInv := setAt prev.openInv stp.proc (some msg)
            invIds := msg.id :: prev.invIds }
        | .receive sender msg =>
          { prev with
            st := setAt prev.st stp.proc (B.onReceive stp.proc (prev.st stp.proc) sender msg)
            recvdIds := msg.id :: prev.recvdIds }
        | .ksaDecide ksa val =>
          { prev with
            st := setAt prev.st stp.proc (B.onKSADecide stp.proc (prev.st stp.proc) ksa val)
            ksaDec := (stp.proc, ksa, val) :: prev.ksaDec }
        | .localStep =>
          match B.nextStep stp.proc (prev.st stp.proc) with
          | .internal nxt => { prev with st := setAt prev.st stp.proc nxt }
          | _ => prev
        | .send to msg =>
          let nxt := match B.nextStep stp.proc (prev.st stp.proc) with
            | .send _ _ n' => n'
            | _ => prev.st stp.proc
          { prev with
            st := setAt prev.st stp.proc nxt
            sent := (stp.proc, to, msg) :: prev.sent
            sentIds := msg.id :: prev.sentIds }
        | .ksaPropose ksa val =>
          let nxt := match B.nextStep stp.proc (prev.st stp.proc) with
            | .ksaPropose _ _ n' => n'
            | _ => prev.st stp.proc
          { prev with
            st := setAt prev.st stp.proc nxt
            ksaProp := (stp.proc, ksa, val) :: prev.ksaProp }
        | .bcastDeliver _ _ =>
          let nxt := match B.nextStep stp.proc (prev.st stp.proc) with
            | .bcastDeliver _ _ n' => n'
            | _ => prev.st stp.proc
          { prev with st := setAt prev.st stp.proc nxt }
        | .bcastReturn _ =>
          let nxt := match B.nextStep stp.proc (prev.st stp.proc) with
            | .bcastReturn _ n' => n'
            | _ => prev.st stp.proc
          { prev with
            st := setAt prev.st stp.proc nxt
            openInv := setAt prev.openInv stp.proc none }
      else prev

private theorem loopKSADecide_in_ksaProp {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (t : Nat) {i : Fin (k + 1)} {ksa val : Nat} :
    (runSchedState hkn hk N B t).phase = .loopKSADecide i ksa val →
    (finInc hkn i, ksa, val) ∈ (runSchedState hkn hk N B t).ksaProp := by
  induction t generalizing i ksa val with
  | zero => intro h; simp [runSchedState, initSchedState] at h
  | succ t ih =>
    intro hph'
    let s := runSchedState hkn hk N B t
    have hs'def : runSchedState hkn hk N B (t + 1) = (schedStep hkn hk N B s).1 := rfl
    have hphS : (schedStep hkn hk N B s).1.phase = .loopKSADecide i ksa val := by rwa [← hs'def]
    cases hph : s.phase with
    | loopStep i0 =>
      by_cases hc : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = true
      · simp only [schedStep, hph, hc, ↓reduceIte] at hphS
        by_cases hn : s.localDel < (N : Int)
        · simp [hn] at hphS
        · simp only [hn, ↓reduceIte] at hphS
          by_cases hl : i0.val + 1 < k + 1 <;> simp [hl] at hphS
      · have hcf : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = false :=
          Bool.eq_false_iff.2 hc
        simp only [schedStep, hph, hcf, Bool.false_eq_true, ↓reduceIte] at hphS
        cases hns : B.nextStep (finInc hkn i0) (s.bState (finInc hkn i0)) with
        | ksaPropose ksa' val' nxt =>
          simp only [hns] at hphS
          injection hphS with hi hkEq hvEq
          subst hi hkEq hvEq
          rw [hs'def]; simp [schedStep, hph, hcf, hns]
        | send to _ _ =>
          simp only [hns] at hphS
          by_cases hs : (to == finInc hkn i0) = true <;> simp [hs] at hphS
        | _ => simp only [hns] at hphS; cases hphS
    | selfRecv _ _ => simp [schedStep, hph] at hphS
    | loopKSADecide i0 ksa0 val0 =>
      have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
      dsimp only at hkc
      by_cases hc : (decide (i0.val + 1 = k) &&
          allDecidedBelow k hkn ((finInc hkn i0, ksa0, loopKSAValCopy hkn s i0 ksa0 val0) :: s.ksaDec) ksa0) = true
      · rw [(hkc.2.2.2.2.1 hc).1] at hphS; cases hphS
      · have hfl := hkc.2.2.2.2.2 (Bool.eq_false_iff.2 hc)
        rw [hfl.1] at hphS; cases hphS
    | drainL23 =>
      simp only [schedStep, hph] at hphS
      cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
          e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
          s.pendingP2P with
      | none => simp [hpop] at hphS
      | some yr => rcases yr with ⟨⟨_, _, _⟩, _⟩; simp [hpop] at hphS
    | suffixStep slot =>
      simp only [schedStep, hph] at hphS
      by_cases he : slot % 2 = 0
      · simp only [he, ↓reduceIte] at hphS
        cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
            e.2.1 == finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
            s.pendingP2P with
        | none => simp [hpop] at hphS
        | some yr => rcases yr with ⟨⟨_, _, _⟩, _⟩; simp [hpop] at hphS
      · simp only [he, ↓reduceIte] at hphS
        cases hns : B.nextStep (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
            (s.bState (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)) with
        | _ => simp only [hns] at hphS; cases hphS
    | suffixKSADecide _ _ _ _ => simp [schedStep, hph] at hphS

/-- Under per-process decision uniqueness, `decidedAt` recovers the unique decided value. -/
theorem decidedAt_eq_some_of_mem {n : Nat} :
    ∀ {l : List (Fin n × Nat × Nat)} {p : Fin n} {ksa w : Nat},
      (p, ksa, w) ∈ l →
      (∀ w', (p, ksa, w') ∈ l → w' = w) →
      decidedAt l p ksa = some w
  | [], _, _, _, hmem, _ => by cases hmem
  | (p', ksa', w') :: rest, p, ksa, w, hmem, huniq => by
    have hdef : decidedAt ((p', ksa', w') :: rest) p ksa =
        if p' == p && ksa' == ksa then some w' else decidedAt rest p ksa := rfl
    rw [hdef]
    by_cases hp : (p' == p && ksa' == ksa) = true
    · have h1 := hp
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      have hw : w' = w := huniq w' (List.mem_cons.2 (Or.inl rfl))
      simp [hw]
    · have hpF : (p' == p && ksa' == ksa) = false := Bool.eq_false_iff.2 hp
      simp only [hpF, Bool.false_eq_true, ↓reduceIte]
      cases List.mem_cons.1 hmem with
      | inl he =>
        have h1 : (p' == p && ksa' == ksa) = true := by cases he; simp
        rw [h1] at hpF; cases hpF
      | inr hrest =>
        exact decidedAt_eq_some_of_mem hrest (fun w'' hw'' => huniq w'' (List.mem_cons.2 (Or.inr hw'')))

private theorem popFirst_head_sat {α : Type} {pred : α → Bool} :
    ∀ {l : List α} {a : α} {rest : List α}, popFirst pred l = some (a, rest) → pred a = true
  | [], _, _, h => by simp [popFirst] at h
  | x :: xs, a, rest, h => by
    rw [popFirst.eq_2] at h
    by_cases hx : pred x = true
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h
      injection h with hxa _; exact hxa ▸ hx
    · have hxF : pred x = false := Bool.eq_false_iff.2 hx
      simp only [hxF, Bool.false_eq_true, ↓reduceIte] at h
      cases hpop : popFirst pred xs with
      | none => rw [hpop] at h; cases h
      | some yr =>
        rcases yr with ⟨y, ys⟩
        rw [hpop] at h; simp only [Option.map_some, Option.some.injEq] at h
        injection h with hya _; rw [← hya]; exact popFirst_head_sat hpop

/-- Any `.receive` step before entering `.suffixStep 0` is either a `p_{k-1} → p_k`
`.drainL23` delivery or a self-delivery (`ps = pr`). -/
theorem alphaPlus_receive_cases_before_suffix {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (B : BImpl n) {t : Nat} {pr ps : Fin n} {msg : P2PMsg}
    (hrk : phaseRank (runSchedState hkn hk N B t).phase ≤ k)
    (hα : alphaPlusTrace hkn hk N B t = some ⟨pr, .receive ps msg⟩) :
    ((runSchedState hkn hk N B t).phase = .drainL23 ∧
      pr = finInc hkn ⟨k, Nat.lt_succ_self k⟩ ∧ ps = finInc hkn ⟨k - 1, by omega⟩) ∨
    ps = pr := by
  let s := runSchedState hkn hk N B t
  have hrk' : phaseRank s.phase ≤ k := hrk
  have hα' : (schedStep hkn hk N B s).2 = some ⟨pr, .receive ps msg⟩ := hα
  cases hph : s.phase with
  | suffixStep _ => rw [hph] at hrk'; simp [phaseRank] at hrk'; omega
  | suffixKSADecide _ _ _ _ => rw [hph] at hrk'; simp [phaseRank] at hrk'; omega
  | selfRecv i0 m0 =>
    simp only [schedStep, hph, Option.some.injEq] at hα'
    have hpr : finInc hkn i0 = pr := congrArg CAMPStep.proc hα'
    have hact : CAMPAction.receive (finInc hkn i0) m0 = .receive ps msg := congrArg CAMPStep.act hα'
    injection hact with hps _
    right; rw [← hps, hpr]
  | loopStep i0 =>
    simp only [schedStep, hph] at hα'
    by_cases hc : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = true
    · simp only [hc, ↓reduceIte] at hα'
      by_cases hn : s.localDel < (N : Int)
      · simp only [hn, ↓reduceIte, Option.some.injEq] at hα'
        cases congrArg CAMPStep.act hα'
      · simp only [hn, ↓reduceIte] at hα'
        simp at hα'
    · have hcf : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = false := Bool.eq_false_iff.2 hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hα'
      cases hns : B.nextStep (finInc hkn i0) (s.bState (finInc hkn i0)) with
      | send to _ _ =>
        simp only [hns] at hα'
        by_cases hs : (to == finInc hkn i0) = true <;>
          (simp only [hs, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα')
      | _ =>
        simp only [hns] at hα'
        injection hα' with hs; cases congrArg CAMPStep.act hs
  | loopKSADecide i0 ksa val =>
    have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
    rw [hkc.1] at hα'
    injection hα' with hs; cases congrArg CAMPStep.act hs
  | drainL23 =>
    simp only [schedStep, hph] at hα'
    cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
        e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
        s.pendingP2P with
    | none => simp [hpop] at hα'
    | some yr =>
      rcases yr with ⟨⟨_, _, msg'⟩, rest⟩
      simp only [hpop, Option.some.injEq] at hα'
      have hpr : finInc hkn ⟨k, Nat.lt_succ_self k⟩ = pr := congrArg CAMPStep.proc hα'
      have hact : CAMPAction.receive (finInc hkn ⟨k - 1, by omega⟩) msg' = .receive ps msg :=
        congrArg CAMPStep.act hα'
      injection hact with hps _
      left; exact ⟨rfl, hpr.symm, hps.symm⟩

/-- Any `BEnvReachable k B e` environment preserves `k`-SA decision soundness and uniqueness. -/
theorem bEnvReachable_ksa_inv {n k : Nat} {B : BImpl n} {e : BEnvState n B.State}
    (hr : BEnvReachable k B e) :
    (∀ p ksa w, (p, ksa, w) ∈ e.ksaDec → ∃ v, (p, ksa, v) ∈ e.ksaProp) ∧
    (∀ p ksa v₁ v₂, (p, ksa, v₁) ∈ e.ksaProp → (p, ksa, v₂) ∈ e.ksaProp → v₁ = v₂) ∧
    (∀ p ksa w₁ w₂, (p, ksa, w₁) ∈ e.ksaDec → (p, ksa, w₂) ∈ e.ksaDec → w₁ = w₂) := by
  induction hr with
  | init => exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
  | envInvoke _ _ _ _ _ ih => exact ih
  | envReceive _ _ _ _ _ _ ih => exact ih
  | envKSADecide p0 ksa0 w0 _ hprop hfresh _ _ ih =>
    refine ⟨?_, ih.2.1, ?_⟩
    · intro p ksa w hm
      cases List.mem_cons.1 hm with
      | inl he => cases he; exact hprop
      | inr hrest => exact ih.1 p ksa w hrest
    · intro p ksa w₁ w₂ hm₁ hm₂
      cases List.mem_cons.1 hm₁ with
      | inl h1 =>
        cases h1
        cases List.mem_cons.1 hm₂ with
        | inl h2 => cases h2; rfl
        | inr hr2 => exact absurd hr2 (hfresh w₂)
      | inr hr1 =>
        cases List.mem_cons.1 hm₂ with
        | inl h2 => cases h2; exact absurd hr1 (hfresh w₁)
        | inr hr2 => exact ih.2.2 p ksa w₁ w₂ hr1 hr2
  | algInternal _ _ _ _ ih => exact ih
  | algSend _ _ _ _ _ _ _ _ ih => exact ih
  | algKSAPropose p0 ksa0 val0 _ _ _ hfresh ih =>
    refine ⟨?_, ?_, ih.2.2⟩
    · intro p ksa w hm
      obtain ⟨v, hv⟩ := ih.1 p ksa w hm
      exact ⟨v, List.mem_cons.2 (Or.inr hv)⟩
    · intro p ksa v₁ v₂ hm₁ hm₂
      cases List.mem_cons.1 hm₁ with
      | inl h1 =>
        cases h1
        cases List.mem_cons.1 hm₂ with
        | inl h2 => cases h2; rfl
        | inr hr2 => exact absurd hr2 (hfresh v₂)
      | inr hr1 =>
        cases List.mem_cons.1 hm₂ with
        | inl h2 => cases h2; exact absurd hr1 (hfresh v₁)
        | inr hr2 => exact ih.2.1 p ksa v₁ v₂ hr1 hr2
  | algBcastDeliver _ _ _ _ _ _ ih => exact ih
  | algBcastReturn _ _ _ _ _ _ ih => exact ih

private theorem schedStep_localStep_nonInternal {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (B : BImpl n) (t : Nat) {p : Fin n}
    (hα : alphaPlusTrace hkn hk N B t = some ⟨p, .localStep⟩)
    (hni : ∀ nxt, B.nextStep p ((runSchedState hkn hk N B t).bState p) ≠ .internal nxt) :
    (runSchedState hkn hk N B (t + 1)).bState p = (runSchedState hkn hk N B t).bState p := by
  let s := runSchedState hkn hk N B t
  have hs'def : runSchedState hkn hk N B (t + 1) = (schedStep hkn hk N B s).1 := rfl
  have hα' : (schedStep hkn hk N B s).2 = some ⟨p, .localStep⟩ := hα
  rw [hs'def]
  cases hph : s.phase with
  | loopStep i0 =>
    by_cases hc : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = true
    · simp only [schedStep, hph, hc, ↓reduceIte] at hα'
      by_cases hn : s.localDel < (N : Int)
      · simp only [hn, ↓reduceIte, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα'
      · simp only [hn, ↓reduceIte] at hα'; simp at hα'
    · have hcf : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = false := Bool.eq_false_iff.2 hc
      simp only [schedStep, hph, hcf, Bool.false_eq_true, ↓reduceIte] at hα'
      cases hns : B.nextStep (finInc hkn i0) (s.bState (finInc hkn i0)) with
      | idle => simp [schedStep, hph, hcf, hns]; rfl
      | internal nxt =>
        simp only [hns, Option.some.injEq] at hα'
        have hp : finInc hkn i0 = p := congrArg CAMPStep.proc hα'
        subst hp; exact absurd hns (hni nxt)
      | send to _ _ =>
        simp only [hns] at hα'
        by_cases hs : (to == finInc hkn i0) = true <;>
          (simp only [hs, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα')
      | _ => simp only [hns, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα'
  | selfRecv _ _ => simp [schedStep, hph] at hα'
  | loopKSADecide _ _ _ =>
    have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
    rw [hkc.1] at hα'; injection hα' with hs; cases congrArg CAMPStep.act hs
  | drainL23 =>
    simp only [schedStep, hph] at hα'
    cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
        e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
        s.pendingP2P with
    | none => simp [hpop] at hα'
    | some yr =>
      rcases yr with ⟨⟨_, _, _⟩, _⟩
      simp only [hpop] at hα'; injection hα' with hs; cases congrArg CAMPStep.act hs
  | suffixStep slot =>
    by_cases he : slot % 2 = 0
    · simp only [schedStep, hph, he, ↓reduceIte] at hα'
      cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
          e.2.1 == finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
          s.pendingP2P with
      | none => simp [hpop] at hα'
      | some yr =>
        rcases yr with ⟨⟨_, _, _⟩, _⟩
        simp only [hpop] at hα'; injection hα' with hs; cases congrArg CAMPStep.act hs
    · simp only [schedStep, hph, he, ↓reduceIte] at hα'
      cases hns : B.nextStep (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
          (s.bState (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)) with
      | idle => simp [schedStep, hph, he, hns]; rfl
      | internal nxt =>
        simp only [hns, Option.some.injEq] at hα'
        have hp : finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩ = p :=
          congrArg CAMPStep.proc hα'
        rw [hp] at hns
        exact absurd hns (hni nxt)
      | _ => simp only [hns, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα'
  | suffixKSADecide _ _ _ _ =>
    simp only [schedStep, hph, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα'

/-- Inductive environment invariant proving `BEnvReachable k B` along the prefix `0 ≤ t ≤ tS`
of `gammaPlusFrom` (`γ_j^+`). -/
theorem gammaPrefixEnv_inv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {tS : Nat}
    (hphS : (runSchedState hkn hk N B tS).phase = .suffixStep 0)
    (hrkLe : ∀ t < tS, phaseRank (runSchedState hkn hk N B t).phase ≤ k)
    (j : Fin (k + 1)) :
    let oReset := (runSchedState hkn hk N B tS).lastResetEndTick
    let pk := finInc hkn ⟨k - 1, by omega⟩
    let pj := finInc hkn j
    ∀ t ≤ tS,
      let env := gammaPrefixEnv hkn hk N B oReset j t
      BEnvReachable k B env ∧
      env.st = gammaInfState hkn hk N B j oReset t ∧
      (env.openInv pj = (runSchedState hkn hk N B t).openInv pj) ∧
      (∀ q, q ≠ pj → ¬ (j.val = k ∧ oReset ≠ none ∧ q = pk) → env.openInv q = none) ∧
      (∀ tR, !(j.val < k) → oReset = some tR →
        env.openInv pk = (runSchedState hkn hk N B (min t tR)).openInv pk) ∧
      (∀ bid ∈ env.invIds, bid < (runSchedState hkn hk N B t).nextBId) ∧
      (∀ pid ∈ env.sentIds, pid < (runSchedState hkn hk N B t).nextP2PId) ∧
      (∀ e ∈ env.sent, e.2.2.id ∈ env.sentIds) ∧
      (∀ rid ∈ env.recvdIds, rid ∈ env.sentIds) ∧
      (∀ rid ∈ env.recvdIds, rid ∈ (runSchedState hkn hk N B t).allRecvdIds) ∧
      (∀ e ∈ env.sent, e ∈ (runSchedState hkn hk N B t).allSent) ∧
      (∀ e ∈ env.ksaProp, e ∈ (runSchedState hkn hk N B t).ksaProp ∧
        (e.1 = pj ∨ (j.val = k ∧ oReset ≠ none ∧ e.1 = pk))) ∧
      (∀ e ∈ env.ksaDec, e ∈ (runSchedState hkn hk N B t).ksaDec ∧
        (e.1 = pj ∨ (j.val = k ∧ oReset ≠ none ∧ e.1 = pk))) ∧
      (∀ ts < t, ∀ ps pr msg,
        alphaPlusTrace hkn hk N B ts = some ⟨ps, .send pr msg⟩ →
        keepPrefixStep hkn hk j oReset ts ⟨ps, .send pr msg⟩ = true →
        (ps, pr, msg) ∈ env.sent) ∧
      (∀ tp < t, ∀ q ksa v,
        alphaPlusTrace hkn hk N B tp = some ⟨q, .ksaPropose ksa v⟩ →
        keepPrefixStep hkn hk j oReset tp ⟨q, .ksaPropose ksa v⟩ = true →
        (q, ksa, v) ∈ env.ksaProp) ∧
      (∀ e ∈ env.ksaDec, ∃ q, (q, e.2.1, e.2.2) ∈ env.ksaProp) := by
  intro oReset pk pj t
  induction t with
  | zero =>
    intro _
    refine ⟨BEnvReachable.init, ?_, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by omega), (fun _ h => by omega), (fun _ h => by cases h)⟩
    funext q
    dsimp [gammaPrefixEnv, gammaInfState]
    by_cases h1 : q = pj
    · simp [h1, pj, runSchedState, initSchedState]
    · simp only [h1, pj, ↓reduceIte]
      by_cases hni : !(j.val < k)
      · simp only [hni, ↓reduceIte]
        cases oReset with
        | none => rfl
        | some tR =>
          by_cases h2 : q = pk
          · simp [h2, pk, runSchedState, initSchedState]
          · simp [h2, pk]
      · simp [hni]
  | succ t ih =>
    intro hle
    obtain ⟨ihReach, ihSt, ihOpenJ, ihOpenOther, ihOpenK, ihInvIds, ihSentIds, ihSentMemIds,
      ihRecSentIds, ihRecIds, ihSent, ihProp, ihDec, ihSendKeep, ihPropKeep, ihDecProp⟩ := ih (by omega)
    let env := gammaPrefixEnv hkn hk N B oReset j t
    have hltS : t < tS := by omega
    have hrk := hrkLe t hltS
    have hsum := runSchedState_summary hkn hk N B hsafe t
    have hcover := prefix_reset_cover hkn hk N B hsafe hphS hrkLe
    have hkeepActive : ∀ q a, keepPrefixStep hkn hk j oReset t ⟨q, a⟩ = true →
        q = pj ∨ (j.val = k ∧ ∃ tR, oReset = some tR ∧ t < tR ∧ q = pk) := by
      intro q a hkeep
      simp only [keepPrefixStep] at hkeep
      by_cases hlt : j.val < k
      · simp only [hlt, ↓reduceIte, beq_iff_eq] at hkeep
        exact Or.inl hkeep
      · simp only [hlt, ↓reduceIte] at hkeep
        cases ho : oReset with
        | none =>
          rw [ho] at hkeep; simp only [beq_iff_eq] at hkeep; exact Or.inl hkeep
        | some tR =>
          rw [ho] at hkeep
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hkeep
          rcases hkeep with ⟨hltR, hq⟩ | hq
          · have hjk : j.val = k := by have := j.isLt; omega
            exact Or.inr ⟨hjk, tR, rfl, hltR, hq⟩
          · exact Or.inl hq
    have hStMatch : ∀ q a, keepPrefixStep hkn hk j oReset t ⟨q, a⟩ = true →
        env.st q = (runSchedState hkn hk N B t).bState q ∧
        env.openInv q = (runSchedState hkn hk N B t).openInv q := by
      intro q a hkeep
      rcases hkeepActive q a hkeep with rfl | ⟨hjk, tR, hoR, hltR, rfl⟩
      · refine ⟨?_, ihOpenJ⟩
        rw [ihSt]; dsimp [gammaInfState]; simp [pj]
      · have hni : (!decide (j.val < k)) = true := by simp [hjk]
        have hmin : min t tR = t := Nat.min_eq_left (Nat.le_of_lt hltR)
        have hne : pk ≠ pj := by
          intro heq
          have hinj := congrArg Fin.val (finInc_inj hkn heq)
          dsimp at hinj; omega
        refine ⟨?_, ?_⟩
        · rw [ihSt]; dsimp only [gammaInfState, pk, pj]; rw [hoR]; simp [hni, hmin]
        · rw [ihOpenK tR hni hoR, hmin]
    have hBStNext : ∀ q,
        (q = pj ∨ (j.val = k ∧ ∃ tR, oReset = some tR ∧ t < tR ∧ q = pk)) →
        (∀ stp, alphaPlusTrace hkn hk N B t = some stp →
          keepPrefixStep hkn hk j oReset t stp = true → stp.proc ≠ q) →
        (runSchedState hkn hk N B (t + 1)).bState q = (runSchedState hkn hk N B t).bState q ∧
        (runSchedState hkn hk N B (t + 1)).openInv q = (runSchedState hkn hk N B t).openInv q := by
      intro q hq hne
      cases hα : alphaPlusTrace hkn hk N B t with
      | none =>
        have hb := hsum.bState_spec; rw [hα] at hb
        refine ⟨congrFun hb q, ?_⟩
        rcases hsum.openInv_change q with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
        · exact h
        · rw [hα] at h; cases h
        · rw [hα] at h; cases h
      | some stp =>
        have hneProc : stp.proc ≠ q := by
          intro hqe
          have hkp : keepPrefixStep hkn hk j oReset t stp = true := by
            rcases hq with rfl | ⟨hjk, tR, hoR, hltR, rfl⟩
            · dsimp only [keepPrefixStep]
              by_cases hlt : j.val < k
              · simp [hlt, hqe, pj]
              · cases oReset <;> simp [hlt, hqe, pj]
            · dsimp only [keepPrefixStep]
              have hnk : ¬ (j.val < k) := by omega
              rw [hoR]; simp [hnk, hqe, hltR, pk]
          exact hne stp hα hkp hqe
        have hb := hsum.bState_spec; rw [hα] at hb
        refine ⟨hb.1 q hneProc.symm, ?_⟩
        rcases hsum.openInv_change q with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
        · exact h
        · rw [hα] at h; injection h with hEq; exact absurd (congrArg CAMPStep.proc hEq) hneProc
        · rw [hα] at h; injection h with hEq; exact absurd (congrArg CAMPStep.proc hEq) hneProc
    have hStutter :
        gammaPrefixEnv hkn hk N B oReset j (t + 1) = env →
        gammaInfTrace hkn hk N B j oReset t = none →
        (∀ stp, alphaPlusTrace hkn hk N B t = some stp →
          keepPrefixStep hkn hk j oReset t stp = true → False) →
        BEnvReachable k B (gammaPrefixEnv hkn hk N B oReset j (t + 1)) ∧
        (gammaPrefixEnv hkn hk N B oReset j (t + 1)).st = gammaInfState hkn hk N B j oReset (t + 1) ∧
        ((gammaPrefixEnv hkn hk N B oReset j (t + 1)).openInv pj = (runSchedState hkn hk N B (t + 1)).openInv pj) ∧
        (∀ q, q ≠ pj → ¬ (j.val = k ∧ oReset ≠ none ∧ q = pk) →
          (gammaPrefixEnv hkn hk N B oReset j (t + 1)).openInv q = none) ∧
        (∀ tR, !(j.val < k) → oReset = some tR →
          (gammaPrefixEnv hkn hk N B oReset j (t + 1)).openInv pk =
            (runSchedState hkn hk N B (min (t + 1) tR)).openInv pk) ∧
        (∀ bid ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).invIds,
          bid < (runSchedState hkn hk N B (t + 1)).nextBId) ∧
        (∀ pid ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).sentIds,
          pid < (runSchedState hkn hk N B (t + 1)).nextP2PId) ∧
        (∀ e ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).sent,
          e.2.2.id ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).sentIds) ∧
        (∀ rid ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).recvdIds,
          rid ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).sentIds) ∧
        (∀ rid ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).recvdIds,
          rid ∈ (runSchedState hkn hk N B (t + 1)).allRecvdIds) ∧
        (∀ e ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).sent,
          e ∈ (runSchedState hkn hk N B (t + 1)).allSent) ∧
        (∀ e ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).ksaProp,
          e ∈ (runSchedState hkn hk N B (t + 1)).ksaProp ∧ (e.1 = pj ∨ (j.val = k ∧ oReset ≠ none ∧ e.1 = pk))) ∧
        (∀ e ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).ksaDec,
          e ∈ (runSchedState hkn hk N B (t + 1)).ksaDec ∧ (e.1 = pj ∨ (j.val = k ∧ oReset ≠ none ∧ e.1 = pk))) ∧
        (∀ ts < t + 1, ∀ ps pr msg,
          alphaPlusTrace hkn hk N B ts = some ⟨ps, .send pr msg⟩ →
          keepPrefixStep hkn hk j oReset ts ⟨ps, .send pr msg⟩ = true →
          (ps, pr, msg) ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).sent) ∧
        (∀ tp < t + 1, ∀ q ksa v,
          alphaPlusTrace hkn hk N B tp = some ⟨q, .ksaPropose ksa v⟩ →
          keepPrefixStep hkn hk j oReset tp ⟨q, .ksaPropose ksa v⟩ = true →
          (q, ksa, v) ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).ksaProp) ∧
        (∀ e ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).ksaDec,
          ∃ q, (q, e.2.1, e.2.2) ∈ (gammaPrefixEnv hkn hk N B oReset j (t + 1)).ksaProp) := by
      intro hEqEnv hTrNone hNoKeep
      rw [hEqEnv]
      refine ⟨ihReach, ?_, ?_, ihOpenOther, ?_, ?_, ?_, ihSentMemIds, ihRecSentIds,
        ?_, ?_, ?_, ?_, ?_, ?_, ihDecProp⟩
      · have hEv := (gammaInfState_evol hkn hk N B hsafe j oReset).2 t
        rw [hTrNone] at hEv; rw [hEv]; exact ihSt
      · have hb := hBStNext pj (Or.inl rfl) (fun stp hs hkp _ => hNoKeep stp hs hkp)
        rw [hb.2]; exact ihOpenJ
      · intro tR hni hoR
        by_cases hltR : t < tR
        · have hjk : j.val = k := by have := j.isLt; simp at hni; omega
          have hmin1 : min (t + 1) tR = t + 1 := Nat.min_eq_left hltR
          have hmin0 : min t tR = t := Nat.min_eq_left (Nat.le_of_lt hltR)
          have hb := hBStNext pk (Or.inr ⟨hjk, tR, hoR, hltR, rfl⟩) (fun stp hs hkp _ => hNoKeep stp hs hkp)
          rw [hmin1, hb.2, ← hmin0]; exact ihOpenK tR hni hoR
        · have hmin1 : min (t + 1) tR = tR := Nat.min_eq_right (by omega)
          have hmin0 : min t tR = tR := Nat.min_eq_right (by omega)
          rw [hmin1, ← hmin0]; exact ihOpenK tR hni hoR
      · intro bid hb; exact Nat.lt_of_lt_of_le (ihInvIds bid hb) hsum.nextBId_le
      · intro pid hp; exact Nat.lt_of_lt_of_le (ihSentIds pid hp) hsum.nextP2PId_le
      · intro rid hr; exact hsum.allRecvd_mono rid (ihRecIds rid hr)
      · intro e he; exact hsum.allSent_mono e (ihSent e he)
      · intro e he; exact ⟨hsum.ksaProp_mono e (ihProp e he).1, (ihProp e he).2⟩
      · intro e he; exact ⟨hsum.ksaDec_mono e (ihDec e he).1, (ihDec e he).2⟩
      · intro ts hts ps pr msg htsStep htsKeep
        cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hts) with
        | inl hlt => exact ihSendKeep ts hlt ps pr msg htsStep htsKeep
        | inr heq => subst heq; exact absurd htsKeep (fun h => hNoKeep _ htsStep h)
      · intro tp htp q ksa v htpStep htpKeep
        cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 htp) with
        | inl hlt => exact ihPropKeep tp hlt q ksa v htpStep htpKeep
        | inr heq => subst heq; exact absurd htpKeep (fun h => hNoKeep _ htpStep h)
    cases hα : alphaPlusTrace hkn hk N B t with
    | none =>
      refine hStutter ?_ (by simp [gammaInfTrace, hα]) (fun _ h _ => by rw [hα] at h; cases h)
      dsimp only [gammaPrefixEnv, env]; rw [hα]
    | some stp =>
      by_cases hkeep : keepPrefixStep hkn hk j oReset t stp = true
      · have hTrSome : gammaInfTrace hkn hk N B j oReset t = some stp := by
          simp [gammaInfTrace, hα, hkeep]
        have hEvol := (gammaInfState_evol hkn hk N B hsafe j oReset).2 t
        rw [hTrSome] at hEvol
        obtain ⟨hStProc, hOpenProc⟩ := hStMatch stp.proc stp.act hkeep
        have hProcAct := hkeepActive stp.proc stp.act hkeep
        have hProcTag : stp.proc = pj ∨ (j.val = k ∧ oReset ≠ none ∧ stp.proc = pk) := by
          rcases hProcAct with h | ⟨hjk, tR, hoR, _, hpk⟩
          · exact Or.inl h
          · exact Or.inr ⟨hjk, (fun h => by change oReset = none at h; rw [h] at hoR; cases hoR), hpk⟩
        have hKeepHist : ∀ q, q = stp.proc →
            ∀ th < t, ∀ stp', alphaPlusTrace hkn hk N B th = some stp' → stp'.proc = q →
            keepPrefixStep hkn hk j oReset th stp' = true := by
          intro q hq th hth stp' _ hproc'
          rcases hProcAct with hp0 | ⟨hjk, tR, hoR, hltR, hp0⟩
          · dsimp only [keepPrefixStep]; rw [hproc', hq, hp0]
            by_cases hlt : j.val < k
            · simp [hlt, pj]
            · cases oReset <;> simp [hlt, pj]
          · dsimp only [keepPrefixStep]; rw [hproc', hq, hp0]
            have hnk : ¬ (j.val < k) := by omega
            have hltTh : th < tR := Nat.lt_trans hth hltR
            rw [hoR]; simp [hnk, hltTh, pk]
        have henvNext : gammaPrefixEnv hkn hk N B oReset j (t + 1) =
            match stp.act with
            | .bcastInvoke msg =>
              { env with
                st := setAt env.st stp.proc (B.onBcastInvoke stp.proc (env.st stp.proc) msg)
                openInv := setAt env.openInv stp.proc (some msg)
                invIds := msg.id :: env.invIds }
            | .receive sender msg =>
              { env with
                st := setAt env.st stp.proc (B.onReceive stp.proc (env.st stp.proc) sender msg)
                recvdIds := msg.id :: env.recvdIds }
            | .ksaDecide ksa val =>
              { env with
                st := setAt env.st stp.proc (B.onKSADecide stp.proc (env.st stp.proc) ksa val)
                ksaDec := (stp.proc, ksa, val) :: env.ksaDec }
            | .localStep =>
              match B.nextStep stp.proc (env.st stp.proc) with
              | .internal nxt => { env with st := setAt env.st stp.proc nxt }
              | _ => env
            | .send to msg =>
              let nxt := match B.nextStep stp.proc (env.st stp.proc) with
                | .send _ _ n' => n'
                | _ => env.st stp.proc
              { env with
                st := setAt env.st stp.proc nxt
                sent := (stp.proc, to, msg) :: env.sent
                sentIds := msg.id :: env.sentIds }
            | .ksaPropose ksa val =>
              let nxt := match B.nextStep stp.proc (env.st stp.proc) with
                | .ksaPropose _ _ n' => n'
                | _ => env.st stp.proc
              { env with
                st := setAt env.st stp.proc nxt
                ksaProp := (stp.proc, ksa, val) :: env.ksaProp }
            | .bcastDeliver _ _ =>
              let nxt := match B.nextStep stp.proc (env.st stp.proc) with
                | .bcastDeliver _ _ n' => n'
                | _ => env.st stp.proc
              { env with st := setAt env.st stp.proc nxt }
            | .bcastReturn _ =>
              let nxt := match B.nextStep stp.proc (env.st stp.proc) with
                | .bcastReturn _ n' => n'
                | _ => env.st stp.proc
              { env with
                st := setAt env.st stp.proc nxt
                openInv := setAt env.openInv stp.proc none } := by
          dsimp only [gammaPrefixEnv, env]; rw [hα]; dsimp only; simp only [hkeep, ↓reduceIte]
        have hOpenPreserved : ∀ (open' : Fin n → Option BMsg),
            (∀ q, q ≠ stp.proc → open' q = env.openInv q) →
            open' stp.proc = (runSchedState hkn hk N B (t + 1)).openInv stp.proc →
            (open' pj = (runSchedState hkn hk N B (t + 1)).openInv pj) ∧
            (∀ q, q ≠ pj → ¬ (j.val = k ∧ oReset ≠ none ∧ q = pk) → open' q = none) ∧
            (∀ tR, !(j.val < k) → oReset = some tR →
              open' pk = (runSchedState hkn hk N B (min (t + 1) tR)).openInv pk) := by
          intro open' hother hself
          refine ⟨?_, ?_, ?_⟩
          · by_cases hpj : stp.proc = pj
            · rw [← hpj, hself]
            · rw [hother pj (Ne.symm hpj), ihOpenJ]
              exact (hBStNext pj (Or.inl rfl) (fun stp' hs' _ hp' =>
                by rw [hα] at hs'; cases hs'; exact hpj hp')).2.symm
          · intro q hq1 hq2
            have hne : q ≠ stp.proc := fun he => by
              subst he
              rcases hProcTag with h | h
              · exact hq1 h
              · exact hq2 h
            rw [hother q hne]; exact ihOpenOther q hq1 hq2
          · intro tR hni hoR
            by_cases hltR : t < tR
            · have hjk : j.val = k := by have := j.isLt; simp at hni; omega
              have hmin1 : min (t + 1) tR = t + 1 := Nat.min_eq_left hltR
              have hmin0 : min t tR = t := Nat.min_eq_left (Nat.le_of_lt hltR)
              rw [hmin1]
              by_cases hpk : stp.proc = pk
              · rw [← hpk, hself]
              · rw [hother pk (Ne.symm hpk), ihOpenK tR hni hoR, hmin0]
                exact (hBStNext pk (Or.inr ⟨hjk, tR, hoR, hltR, rfl⟩) (fun stp' hs' _ hp' =>
                  by rw [hα] at hs'; cases hs'; exact hpk hp')).2.symm
            · have hnePk : pk ≠ stp.proc := by
                intro hEq
                rcases hProcAct with h | ⟨_, tR', hoR', hltR', _⟩
                · have hinj := congrArg Fin.val (finInc_inj hkn (hEq.trans h))
                  simp at hni; dsimp at hinj; omega
                · rw [hoR] at hoR'; injection hoR' with hEqR; omega
              have hmin1 : min (t + 1) tR = tR := Nat.min_eq_right (by omega)
              have hmin0 : min t tR = tR := Nat.min_eq_right (by omega)
              rw [hother pk hnePk, ihOpenK tR hni hoR, hmin1, hmin0]
        have hOpenSame : (∀ m, stp.act ≠ .bcastInvoke m) → (∀ m, stp.act ≠ .bcastReturn m) →
            (runSchedState hkn hk N B (t + 1)).openInv stp.proc =
              (runSchedState hkn hk N B t).openInv stp.proc := by
          intro hni hnr
          rcases hsum.openInv_change stp.proc with h | ⟨m, _, _, h⟩ | ⟨m, _, _, h⟩
          · exact h
          · rw [hα] at h; injection h with hEq
            exact absurd (congrArg CAMPStep.act hEq) (hni m)
          · rw [hα] at h; injection h with hEq
            exact absurd (congrArg CAMPStep.act hEq) (hnr m)
        rcases stp with ⟨p0, a0⟩
        dsimp only at hα hkeep hTrSome hEvol hStProc hOpenProc hProcAct hProcTag
        dsimp only at hKeepHist henvNext hOpenPreserved hOpenSame
        have hMonoRest :
            (∀ bid ∈ env.invIds, bid < (runSchedState hkn hk N B (t + 1)).nextBId) ∧
            (∀ pid ∈ env.sentIds, pid < (runSchedState hkn hk N B (t + 1)).nextP2PId) ∧
            (∀ rid ∈ env.recvdIds, rid ∈ (runSchedState hkn hk N B (t + 1)).allRecvdIds) ∧
            (∀ e ∈ env.sent, e ∈ (runSchedState hkn hk N B (t + 1)).allSent) ∧
            (∀ e ∈ env.ksaProp, e ∈ (runSchedState hkn hk N B (t + 1)).ksaProp ∧
              (e.1 = pj ∨ (j.val = k ∧ oReset ≠ none ∧ e.1 = pk))) ∧
            (∀ e ∈ env.ksaDec, e ∈ (runSchedState hkn hk N B (t + 1)).ksaDec ∧
              (e.1 = pj ∨ (j.val = k ∧ oReset ≠ none ∧ e.1 = pk))) :=
          ⟨fun bid hb => Nat.lt_of_lt_of_le (ihInvIds bid hb) hsum.nextBId_le,
           fun pid hp => Nat.lt_of_lt_of_le (ihSentIds pid hp) hsum.nextP2PId_le,
           fun rid hr => hsum.allRecvd_mono rid (ihRecIds rid hr),
           fun e he => hsum.allSent_mono e (ihSent e he),
           fun e he => ⟨hsum.ksaProp_mono e (ihProp e he).1, (ihProp e he).2⟩,
           fun e he => ⟨hsum.ksaDec_mono e (ihDec e he).1, (ihDec e he).2⟩⟩
        have hSendNoStep : (∀ pr m', a0 ≠ .send pr m') →
            ∀ ts < t + 1, ∀ ps pr m', alphaPlusTrace hkn hk N B ts = some ⟨ps, .send pr m'⟩ →
              keepPrefixStep hkn hk j oReset ts ⟨ps, .send pr m'⟩ = true → (ps, pr, m') ∈ env.sent := by
          intro hne ts hts ps pr m' htsS htsK
          cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hts) with
          | inl hlt => exact ihSendKeep ts hlt ps pr m' htsS htsK
          | inr heq => subst heq; rw [hα] at htsS; cases htsS; exact absurd rfl (hne pr m')
        have hPropNoStep : (∀ ksa v, a0 ≠ .ksaPropose ksa v) →
            ∀ tp < t + 1, ∀ q ksa v, alphaPlusTrace hkn hk N B tp = some ⟨q, .ksaPropose ksa v⟩ →
              keepPrefixStep hkn hk j oReset tp ⟨q, .ksaPropose ksa v⟩ = true → (q, ksa, v) ∈ env.ksaProp := by
          intro hne tp htp q ksa v htpS htpK
          cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 htp) with
          | inl hlt => exact ihPropKeep tp hlt q ksa v htpS htpK
          | inr heq => subst heq; rw [hα] at htpS; cases htpS; exact absurd rfl (hne ksa v)
        rw [henvNext]
        cases a0 with
        | bcastInvoke msg =>
          dsimp only
          have hspec := hsum.bcastInvoke_spec p0 msg hα
          have hNotMem : ¬ msg.id ∈ env.invIds := fun hm => by have := ihInvIds msg.id hm; omega
          have hReach' : BEnvReachable k B _ := BEnvReachable.envInvoke p0 msg ihReach
            (by rw [hOpenProc]; exact hspec.2.2.1) hNotMem
          have hSt' : setAt env.st p0 (B.onBcastInvoke p0 (env.st p0) msg) =
              gammaInfState hkn hk N B j oReset (t + 1) := by
            funext q
            have hevAct := hEvol.2; dsimp only at hevAct
            by_cases hq : q = p0
            · subst q; rw [setAt_self, ihSt, hevAct]
            · rw [setAt_ne _ _ hq, ihSt, (hEvol.1 q hq).symm]
          have hOpen' := hOpenPreserved (setAt env.openInv p0 (some msg))
            (fun q hq => setAt_ne _ _ hq) (by rw [setAt_self, hspec.2.2.2])
          refine ⟨hReach', hSt', hOpen'.1, hOpen'.2.1, hOpen'.2.2, ?_, hMonoRest.2.1,
            ihSentMemIds, ihRecSentIds, hMonoRest.2.2.1, hMonoRest.2.2.2.1, hMonoRest.2.2.2.2.1,
            hMonoRest.2.2.2.2.2, hSendNoStep (fun _ _ h => by cases h),
            hPropNoStep (fun _ _ h => by cases h), ihDecProp⟩
          intro bid hb
          cases List.mem_cons.1 hb with
          | inl h => subst h; rw [hspec.1]; omega
          | inr hr => exact hMonoRest.1 bid hr
        | receive sender msg =>
          dsimp only
          have hspec := hsum.recv_spec p0 sender msg hα
          have htsSend : ∃ ts < t, alphaPlusTrace hkn hk N B ts = some ⟨sender, .send p0 msg⟩ ∧
              keepPrefixStep hkn hk j oReset ts ⟨sender, .send p0 msg⟩ = true := by
            obtain ⟨ts, hts, htsStep⟩ := mem_allSent_exists_send hkn hk N B hsafe hspec.1
            refine ⟨ts, hts, htsStep, ?_⟩
            rcases alphaPlus_receive_cases_before_suffix hkn hk N B hrk hα with
              ⟨hphD, hprK, hpsPk⟩ | heqS
            · have hoR : ∃ tR, oReset = some tR ∧ t < tR := by
                cases ho : oReset with
                | none => exact absurd hphD ((hcover.1 ho).1 t (Nat.le_of_lt hltS))
                | some tR => exact ⟨tR, rfl, (hcover.2 tR ho).2.2.1 t (Nat.le_of_lt hltS) hphD⟩
              obtain ⟨tR, hoEq, hltR⟩ := hoR
              have hjk : j.val = k := by
                rcases hProcAct with h | ⟨hjk', _, _, _, _⟩
                · have hinj := congrArg Fin.val (finInc_inj hkn (hprK.symm.trans h))
                  dsimp at hinj; exact hinj.symm
                · exact hjk'
              dsimp only [keepPrefixStep]
              have hnk : ¬ (j.val < k) := by omega
              have hltTs : ts < tR := Nat.lt_trans hts hltR
              rw [hoEq]; simp [hnk, hpsPk, hltTs]
            · subst sender
              exact hKeepHist p0 rfl ts hts ⟨p0, .send p0 msg⟩ htsStep rfl
          obtain ⟨ts, hts, htsStep, htsKeep⟩ := htsSend
          have hInSent : (sender, p0, msg) ∈ env.sent :=
            ihSendKeep ts hts sender p0 msg htsStep htsKeep
          have hNotRec : ¬ msg.id ∈ env.recvdIds := fun hm => hspec.2.1 (ihRecIds msg.id hm)
          have hReach' : BEnvReachable k B _ :=
            BEnvReachable.envReceive sender p0 msg ihReach hInSent hNotRec
          have hSt' : setAt env.st p0 (B.onReceive p0 (env.st p0) sender msg) =
              gammaInfState hkn hk N B j oReset (t + 1) := by
            funext q
            have hevAct := hEvol.2; dsimp only at hevAct
            by_cases hq : q = p0
            · subst q; rw [setAt_self, ihSt, hevAct]
            · rw [setAt_ne _ _ hq, ihSt, (hEvol.1 q hq).symm]
          have hOpen' := hOpenPreserved env.openInv (fun _ _ => rfl)
            (by rw [hOpenProc]; exact (hOpenSame (fun _ h => by cases h) (fun _ h => by cases h)).symm)
          refine ⟨hReach', hSt', hOpen'.1, hOpen'.2.1, hOpen'.2.2, hMonoRest.1, hMonoRest.2.1,
            ihSentMemIds, ?_, ?_, hMonoRest.2.2.2.1, hMonoRest.2.2.2.2.1, hMonoRest.2.2.2.2.2,
            hSendNoStep (fun _ _ h => by cases h), hPropNoStep (fun _ _ h => by cases h), ihDecProp⟩
          · intro rid hr
            cases List.mem_cons.1 hr with
            | inl h => subst h; exact ihSentMemIds _ hInSent
            | inr hrest => exact ihRecSentIds rid hrest
          · intro rid hr
            cases List.mem_cons.1 hr with
            | inl h => subst h; exact hspec.2.2
            | inr hrest => exact hMonoRest.2.2.1 rid hrest
        | ksaDecide ksa w =>
          dsimp only
          have hspec := hsum.ksaDecide_spec p0 ksa w hα
          have hPropSelf : ∃ v, (p0, ksa, v) ∈ env.ksaProp := by
            obtain ⟨tp, htp, v, htpStep⟩ := (alphaPlus_ksaOneShot hkn hk N B hsafe).2.2 t p0 ksa w hα
            exact ⟨v, ihPropKeep tp htp p0 ksa v htpStep (hKeepHist p0 rfl tp htp _ htpStep rfl)⟩
          have hDecFresh : ∀ w', ¬ (p0, ksa, w') ∈ env.ksaDec :=
            fun w' hm => hspec.1 w' (ihDec (p0, ksa, w') hm).1
          have hPropW : ∃ q, (q, ksa, w) ∈ env.ksaProp := by
            let s := runSchedState hkn hk N B t
            have hα' : (schedStep hkn hk N B s).2 = some ⟨p0, .ksaDecide ksa w⟩ := hα
            cases hph : s.phase with
            | loopStep i0 =>
              by_cases hc : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = true
              · simp only [schedStep, hph, hc, ↓reduceIte] at hα'
                by_cases hn : s.localDel < (N : Int)
                · simp only [hn, ↓reduceIte, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα'
                · simp only [hn, ↓reduceIte] at hα'; simp at hα'
              · have hcf : ((s.openInv (finInc hkn i0)).isNone && s.curSelfDel) = false := Bool.eq_false_iff.2 hc
                simp only [schedStep, hph, hcf, Bool.false_eq_true, ↓reduceIte] at hα'
                cases hns : B.nextStep (finInc hkn i0) (s.bState (finInc hkn i0)) with
                | send to _ _ =>
                  simp only [hns] at hα'
                  by_cases hs : (to == finInc hkn i0) = true <;>
                    (simp only [hs, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hα';
                      cases congrArg CAMPStep.act hα')
                | _ => simp only [hns, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα'
            | selfRecv _ _ => simp [schedStep, hph] at hα'
            | drainL23 =>
              simp only [schedStep, hph] at hα'
              cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
                  e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
                  s.pendingP2P with
              | none => simp [hpop] at hα'
              | some yr =>
                rcases yr with ⟨⟨_, _, _⟩, _⟩
                simp only [hpop] at hα'; injection hα' with hs; cases congrArg CAMPStep.act hs
            | suffixStep slot =>
              simp only [schedStep, hph] at hα'
              by_cases he : slot % 2 = 0
              · simp only [he, ↓reduceIte] at hα'
                cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
                    e.2.1 == finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
                    s.pendingP2P with
                | none => simp [hpop] at hα'
                | some yr =>
                  rcases yr with ⟨⟨_, _, _⟩, _⟩
                  simp only [hpop] at hα'; injection hα' with hs; cases congrArg CAMPStep.act hs
              · simp only [he, ↓reduceIte] at hα'
                cases hns : B.nextStep (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
                    (s.bState (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)) with
                | _ => simp only [hns, Option.some.injEq] at hα'; cases congrArg CAMPStep.act hα'
            | suffixKSADecide _ _ _ _ =>
              have hrk' : phaseRank s.phase ≤ k := hrk
              rw [hph] at hrk'; simp [phaseRank] at hrk'; omega
            | loopKSADecide i0 ksa0 val0 =>
              have hkc := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hph
              rw [hkc.1, Option.some.injEq] at hα'
              have hpi0 : finInc hkn i0 = p0 := congrArg CAMPStep.proc hα'
              have hca := congrArg CAMPStep.act hα'
              injection hca with hkEq hwEq
              subst ksa0
              by_cases hcopy : i0.val = k ∧ allDecidedBelow k hkn s.ksaDec ksa = true
              · have hall : allDecidedBelow k hkn s.ksaDec ksa = true := hcopy.2
                have hrkT : phaseRank s.phase = k := by simp [phaseRank, hph, hcopy.1]
                have hoR : ∃ tR, oReset = some tR := by
                  cases ho : oReset with
                  | none => exact absurd hall (by rw [(hcover.1 ho).2 t hltS ksa]; simp)
                  | some tR => exact ⟨tR, rfl⟩
                obtain ⟨tR, hoEq⟩ := hoR
                obtain ⟨t_prop, t_dec, v0, w0, _, htdLtR, _, hdStep⟩ :=
                  (hcover.2 tR hoEq).2.2.2 t hltS ksa hrkT hall
                have htdLtS : t_dec < tS := Nat.lt_of_lt_of_le htdLtR (hcover.2 tR hoEq).1
                have hrkD : phaseRank (runSchedState hkn hk N B t_dec).phase ≤ k := hrkLe t_dec htdLtS
                have hdStep' : (schedStep hkn hk N B (runSchedState hkn hk N B t_dec)).2 =
                    some ⟨pk, .ksaDecide ksa w0⟩ := hdStep
                have hw0Prop : phaseRank (runSchedState hkn hk N B t_dec).phase = k - 1 ∧
                    (pk, ksa, w0) ∈ (runSchedState hkn hk N B t_dec).ksaProp := by
                  cases hphD : (runSchedState hkn hk N B t_dec).phase with
                  | loopKSADecide iD ksaD valD =>
                    have hkcD := schedStep_loopKSADecide_postReset (hkn := hkn) (hk := hk) (N := N) (B := B) hphD
                    rw [hkcD.1, Option.some.injEq] at hdStep'
                    have hpD : finInc hkn iD = pk := congrArg CAMPStep.proc hdStep'
                    have hiD : iD = ⟨k - 1, by omega⟩ := finInc_inj hkn hpD
                    have hcaD := congrArg CAMPStep.act hdStep'
                    injection hcaD with hkEqD hwEqD
                    have hneK : iD.val ≠ k := by rw [hiD]; dsimp; omega
                    have hwVal : w0 = valD := by
                      rw [← hwEqD]; dsimp only [loopKSAValCopy]; simp [hneK]
                    subst hkEqD hwVal
                    exact ⟨by simp [phaseRank, hiD], hpD ▸ loopKSADecide_in_ksaProp hkn hk N B t_dec hphD⟩
                  | suffixStep _ => rw [hphD] at hrkD; simp [phaseRank] at hrkD; omega
                  | suffixKSADecide _ _ _ _ => rw [hphD] at hrkD; simp [phaseRank] at hrkD; omega
                  | selfRecv _ _ => simp [schedStep, hphD] at hdStep'
                  | drainL23 =>
                    simp only [schedStep, hphD] at hdStep'
                    cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
                        e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
                        (runSchedState hkn hk N B t_dec).pendingP2P with
                    | none => simp [hpop] at hdStep'
                    | some yr =>
                      rcases yr with ⟨⟨_, _, _⟩, _⟩
                      simp only [hpop] at hdStep'; injection hdStep' with hs; cases congrArg CAMPStep.act hs
                  | loopStep iD =>
                    by_cases hcD : (((runSchedState hkn hk N B t_dec).openInv (finInc hkn iD)).isNone &&
                        (runSchedState hkn hk N B t_dec).curSelfDel) = true
                    · simp only [schedStep, hphD, hcD, ↓reduceIte] at hdStep'
                      by_cases hnD : (runSchedState hkn hk N B t_dec).localDel < (N : Int)
                      · simp only [hnD, ↓reduceIte, Option.some.injEq] at hdStep'
                        cases congrArg CAMPStep.act hdStep'
                      · simp only [hnD, ↓reduceIte] at hdStep'; simp at hdStep'
                    · have hcfD : (((runSchedState hkn hk N B t_dec).openInv (finInc hkn iD)).isNone &&
                          (runSchedState hkn hk N B t_dec).curSelfDel) = false := Bool.eq_false_iff.2 hcD
                      simp only [schedStep, hphD, hcfD, Bool.false_eq_true, ↓reduceIte] at hdStep'
                      cases hnsD : B.nextStep (finInc hkn iD)
                          ((runSchedState hkn hk N B t_dec).bState (finInc hkn iD)) with
                      | send to _ _ =>
                        simp only [hnsD] at hdStep'
                        by_cases hs : (to == finInc hkn iD) = true <;>
                          (simp only [hs, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hdStep';
                            cases congrArg CAMPStep.act hdStep')
                      | _ =>
                        simp only [hnsD, Option.some.injEq] at hdStep'
                        cases congrArg CAMPStep.act hdStep'
                have htLe : t_dec + 1 ≤ t := by
                  by_cases hgt : t_dec + 1 ≤ t
                  · exact hgt
                  · exfalso
                    have htle : t ≤ t_dec := by omega
                    have hrm := (runSchedState_phaseRank_mono hkn hk N B htle).1
                    rw [hrkT, hw0Prop.1] at hrm; omega
                have hdecMemT : (pk, ksa, w0) ∈ s.ksaDec := by
                  have hdec1 := (runSchedState_summary hkn hk N B hsafe t_dec).ksaDecide_spec pk ksa w0 hdStep
                  exact (runSchedState_mono_all hkn hk N B hsafe htLe).2.2.2.2.2 _ hdec1.2
                have hw0Eq : w = w0 := by
                  have huniq : ∀ w', (pk, ksa, w') ∈ s.ksaDec → w' = w0 := by
                    intro w' hw'
                    obtain ⟨t', _, hd'⟩ := mem_ksaDec_exists_decide hkn hk N B hw'
                    have hteq := (alphaPlus_ksaOneShot hkn hk N B hsafe).2.1 t' t_dec pk ksa w' w0 hd' hdStep
                    rw [hteq] at hd'
                    rw [hdStep] at hd'; injection hd' with hEq'
                    have hca' := congrArg CAMPStep.act hEq'
                    injection hca' with _ hwEq'; exact hwEq'.symm
                  have hdat : decidedAt s.ksaDec pk ksa = some w0 := decidedAt_eq_some_of_mem hdecMemT huniq
                  rw [← hwEq]; dsimp only [loopKSAValCopy]; rw [hdat]; simp [hcopy]
                obtain ⟨tp0, htp0Lt, htp0Step⟩ := mem_ksaProp_exists_propose hkn hk N B hsafe hw0Prop.2
                have hjk : j.val = k := by
                  rcases hProcAct with h | ⟨hjk', _, _, _, _⟩
                  · have hinj := congrArg Fin.val (finInc_inj hkn (hpi0.trans h))
                    rw [← hinj, hcopy.1]
                  · exact hjk'
                have htp0Keep : keepPrefixStep hkn hk j oReset tp0 ⟨pk, .ksaPropose ksa w0⟩ = true := by
                  dsimp only [keepPrefixStep]
                  have hnk : ¬ (j.val < k) := by omega
                  have hltR0 : tp0 < tR := Nat.lt_trans htp0Lt htdLtR
                  rw [hoEq]; simp [hnk, hltR0, pk]
                exact ⟨pk, hw0Eq.symm ▸ ihPropKeep tp0 (by omega) pk ksa w0 htp0Step htp0Keep⟩
              · have hwVal : w = val0 := by
                  rw [← hwEq]; dsimp only [loopKSAValCopy]
                  by_cases hi : i0.val = k
                  · have hallF : allDecidedBelow k hkn s.ksaDec ksa = false := by
                      cases h : allDecidedBelow k hkn s.ksaDec ksa with
                      | true => exact absurd ⟨hi, h⟩ hcopy
                      | false => rfl
                    simp [hi, hallF]
                  · simp [hi]
                have hmemP : (p0, ksa, w) ∈ s.ksaProp := by
                  rw [hwVal, ← hpi0]; exact loopKSADecide_in_ksaProp hkn hk N B t hph
                obtain ⟨tp0, htp0Lt, htp0Step⟩ := mem_ksaProp_exists_propose hkn hk N B hsafe hmemP
                exact ⟨p0, ihPropKeep tp0 htp0Lt p0 ksa w htp0Step
                  (hKeepHist p0 rfl tp0 htp0Lt _ htp0Step rfl)⟩
          have hAgree : DistinctCountAtMost (fun u => u = w ∨ ∃ q, (q, ksa, u) ∈ env.ksaDec) k := by
            have hKsa := alphaPlus_ksaAgreement hkn hk N B hsafe ksa
            intro l hnd hp
            apply hKsa l hnd
            intro u hu
            rcases hp u hu with rfl | ⟨q, hq⟩
            · exact ⟨t, p0, hα⟩
            · obtain ⟨t', _, hd'⟩ := mem_ksaDec_exists_decide hkn hk N B (ihDec (q, ksa, u) hq).1
              exact ⟨t', q, hd'⟩
          have hReach' : BEnvReachable k B _ :=
            BEnvReachable.envKSADecide p0 ksa w ihReach hPropSelf hDecFresh hPropW hAgree
          have hSt' : setAt env.st p0 (B.onKSADecide p0 (env.st p0) ksa w) =
              gammaInfState hkn hk N B j oReset (t + 1) := by
            funext q
            have hevAct := hEvol.2; dsimp only at hevAct
            by_cases hq : q = p0
            · subst q; rw [setAt_self, ihSt, hevAct]
            · rw [setAt_ne _ _ hq, ihSt, (hEvol.1 q hq).symm]
          have hOpen' := hOpenPreserved env.openInv (fun _ _ => rfl)
            (by rw [hOpenProc]; exact (hOpenSame (fun _ h => by cases h) (fun _ h => by cases h)).symm)
          refine ⟨hReach', hSt', hOpen'.1, hOpen'.2.1, hOpen'.2.2, hMonoRest.1, hMonoRest.2.1,
            ihSentMemIds, ihRecSentIds, hMonoRest.2.2.1, hMonoRest.2.2.2.1, hMonoRest.2.2.2.2.1, ?_,
            hSendNoStep (fun _ _ h => by cases h), hPropNoStep (fun _ _ h => by cases h), ?_⟩
          · intro e he
            cases List.mem_cons.1 he with
            | inl h => subst h; exact ⟨hspec.2, hProcTag⟩
            | inr hrest => exact hMonoRest.2.2.2.2.2 e hrest
          · intro e he
            cases List.mem_cons.1 he with
            | inl h => subst h; exact hPropW
            | inr hrest => exact ihDecProp e hrest
        | localStep =>
          dsimp only
          have hOpenSameAct : (runSchedState hkn hk N B (t + 1)).openInv p0 =
              (runSchedState hkn hk N B t).openInv p0 :=
            hOpenSame (fun _ h => by cases h) (fun _ h => by cases h)
          cases hns : B.nextStep p0 (env.st p0) with
          | internal nxt =>
            have hnsSched : B.nextStep p0 ((runSchedState hkn hk N B t).bState p0) = .internal nxt := by
              rwa [← hStProc]
            have hReach' : BEnvReachable k B { env with st := setAt env.st p0 nxt } :=
              BEnvReachable.algInternal p0 nxt ihReach hns
            have hSt' : setAt env.st p0 nxt = gammaInfState hkn hk N B j oReset (t + 1) := by
              funext q
              have hevAct := hEvol.2; dsimp only at hevAct
              have htrue : (match B.nextStep p0 (gammaInfState hkn hk N B j oReset t p0) with
                  | .internal _ => true | _ => false) = true := by
                rw [← ihSt, hns]
              obtain ⟨nxt', hns', heqNxt'⟩ := hevAct htrue
              rw [← ihSt, hns] at hns'; injection hns' with hnx
              subst hnx
              by_cases hq : q = p0
              · subst q; rw [setAt_self, heqNxt']
              · rw [setAt_ne _ _ hq, ihSt, (hEvol.1 q hq).symm]
            have hOpen' := hOpenPreserved env.openInv (fun _ _ => rfl) (by rw [hOpenProc, hOpenSameAct])
            exact ⟨hReach', hSt', hOpen'.1, hOpen'.2.1, hOpen'.2.2, hMonoRest.1, hMonoRest.2.1,
              ihSentMemIds, ihRecSentIds, hMonoRest.2.2.1, hMonoRest.2.2.2.1, hMonoRest.2.2.2.2.1,
              hMonoRest.2.2.2.2.2, hSendNoStep (fun _ _ h => by cases h),
              hPropNoStep (fun _ _ h => by cases h), ihDecProp⟩
          | _ =>
            have hni : ∀ nxt, B.nextStep p0 ((runSchedState hkn hk N B t).bState p0) ≠ .internal nxt := by
              intro nxt h; rw [← hStProc, hns] at h; cases h
            have hbSame := schedStep_localStep_nonInternal hkn hk N B t hα hni
            have hSt' : env.st = gammaInfState hkn hk N B j oReset (t + 1) := by
              funext q
              by_cases hq : q = p0
              · subst q
                rw [hStProc]
                rcases hProcAct with h | ⟨hjk, tR, hoR, hltR, hpk⟩
                · dsimp only [gammaInfState]; rw [← hbSame]; simp [h, pj]
                · have hne' : pk ≠ pj := fun hEq => by
                    have hinj := congrArg Fin.val (finInc_inj hkn hEq)
                    dsimp at hinj; omega
                  have hni' : (!decide (j.val < k)) = true := by simp [hjk]
                  have hmin1 : min (t + 1) tR = t + 1 := Nat.min_eq_left hltR
                  dsimp only [gammaInfState]; rw [← hbSame, hoR]; simp [hni', hpk, pk, hmin1]
              · rw [ihSt, (hEvol.1 q hq).symm]
            have hOpen' := hOpenPreserved env.openInv (fun _ _ => rfl) (by rw [hOpenProc, hOpenSameAct])
            exact ⟨ihReach, hSt', hOpen'.1, hOpen'.2.1, hOpen'.2.2, hMonoRest.1, hMonoRest.2.1,
              ihSentMemIds, ihRecSentIds, hMonoRest.2.2.1, hMonoRest.2.2.2.1, hMonoRest.2.2.2.2.1,
              hMonoRest.2.2.2.2.2, hSendNoStep (fun _ _ h => by cases h),
              hPropNoStep (fun _ _ h => by cases h), ihDecProp⟩
        | send to msg =>
          dsimp only
          have hspec := hsum.send_spec p0 to msg hα
          have hevAct := hEvol.2; dsimp only at hevAct
          obtain ⟨nxt, hns, hstNxt⟩ := hevAct
          rw [← ihSt] at hns
          have hNotMem : ¬ msg.id ∈ env.sentIds := fun hm => by have := ihSentIds msg.id hm; omega
          have hReach' : BEnvReachable k B { env with
              st := setAt env.st p0 (match B.nextStep p0 (env.st p0) with
                | .send _ _ n' => n' | _ => env.st p0)
              sent := (p0, to, msg) :: env.sent
              sentIds := msg.id :: env.sentIds } := by
            rw [hns]; dsimp only
            exact BEnvReachable.algSend p0 to msg.payload msg.id nxt ihReach hns hNotMem
          have hSt' : setAt env.st p0 (match B.nextStep p0 (env.st p0) with
                | .send _ _ n' => n' | _ => env.st p0) =
              gammaInfState hkn hk N B j oReset (t + 1) := by
            funext q
            by_cases hq : q = p0
            · subst q; rw [setAt_self, hns]; exact hstNxt.symm
            · rw [setAt_ne _ _ hq, ihSt, (hEvol.1 q hq).symm]
          have hOpen' := hOpenPreserved env.openInv (fun _ _ => rfl)
            (by rw [hOpenProc]; exact (hOpenSame (fun _ h => by cases h) (fun _ h => by cases h)).symm)
          refine ⟨hReach', hSt', hOpen'.1, hOpen'.2.1, hOpen'.2.2, hMonoRest.1, ?_, ?_, ?_,
            hMonoRest.2.2.1, ?_, hMonoRest.2.2.2.2.1, hMonoRest.2.2.2.2.2, ?_,
            hPropNoStep (fun _ _ h => by cases h), ihDecProp⟩
          · intro pid hp
            cases List.mem_cons.1 hp with
            | inl h => subst h; rw [hspec.1]; omega
            | inr hrest => exact hMonoRest.2.1 pid hrest
          · intro e he
            cases List.mem_cons.1 he with
            | inl h => subst h; exact List.mem_cons.2 (Or.inl rfl)
            | inr hrest => exact List.mem_cons.2 (Or.inr (ihSentMemIds e hrest))
          · intro rid hr; exact List.mem_cons.2 (Or.inr (ihRecSentIds rid hr))
          · intro e he
            cases List.mem_cons.1 he with
            | inl h => subst h; exact hspec.2.2
            | inr hrest => exact hMonoRest.2.2.2.1 e hrest
          · intro ts hts ps pr m' htsStep htsKeep
            cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hts) with
            | inl hlt => exact List.mem_cons.2 (Or.inr (ihSendKeep ts hlt ps pr m' htsStep htsKeep))
            | inr heq => subst heq; rw [hα] at htsStep; cases htsStep; exact List.mem_cons.2 (Or.inl rfl)
        | ksaPropose ksa val =>
          dsimp only
          have hspec := hsum.ksaPropose_spec p0 ksa val hα
          have hevAct := hEvol.2; dsimp only at hevAct
          obtain ⟨nxt, hns, hstNxt⟩ := hevAct
          rw [← ihSt] at hns
          have hFresh : ∀ v, ¬ (p0, ksa, v) ∈ env.ksaProp := fun v hm => hspec.1 v (ihProp _ hm).1
          have hReach' : BEnvReachable k B { env with
              st := setAt env.st p0 (match B.nextStep p0 (env.st p0) with
                | .ksaPropose _ _ n' => n' | _ => env.st p0)
              ksaProp := (p0, ksa, val) :: env.ksaProp } := by
            rw [hns]; dsimp only
            exact BEnvReachable.algKSAPropose p0 ksa val nxt ihReach hns hFresh
          have hSt' : setAt env.st p0 (match B.nextStep p0 (env.st p0) with
                | .ksaPropose _ _ n' => n' | _ => env.st p0) =
              gammaInfState hkn hk N B j oReset (t + 1) := by
            funext q
            by_cases hq : q = p0
            · subst q; rw [setAt_self, hns]; exact hstNxt.symm
            · rw [setAt_ne _ _ hq, ihSt, (hEvol.1 q hq).symm]
          have hOpen' := hOpenPreserved env.openInv (fun _ _ => rfl)
            (by rw [hOpenProc]; exact (hOpenSame (fun _ h => by cases h) (fun _ h => by cases h)).symm)
          refine ⟨hReach', hSt', hOpen'.1, hOpen'.2.1, hOpen'.2.2, hMonoRest.1, hMonoRest.2.1,
            ihSentMemIds, ihRecSentIds, hMonoRest.2.2.1, hMonoRest.2.2.2.1, ?_,
            hMonoRest.2.2.2.2.2, hSendNoStep (fun _ _ h => by cases h), ?_, ?_⟩
          · intro e he
            cases List.mem_cons.1 he with
            | inl h => subst h; exact ⟨hspec.2, hProcTag⟩
            | inr hrest => exact hMonoRest.2.2.2.2.1 e hrest
          · intro tp htp q ksa' v htpStep htpKeep
            cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 htp) with
            | inl hlt => exact List.mem_cons.2 (Or.inr (ihPropKeep tp hlt q ksa' v htpStep htpKeep))
            | inr heq => subst heq; rw [hα] at htpStep; cases htpStep; exact List.mem_cons.2 (Or.inl rfl)
          · intro e he; obtain ⟨q, hq⟩ := ihDecProp e he; exact ⟨q, List.mem_cons_of_mem _ hq⟩
        | bcastDeliver sender msg =>
          dsimp only
          have hevAct := hEvol.2; dsimp only at hevAct
          obtain ⟨nxt, hns, hstNxt⟩ := hevAct
          rw [← ihSt] at hns
          have hReach' : BEnvReachable k B { env with
              st := setAt env.st p0 (match B.nextStep p0 (env.st p0) with
                | .bcastDeliver _ _ n' => n' | _ => env.st p0) } := by
            rw [hns]; dsimp only
            exact BEnvReachable.algBcastDeliver p0 sender msg nxt ihReach hns
          have hSt' : setAt env.st p0 (match B.nextStep p0 (env.st p0) with
                | .bcastDeliver _ _ n' => n' | _ => env.st p0) =
              gammaInfState hkn hk N B j oReset (t + 1) := by
            funext q
            by_cases hq : q = p0
            · subst q; rw [setAt_self, hns]; exact hstNxt.symm
            · rw [setAt_ne _ _ hq, ihSt, (hEvol.1 q hq).symm]
          have hOpen' := hOpenPreserved env.openInv (fun _ _ => rfl)
            (by rw [hOpenProc]; exact (hOpenSame (fun _ h => by cases h) (fun _ h => by cases h)).symm)
          exact ⟨hReach', hSt', hOpen'.1, hOpen'.2.1, hOpen'.2.2, hMonoRest.1, hMonoRest.2.1,
            ihSentMemIds, ihRecSentIds, hMonoRest.2.2.1, hMonoRest.2.2.2.1, hMonoRest.2.2.2.2.1,
            hMonoRest.2.2.2.2.2, hSendNoStep (fun _ _ h => by cases h),
            hPropNoStep (fun _ _ h => by cases h), ihDecProp⟩
        | bcastReturn msg =>
          dsimp only
          have hspec := hsum.bcastReturn_spec p0 msg hα
          have hevAct := hEvol.2; dsimp only at hevAct
          obtain ⟨nxt, hns, hstNxt⟩ := hevAct
          rw [← ihSt] at hns
          have hReach' : BEnvReachable k B { env with
              st := setAt env.st p0 (match B.nextStep p0 (env.st p0) with
                | .bcastReturn _ n' => n' | _ => env.st p0)
              openInv := setAt env.openInv p0 none } := by
            rw [hns]; dsimp only
            exact BEnvReachable.algBcastReturn p0 msg nxt ihReach hns (by rw [hOpenProc]; exact hspec.1)
          have hSt' : setAt env.st p0 (match B.nextStep p0 (env.st p0) with
                | .bcastReturn _ n' => n' | _ => env.st p0) =
              gammaInfState hkn hk N B j oReset (t + 1) := by
            funext q
            by_cases hq : q = p0
            · subst q; rw [setAt_self, hns]; exact hstNxt.symm
            · rw [setAt_ne _ _ hq, ihSt, (hEvol.1 q hq).symm]
          have hOpen' := hOpenPreserved (setAt env.openInv p0 none)
            (fun q hq => setAt_ne _ _ hq) (by rw [setAt_self, hspec.2])
          exact ⟨hReach', hSt', hOpen'.1, hOpen'.2.1, hOpen'.2.2, hMonoRest.1, hMonoRest.2.1,
            ihSentMemIds, ihRecSentIds, hMonoRest.2.2.1, hMonoRest.2.2.2.1, hMonoRest.2.2.2.2.1,
            hMonoRest.2.2.2.2.2, hSendNoStep (fun _ _ h => by cases h),
            hPropNoStep (fun _ _ h => by cases h), ihDecProp⟩
      · refine hStutter ?_ (by simp [gammaInfTrace, hα, hkeep]) ?_
        · dsimp only [gammaPrefixEnv, env]; rw [hα]; dsimp only; simp [hkeep]
        · intro stp' hs' hkp'
          rw [hα] at hs'; cases hs'; exact absurd hkp' hkeep

end GammaPlusTrace

end PNP.GayMP24NSoloLemma14Core
