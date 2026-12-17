/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KhanchandaniW19TwoElemCASCore
import PNP.KhanchandaniW19CASHistoryInv

/-!
# Khanchandani–Wattenhofer (2019/2020) `CAS` Linearizability (`Lemmas 5–13`, `Theorem 14`)

This module formalizes `Lemmas 5–13`, complete Herlihy–Wing linearizability (`Theorem 14`) for both
single-CAS (`2n + 2` registers) and multi-CAS (`2m + 2n` registers) Algorithm 1, register bit-width
bounds (`O(log T + log n + W)`), and the obstruction-free binary consensus simulation compiler over
`Ovens23.DetAlgo`, building strictly on `PNP.KhanchandaniW19TwoElemCASCore` and
`PNP.KhanchandaniW19CASHistoryInv`.

In particular, this module mechanizes the repaired arguments:
- **Repaired `Lemma 5` (`[P2-1]`):** Direct strong induction on the step entering Line 20, proving
  `seq15 - seq15 % 2 ≤ V[o].seq` and `seq5 + 2 ≤ V[o].seq` without assuming stalling helpers run
  Line 19.
- **Repaired `Lemma 9` (`[E4]`):** Allows `j = h` and `x ≥ 2`, using the global invariant
  `P[o].seq ≤ V[o].seq + 2`.
- **Repaired `Lemmas 10–13` (`[E3]`):** Under non-strict `useStrict = false` (`≤`), proves
  `casL20` returns `casAck true` iff `cid = vOwner o (seq5 + 2)`.
- **Complete Linearization (`[E5]` + `[P2-3]`):** Drops pending Case-4 calls, retains Case-3a
  pending calls with return `true`, places Case-3b completed calls at `(t19, 1, pid)` immediately
  after the Case-3a winner `(t19, 0, pid)`, and proves `Theorem 14`.
-/

set_option autoImplicit false

namespace PNP.KhanchandaniW19CASPaperLemmas

open PNP.Ovens23SwapModelCore
open PNP.KhanchandaniW19TwoElemCASCore
open PNP.KhanchandaniW19CASHistoryInv

/-! ## Section 3: Paper `Lemmas 5–13` (`[P2-1]`, `[E3]`, `[E4]`) -/

section PaperLemmas

/-- Prefix state-and-history pair after executing the first `k` steps of `sched`. -/
def stAt {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (k : ℕ) : CASSimState m n Val × AuxHist m n Val :=
  execHist useStrict defaultVal (initCfg hn initVal defaultVal, initHist m n defaultVal)
    (sched.take k)

/-- One-step unfolding of `stAt` at `t < sched.length`. -/
theorem stAt_succ {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) {t : ℕ} (ht : t < sched.length) :
    stAt hn initVal defaultVal useStrict sched (t + 1) =
      (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched t).1 sched[t],
       stepHist useStrict defaultVal (stAt hn initVal defaultVal useStrict sched t).1
         (stAt hn initVal defaultVal useStrict sched t).2 sched[t]) := by
  unfold stAt
  rw [List.take_succ_eq_append_getElem ht, execHist_append]
  rfl

/-- The first component of `stAt` equals `execCfgWith` on `sched.take k`. -/
theorem stAt_fst {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (k : ℕ) :
    (stAt hn initVal defaultVal useStrict sched k).1 =
      execCfgWith useStrict (initCfg hn initVal defaultVal) (sched.take k) :=
  execHist_fst _ _ _ _ _

/-- `HistInv` holds at every prefix `stAt ... k`. -/
theorem stAt_inv {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (k : ℕ) :
    HistInv initVal (stAt hn initVal defaultVal useStrict sched k).1
      (stAt hn initVal defaultVal useStrict sched k).2 :=
  histInv_exec hn useStrict initVal defaultVal (sched.take k)

/-- Step counter at prefix `k ≤ sched.length` equals `k`. -/
theorem stAt_stepCount {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) {k : ℕ} (hk : k ≤ sched.length) :
    (stAt hn initVal defaultVal useStrict sched k).1.stepCount = k := by
  rw [stAt_fst, execCfgWith_stepCount]
  simp [initCfg, List.length_take, hk]

private theorem stepCfgWith_invoke_reg {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (p : Fin n) (o : Fin m) (op : CASOp Val) :
    let s' := stepCfgWith useStrict s (.invoke p o op)
    s'.V = s.V ∧ s'.P = s.P ∧ s'.A = s.A ∧ s'.R = s.R := by
  cases hpc : s.pc p with
  | idle =>
    cases op with
    | read => simp [stepCfgWith, hpc]
    | cas a b => dsimp only [stepCfgWith]; rw [hpc]; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => cases op <;> simp [stepCfgWith, hpc]

private theorem stepCfgWith_invoke_idle_calls {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {s : CASSimState m n Val} {p : Fin n} (hpc : s.pc p = .idle)
    (o : Fin m) (op : CASOp Val) :
    ∃ hlen : (stepCfgWith useStrict s (.invoke p o op)).calls.length = s.calls.length + 1,
      ((stepCfgWith useStrict s (.invoke p o op)).calls[s.calls.length]'(by
        rw [hlen]; exact Nat.lt_succ_self _)).proc = p ∧
      ((stepCfgWith useStrict s (.invoke p o op)).calls[s.calls.length]'(by
        rw [hlen]; exact Nat.lt_succ_self _)).startStep = s.stepCount := by
  have hlen : (stepCfgWith useStrict s (.invoke p o op)).calls.length = s.calls.length + 1 := by
    cases op with
    | read => simp [stepCfgWith, hpc]
    | cas a b => dsimp only [stepCfgWith]; rw [hpc]; dsimp only; split_ifs <;> simp
  refine ⟨hlen, ?_, ?_⟩
  · cases op with
    | read => simp [stepCfgWith, hpc, List.getElem_append_right]
    | cas a b =>
      simp only [stepCfgWith, hpc]; split_ifs <;> simp [List.getElem_append_right]
  · cases op with
    | read => simp [stepCfgWith, hpc, List.getElem_append_right]
    | cas a b =>
      simp only [stepCfgWith, hpc]; split_ifs <;> simp [List.getElem_append_right]

private theorem stepCfgWith_invoke_nonidle_calls {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {s : CASSimState m n Val} {p : Fin n} (hne : s.pc p ≠ .idle)
    (o : Fin m) (op : CASOp Val) :
    (stepCfgWith useStrict s (.invoke p o op)).calls = s.calls := by
  cases hpc : s.pc p
  · exact False.elim (hne hpc)
  all_goals simp [stepCfgWith, hpc]

private theorem stepCfgWith_advance_calls_len {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (p : Fin n) :
    (stepCfgWith useStrict s (.advance p)).calls.length = s.calls.length := by
  cases hpc : s.pc p <;> simp [stepCfgWith, hpc]

private theorem stepCfgWith_advance_P_ne {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {s : CASSimState m n Val} {p : Fin n}
    (h13 : ∀ cid o s5 ci, s.pc p ≠ .casL13 cid o s5 ci)
    (h14 : ∀ cid o s5 ci, s.pc p ≠ .casL14 cid o s5 ci) :
    (stepCfgWith useStrict s (.advance p)).P = s.P := by
  cases hpc : s.pc p with
  | casL13 _ _ _ _ => exact False.elim (h13 _ _ _ _ hpc)
  | casL14 _ _ _ _ => exact False.elim (h14 _ _ _ _ hpc)
  | _ => simp [stepCfgWith, hpc]

private theorem stepCfgWith_advance_V_ne {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {s : CASSimState m n Val} {p : Fin n}
    (h19 : ∀ cid o s5 ci s15 val16, s.pc p ≠ .casL19 cid o s5 ci s15 val16) :
    (stepCfgWith useStrict s (.advance p)).V = s.V := by
  cases hpc : s.pc p with
  | casL19 _ _ _ _ _ _ => exact False.elim (h19 _ _ _ _ _ _ hpc)
  | _ => simp [stepCfgWith, hpc]

private theorem getElem_finishCall_eq {m n : ℕ} {Val : Type}
    (calls : List (CallRecord m n Val)) (cid te : ℕ) (ret : CASResp Val)
    {i : ℕ} (hi : i < calls.length)
    (hid : ∀ j (hj : j < calls.length), calls[j].callId = j) (heq : i = cid)
    (hii : i < (finishCall calls cid te ret).length) :
    (finishCall calls cid te ret)[i]'hii = { calls[i] with endStep := some te, ret := some ret } := by
  subst heq; unfold finishCall at hii ⊢; simp [List.getElem_map, hid i hi]

private theorem calls_getElem_congr {m n : ℕ} {Val : Type}
    {l₁ l₂ : List (CallRecord m n Val)} (heq : l₁ = l₂) {i₁ i₂ : ℕ} (hi : i₁ = i₂)
    (h₁ : i₁ < l₁.length) (h₂ : i₂ < l₂.length) :
    l₁[i₁]'h₁ = l₂[i₂]'h₂ := by
  subst heq hi; rfl

/-- Single-step stability of call records, `callHist`, `pWinAt`, `vOwner`, and `vWriteStep`. -/
private theorem stepHist_stable {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {initVal : Fin m → Val} {defaultVal : Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    (act : SchedAct m n Val) :
    let s' := stepCfgWith useStrict s act
    let h' := stepHist useStrict defaultVal s h act
    s.calls.length ≤ s'.calls.length ∧
    (∀ i (hi' : i < s.calls.length) (hii : i < s'.calls.length),
      let c' := s'.calls[i]'hii
      c'.callId = s.calls[i].callId ∧ c'.proc = s.calls[i].proc ∧ c'.obj = s.calls[i].obj ∧
      c'.op = s.calls[i].op ∧ c'.startStep = s.calls[i].startStep ∧
      (∀ te, s.calls[i].endStep = some te → c' = s.calls[i]) ∧
      (h'.callHist i).ci = (h.callHist i).ci ∧ (h'.callHist i).seq5 = (h.callHist i).seq5 ∧
      (h'.callHist i).newVal = (h.callHist i).newVal ∧
      ((h.callHist i).didL13 = true → (h'.callHist i).didL13 = true) ∧
      (∀ t20, (h.callHist i).t20Enter = some t20 →
        (h'.callHist i).t20Enter = some t20 ∧
        (h'.callHist i).seq15Read = (h.callHist i).seq15Read)) ∧
    (∀ o x, x ≤ (s.P o).seq → h'.pWinAt o x = h.pWinAt o x) ∧
    (∀ o y, y ≤ (s.V o).seq → h'.vOwner o y = h.vOwner o y ∧ h'.vWriteStep o y = h.vWriteStep o y) := by
  refine ⟨stepCfgWith_calls_mono useStrict s act, ?_, ?_, ?_⟩
  · intro i hi' hii
    cases act with
    | invoke p o op =>
      dsimp only [stepCfgWith, stepHist] at hii ⊢; revert hii
      cases hpc : s.pc p
      · cases op with
        | read =>
          intro hii; simp [List.getElem_append_left hi', Function.update_of_ne (ne_of_lt hi')]
        | cas a b =>
          intro hii; dsimp only; split_ifs <;>
            simp [List.getElem_append_left hi', Function.update_of_ne (ne_of_lt hi')]
      all_goals (intro hii; simp)
    | advance p =>
      have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk
      dsimp only [stepCfgWith, stepHist] at hii ⊢; revert hii
      cases hpc : s.pc p <;> rw [hpc] at hpOk <;> dsimp only
      · intro _; simp
      · intro _; simp
      · intro _; simp
      · rename_i cid _ _ _; intro hii
        rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht20, _⟩
        by_cases hic : i = cid <;> split_ifs <;> simp [Function.update_of_ne, hic, ht20]
      · rename_i cid _ _ _; intro hii
        rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, h13, _, _, ht20, _⟩
        by_cases hic : i = cid <;> split_ifs <;> simp [Function.update_of_ne, hic, h13, ht20]
      · rename_i cid _ _ _; intro hii
        rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, h13, _, _, ht20, _⟩
        by_cases hic : i = cid <;> simp [Function.update_of_ne, hic, h13, ht20]
      · rename_i cid _ _ _ _ _ _; intro hii
        rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, h13, _, _, ht20, _⟩
        by_cases hic : i = cid <;> split_ifs <;> simp [Function.update_of_ne, hic, h13, ht20]
      · intro _; split_ifs <;> simp
      · rename_i cid _ _ _ _ _; intro hii
        rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, h13, _, _, ht20, _⟩
        by_cases hic : i = cid <;> split_ifs <;> simp [Function.update_of_ne, hic, h13, ht20]
      · rename_i cid _ _ _; intro hii
        rcases hpOk with ⟨hcid, _, _, _, hend, _⟩
        by_cases hic : i = cid
        · subst hic
          have hceq : (finishCall s.calls i s.stepCount (.casAck (s.R p).ret))[i]'hii =
              { s.calls[i] with endStep := some s.stepCount, ret := some (.casAck (s.R p).ret) } :=
            getElem_finishCall_eq s.calls i s.stepCount (.casAck (s.R p).ret) hi' hi.calls_id rfl hii
          rw [hceq]
          refine ⟨rfl, rfl, rfl, rfl, rfl, fun te hte => ?_, rfl, rfl, rfl, id, fun _ ht => ⟨ht, rfl⟩⟩
          rw [hend] at hte; cases hte
        · have hne := getElem_finishCall_ne s.calls _ s.stepCount (.casAck (s.R p).ret)
            hi' hi.calls_id hic
          simp [hne]
  · intro o x hx
    cases act with
    | invoke p _ op =>
      cases hpc : s.pc p <;> cases op <;> try (simp [stepHist, hpc]; done)
      · dsimp only [stepHist]; rw [hpc]; dsimp only; split_ifs <;> rfl
    | advance p =>
      cases hpc : s.pc p with
      | casL14 cid o' s5 ci =>
        dsimp only [stepHist]; rw [hpc]; dsimp only; split_ifs with hlt
        · by_cases hoo : o' = o
          · subst hoo; dsimp only
            rw [Function.update_self, Function.update_of_ne (by omega : x ≠ s5 + 2)]
          · dsimp only; rw [Function.update_of_ne (Ne.symm hoo)]
        · rfl
      | _ =>
        dsimp only [stepHist]; rw [hpc]
        all_goals (try (dsimp only; (try split_ifs) <;> rfl))
  · intro o y hy
    cases act with
    | invoke p _ op =>
      cases hpc : s.pc p <;> cases op <;> try (simp [stepHist, hpc]; done)
      · dsimp only [stepHist]; rw [hpc]; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
    | advance p =>
      cases hpc : s.pc p with
      | casL19 cid o' s5 ci s15 val16 =>
        dsimp only [stepHist]; rw [hpc]; dsimp only; split_ifs with hlt
        · by_cases hoo : o' = o
          · subst hoo; dsimp only
            simp only [Function.update_self]
            exact ⟨by rw [Function.update_of_ne (by omega : y ≠ s15)],
              by rw [Function.update_of_ne (by omega : y ≠ s15)]⟩
          · dsimp only; exact ⟨by rw [Function.update_of_ne (Ne.symm hoo)],
              by rw [Function.update_of_ne (Ne.symm hoo)]⟩
        · exact ⟨rfl, rfl⟩
      | _ =>
        dsimp only [stepHist]; rw [hpc]
        all_goals (try (dsimp only; (try split_ifs) <;> exact ⟨rfl, rfl⟩))

/-- Multi-step stability across prefixes `k₁ ≤ k₂ ≤ sched.length`. -/
theorem execHist_stable {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hk₂ : k₂ ≤ sched.length) :
    let st₁ := stAt hn initVal defaultVal useStrict sched k₁
    let st₂ := stAt hn initVal defaultVal useStrict sched k₂
    st₁.1.calls.length ≤ st₂.1.calls.length ∧
    (∀ i (hi₁ : i < st₁.1.calls.length) (hi₂ : i < st₂.1.calls.length),
      (st₂.1.calls[i]'hi₂).callId = st₁.1.calls[i].callId ∧
      (st₂.1.calls[i]'hi₂).proc = st₁.1.calls[i].proc ∧
      (st₂.1.calls[i]'hi₂).obj = st₁.1.calls[i].obj ∧
      (st₂.1.calls[i]'hi₂).op = st₁.1.calls[i].op ∧
      (st₂.1.calls[i]'hi₂).startStep = st₁.1.calls[i].startStep ∧
      (∀ te, st₁.1.calls[i].endStep = some te → st₂.1.calls[i]'hi₂ = st₁.1.calls[i]) ∧
      (st₂.2.callHist i).ci = (st₁.2.callHist i).ci ∧
      (st₂.2.callHist i).seq5 = (st₁.2.callHist i).seq5 ∧
      (st₂.2.callHist i).newVal = (st₁.2.callHist i).newVal ∧
      ((st₁.2.callHist i).didL13 = true → (st₂.2.callHist i).didL13 = true) ∧
      (∀ t20, (st₁.2.callHist i).t20Enter = some t20 →
        (st₂.2.callHist i).t20Enter = some t20 ∧
        (st₂.2.callHist i).seq15Read = (st₁.2.callHist i).seq15Read)) ∧
    (∀ o x, x ≤ (st₁.1.P o).seq → st₂.2.pWinAt o x = st₁.2.pWinAt o x) ∧
    (∀ o y, y ≤ (st₁.1.V o).seq → st₂.2.vOwner o y = st₁.2.vOwner o y ∧
      st₂.2.vWriteStep o y = st₁.2.vWriteStep o y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact ⟨le_rfl, fun i _ _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      rfl, rfl, rfl, id, fun _ ht => ⟨ht, rfl⟩⟩, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | succ d ih =>
    have hlt : k₁ + d < sched.length := by omega
    have hprev := ih (Nat.le_add_right k₁ d) (by omega)
    have hs := stepHist_stable useStrict (defaultVal := defaultVal)
      (stAt_inv hn initVal defaultVal useStrict sched (k₁ + d)) sched[k₁ + d]
    have hmono := execCfgWith_mono hn initVal defaultVal useStrict sched (Nat.le_add_right k₁ d)
    have hlen : (stAt hn initVal defaultVal useStrict sched (k₁ + (d + 1))).1.calls.length ≥
        (stAt hn initVal defaultVal useStrict sched (k₁ + d)).1.calls.length := by
      rw [← Nat.add_assoc, stAt_succ hn initVal defaultVal useStrict sched hlt]; exact hs.1
    refine ⟨le_trans hprev.1 hlen, fun i hi₁ hi₂ => ?_, fun o x hx => ?_, fun o y hy => ?_⟩
    · have him : i < (stAt hn initVal defaultVal useStrict sched (k₁ + d)).1.calls.length :=
        lt_of_lt_of_le hi₁ hprev.1
      have hp := hprev.2.1 i hi₁ him
      have hi₂' : i < (stepCfgWith useStrict
          (stAt hn initVal defaultVal useStrict sched (k₁ + d)).1 sched[k₁ + d]).calls.length := by
        simpa [← Nat.add_assoc, stAt_succ hn initVal defaultVal useStrict sched hlt] using hi₂
      have hm := hs.2.1 i him hi₂'
      revert hi₂
      rw [← Nat.add_assoc, stAt_succ hn initVal defaultVal useStrict sched hlt]
      intro _
      exact ⟨hm.1.trans hp.1, hm.2.1.trans hp.2.1, hm.2.2.1.trans hp.2.2.1,
        hm.2.2.2.1.trans hp.2.2.2.1, hm.2.2.2.2.1.trans hp.2.2.2.2.1,
        fun te hte => (hm.2.2.2.2.2.1 te (by rw [hp.2.2.2.2.2.1 te hte]; exact hte)).trans
          (hp.2.2.2.2.2.1 te hte),
        hm.2.2.2.2.2.2.1.trans hp.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1.trans hp.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.1.trans hp.2.2.2.2.2.2.2.2.1,
        fun hd => hm.2.2.2.2.2.2.2.2.2.1 (hp.2.2.2.2.2.2.2.2.2.1 hd),
        fun t h => ⟨(hm.2.2.2.2.2.2.2.2.2.2 t (hp.2.2.2.2.2.2.2.2.2.2 t h).1).1,
          (hm.2.2.2.2.2.2.2.2.2.2 t (hp.2.2.2.2.2.2.2.2.2.2 t h).1).2.trans
            (hp.2.2.2.2.2.2.2.2.2.2 t h).2⟩⟩
    · dsimp only at hmono; rw [← stAt_fst, ← stAt_fst] at hmono
      rw [← Nat.add_assoc, stAt_succ hn initVal defaultVal useStrict sched hlt]
      rw [hs.2.2.1 o x (le_trans hx (hmono.2.1 o))]
      exact hprev.2.2.1 o x hx
    · dsimp only at hmono; rw [← stAt_fst, ← stAt_fst] at hmono
      rw [← Nat.add_assoc, stAt_succ hn initVal defaultVal useStrict sched hlt]
      have hvo := hs.2.2.2 o y (le_trans hy (hmono.1 o))
      have hp := hprev.2.2.2 o y hy
      exact ⟨hvo.1.trans hp.1, hvo.2.trans hp.2⟩

/-- Any call with `didL13 = true` already recorded its `ci` into `A[proc].c` at Line 11. -/
private theorem didL13_le_aC {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (k : ℕ) (hk : k ≤ sched.length) :
    ∀ w (hw : w < (stAt hn initVal defaultVal useStrict sched k).1.calls.length),
      ((stAt hn initVal defaultVal useStrict sched k).2.callHist w).didL13 = true →
      ((stAt hn initVal defaultVal useStrict sched k).2.callHist w).ci ≤
        ((stAt hn initVal defaultVal useStrict sched k).1.A
          (stAt hn initVal defaultVal useStrict sched k).1.calls[w].proc).c := by
  induction k with
  | zero => intro w hw; simp [stAt, initCfg] at hw
  | succ k ih =>
    have hlt : k < sched.length := by omega
    have hprev := ih (by omega)
    have hi := stAt_inv hn initVal defaultVal useStrict sched k
    have hs := stepHist_stable useStrict (defaultVal := defaultVal) hi sched[k]
    have ha := (stepCfgWith_reg_mono useStrict hi.sim sched[k]).2.2.1
    rw [stAt_succ hn initVal defaultVal useStrict sched hlt]
    intro w hw hd
    by_cases hltw : w < (stAt hn initVal defaultVal useStrict sched k).1.calls.length
    · have hm := hs.2.1 w hltw hw
      rw [hm.2.1, hm.2.2.2.2.2.2.1]
      have hsame_or_13 :
          ((stepHist useStrict defaultVal (stAt hn initVal defaultVal useStrict sched k).1
              (stAt hn initVal defaultVal useStrict sched k).2 sched[k]).callHist w).didL13 =
            ((stAt hn initVal defaultVal useStrict sched k).2.callHist w).didL13 ∨
          ∃ p o seq5 ci, sched[k] = .advance p ∧
            (stAt hn initVal defaultVal useStrict sched k).1.pc p = .casL13 w o seq5 ci := by
        cases hact : sched[k] with
        | invoke p o op =>
          cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p <;> cases op <;>
            simp [stepHist, hpc, Function.update_of_ne (ne_of_lt hltw)]
          · split_ifs <;> simp [Function.update_of_ne (ne_of_lt hltw)]
        | advance p =>
          cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p with
          | casL13 cid _ _ _ =>
            dsimp only [stepHist]; rw [hpc]; dsimp only
            by_cases hwe : w = cid
            · exact Or.inr ⟨p, _, _, _, rfl, hwe ▸ hpc⟩
            · left; split_ifs <;> simp [Function.update_of_ne hwe]
          | casL14 cid _ _ _ =>
            left; dsimp only [stepHist]; rw [hpc]; dsimp only; split_ifs <;>
              (by_cases hwe : w = cid <;> simp [hwe])
          | casL15 cid _ _ _ =>
            left; dsimp only [stepHist]; rw [hpc]; dsimp only
            by_cases hwe : w = cid <;> simp [hwe]
          | casL16 cid _ _ _ _ _ _ =>
            left; dsimp only [stepHist]; rw [hpc]; dsimp only; split_ifs <;>
              (by_cases hwe : w = cid <;> simp [hwe])
          | casL18 _ _ _ _ _ _ _ _ _ =>
            left; dsimp only [stepHist]; rw [hpc]; dsimp only; split_ifs <;> rfl
          | casL19 cid _ _ _ _ _ =>
            left; dsimp only [stepHist]; rw [hpc]; dsimp only; split_ifs <;>
              (by_cases hwe : w = cid <;> simp [hwe])
          | _ => left; simp [stepHist, hpc]
      rcases hsame_or_13 with hsame | ⟨p, o, seq5, ci, hact, hpc⟩
      · rw [hsame] at hd; exact le_trans (hprev w hltw hd) (ha _)
      · have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
        have hsOk := hi.sim.pc_ok p; unfold pcInv at hsOk; rw [hpc] at hsOk
        rcases hpOk with ⟨_, _, hp, _, _, _, _, hci, _⟩
        rw [hp, hci]; exact le_trans (by omega) (ha p)
    · exfalso
      cases hact : sched[k] with
      | invoke p o op =>
        rw [hact] at hw hd
        cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p
        · cases op with
          | read =>
            dsimp only [stepCfgWith, stepHist] at hw hd; rw [hpc] at hw hd; dsimp only at hw hd
            have hwe : w = (stAt hn initVal defaultVal useStrict sched k).1.calls.length := by
              simp at hw; omega
            subst hwe; simp [Function.update_self] at hd
          | cas a b =>
            dsimp only [stepCfgWith, stepHist] at hw hd; rw [hpc] at hw hd; dsimp only at hw hd
            split_ifs at hw hd <;>
              (have hwe : w = (stAt hn initVal defaultVal useStrict sched k).1.calls.length := by
                simp at hw; omega
               subst hwe; simp [Function.update_self] at hd)
        all_goals
          have hlen := stepCfgWith_invoke_nonidle_calls useStrict
            (show (stAt hn initVal defaultVal useStrict sched k).1.pc p ≠ .idle by rw [hpc]; simp)
            o op
          dsimp only at hw; rw [hlen] at hw; omega
      | advance p =>
        rw [hact] at hw
        have heq := stepCfgWith_advance_calls_len useStrict
          (stAt hn initVal defaultVal useStrict sched k).1 p
        dsimp only at hw; omega

/-- Two distinct calls by the same process are real-time ordered (`c₁.endStep < c₂.startStep`). -/
theorem same_proc_calls_precede {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) {k : ℕ} (hk : k ≤ sched.length) :
    let s := (stAt hn initVal defaultVal useStrict sched k).1
    ∀ i j (hi : i < s.calls.length) (hj : j < s.calls.length),
      i < j → s.calls[i].proc = s.calls[j].proc → s.calls[i].Precedes s.calls[j] := by
  induction k with
  | zero => intro s i j hi; simp [s, stAt, execHist, initCfg] at hi
  | succ k ih =>
    intro s i j hi' hj' hij hpr
    have hk' : k < sched.length := by omega
    have hi_k := stAt_inv hn initVal defaultVal useStrict sched k
    have hs := stepHist_stable useStrict (defaultVal := defaultVal) hi_k sched[k]
    dsimp only [s] at hi' hj' hpr ⊢
    revert hi' hj' hpr
    rw [stAt_succ hn initVal defaultVal useStrict sched hk']
    intro hi' hj' hpr
    let sk := (stAt hn initVal defaultVal useStrict sched k).1
    let hk_aux := (stAt hn initVal defaultVal useStrict sched k).2
    by_cases hj_old : j < sk.calls.length
    · have hi_old : i < sk.calls.length := lt_trans hij hj_old
      have mi := hs.2.1 i hi_old hi'
      have mj := hs.2.1 j hj_old hj'
      obtain ⟨te, hte, hlt⟩ := ih (by omega) i j hi_old hj_old hij (by rw [← mi.2.1, ← mj.2.1]; exact hpr)
      refine ⟨te, ?_, by rw [mj.2.2.2.2.1]; exact hlt⟩
      rw [mi.2.2.2.2.2.1 te hte]; exact hte
    · obtain ⟨act, hact⟩ : ∃ a, sched[k] = a := ⟨sched[k], rfl⟩
      cases act with
      | advance p =>
        rw [hact] at hj'
        have heq := stepCfgWith_advance_calls_len useStrict sk p
        exact False.elim (hj_old (by dsimp only [sk] at *; omega))
      | invoke p o op =>
        have hpc_idle : sk.pc p = .idle := by
          by_contra hne
          have hj'' : j < (stepCfgWith useStrict sk (.invoke p o op)).calls.length := by
            rw [← hact]; exact hj'
          have heq := stepCfgWith_invoke_nonidle_calls useStrict hne o op
          exact hj_old (by dsimp only [sk] at heq hj'' ⊢; rw [heq] at hj''; exact hj'')
        obtain ⟨hlen_eq, hnew_pr, hnew_st⟩ := stepCfgWith_invoke_idle_calls useStrict hpc_idle o op
        have hj_eq : j = sk.calls.length := by
          have hj'' : j < (stepCfgWith useStrict sk (.invoke p o op)).calls.length := by
            rw [← hact]; exact hj'
          omega
        have hi_old : i < sk.calls.length := by omega
        have mi := hs.2.1 i hi_old hi'
        have heq_c : (stepCfgWith useStrict sk sched[k]).calls =
            (stepCfgWith useStrict sk (.invoke p o op)).calls :=
          congrArg (fun a => (stepCfgWith useStrict sk a).calls) hact
        have hj_pr : ((stepCfgWith useStrict sk sched[k]).calls[j]'hj').proc = p := by
          rw [calls_getElem_congr heq_c hj_eq hj' (by rw [hlen_eq]; exact Nat.lt_succ_self _)]
          exact hnew_pr
        have hip : sk.calls[i].proc = p := by
          rw [← mi.2.1, hpr, hj_pr]
        have hci0_or : (hk_aux.callHist i).ci = 0 ∨ 1 ≤ (hk_aux.callHist i).ci := by omega
        obtain ⟨te, hte⟩ : ∃ te, sk.calls[i].endStep = some te := by
          rcases hci0_or with hc0 | hc1
          · exact ⟨_, ((hi_k.calls_meta i hi_old).2.2.2.2.2.2.2.1 hc0).1⟩
          · obtain ⟨hle, hcc, _⟩ := (hi_k.calls_meta i hi_old).2.2.2.2.2.2.2.2 hc1
            obtain ⟨_, _, _, hiff⟩ := (hi_k.counter_bounds (sk.calls[i].proc) (hk_aux.callHist i).ci).1
              ⟨hc1, hle⟩
            cases he : sk.calls[i].endStep with
            | some te => exact ⟨te, rfl⟩
            | none =>
              have hnd_cc : sk.calls[hk_aux.counterCall (sk.calls[i].proc)
                  (hk_aux.callHist i).ci].endStep = none := by
                rw [calls_getElem_congr rfl hcc _ hi_old]; exact he
              exact False.elim ((hiff.1 hnd_cc).1 (by rw [hip]; exact hpc_idle))
        refine ⟨te, ?_, ?_⟩
        · rw [mi.2.2.2.2.2.1 te hte]; exact hte
        · rw [calls_getElem_congr heq_c hj_eq hj' (by rw [hlen_eq]; exact Nat.lt_succ_self _), hnew_st]
          exact (hi_k.calls_end_bounds i hi_old te hte).2

/-- Call `startStep` values are strictly increasing with call index `i < j`. -/
theorem startStep_strict_mono {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (k : ℕ) (hk : k ≤ sched.length) :
    let s := (stAt hn initVal defaultVal useStrict sched k).1
    (∀ i (hi : i < s.calls.length), s.calls[i].startStep < k) ∧
    (∀ i j (hi : i < s.calls.length) (hj : j < s.calls.length),
      i < j → s.calls[i].startStep < s.calls[j].startStep) := by
  induction k with
  | zero =>
    intro s; constructor
    · intro i hi; simp [s, stAt, execHist, initCfg] at hi
    · intro i j hi; simp [s, stAt, execHist, initCfg] at hi
  | succ k ih =>
    have hlt : k < sched.length := by omega
    obtain ⟨ih_lt, ih_mono⟩ := ih (by omega)
    have hs := stepHist_stable useStrict (defaultVal := defaultVal)
      (stAt_inv hn initVal defaultVal useStrict sched k) sched[k]
    have hsc := stAt_stepCount hn initVal defaultVal useStrict sched (show k ≤ sched.length by omega)
    intro s; dsimp only [s]; rw [stAt_succ hn initVal defaultVal useStrict sched hlt]; dsimp only
    cases hact : sched[k] with
    | advance p =>
      have hs_a := stepHist_stable useStrict (defaultVal := defaultVal)
        (stAt_inv hn initVal defaultVal useStrict sched k) (.advance p)
      have hlen := stepCfgWith_advance_calls_len useStrict
        (stAt hn initVal defaultVal useStrict sched k).1 p
      constructor
      · intro i hi; rw [(hs_a.2.1 i (by omega) hi).2.2.2.2.1]
        exact lt_trans (ih_lt i (by omega)) (lt_add_one k)
      · intro i j hi hj hij
        rw [(hs_a.2.1 i (by omega) hi).2.2.2.2.1, (hs_a.2.1 j (by omega) hj).2.2.2.2.1]
        exact ih_mono i j (by omega) (by omega) hij
    | invoke p o op =>
      have hs_i := stepHist_stable useStrict (defaultVal := defaultVal)
        (stAt_inv hn initVal defaultVal useStrict sched k) (.invoke p o op)
      by_cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p = .idle
      · obtain ⟨hlen_eq, _, hnew_st⟩ := stepCfgWith_invoke_idle_calls useStrict hpc o op
        refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
        · by_cases ho : i < (stAt hn initVal defaultVal useStrict sched k).1.calls.length
          · rw [(hs_i.2.1 i ho hi).2.2.2.2.1]; exact lt_trans (ih_lt i ho) (lt_add_one k)
          · have he : i = (stAt hn initVal defaultVal useStrict sched k).1.calls.length := by omega
            rw [calls_getElem_congr rfl he hi (by rw [hlen_eq]; exact Nat.lt_succ_self _), hnew_st, hsc]
            exact lt_add_one k
        · by_cases hj_o : j < (stAt hn initVal defaultVal useStrict sched k).1.calls.length
          · rw [(hs_i.2.1 i (lt_trans hij hj_o) hi).2.2.2.2.1, (hs_i.2.1 j hj_o hj).2.2.2.2.1]
            exact ih_mono i j (lt_trans hij hj_o) hj_o hij
          · have hj_e : j = (stAt hn initVal defaultVal useStrict sched k).1.calls.length := by omega
            rw [(hs_i.2.1 i (by omega) hi).2.2.2.2.1,
              calls_getElem_congr rfl hj_e hj (by rw [hlen_eq]; exact Nat.lt_succ_self _), hnew_st, hsc]
            exact ih_lt i (by omega)
      · have hcalls := stepCfgWith_invoke_nonidle_calls useStrict hpc o op
        have hlen : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.invoke p o op)).calls.length =
            (stAt hn initVal defaultVal useStrict sched k).1.calls.length := by rw [hcalls]
        constructor
        · intro i hi; rw [(hs_i.2.1 i (by omega) hi).2.2.2.2.1]
          exact lt_trans (ih_lt i (by omega)) (lt_add_one k)
        · intro i j hi hj hij
          rw [(hs_i.2.1 i (by omega) hi).2.2.2.2.1, (hs_i.2.1 j (by omega) hj).2.2.2.2.1]
          exact ih_mono i j (by omega) (by omega) hij

/-- **Lemma 6 (Unique Winner per Even `V[o].seq` Step):** At every even `x ≥ 2` with
`x ≤ (s.V o).seq`, `V[o]` was first raised from `x - 2` to `x` at step `t = h.vWriteStep o x`
by the unique winning slow-path call `w = h.vOwner o x = h.pWinAt o x` (`w.seq5 = x - 2`). -/
theorem lemma6_vWrite_unique_winner {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    {o : Fin m} {x : ℕ} (hx2 : 2 ≤ x) (hxe : x % 2 = 0) (hxV : x ≤ (s.V o).seq) :
    let w := h.vOwner o x
    ∃ _hw : w < s.calls.length,
      s.calls[w].obj = o ∧ w = h.pWinAt o x ∧ (h.callHist w).seq5 = x - 2 ∧
      (h.callHist w).didL13 = true ∧ h.vWriteStep o x < s.stepCount ∧
      s.calls[w].startStep < h.vWriteStep o x := by
  obtain ⟨hw, ho, _, _, hpw, h5, h13, hlt, _, hst, _⟩ := (hi.vReg_ok o).2.2 x hx2 hxe hxV
  exact ⟨hw, ho, hpw, h5, h13, hlt, hst⟩

/-- **Lemma 7 (`P[o]` Stability Across Equal Even `P[o].seq`):** If `t₁ ≤ t₂ ≤ sched.length` and
`P[o].seq` has the same even value `x ≥ 2` at both `t₁` and `t₂`, then `(P o)` at `t₂` equals
`(P o)` at `t₁`. -/
theorem lemma7_pReg_stable_while_even {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (o : Fin m) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ sched.length)
    (_h2 : 2 ≤ ((stAt hn initVal defaultVal useStrict sched t₁).1.P o).seq)
    (hev : ((stAt hn initVal defaultVal useStrict sched t₁).1.P o).seq % 2 = 0)
    (heq : ((stAt hn initVal defaultVal useStrict sched t₂).1.P o).seq =
      ((stAt hn initVal defaultVal useStrict sched t₁).1.P o).seq) :
    (stAt hn initVal defaultVal useStrict sched t₂).1.P o =
      (stAt hn initVal defaultVal useStrict sched t₁).1.P o := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : t₁ + d < sched.length := by omega
    have hmono := execCfgWith_mono hn initVal defaultVal useStrict sched (Nat.le_add_right t₁ d)
    have hs_mono := stepCfgWith_reg_mono useStrict
      (stAt_inv hn initVal defaultVal useStrict sched (t₁ + d)).sim sched[t₁ + d]
    have hseq_d : ((stAt hn initVal defaultVal useStrict sched (t₁ + d)).1.P o).seq =
        ((stAt hn initVal defaultVal useStrict sched t₁).1.P o).seq := by
      have hm1 := hmono.2.1 o; have hm2 := hs_mono.2.1 o
      rw [← stAt_fst, ← stAt_fst] at hm1
      have hsucc : ((stAt hn initVal defaultVal useStrict sched (t₁ + (d + 1))).1.P o).seq ≥
          ((stAt hn initVal defaultVal useStrict sched (t₁ + d)).1.P o).seq := by
        rw [← Nat.add_assoc, stAt_succ hn initVal defaultVal useStrict sched hlt]; exact hm2
      omega
    have ih_eq := ih (Nat.le_add_right t₁ d) (by omega) hseq_d
    have hstep_same : ((stAt hn initVal defaultVal useStrict sched (t₁ + (d + 1))).1.P o).seq =
        ((stAt hn initVal defaultVal useStrict sched (t₁ + d)).1.P o).seq := by omega
    rw [← ih_eq]
    rw [← Nat.add_assoc, stAt_succ hn initVal defaultVal useStrict sched hlt] at hstep_same ⊢
    cases hact : sched[t₁ + d] with
    | invoke q o' op =>
      exact congrFun (stepCfgWith_invoke_reg useStrict _ q o' op).2.1 o
    | advance q =>
      rw [hact] at hstep_same
      have hi := stAt_inv hn initVal defaultVal useStrict sched (t₁ + d)
      cases hpc : (stAt hn initVal defaultVal useStrict sched (t₁ + d)).1.pc q with
      | casL13 cid o' s5 ci =>
        dsimp only [stepCfgWith] at hstep_same ⊢; rw [hpc] at hstep_same ⊢; dsimp only at hstep_same ⊢
        by_cases hoo : o' = o
        · subst o'; simp only [Function.update_self] at hstep_same ⊢
          have hsOk := hi.sim.pc_ok q; unfold pcInv at hsOk; rw [hpc] at hsOk
          split_ifs at hstep_same ⊢
          · simp only at hstep_same; omega
          · rfl
        · simp [Function.update_of_ne (Ne.symm hoo)]
      | casL14 cid o' s5 ci =>
        dsimp only [stepCfgWith] at hstep_same ⊢; rw [hpc] at hstep_same ⊢; dsimp only at hstep_same ⊢
        by_cases hoo : o' = o
        · subst o'; simp only [Function.update_self] at hstep_same ⊢
          split_ifs at hstep_same ⊢
          · simp only at hstep_same; cases hp0 : (stAt hn initVal defaultVal useStrict sched (t₁ + d)).1.P o
            simp only [hp0] at hstep_same; simp [hstep_same]
          · rfl
        · simp [Function.update_of_ne (Ne.symm hoo)]
      | _ =>
        exact congrFun (stepCfgWith_advance_P_ne useStrict (fun _ _ _ _ h => by simp [hpc] at h)
          (fun _ _ _ _ h => by simp [hpc] at h)) o

/-- **Lemma 8 (Winner Precedes Interfering Line-18 Helper):** When process `q` is at `.casL18`
with even `seq15` (`ca16 = cp15`), the winning call `w = h.pWinAt o seq15 = h.counterCall pid15 cp15`
already completed Line 11–13 (`w.seq5 = seq15 - 2`, `didL13 = true`), wrote `newVal` to `A[pid15]`,
and precedes `q`'s Line-18 step. -/
theorem lemma8_winner_precedes_loser_L18 {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    {q : Fin n} {cid : ℕ} {o : Fin m} {seq5 ci seq15 : ℕ} {pid15 : Fin n}
    {cp15 ca16 : ℕ} {val16 : Val}
    (hpc : s.pc q = .casL18 cid o seq5 ci seq15 pid15 cp15 ca16 val16) :
    let w := h.counterCall pid15 cp15
    ∃ _hw : w < s.calls.length,
      w = h.pWinAt o seq15 ∧ s.calls[w].proc = pid15 ∧ s.calls[w].obj = o ∧
      (h.callHist w).seq5 + 2 = seq15 ∧ (h.callHist w).didL13 = true ∧
      val16 = (h.callHist w).newVal ∧ val16 = h.aWrittenVal pid15 ca16 := by
  have hpOk := hi.pc_ok q; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, _, _, hpw, hkp, hko, _, hk5, hk13,
    haw, hnv⟩
  exact ⟨hw, hpw, hkp, hko, hk5, hk13, hnv, haw⟩

/-- **Repaired `Lemma 9` (`[E4]`):** For every even `x ≥ 2` with `x ≤ P[o].seq` at step `k`,
some process (possibly the same call `j` itself `[E4]`) executed Line 13 raising `P[o].seq` to
`x - 1` before Line 14 raised it to `x` at step `t14 < k`, and the winning call `w = h.pWinAt o x`
has `w.seq5 = x - 2 ≤ V[o].seq` (`P[o].seq ≤ V[o].seq + 2`). -/
theorem lemma9_pReg_preceding_casL13 {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) {k : ℕ} (hk : k ≤ sched.length) (o : Fin m)
    {x : ℕ} (hx2 : 2 ≤ x) (hxe : x % 2 = 0)
    (hxP : x ≤ ((stAt hn initVal defaultVal useStrict sched k).1.P o).seq) :
    let w := (stAt hn initVal defaultVal useStrict sched k).2.pWinAt o x
    ∃ t14 < k, ∃ _hw : w < (stAt hn initVal defaultVal useStrict sched k).1.calls.length,
      ((stAt hn initVal defaultVal useStrict sched t14).1.P o).seq = x - 1 ∧
      ((stAt hn initVal defaultVal useStrict sched (t14 + 1)).1.P o).seq = x ∧
      (stAt hn initVal defaultVal useStrict sched k).1.calls[w].obj = o ∧
      ((stAt hn initVal defaultVal useStrict sched k).2.callHist w).didL13 = true ∧
      ((stAt hn initVal defaultVal useStrict sched k).2.callHist w).seq5 = x - 2 ∧
      ((stAt hn initVal defaultVal useStrict sched k).1.P o).seq ≤
        ((stAt hn initVal defaultVal useStrict sched k).1.V o).seq + 2 := by
  classical
  let sAt := fun t => (stAt hn initVal defaultVal useStrict sched t).1
  let hAt := fun t => (stAt hn initVal defaultVal useStrict sched t).2
  have hex : ∃ t, t ≤ k ∧ x ≤ (sAt t |>.P o).seq := ⟨k, le_rfl, hxP⟩
  let t14p := Nat.find hex
  have ht14p_spec : t14p ≤ k ∧ x ≤ (sAt t14p |>.P o).seq := Nat.find_spec hex
  have ht14p_pos : 1 ≤ t14p := by
    by_contra h0; have hz : t14p = 0 := by omega
    rw [hz] at ht14p_spec; simp [sAt, stAt, initCfg] at ht14p_spec; omega
  let t14 := t14p - 1
  have ht14_lt : t14 < k := by omega
  have ht14_succ : t14 + 1 = t14p := by omega
  have ht14_prev : (sAt t14 |>.P o).seq < x := by
    by_contra hle; have := Nat.find_min hex (show t14 < t14p by omega); exact this ⟨by omega, by omega⟩
  have hstep14 : ∃ p cid seq5 ci, sched[t14] = .advance p ∧
      (sAt t14 |>.pc p) = .casL14 cid o seq5 ci ∧
      (sAt t14 |>.P o).seq ≤ seq5 + 2 ∧ seq5 + 2 ≥ x ∧ (sAt (t14 + 1) |>.P o).seq = seq5 + 2 := by
    have hst : sAt (t14 + 1) = stepCfgWith useStrict (sAt t14) sched[t14] := by
      dsimp only [sAt]; rw [stAt_succ hn initVal defaultVal useStrict sched (by omega)]
    have hafter : x ≤ (stepCfgWith useStrict (sAt t14) sched[t14] |>.P o).seq := by
      rw [← hst, ht14_succ]; exact ht14p_spec.2
    cases hact : sched[t14] with
    | invoke q o' op =>
      rw [hact, (stepCfgWith_invoke_reg useStrict (sAt t14) q o' op).2.1] at hafter; omega
    | advance p =>
      rw [hact] at hafter
      have hi14 := stAt_inv hn initVal defaultVal useStrict sched t14
      cases hpc : (sAt t14).pc p with
      | casL13 cid o' seq5 ci =>
        have hsOk := hi14.sim.pc_ok p; unfold pcInv at hsOk; rw [hpc] at hsOk
        dsimp only [stepCfgWith] at hafter; rw [hpc] at hafter; dsimp only at hafter
        by_cases hoo : o' = o
        · subst o'; simp only [Function.update_self] at hafter; split_ifs at hafter
          · have : x ≤ seq5 + 1 := by simpa using hafter
            have hseq_lt : (sAt t14 |>.P o).seq < seq5 + 1 := by omega
            have h5_le : seq5 ≤ (sAt t14 |>.V o).seq := hsOk.2.2.1
            have h5_even : seq5 % 2 = 0 := hsOk.2.2.2.1
            have hvP := hi14.vSeq_le_pSeq o
            dsimp only [sAt] at ht14_prev hseq_lt h5_le
            omega
          · omega
        · simp [Function.update_of_ne (Ne.symm hoo)] at hafter; omega
      | casL14 cid o' seq5 ci =>
        dsimp only [stepCfgWith] at hafter; rw [hpc] at hafter; dsimp only at hafter
        by_cases hoo : o' = o
        · subst o'; simp only [Function.update_self] at hafter; split_ifs at hafter with hle
          · exact ⟨p, cid, seq5, ci, rfl, hpc, hle, by simpa using hafter,
              by rw [hst, hact]; simp [stepCfgWith, hpc, hle]⟩
          · omega
        · simp [Function.update_of_ne (Ne.symm hoo)] at hafter; omega
      | _ =>
        rw [stepCfgWith_advance_P_ne useStrict (fun _ _ _ _ h => by simp [hpc] at h)
          (fun _ _ _ _ h => by simp [hpc] at h)] at hafter; omega
  obtain ⟨p, cid, seq5, ci, _, hpc14, _, hx_le, hP_after⟩ := hstep14
  have hi14 := stAt_inv hn initVal defaultVal useStrict sched t14
  have hsOk := hi14.sim.pc_ok p; unfold pcInv at hsOk; rw [hpc14] at hsOk
  have h5_even : seq5 % 2 = 0 := hsOk.2.2.2.1
  have h5_p : seq5 + 1 ≤ (sAt t14 |>.P o).seq := hsOk.2.2.2.2.2.2
  dsimp only [sAt] at ht14_prev h5_p hP_after
  have hseq_eq : seq5 + 2 = x := by omega
  have hP14_eq : (sAt t14 |>.P o).seq = x - 1 := by dsimp only [sAt]; omega
  have hP_after_eq : ((stAt hn initVal defaultVal useStrict sched (t14 + 1)).1.P o).seq = x := by
    rw [hP_after, hseq_eq]
  have hi14p := stAt_inv hn initVal defaultVal useStrict sched (t14 + 1)
  obtain ⟨hkc, _, hko, _, _, _, hd13, _, _, heven⟩ := hi14p.pReg_ok o (by omega)
  obtain ⟨_, _, hpw⟩ := heven (by rw [hP_after_eq]; exact hxe)
  have hstab := execHist_stable hn initVal defaultVal useStrict sched (show t14 + 1 ≤ k by omega) hk
  have hw_eq : (hAt k).pWinAt o x = (hAt (t14 + 1)).pWinAt o x :=
    hstab.2.2.1 o x (by rw [hP_after_eq])
  have hw_eq' : (hAt k).pWinAt o x = (hAt (t14 + 1)).pOwner o := by
    rw [hw_eq, ← hP_after_eq, hpw]
  have hm := hstab.2.1 ((hAt (t14 + 1)).pOwner o) hkc (lt_of_lt_of_le hkc hstab.1)
  refine ⟨t14, ht14_lt, by rw [hw_eq']; exact lt_of_lt_of_le hkc hstab.1, hP14_eq, hP_after_eq, ?_, ?_, ?_, ?_⟩
  · dsimp only [hAt] at hw_eq' ⊢
    rw [calls_getElem_congr rfl hw_eq' _ (lt_of_lt_of_le hkc hstab.1), hm.2.2.1, hko]
  · rw [hw_eq']; exact hm.2.2.2.2.2.2.2.2.2.1 hd13
  · rw [hw_eq', hm.2.2.2.2.2.2.2.1]
    have h5_eq : ((hAt (t14 + 1)).callHist ((hAt (t14 + 1)).pOwner o)).seq5 =
        (hAt (t14 + 1)).pSeq5 o := (hi14p.pReg_ok o (by omega)).2.2.2.2.2.2.2.1.symm
    have h2' := ((hi14p.pReg_ok o (by omega)).2.2.2.2.2.2.2.2.2 (by rw [hP_after_eq]; exact hxe)).2.1
    dsimp only [hAt] at h5_eq h2' ⊢
    rw [hP_after_eq, ← h5_eq] at h2'; omega
  · exact (stAt_inv hn initVal defaultVal useStrict sched k).sim.pSeq_le_vSeq_add_two o

/-- Whenever `t20Enter = some t20` holds for call `k` by step `t`, step `t20 < t` entered
`.casL20` via either `.casL16` (false branch) or `.casL19`. -/
private theorem t20Enter_witness {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) :
    ∀ (t : ℕ) (ht : t ≤ sched.length) k
      (hk : k < (stAt hn initVal defaultVal useStrict sched t).1.calls.length) t20,
      ((stAt hn initVal defaultVal useStrict sched t).2.callHist k).t20Enter = some t20 →
      ∃ h20 : t20 < t, ∃ q o s5 ci,
        sched[t20]'(lt_of_lt_of_le h20 ht) = .advance q ∧
        (stAt hn initVal defaultVal useStrict sched t).1.calls[k].obj = o ∧
        ((stAt hn initVal defaultVal useStrict sched t).2.callHist k).seq5 = s5 ∧
        ((∃ s15 pid15 cp15,
            (stAt hn initVal defaultVal useStrict sched t20).1.pc q =
              .casL16 k o s5 ci s15 pid15 cp15 ∧
            ¬ (s15 % 2 = 0 ∧ cp15 = ((stAt hn initVal defaultVal useStrict sched t20).1.A pid15).c)) ∨
          (∃ s15 val16,
            (stAt hn initVal defaultVal useStrict sched t20).1.pc q =
              .casL19 k o s5 ci s15 val16)) := by
  intro t
  induction t with
  | zero => intro ht k hk; simp [stAt, initCfg] at hk
  | succ t ih =>
    intro ht k hk t20 ht20
    have ht_lt : t < sched.length := by omega
    have hi := stAt_inv hn initVal defaultVal useStrict sched t
    have hs := stepHist_stable useStrict (defaultVal := defaultVal) hi sched[t]
    have hsc := stAt_stepCount hn initVal defaultVal useStrict sched (by omega : t ≤ sched.length)
    by_cases hk_old : k < (stAt hn initVal defaultVal useStrict sched t).1.calls.length
    · have hm := hs.2.1 k hk_old (by rw [stAt_succ hn initVal defaultVal useStrict sched ht_lt] at hk; exact hk)
      cases hprev : ((stAt hn initVal defaultVal useStrict sched t).2.callHist k).t20Enter with
      | some t20' =>
        have hst' := (hm.2.2.2.2.2.2.2.2.2.2 t20' hprev).1
        rw [stAt_succ hn initVal defaultVal useStrict sched ht_lt, hst'] at ht20
        cases ht20
        obtain ⟨h20, q, o, s5, ci, hact, ho, hs5, hbr⟩ := ih (by omega) k hk_old t20 hprev
        have hfst : (stAt hn initVal defaultVal useStrict sched (t + 1)).1 =
            stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched t).1 sched[t] := by
          rw [stAt_succ hn initVal defaultVal useStrict sched ht_lt]
        refine ⟨lt_trans h20 (lt_add_one t), q, o, s5, ci, hact, ?_, ?_, hbr⟩
        · rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hk (lt_of_lt_of_le hk_old hs.1),
            hm.2.2.1]; exact ho
        · rw [stAt_succ hn initVal defaultVal useStrict sched ht_lt, hm.2.2.2.2.2.2.2.1]; exact hs5
      | none =>
        have h_obj_eq : ((stAt hn initVal defaultVal useStrict sched (t + 1)).1.calls[k]'hk).obj =
            (stAt hn initVal defaultVal useStrict sched t).1.calls[k].obj := by
          simpa only [stAt_succ hn initVal defaultVal useStrict sched ht_lt] using hm.2.2.1
        have h_s5_eq : ((stAt hn initVal defaultVal useStrict sched (t + 1)).2.callHist k).seq5 =
            ((stAt hn initVal defaultVal useStrict sched t).2.callHist k).seq5 := by
          simpa only [stAt_succ hn initVal defaultVal useStrict sched ht_lt] using hm.2.2.2.2.2.2.2.1
        rw [stAt_succ hn initVal defaultVal useStrict sched ht_lt] at ht20
        cases hact : sched[t] with
        | invoke p o' op =>
          rw [hact] at ht20
          cases hpc : (stAt hn initVal defaultVal useStrict sched t).1.pc p
          · cases op with
            | read => simp [stepHist, hpc, Function.update_of_ne (ne_of_lt hk_old), hprev] at ht20
            | cas a b =>
              dsimp only [stepHist] at ht20; rw [hpc] at ht20; dsimp only at ht20
              split_ifs at ht20 <;> simp [Function.update_of_ne (ne_of_lt hk_old), hprev] at ht20
          all_goals simp [stepHist, hpc, hprev] at ht20
        | advance q =>
          rw [hact] at ht20
          have hpOk := hi.pc_ok q; unfold pcHistInv at hpOk
          cases hpc : (stAt hn initVal defaultVal useStrict sched t).1.pc q <;>
            rw [hpc] at hpOk <;> dsimp only [stepHist] at ht20
          · rw [hpc] at ht20; simp [hprev] at ht20
          · rw [hpc] at ht20; simp [hprev] at ht20
          · rw [hpc] at ht20; simp [hprev] at ht20
          · rename_i cid _ _ _
            rw [hpc] at ht20; dsimp only at ht20
            rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht20_none, _⟩
            by_cases hkc : k = cid
            · subst hkc; split_ifs at ht20 <;> simp [Function.update_self, ht20_none] at ht20
            · split_ifs at ht20 <;> simp [Function.update_of_ne hkc, hprev] at ht20
          · rename_i cid _ _ _
            rw [hpc] at ht20; dsimp only at ht20
            rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht20_none, _⟩
            by_cases hkc : k = cid
            · subst hkc; split_ifs at ht20 <;> simp [Function.update_self, ht20_none] at ht20
            · split_ifs at ht20 <;> simp [Function.update_of_ne hkc, hprev] at ht20
          · rename_i cid _ _ _
            rw [hpc] at ht20; dsimp only at ht20
            rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht20_none, _⟩
            by_cases hkc : k = cid
            · subst hkc; simp [Function.update_self, ht20_none] at ht20
            · simp [Function.update_of_ne hkc, hprev] at ht20
          · rename_i cid o' s5' ci' s15 pid15 cp15
            rw [hpc] at ht20; dsimp only at ht20; split_ifs at ht20 with hcond
            · rw [hprev] at ht20; cases ht20
            · by_cases hkc : k = cid
              · subst hkc; simp only [Function.update_self, hsc, Option.some.injEq] at ht20
                subst ht20; rcases hpOk with ⟨_, _, _, ho, _, _, _, _, hs5, _⟩
                exact ⟨lt_add_one t, q, o', s5', ci', hact, h_obj_eq.trans ho, h_s5_eq.trans hs5,
                  Or.inl ⟨s15, pid15, cp15, hpc, hcond⟩⟩
              · simp [Function.update_of_ne hkc, hprev] at ht20
          · rw [hpc] at ht20; dsimp only at ht20; split_ifs at ht20 <;> simp [hprev] at ht20
          · rename_i cid o' s5' ci' s15 val16
            rw [hpc] at ht20; dsimp only at ht20
            by_cases hkc : k = cid
            · subst hkc; rcases hpOk with ⟨_, _, _, ho, _, _, _, _, hs5, _⟩
              split_ifs at ht20 <;>
                (simp only [Function.update_self, hsc, Option.some.injEq] at ht20; subst ht20;
                 exact ⟨lt_add_one t, q, o', s5', ci', hact, h_obj_eq.trans ho, h_s5_eq.trans hs5,
                   Or.inr ⟨s15, val16, hpc⟩⟩)
            · split_ifs at ht20 <;> simp [Function.update_of_ne hkc, hprev] at ht20
          · rw [hpc] at ht20; simp [hprev] at ht20
    · exfalso
      rw [stAt_succ hn initVal defaultVal useStrict sched ht_lt] at hk ht20
      dsimp only at hk
      cases hact : sched[t] with
      | advance q =>
        rw [hact] at hk
        have heq := stepCfgWith_advance_calls_len useStrict
          (stAt hn initVal defaultVal useStrict sched t).1 q
        omega
      | invoke p o' op =>
        rw [hact] at hk ht20
        cases hpc : (stAt hn initVal defaultVal useStrict sched t).1.pc p
        · cases op with
          | read =>
            have hke : k = (stAt hn initVal defaultVal useStrict sched t).1.calls.length := by
              simp [stepCfgWith, hpc] at hk; omega
            subst hke; simp [stepHist, hpc, Function.update_self] at ht20
          | cas a b =>
            have hke : k = (stAt hn initVal defaultVal useStrict sched t).1.calls.length := by
              dsimp only [stepCfgWith] at hk; rw [hpc] at hk; dsimp only at hk; split_ifs at hk <;>
                (simp at hk; omega)
            subst hke; dsimp only [stepHist] at ht20; rw [hpc] at ht20; dsimp only at ht20
            split_ifs at ht20 <;> simp [Function.update_self] at ht20
        all_goals
          have heq : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched t).1
              (.invoke p o' op)).calls.length =
              (stAt hn initVal defaultVal useStrict sched t).1.calls.length := by simp [stepCfgWith, hpc]
          omega

/-- **Repaired `Lemma 5` (`[P2-1]`):** Whenever process `p` steps into `.casL20` at step `t`
(via either the false branch of `.casL16` or `.casL19`), `seq15 - seq15 % 2 ≤ V[o].seq` and
`seq5 + 2 ≤ V[o].seq` hold immediately after step `t` (`0`-gap strong induction on `t`). -/
theorem lemma5_vSeq_ge_after_L15 {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) :
    ∀ (t : ℕ) (ht : t < sched.length), ∀ p cid o seq5 ci,
      sched[t] = .advance p →
      (∃ seq15 pid15 cp15, (stAt hn initVal defaultVal useStrict sched t).1.pc p =
          .casL16 cid o seq5 ci seq15 pid15 cp15 ∧
          ¬ (seq15 % 2 = 0 ∧ cp15 = ((stAt hn initVal defaultVal useStrict sched t).1.A pid15).c)) ∨
        (∃ seq15 val16, (stAt hn initVal defaultVal useStrict sched t).1.pc p =
          .casL19 cid o seq5 ci seq15 val16) →
      let st' := stAt hn initVal defaultVal useStrict sched (t + 1)
      let seq15 := (st'.2.callHist cid).seq15Read
      seq15 - seq15 % 2 ≤ (st'.1.V o).seq ∧ seq5 + 2 ≤ (st'.1.V o).seq := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht p cid o seq5 ci hact hbr
    have hi_t := stAt_inv hn initVal defaultVal useStrict sched t
    rcases hbr with ⟨seq15, pid15, cp15, hpc, hcond⟩ | ⟨seq15, val16, hpc⟩
    · have hpOk := hi_t.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
      rcases hpOk with ⟨hcid, _, _, ho, _, _, _, _, h5, _, _, h15, _, _, hs15, hwin⟩
      have hsOk := hi_t.sim.pc_ok p; unfold pcInv at hsOk; rw [hpc] at hsOk
      have h5ev : seq5 % 2 = 0 := hsOk.2.2.2.1
      have hseq15_after : ((stAt hn initVal defaultVal useStrict sched (t + 1)).2.callHist cid).seq15Read =
          seq15 := by
        rw [stAt_succ hn initVal defaultVal useStrict sched ht, hact]
        dsimp only [stepHist]; rw [hpc]; dsimp only
        by_cases hcond' : seq15 % 2 = 0 ∧
            cp15 = ((stAt hn initVal defaultVal useStrict sched t).1.A pid15).c <;>
          simp [hcond', Function.update_self, h15]
      have hV_eq : ((stAt hn initVal defaultVal useStrict sched (t + 1)).1.V o).seq =
          ((stAt hn initVal defaultVal useStrict sched t).1.V o).seq := by
        rw [stAt_succ hn initVal defaultVal useStrict sched ht, hact]
        dsimp only [stepCfgWith]; rw [hpc]
      dsimp only; rw [hseq15_after, hV_eq]
      by_cases h15ev : seq15 % 2 = 0
      · have hne_c : cp15 ≠ ((stAt hn initVal defaultVal useStrict sched t).1.A pid15).c :=
          fun heq => hcond ⟨h15ev, heq⟩
        obtain ⟨hcp1, hcp2, hk, _, hkp, hko, hkci, hk5, hk13⟩ := hwin h15ev
        let kcid := (stAt hn initVal defaultVal useStrict sched t).2.counterCall pid15 cp15
        have hac := didL13_le_aC hn initVal defaultVal useStrict sched t (by omega) kcid hk hk13
        rw [hkp, hkci] at hac
        have hcp_lt : cp15 < (stAt hn initVal defaultVal useStrict sched t).1.localC pid15 := by
          have := hi_t.sim.aC_le_localC pid15; omega
        obtain ⟨_, _, _, hcb⟩ := (hi_t.counter_bounds pid15 cp15).1 ⟨hcp1, hcp2⟩
        have hdone : ((stAt hn initVal defaultVal useStrict sched t).1.calls[kcid]'hk).endStep.isSome = true := by
          cases hend : ((stAt hn initVal defaultVal useStrict sched t).1.calls[kcid]'hk).endStep
          · have hbad := hcb.1 hend; omega
          · rfl
        have hk_meta := (hi_t.calls_meta kcid hk).2.2.2.2.2.1 hdone
        rcases hk_meta with hc0 | ht20_some
        · rw [hkci] at hc0; omega
        · obtain ⟨t20, ht20, _⟩ := (hi_t.calls_meta kcid hk).2.2.2.2.1 ht20_some
          obtain ⟨ht20_lt, q, o_k, s5_k, ci_k, hact_k, ho_k, hs5_k, hbr_k⟩ :=
            t20Enter_witness hn initVal defaultVal useStrict sched t (by omega) kcid hk t20 ht20
          have hih := ih t20 ht20_lt (lt_trans ht20_lt ht) q kcid o_k s5_k ci_k hact_k hbr_k
          have hmono := (execCfgWith_mono hn initVal defaultVal useStrict sched
            (show t20 + 1 ≤ t by omega)).1 o_k
          rw [← stAt_fst, ← stAt_fst] at hmono
          have ho_eq : o_k = o := ho_k.symm.trans hko
          subst ho_eq
          rw [hs5_k] at hk5
          have hres : seq15 - seq15 % 2 ≤ ((stAt hn initVal defaultVal useStrict sched t).1.V o_k).seq := by
            omega
          exact ⟨hres, by omega⟩
      · have hP_le : seq15 ≤ ((stAt hn initVal defaultVal useStrict sched t).1.P o).seq := by
          have := (hi_t.calls_meta cid hcid).2.2.1; rw [h15, ho] at this; exact this
        have hPV := hi_t.sim.pSeq_le_vSeq_add_two o
        have hVev := hi_t.sim.vSeq_even o
        have hres : seq15 - seq15 % 2 ≤ ((stAt hn initVal defaultVal useStrict sched t).1.V o).seq := by omega
        exact ⟨hres, by omega⟩
    · have hpOk := hi_t.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
      rcases hpOk with ⟨_, _, _, _, _, _, _, _, h5, _, _, h15, _, _, hs15, h15ev, _⟩
      have hsOk := hi_t.sim.pc_ok p; unfold pcInv at hsOk; rw [hpc] at hsOk
      have h5ev : seq5 % 2 = 0 := hsOk.2.2.2.1
      have hseq15_after : ((stAt hn initVal defaultVal useStrict sched (t + 1)).2.callHist cid).seq15Read =
          seq15 := by
        rw [stAt_succ hn initVal defaultVal useStrict sched ht, hact]
        dsimp only [stepHist]; rw [hpc]; dsimp only
        by_cases hlt' : ((stAt hn initVal defaultVal useStrict sched t).1.V o).seq < seq15 <;>
          simp [hlt', Function.update_self, h15]
      have hV_after : seq15 ≤ ((stAt hn initVal defaultVal useStrict sched (t + 1)).1.V o).seq := by
        rw [stAt_succ hn initVal defaultVal useStrict sched ht, hact]
        dsimp only [stepCfgWith]; rw [hpc]; dsimp only; rw [Function.update_self]
        split_ifs with hle
        · exact le_rfl
        · omega
      dsimp only; rw [hseq15_after]
      exact ⟨by omega, by omega⟩

/-- Helper: any process standing at `.casL20 cid o seq5 ci` already has `seq5 + 2 ≤ (s.V o).seq`. -/
theorem casL20_vSeq_ge {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) {t : ℕ} (ht : t ≤ sched.length) {p : Fin n}
    {cid : ℕ} {o : Fin m} {seq5 ci : ℕ}
    (hpc : (stAt hn initVal defaultVal useStrict sched t).1.pc p = .casL20 cid o seq5 ci) :
    seq5 + 2 ≤ ((stAt hn initVal defaultVal useStrict sched t).1.V o).seq := by
  have hi := stAt_inv hn initVal defaultVal useStrict sched t
  have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
  rcases hpOk with ⟨hcid, _, _, ho, _, _, _, _, hs5, _, _, _, _, hts, _⟩
  obtain ⟨t20, ht20_some, _⟩ := (hi.calls_meta cid hcid).2.2.2.2.1 hts
  obtain ⟨ht20_lt, q, o_k, s5_k, ci_k, hact_k, ho_k, hs5_k, hbr_k⟩ :=
    t20Enter_witness hn initVal defaultVal useStrict sched t ht cid hcid t20 ht20_some
  have h5 := lemma5_vSeq_ge_after_L15 hn initVal defaultVal useStrict sched t20
    (lt_of_lt_of_le ht20_lt ht) q cid o_k s5_k ci_k hact_k hbr_k
  have hmono := (execCfgWith_mono hn initVal defaultVal useStrict sched
    (show t20 + 1 ≤ t by omega)).1 o_k
  rw [← stAt_fst, ← stAt_fst] at hmono
  rw [ho] at ho_k; rw [hs5] at hs5_k
  have hv1 : s5_k + 2 ≤ ((stAt hn initVal defaultVal useStrict sched t).1.V o_k).seq :=
    le_trans h5.2 hmono
  rw [← ho_k, ← hs5_k] at hv1
  exact hv1

/-- Every `CallRecord.startStep` corresponds to an `.invoke` schedule step. -/
theorem startStep_is_invoke {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) :
    ∀ k (hk : k ≤ sched.length), ∀ i (hi : i < (stAt hn initVal defaultVal useStrict sched k).1.calls.length),
      let ts := (stAt hn initVal defaultVal useStrict sched k).1.calls[i].startStep
      ∃ hts : ts < k, ∃ p o op, sched[ts]'(lt_of_lt_of_le hts hk) = .invoke p o op := by
  intro k
  induction k with
  | zero => intro _ i hi; simp [stAt, initCfg] at hi
  | succ k ih =>
    intro hk i hi
    have hlt : k < sched.length := by omega
    have hs := stepHist_stable useStrict (defaultVal := defaultVal)
      (stAt_inv hn initVal defaultVal useStrict sched k) sched[k]
    have hsc := stAt_stepCount hn initVal defaultVal useStrict sched (by omega : k ≤ sched.length)
    dsimp only
    revert hi
    rw [stAt_succ hn initVal defaultVal useStrict sched hlt]
    intro hi
    by_cases hio : i < (stAt hn initVal defaultVal useStrict sched k).1.calls.length
    · obtain ⟨hts, p, o, op, hact⟩ := ih (by omega) i hio
      have hts_eq : ((stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
          sched[k]).calls[i]'hi).startStep =
          (stAt hn initVal defaultVal useStrict sched k).1.calls[i].startStep :=
        (hs.2.1 i hio hi).2.2.2.2.1
      have hts' : ((stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
          sched[k]).calls[i]'hi).startStep < k + 1 := by
        rw [hts_eq]; exact lt_trans hts (lt_add_one k)
      refine ⟨hts', p, o, op, ?_⟩
      convert hact using 2
    · obtain ⟨act, hact⟩ : ∃ a, sched[k] = a := ⟨sched[k], rfl⟩
      cases act with
      | advance p =>
        have hi' : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.advance p)).calls.length := by
          rw [← hact]; exact hi
        have heq := stepCfgWith_advance_calls_len useStrict
          (stAt hn initVal defaultVal useStrict sched k).1 p
        omega
      | invoke p o op =>
        have hlen_hi : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.invoke p o op)).calls.length := by
          rw [← hact]; exact hi
        cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p
        · obtain ⟨hlen_eq, _, hnew_st⟩ := stepCfgWith_invoke_idle_calls useStrict hpc o op
          have hie : i = (stAt hn initVal defaultVal useStrict sched k).1.calls.length := by omega
          have heq_c : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
              sched[k]).calls =
              (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
              (.invoke p o op)).calls :=
            congrArg (fun a => (stepCfgWith useStrict _ a).calls) hact
          have hts_eq : ((stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
              sched[k]).calls[i]'hi).startStep = k := by
            rw [calls_getElem_congr heq_c hie hi (by rw [hlen_eq]; exact Nat.lt_succ_self _), hnew_st, hsc]
          refine ⟨by rw [hts_eq]; exact lt_add_one k, p, o, op, ?_⟩
          have hget : sched[((stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
              sched[k]).calls[i]'hi).startStep]'(lt_of_lt_of_le
                (by rw [hts_eq]; exact lt_add_one k) hk) = sched[k]'hlt := by
            congr 1
          rw [hget, hact]
        all_goals
          have heq := stepCfgWith_invoke_nonidle_calls useStrict
            (show (stAt hn initVal defaultVal useStrict sched k).1.pc p ≠ .idle by rw [hpc]; simp)
            o op
          rw [heq] at hlen_hi; omega

/-- Every `vWriteStep o y` for even `2 ≤ y ≤ (s.V o).seq` corresponds to an `.advance` step, so
it can never collide with any call's `startStep` (`[E5]`). -/
theorem startStep_vWriteAtStep_none {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (k : ℕ) (hk : k ≤ sched.length) :
    let st := stAt hn initVal defaultVal useStrict sched k
    ∀ o y, 2 ≤ y → y % 2 = 0 → y ≤ (st.1.V o).seq →
      (∃ htw : st.2.vWriteStep o y < k, ∃ q,
        sched[st.2.vWriteStep o y]'(lt_of_lt_of_le htw hk) = .advance q) ∧
      (∀ i (hi : i < st.1.calls.length), st.1.calls[i].startStep ≠ st.2.vWriteStep o y) := by
  have hv : ∀ t (ht : t ≤ sched.length) o y, 2 ≤ y → y % 2 = 0 →
      y ≤ ((stAt hn initVal defaultVal useStrict sched t).1.V o).seq →
      ∃ htw : (stAt hn initVal defaultVal useStrict sched t).2.vWriteStep o y < t, ∃ q,
        sched[(stAt hn initVal defaultVal useStrict sched t).2.vWriteStep o y]'(lt_of_lt_of_le htw ht) =
          .advance q := by
    intro t
    induction t with
    | zero => intro _ o y hy2 _ hyV; simp [stAt, initCfg] at hyV; omega
    | succ t ih =>
      intro ht o y hy2 hye hyV
      have ht_lt : t < sched.length := by omega
      have hi := stAt_inv hn initVal defaultVal useStrict sched t
      have hs := stepHist_stable useStrict (defaultVal := defaultVal) hi sched[t]
      have hsc := stAt_stepCount hn initVal defaultVal useStrict sched (by omega : t ≤ sched.length)
      by_cases hy_old : y ≤ ((stAt hn initVal defaultVal useStrict sched t).1.V o).seq
      · obtain ⟨htw, q, hq⟩ := ih (by omega) o y hy2 hye hy_old
        have hweq : (stAt hn initVal defaultVal useStrict sched (t + 1)).2.vWriteStep o y =
            (stAt hn initVal defaultVal useStrict sched t).2.vWriteStep o y := by
          rw [stAt_succ hn initVal defaultVal useStrict sched ht_lt]
          exact (hs.2.2.2 o y hy_old).2
        have htw' : (stAt hn initVal defaultVal useStrict sched (t + 1)).2.vWriteStep o y < t + 1 := by
          rw [hweq]; exact lt_trans htw (lt_add_one t)
        refine ⟨htw', q, ?_⟩
        convert hq using 2
      · rw [stAt_succ hn initVal defaultVal useStrict sched ht_lt] at hyV ⊢
        cases hact : sched[t] with
        | invoke p o' op =>
          rw [hact, (stepCfgWith_invoke_reg useStrict _ p o' op).1] at hyV; omega
        | advance q =>
          rw [hact] at hyV
          cases hpc : (stAt hn initVal defaultVal useStrict sched t).1.pc q with
          | casL19 cid o' s5 ci s15 val16 =>
            have hsOk := hi.sim.pc_ok q; unfold pcInv at hsOk; rw [hpc] at hsOk
            have hpV := hi.sim.pSeq_le_vSeq_add_two o'
            have hVev := hi.sim.vSeq_even o'
            dsimp only [stepCfgWith] at hyV; rw [hpc] at hyV; dsimp only at hyV
            by_cases hoo : o' = o
            · subst hoo; simp only [Function.update_self] at hyV
              split_ifs at hyV with hltV
              · have hys : y = s15 := by simp only at hyV; omega
                subst hys
                have hw_eq : (stepHist useStrict defaultVal
                    (stAt hn initVal defaultVal useStrict sched t).1
                    (stAt hn initVal defaultVal useStrict sched t).2
                    (.advance q)).vWriteStep o' y = t := by
                  dsimp only [stepHist]; rw [hpc]; dsimp only
                  split_ifs with hlt'
                  · simp [Function.update_self, hsc]
                  · omega
                rw [hw_eq]; exact ⟨lt_add_one t, q, hact⟩
              · omega
            · simp [Function.update_of_ne (Ne.symm hoo)] at hyV; omega
          | _ =>
            rw [stepCfgWith_advance_V_ne useStrict (fun _ _ _ _ _ _ h => by simp [hpc] at h)] at hyV
            omega
  intro st o y hy2 hye hyV
  obtain ⟨htw, q, hq⟩ := hv k hk o y hy2 hye hyV
  refine ⟨⟨htw, q, hq⟩, fun i hi heq => ?_⟩
  obtain ⟨hts, p, o', op, hinv⟩ := startStep_is_invoke hn initVal defaultVal useStrict sched k hk i hi
  have : sched[st.1.calls[i].startStep]'(lt_of_lt_of_le hts hk) =
      sched[st.2.vWriteStep o y]'(lt_of_lt_of_le htw hk) := by congr 1
  rw [hinv, hq] at this; cases this

/-- `counterCall p c` is stable whenever `c ≤ s.localC p`. -/
private theorem stepHist_counterCall_le {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (defaultVal : Val) {s : CASSimState m n Val} {h : AuxHist m n Val}
    (act : SchedAct m n Val) {p : Fin n} {c : ℕ} (hle : c ≤ s.localC p) :
    (stepHist useStrict defaultVal s h act).counterCall p c = h.counterCall p c := by
  cases act with
  | advance q =>
    cases hpc : s.pc q <;> dsimp only [stepHist] <;> rw [hpc] <;> dsimp only <;>
      (try split_ifs) <;> rfl
  | invoke q o op =>
    cases hpc : s.pc q with
    | idle =>
      cases op with
      | read => simp [stepHist, hpc]
      | cas a b =>
        dsimp only [stepHist]; rw [hpc]; dsimp only; split_ifs
        · rfl
        · rfl
        · by_cases hqp : q = p
          · subst hqp; simp [Function.update_self, Function.update_of_ne (by omega : c ≠ s.localC q + 1)]
          · simp [Function.update_of_ne (Ne.symm hqp)]
    | _ => cases op <;> simp [stepHist, hpc]

private theorem stepCfgWith_R_changed_is_casL18 {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {s : CASSimState m n Val} {act : SchedAct m n Val} {p : Fin n}
    (hne : (stepCfgWith useStrict s act).R p ≠ s.R p)
    (hret : ((stepCfgWith useStrict s act).R p).ret = true) :
    ∃ q cid o s5 ci s15 cp15 ca16 val16,
      act = .advance q ∧ s.pc q = .casL18 cid o s5 ci s15 p cp15 ca16 val16 ∧
      (stepCfgWith useStrict s act).R p = ⟨ca16, true⟩ := by
  cases act with
  | invoke q o op =>
    exact False.elim (hne (congrFun (stepCfgWith_invoke_reg useStrict s q o op).2.2.2 p))
  | advance q =>
    cases hpc : s.pc q with
    | casL12 _ _ _ _ =>
      by_cases hqp : q = p
      · subst hqp; simp [stepCfgWith, hpc, Function.update_self] at hret
      · exact False.elim (hne (by simp [stepCfgWith, hpc, Function.update_of_ne (Ne.symm hqp)]))
    | casL18 cid o s5 ci s15 pid15 cp15 ca16 val16 =>
      by_cases hqp : pid15 = p
      · subst hqp
        dsimp only [stepCfgWith] at hne ⊢; rw [hpc] at hne ⊢; dsimp only at hne ⊢
        rw [Function.update_self] at hne ⊢
        split_ifs at hne ⊢ <;>
          first
          | exact ⟨q, cid, o, s5, ci, s15, cp15, ca16, val16, rfl, hpc, rfl⟩
          | exact False.elim (hne rfl)
      · exact False.elim (hne (by simp [stepCfgWith, hpc, Function.update_of_ne (Ne.symm hqp)]))
    | _ => exact False.elim (hne (by simp [stepCfgWith, hpc]))

/-- **Lemma 10 (`R[p].ret = true` Witness):** Whenever `(s.R p).ret = true`, the call `cid`
at `h.counterCall p (s.R p).c` already won `P[cid.obj]` at `cid.seq5 + 2 ≤ P[cid.obj].seq`. -/
theorem lemma10_rReg_true_implies_pWinAt {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) :
    ∀ k ≤ sched.length, ∀ p,
      ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret = true →
      let st := stAt hn initVal defaultVal useStrict sched k
      let cid := st.2.counterCall p (st.1.R p).c
      ∃ _hcid : cid < st.1.calls.length,
        st.1.calls[cid].proc = p ∧ 1 ≤ (st.2.callHist cid).ci ∧
        (st.2.callHist cid).ci = (st.1.R p).c ∧
        (st.2.callHist cid).seq5 + 2 ≤ (st.1.P st.1.calls[cid].obj).seq ∧
        cid = st.2.pWinAt (st.1.calls[cid].obj) ((st.2.callHist cid).seq5 + 2) := by
  intro k
  induction k with
  | zero => intro _ p hret; simp [stAt, initCfg] at hret
  | succ k ih =>
    intro hk p hret
    have hk_lt : k < sched.length := by omega
    have hi := stAt_inv hn initVal defaultVal useStrict sched k
    have hs := stepHist_stable useStrict (defaultVal := defaultVal) hi sched[k]
    have hmono := stepCfgWith_reg_mono useStrict hi.sim sched[k]
    rw [stAt_succ hn initVal defaultVal useStrict sched hk_lt] at hret ⊢
    by_cases hsame : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
        sched[k]).R p = (stAt hn initVal defaultVal useStrict sched k).1.R p
    · have hret_old : ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret = true := by
        rw [← hsame]; exact hret
      obtain ⟨hcid, hpr, h1, hci, hs5P, hpw⟩ := ih (by omega) p hret_old
      have hcc := stepHist_counterCall_le useStrict defaultVal sched[k]
        (h := (stAt hn initVal defaultVal useStrict sched k).2) (hi.sim.rC_le_localC p)
      have hcc' : (stepHist useStrict defaultVal (stAt hn initVal defaultVal useStrict sched k).1
          (stAt hn initVal defaultVal useStrict sched k).2 sched[k]).counterCall p
          ((stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            sched[k]).R p).c =
          (stAt hn initVal defaultVal useStrict sched k).2.counterCall p
            ((stAt hn initVal defaultVal useStrict sched k).1.R p).c := by
        rw [hsame]; exact hcc
      have hcid' : (stepHist useStrict defaultVal (stAt hn initVal defaultVal useStrict sched k).1
          (stAt hn initVal defaultVal useStrict sched k).2 sched[k]).counterCall p
          ((stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            sched[k]).R p).c <
          (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            sched[k]).calls.length := by
        rw [hcc']; exact lt_of_lt_of_le hcid hs.1
      have hm := hs.2.1 _ hcid (lt_of_lt_of_le hcid hs.1)
      refine ⟨hcid', ?_, ?_, ?_, ?_, ?_⟩
      · rw [calls_getElem_congr rfl hcc' hcid' (lt_of_lt_of_le hcid hs.1), hm.2.1]; exact hpr
      · rw [hcc']; rw [hm.2.2.2.2.2.2.1]; exact h1
      · rw [hcc', hsame]; rw [hm.2.2.2.2.2.2.1]; exact hci
      · rw [calls_getElem_congr rfl hcc' hcid' (lt_of_lt_of_le hcid hs.1), hm.2.2.1, hcc',
          hm.2.2.2.2.2.2.2.1]
        exact le_trans hs5P (hmono.2.1 _)
      · rw [calls_getElem_congr rfl hcc' hcid' (lt_of_lt_of_le hcid hs.1), hm.2.2.1, hcc',
          hm.2.2.2.2.2.2.2.1, hs.2.2.1 _ _ hs5P]
        exact hpw
    · obtain ⟨q, cid, o, s5, ci, s15, cp15, ca16, val16, hact, hpc, hR_after⟩ :=
        stepCfgWith_R_changed_is_casL18 useStrict hsame hret
      obtain ⟨hw, hpw, hkp, hko, hk5, _⟩ := lemma8_winner_precedes_loser_L18 hi hpc
      have hsOk := hi.sim.pc_ok q; unfold pcInv at hsOk; rw [hpc] at hsOk
      have hpOk := hi.pc_ok q; unfold pcHistInv at hpOk; rw [hpc] at hpOk
      rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcp1, hcpl,
        _, _, _, hci_eq, _⟩
      have hcp_ca : cp15 = ca16 := hsOk.2.2.2.2.2.2.2.2.2.1
      have hca_le : ca16 ≤ (stAt hn initVal defaultVal useStrict sched k).1.localC p := by
        rw [← hcp_ca]; exact hcpl
      have hcc := stepHist_counterCall_le useStrict defaultVal sched[k]
        (h := (stAt hn initVal defaultVal useStrict sched k).2) hca_le
      have hcc' : (stepHist useStrict defaultVal (stAt hn initVal defaultVal useStrict sched k).1
          (stAt hn initVal defaultVal useStrict sched k).2 sched[k]).counterCall p
          ((stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            sched[k]).R p).c =
          (stAt hn initVal defaultVal useStrict sched k).2.counterCall p cp15 := by
        rw [hR_after]; exact hcc.trans (congrArg _ hcp_ca.symm)
      have hw' : (stepHist useStrict defaultVal (stAt hn initVal defaultVal useStrict sched k).1
          (stAt hn initVal defaultVal useStrict sched k).2 sched[k]).counterCall p
          ((stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            sched[k]).R p).c <
          (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            sched[k]).calls.length := by
        rw [hcc']; exact lt_of_lt_of_le hw hs.1
      have hm := hs.2.1 _ hw (lt_of_lt_of_le hw hs.1)
      refine ⟨hw', ?_, ?_, ?_, ?_, ?_⟩
      · rw [calls_getElem_congr rfl hcc' hw' (lt_of_lt_of_le hw hs.1), hm.2.1]; exact hkp
      · rw [hcc', hm.2.2.2.2.2.2.1, hci_eq]; exact hcp1
      · rw [hcc', hR_after, hm.2.2.2.2.2.2.1, hci_eq, hcp_ca]
      · rw [calls_getElem_congr rfl hcc' hw' (lt_of_lt_of_le hw hs.1), hm.2.2.1, hcc',
          hm.2.2.2.2.2.2.2.1, hko, hk5]
        exact le_trans hsOk.2.2.2.2.2.2.2.1 (hmono.2.1 o)
      · rw [calls_getElem_congr rfl hcc' hw' (lt_of_lt_of_le hw hs.1), hm.2.2.1, hcc',
          hm.2.2.2.2.2.2.2.1, hko, hk5, hs.2.2.1 o s15 hsOk.2.2.2.2.2.2.2.1]
        exact hpw

/-- **Lemma 11 (Loser Slow-Path CAS Returns `false`):** If `p` is at `.casL20 cid o seq5 ci` and
`cid ≠ h.vOwner o (seq5 + 2)`, then `(s.R p).ret = false`. -/
theorem lemma11_loser_cas_returns_false {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) {t : ℕ} (ht : t ≤ sched.length) {p : Fin n}
    {cid : ℕ} {o : Fin m} {seq5 ci : ℕ}
    (hpc : (stAt hn initVal defaultVal useStrict sched t).1.pc p = .casL20 cid o seq5 ci)
    (hne : cid ≠ (stAt hn initVal defaultVal useStrict sched t).2.vOwner o (seq5 + 2)) :
    ((stAt hn initVal defaultVal useStrict sched t).1.R p).ret = false := by
  cases hret : ((stAt hn initVal defaultVal useStrict sched t).1.R p).ret
  · rfl
  · exfalso
    have hi := stAt_inv hn initVal defaultVal useStrict sched t
    have hsOk := hi.sim.pc_ok p; unfold pcInv at hsOk; rw [hpc] at hsOk
    have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
    obtain ⟨hcid, _, _, ho, _, _, _, _, hs5, _, _, hcc, _⟩ := hpOk
    obtain ⟨_, _, _, _, _, hpw⟩ := lemma10_rReg_true_implies_pWinAt hn initVal defaultVal useStrict
      sched t ht p hret
    have hcid_eq : (stAt hn initVal defaultVal useStrict sched t).2.counterCall p
        ((stAt hn initVal defaultVal useStrict sched t).1.R p).c = cid := by
      rw [hsOk.2.2.2.2.2]; exact hcc
    have ho' : (stAt hn initVal defaultVal useStrict sched t).1.calls[
        (stAt hn initVal defaultVal useStrict sched t).2.counterCall p
          ((stAt hn initVal defaultVal useStrict sched t).1.R p).c].obj = o := by
      rw [calls_getElem_congr rfl hcid_eq _ hcid]; exact ho
    have hs5' : ((stAt hn initVal defaultVal useStrict sched t).2.callHist
        ((stAt hn initVal defaultVal useStrict sched t).2.counterCall p
          ((stAt hn initVal defaultVal useStrict sched t).1.R p).c)).seq5 = seq5 := by
      rw [hcid_eq]; exact hs5
    rw [ho', hs5', hcid_eq] at hpw
    have hv_le := casL20_vSeq_ge hn initVal defaultVal useStrict sched ht hpc
    have h5ev : (seq5 + 2) % 2 = 0 := by have := hsOk.2.2.2.1; omega
    obtain ⟨_, _, hpw_v, _⟩ := lemma6_vWrite_unique_winner hi (by omega) h5ev hv_le
    exact hne (hpw.trans hpw_v.symm)

/-- Helper: an active slow-path winner (`didL13 = true`, `endStep = none`) stands at
`.casL14..casL20` with `A[proc].c = R[proc].c = ci` and `localC proc = ci`. -/
private theorem winner_active_state {m n : ℕ} {Val : Type} {initVal : Fin m → Val}
    {s : CASSimState m n Val} {h : AuxHist m n Val} (hi : HistInv initVal s h)
    {w : ℕ} (hw : w < s.calls.length) (hd13 : (h.callHist w).didL13 = true)
    (hnd : s.calls[w].endStep = none) :
    let p := s.calls[w].proc
    let ci := (h.callHist w).ci
    s.pc p ≠ .idle ∧ (∀ cid o b s5 c, s.pc p ≠ .casL11 cid o b s5 c) ∧
    (∀ cid o s5 c, s.pc p ≠ .casL12 cid o s5 c) ∧
    (∀ cid o s5 c, s.pc p ≠ .casL13 cid o s5 c) ∧
    (s.A p).c = ci ∧ (s.R p).c = ci ∧ s.localC p = ci := by
  have h1 : 1 ≤ (h.callHist w).ci := by
    by_contra hlt; have hz : (h.callHist w).ci = 0 := by omega
    have hbad := ((hi.calls_meta w hw).2.2.2.2.2.2.2.1 hz).1
    rw [hnd] at hbad; cases hbad
  obtain ⟨hle, hcc, _⟩ := (hi.calls_meta w hw).2.2.2.2.2.2.2.2 h1
  obtain ⟨hcid_lt, _, _, hcb⟩ := (hi.counter_bounds (s.calls[w].proc) (h.callHist w).ci).1 ⟨h1, hle⟩
  have hnd_cc : s.calls[h.counterCall (s.calls[w].proc) (h.callHist w).ci].endStep = none := by
    rw [calls_getElem_congr rfl hcc hcid_lt hw]; exact hnd
  obtain ⟨hni, hact, hlc⟩ := hcb.1 hnd_cc
  have hpOk := hi.pc_ok (s.calls[w].proc); unfold pcHistInv at hpOk
  have hsOk := hi.sim.pc_ok (s.calls[w].proc); unfold pcInv at hsOk
  cases hpc : s.pc (s.calls[w].proc) <;> rw [hpc] at hpOk hsOk
  · exact False.elim (hni hpc)
  · exfalso; rcases hpOk with ⟨_, ha, _, _, _, _, _, _, _, _, _, hd, _⟩
    have hcw : _ = w := ha.symm.trans (hact.trans hcc); subst hcw; rw [hd13] at hd; cases hd
  · exfalso; rcases hpOk with ⟨_, ha, _, _, _, _, _, _, _, hd, _⟩
    have hcw : _ = w := ha.symm.trans (hact.trans hcc); subst hcw; rw [hd13] at hd; cases hd
  · exfalso; rcases hpOk with ⟨_, ha, _, _, _, _, _, _, _, hd, _⟩
    have hcw : _ = w := ha.symm.trans (hact.trans hcc); subst hcw; rw [hd13] at hd; cases hd
  · rcases hpOk with ⟨_, ha, _, _, _, _, _, hci, _⟩
    have hcw : _ = w := ha.symm.trans (hact.trans hcc); subst hcw
    exact ⟨hni, (fun _ _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      by rw [hsOk.2.2.2.2.1, hci], by rw [hsOk.2.2.2.2.2.1, hci], by rw [← hsOk.1, hci]⟩
  · rcases hpOk with ⟨_, ha, _, _, _, _, _, hci, _⟩
    have hcw : _ = w := ha.symm.trans (hact.trans hcc); subst hcw
    exact ⟨hni, (fun _ _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      by rw [hsOk.2.2.2.2.1, hci], by rw [hsOk.2.2.2.2.2.1, hci], by rw [← hsOk.1, hci]⟩
  · rcases hpOk with ⟨_, ha, _, _, _, _, _, hci, _⟩
    have hcw : _ = w := ha.symm.trans (hact.trans hcc); subst hcw
    exact ⟨hni, (fun _ _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      by rw [hsOk.2.2.2.2.1, hci], by rw [hsOk.2.2.2.2.2.1, hci], by rw [← hsOk.1, hci]⟩
  · rcases hpOk with ⟨_, ha, _, _, _, _, _, hci, _⟩
    have hcw : _ = w := ha.symm.trans (hact.trans hcc); subst hcw
    exact ⟨hni, (fun _ _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      by rw [hsOk.2.2.2.2.1, hci], by rw [hsOk.2.2.2.2.2.1, hci], by rw [← hsOk.1, hci]⟩
  · rcases hpOk with ⟨_, ha, _, _, _, _, _, hci, _⟩
    have hcw : _ = w := ha.symm.trans (hact.trans hcc); subst hcw
    exact ⟨hni, (fun _ _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      by rw [hsOk.2.2.2.2.1, hci], by rw [hsOk.2.2.2.2.2.1, hci], by rw [← hsOk.1, hci]⟩
  · rcases hpOk with ⟨_, ha, _, _, _, _, _, hci, _⟩
    have hcw : _ = w := ha.symm.trans (hact.trans hcc); subst hcw
    exact ⟨hni, (fun _ _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      (fun _ _ _ _ h => (by rw [hpc] at h; cases h)),
      by rw [hsOk.2.2.2.2.1, hci], by rw [hsOk.2.2.2.2.2, hci], by rw [← hsOk.1, hci]⟩

/-- Once `R[w.proc] = (w.ci, true)` holds for an active slow-path winner (`didL13 = true`),
one `false`-strictness step preserves `R[w.proc] = (w.ci, true)` as long as `w.endStep = none`. -/
private theorem winner_R_preserved {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val))
    {t : ℕ} (ht : t < sched.length) {w : ℕ}
    (hw : w < (stAt hn initVal defaultVal false sched t).1.calls.length)
    (hd13 : ((stAt hn initVal defaultVal false sched t).2.callHist w).didL13 = true)
    (hw_next : w < (stAt hn initVal defaultVal false sched (t + 1)).1.calls.length)
    (hnd_next : ((stAt hn initVal defaultVal false sched (t + 1)).1.calls[w]'hw_next).endStep = none)
    (hR : (stAt hn initVal defaultVal false sched t).1.R
      ((stAt hn initVal defaultVal false sched t).1.calls[w].proc) =
      ⟨((stAt hn initVal defaultVal false sched t).2.callHist w).ci, true⟩) :
    (stAt hn initVal defaultVal false sched (t + 1)).1.R
      (((stAt hn initVal defaultVal false sched (t + 1)).1.calls[w]'hw_next).proc) =
      ⟨((stAt hn initVal defaultVal false sched (t + 1)).2.callHist w).ci, true⟩ := by
  have hi := stAt_inv hn initVal defaultVal false sched t
  have hs := stepHist_stable false (defaultVal := defaultVal) hi sched[t]
  have hw' := lt_of_lt_of_le hw hs.1
  have hm := hs.2.1 w hw hw'
  have hnd : (stAt hn initVal defaultVal false sched t).1.calls[w].endStep = none := by
    cases he : (stAt hn initVal defaultVal false sched t).1.calls[w].endStep
    · rfl
    · exfalso
      have heq := hm.2.2.2.2.2.1 _ he
      have hfst : (stAt hn initVal defaultVal false sched (t + 1)).1 =
          stepCfgWith false (stAt hn initVal defaultVal false sched t).1 sched[t] := by
        rw [stAt_succ hn initVal defaultVal false sched ht]
      rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hw_next hw', heq, he] at hnd_next
      cases hnd_next
  obtain ⟨_, _, h12, _, hAc, _, _⟩ := winner_active_state hi hw hd13 hnd
  have hfst : (stAt hn initVal defaultVal false sched (t + 1)).1 =
      stepCfgWith false (stAt hn initVal defaultVal false sched t).1 sched[t] := by
    rw [stAt_succ hn initVal defaultVal false sched ht]
  have h_proc_eq : ((stAt hn initVal defaultVal false sched (t + 1)).1.calls[w]'hw_next).proc =
      (stAt hn initVal defaultVal false sched t).1.calls[w].proc := by
    rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hw_next hw']; exact hm.2.1
  have h_ci_eq : ((stAt hn initVal defaultVal false sched (t + 1)).2.callHist w).ci =
      ((stAt hn initVal defaultVal false sched t).2.callHist w).ci := by
    simpa only [stAt_succ hn initVal defaultVal false sched ht] using hm.2.2.2.2.2.2.1
  rw [h_proc_eq, h_ci_eq, stAt_succ hn initVal defaultVal false sched ht]
  cases hact : sched[t] with
  | invoke q o op =>
    rw [(stepCfgWith_invoke_reg false _ q o op).2.2.2]; exact hR
  | advance q =>
    cases hpc : (stAt hn initVal defaultVal false sched t).1.pc q with
    | casL12 _ _ _ _ =>
      by_cases hqp : q = (stAt hn initVal defaultVal false sched t).1.calls[w].proc
      · subst hqp; exact False.elim (h12 _ _ _ _ hpc)
      · simp [stepCfgWith, hpc, Function.update_of_ne (Ne.symm hqp), hR]
    | casL18 cid o s5 ci s15 pid15 cp15 ca16 val16 =>
      dsimp only [stepCfgWith]; rw [hpc]; dsimp only
      by_cases hqp : pid15 = (stAt hn initVal defaultVal false sched t).1.calls[w].proc
      · subst hqp
        have hsOk := hi.sim.pc_ok q; unfold pcInv at hsOk; rw [hpc] at hsOk
        have hca_le := hsOk.2.2.2.2.2.2.2.2.2.2.1
        rw [hAc] at hca_le
        rw [Function.update_self, hR]; dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hle
        · exact congrArg (fun x => RReg.mk x true) (by omega)
        · rfl
      · simp [Function.update_of_ne (Ne.symm hqp), hR]
    | _ => simp [stepCfgWith, hpc, hR]

private theorem stepCfgWith_pc_eq_casL19 {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {s : CASSimState m n Val} {act : SchedAct m n Val} {q : Fin n}
    {cid : ℕ} {o : Fin m} {s5 ci s15 : ℕ} {val16 : Val}
    (hne : s.pc q ≠ .casL19 cid o s5 ci s15 val16)
    (hpc : (stepCfgWith useStrict s act).pc q = .casL19 cid o s5 ci s15 val16) :
    ∃ pid15 cp15 ca16, act = .advance q ∧
      s.pc q = .casL18 cid o s5 ci s15 pid15 cp15 ca16 val16 := by
  cases act with
  | invoke r o' op =>
    exfalso; apply hne
    cases hpc0 : s.pc r with
    | idle =>
      cases op with
      | read =>
        by_cases hrq : r = q
        · subst hrq; simp [stepCfgWith, hpc0] at hpc
        · simpa [stepCfgWith, hpc0, Function.update_of_ne (Ne.symm hrq)] using hpc
      | cas a b =>
        dsimp only [stepCfgWith] at hpc; rw [hpc0] at hpc; dsimp only at hpc
        by_cases hrq : r = q
        · subst hrq; split_ifs at hpc <;> simp [Function.update_self, hpc0] at hpc
        · split_ifs at hpc <;> simp [Function.update_of_ne (Ne.symm hrq)] at hpc <;> exact hpc
    | _ => cases op <;> simpa [stepCfgWith, hpc0] using hpc
  | advance r =>
    by_cases hrq : r = q
    · subst hrq
      cases hpc0 : s.pc r with
      | casL18 cid' o' s5' ci' s15' pid15 cp15 ca16 val16' =>
        simp [stepCfgWith, hpc0] at hpc
        rcases hpc with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨pid15, cp15, ca16, rfl, rfl⟩
      | casL16 _ _ _ _ _ _ _ =>
        dsimp only [stepCfgWith] at hpc; rw [hpc0] at hpc; dsimp only at hpc
        split_ifs at hpc <;> simp [Function.update_self] at hpc
      | _ => simp [stepCfgWith, hpc0] at hpc
    · exfalso; apply hne
      cases hpc0 : s.pc r with
      | casL16 _ _ _ _ _ _ _ =>
        dsimp only [stepCfgWith] at hpc; rw [hpc0] at hpc; dsimp only at hpc
        split_ifs at hpc <;> simpa [Function.update_of_ne (Ne.symm hrq)] using hpc
      | _ => simpa [stepCfgWith, hpc0, Function.update_of_ne (Ne.symm hrq)] using hpc

/-- **Lemma 12 (`useStrict = false` Winner Guarantee):** At any step `k ≤ sched.length` under
`useStrict = false`: (1) if `q` is at `.casL19` for `seq15`, then the winner `w = pWinAt o seq15`
already has `R[w.proc] = (w.ci, true)` if still active; (2) for every even `2 ≤ y ≤ V[o].seq`,
`w = vOwner o y` already has `R[w.proc] = (w.ci, true)` if still active. -/
theorem lemma12_cas_winner_sets_R_true {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val)) :
    ∀ k ≤ sched.length,
      (∀ q cid o s5 ci s15 val16,
        (stAt hn initVal defaultVal false sched k).1.pc q = .casL19 cid o s5 ci s15 val16 →
        let w := (stAt hn initVal defaultVal false sched k).2.pWinAt o s15
        ∀ (hw : w < (stAt hn initVal defaultVal false sched k).1.calls.length),
          (stAt hn initVal defaultVal false sched k).1.calls[w].endStep = none →
          (stAt hn initVal defaultVal false sched k).1.R
            ((stAt hn initVal defaultVal false sched k).1.calls[w].proc) =
            ⟨((stAt hn initVal defaultVal false sched k).2.callHist w).ci, true⟩) ∧
      (∀ o y, 2 ≤ y → y % 2 = 0 → y ≤ ((stAt hn initVal defaultVal false sched k).1.V o).seq →
        let w := (stAt hn initVal defaultVal false sched k).2.vOwner o y
        ∀ (hw : w < (stAt hn initVal defaultVal false sched k).1.calls.length),
          (stAt hn initVal defaultVal false sched k).1.calls[w].endStep = none →
          (stAt hn initVal defaultVal false sched k).1.R
            ((stAt hn initVal defaultVal false sched k).1.calls[w].proc) =
            ⟨((stAt hn initVal defaultVal false sched k).2.callHist w).ci, true⟩) := by
  intro k
  induction k with
  | zero =>
    intro _; constructor
    · intro q cid o s5 ci s15 val16 hpc; simp [stAt, initCfg] at hpc
    · intro o y hy2 _ hyV; simp [stAt, initCfg] at hyV; omega
  | succ k ih =>
    intro hk
    have hk_lt : k < sched.length := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hi := stAt_inv hn initVal defaultVal false sched k
    have hs := stepHist_stable false (defaultVal := defaultVal) hi sched[k]
    constructor
    · intro q cid o s5 ci s15 val16 hpc w hw hnd
      have hi_k1 := stAt_inv hn initVal defaultVal false sched (k + 1)
      have hsOk' := hi_k1.sim.pc_ok q; unfold pcInv at hsOk'; rw [hpc] at hsOk'
      have h15_2 : 2 ≤ s15 := by omega
      have h15_ev : s15 % 2 = 0 := hsOk'.2.2.2.2.2.2.2.2
      by_cases hsame_pc : (stAt hn initVal defaultVal false sched k).1.pc q =
          .casL19 cid o s5 ci s15 val16
      · have hsOk := hi.sim.pc_ok q; unfold pcInv at hsOk; rw [hsame_pc] at hsOk
        obtain ⟨_, _, hw_old, _, _, _, hd13, _⟩ := lemma9_pReg_preceding_casL13 hn initVal defaultVal
          false sched (by omega) o h15_2 h15_ev hsOk.2.2.2.2.2.2.2.1
        have hw_eq : w = (stAt hn initVal defaultVal false sched k).2.pWinAt o s15 := by
          dsimp only [w]; rw [stAt_succ hn initVal defaultVal false sched hk_lt]
          exact hs.2.2.1 o s15 hsOk.2.2.2.2.2.2.2.1
        have hw_old' : w < (stAt hn initVal defaultVal false sched k).1.calls.length := by
          rw [hw_eq]; exact hw_old
        have hnd_old : (stAt hn initVal defaultVal false sched k).1.calls[w].endStep = none := by
          cases he : (stAt hn initVal defaultVal false sched k).1.calls[w].endStep
          · rfl
          · exfalso
            have hw1 : w < (stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k]).calls.length := by
              have hfst : (stAt hn initVal defaultVal false sched (k + 1)).1 =
                  stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k] := by
                rw [stAt_succ hn initVal defaultVal false sched hk_lt]
              exact hfst ▸ hw
            have hm := (hs.2.1 w hw_old' hw1).2.2.2.2.2.1 _ he
            have hfst : (stAt hn initVal defaultVal false sched (k + 1)).1 =
                stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k] := by
              rw [stAt_succ hn initVal defaultVal false sched hk_lt]
            rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hw hw1, hm, he] at hnd
            cases hnd
        have hd13' : ((stAt hn initVal defaultVal false sched k).2.callHist w).didL13 = true := by
          rw [hw_eq]; exact hd13
        have hR_k : (stAt hn initVal defaultVal false sched k).1.R
            ((stAt hn initVal defaultVal false sched k).1.calls[w].proc) =
            ⟨((stAt hn initVal defaultVal false sched k).2.callHist w).ci, true⟩ := by
          have hnd' : (stAt hn initVal defaultVal false sched k).1.calls[
              (stAt hn initVal defaultVal false sched k).2.pWinAt o s15].endStep = none := by
            rw [calls_getElem_congr rfl hw_eq.symm hw_old hw_old']; exact hnd_old
          have h' := ih1 q cid o s5 ci s15 val16 hsame_pc hw_old hnd'
          rw [calls_getElem_congr rfl hw_eq hw_old' hw_old, hw_eq]; exact h'
        exact winner_R_preserved hn initVal defaultVal sched hk_lt hw_old' hd13' hw hnd hR_k
      · have hpc' : (stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k]).pc q =
            .casL19 cid o s5 ci s15 val16 := by
          simpa only [stAt_succ hn initVal defaultVal false sched hk_lt] using hpc
        obtain ⟨pid15, cp15, ca16, hact, hpc18⟩ := stepCfgWith_pc_eq_casL19 false hsame_pc hpc'
        obtain ⟨hw_old, hpw, hkp, _, _, hd13, _, _⟩ := lemma8_winner_precedes_loser_L18 hi hpc18
        have hsOk := hi.sim.pc_ok q; unfold pcInv at hsOk; rw [hpc18] at hsOk
        have hpOk := hi.pc_ok q; unfold pcHistInv at hpOk; rw [hpc18] at hpOk
        rcases hpOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hci_eq, _⟩
        have hw_eq : w = (stAt hn initVal defaultVal false sched k).2.counterCall pid15 cp15 := by
          dsimp only [w]; rw [stAt_succ hn initVal defaultVal false sched hk_lt]
          rw [hs.2.2.1 o s15 hsOk.2.2.2.2.2.2.2.1, ← hpw]
        have hw_old' : w < (stAt hn initVal defaultVal false sched k).1.calls.length := by
          rw [hw_eq]; exact hw_old
        have hnd_old : (stAt hn initVal defaultVal false sched k).1.calls[w].endStep = none := by
          cases he : (stAt hn initVal defaultVal false sched k).1.calls[w].endStep
          · rfl
          · exfalso
            have hw1 : w < (stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k]).calls.length := by
              have hfst : (stAt hn initVal defaultVal false sched (k + 1)).1 =
                  stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k] := by
                rw [stAt_succ hn initVal defaultVal false sched hk_lt]
              exact hfst ▸ hw
            have hm := (hs.2.1 w hw_old' hw1).2.2.2.2.2.1 _ he
            have hfst : (stAt hn initVal defaultVal false sched (k + 1)).1 =
                stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k] := by
              rw [stAt_succ hn initVal defaultVal false sched hk_lt]
            rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hw hw1, hm, he] at hnd
            cases hnd
        have hd13' : ((stAt hn initVal defaultVal false sched k).2.callHist w).didL13 = true := by
          rw [hw_eq]; exact hd13
        obtain ⟨_, _, _, _, _, hRc, _⟩ := winner_active_state hi hw_old' hd13' hnd_old
        have hw1 : w < (stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k]).calls.length := by
          have hfst : (stAt hn initVal defaultVal false sched (k + 1)).1 =
              stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k] := by
            rw [stAt_succ hn initVal defaultVal false sched hk_lt]
          exact hfst ▸ hw
        have hm := hs.2.1 w hw_old' hw1
        have hcp_ca : cp15 = ca16 := hsOk.2.2.2.2.2.2.2.2.2.1
        have h_proc_k : (stAt hn initVal defaultVal false sched k).1.calls[w].proc = pid15 := by
          rw [calls_getElem_congr rfl hw_eq hw_old' hw_old]; exact hkp
        have h_proc_eq : ((stAt hn initVal defaultVal false sched (k + 1)).1.calls[w]'hw).proc = pid15 := by
          have hfst : (stAt hn initVal defaultVal false sched (k + 1)).1 =
              stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k] := by
            rw [stAt_succ hn initVal defaultVal false sched hk_lt]
          rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hw hw1, hm.2.1, h_proc_k]
        have h_ci_eq : ((stAt hn initVal defaultVal false sched (k + 1)).2.callHist w).ci = cp15 := by
          have h1 : ((stAt hn initVal defaultVal false sched (k + 1)).2.callHist w).ci =
              ((stAt hn initVal defaultVal false sched k).2.callHist w).ci := by
            simpa only [stAt_succ hn initVal defaultVal false sched hk_lt] using hm.2.2.2.2.2.2.1
          rw [h1, hw_eq, hci_eq]
        rw [h_proc_eq, h_ci_eq, stAt_succ hn initVal defaultVal false sched hk_lt, hact]
        dsimp only [stepCfgWith]; rw [hpc18]; dsimp only; rw [Function.update_self]
        have hle : ((stAt hn initVal defaultVal false sched k).1.R pid15).c ≤ ca16 := by
          rw [← h_proc_k, hRc, hw_eq, hci_eq, hcp_ca]
        simp [hle, hcp_ca]
    · intro o y hy2 hyev hyV w hw hnd
      by_cases hy_old : y ≤ ((stAt hn initVal defaultVal false sched k).1.V o).seq
      · have hw_eq : w = (stAt hn initVal defaultVal false sched k).2.vOwner o y := by
          dsimp only [w]; rw [stAt_succ hn initVal defaultVal false sched hk_lt]
          exact (hs.2.2.2 o y hy_old).1
        obtain ⟨hw_old, _, _, _, hd13, _⟩ := lemma6_vWrite_unique_winner hi hy2 hyev hy_old
        have hw_old' : w < (stAt hn initVal defaultVal false sched k).1.calls.length := by
          rw [hw_eq]; exact hw_old
        have hnd_old : (stAt hn initVal defaultVal false sched k).1.calls[w].endStep = none := by
          cases he : (stAt hn initVal defaultVal false sched k).1.calls[w].endStep
          · rfl
          · exfalso
            have hw1 : w < (stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k]).calls.length := by
              have hfst : (stAt hn initVal defaultVal false sched (k + 1)).1 =
                  stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k] := by
                rw [stAt_succ hn initVal defaultVal false sched hk_lt]
              exact hfst ▸ hw
            have hm := (hs.2.1 w hw_old' hw1).2.2.2.2.2.1 _ he
            have hfst : (stAt hn initVal defaultVal false sched (k + 1)).1 =
                stepCfgWith false (stAt hn initVal defaultVal false sched k).1 sched[k] := by
              rw [stAt_succ hn initVal defaultVal false sched hk_lt]
            rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hw hw1, hm, he] at hnd
            cases hnd
        have hd13' : ((stAt hn initVal defaultVal false sched k).2.callHist w).didL13 = true := by
          rw [hw_eq]; exact hd13
        have hR_k : (stAt hn initVal defaultVal false sched k).1.R
            ((stAt hn initVal defaultVal false sched k).1.calls[w].proc) =
            ⟨((stAt hn initVal defaultVal false sched k).2.callHist w).ci, true⟩ := by
          have hnd' : (stAt hn initVal defaultVal false sched k).1.calls[
              (stAt hn initVal defaultVal false sched k).2.vOwner o y].endStep = none := by
            rw [calls_getElem_congr rfl hw_eq.symm hw_old hw_old']; exact hnd_old
          have h' := ih2 o y hy2 hyev hy_old hw_old hnd'
          rw [calls_getElem_congr rfl hw_eq hw_old' hw_old, hw_eq]; exact h'
        exact winner_R_preserved hn initVal defaultVal sched hk_lt hw_old' hd13' hw hnd hR_k
      · have hw_orig := hw
        have hnd_orig := hnd
        rw [stAt_succ hn initVal defaultVal false sched hk_lt] at hyV
        obtain ⟨act, hact⟩ : ∃ a, sched[k] = a := ⟨sched[k], rfl⟩
        cases act with
        | invoke p o' op =>
          rw [hact, (stepCfgWith_invoke_reg false _ p o' op).1] at hyV; omega
        | advance q =>
          rw [hact] at hyV
          have hfst : (stAt hn initVal defaultVal false sched (k + 1)).1 =
              stepCfgWith false (stAt hn initVal defaultVal false sched k).1 (.advance q) := by
            rw [stAt_succ hn initVal defaultVal false sched hk_lt, hact]
          have hw2 : w < (stepCfgWith false (stAt hn initVal defaultVal false sched k).1
              (.advance q)).calls.length := hfst ▸ hw_orig
          have hnd2 : ((stepCfgWith false (stAt hn initVal defaultVal false sched k).1
              (.advance q)).calls[w]'hw2).endStep = none := by
            rw [calls_getElem_congr (congrArg CASSimState.calls hfst.symm) rfl hw2 hw_orig]; exact hnd_orig
          cases hpc : (stAt hn initVal defaultVal false sched k).1.pc q with
          | casL19 cid o' s5 ci s15 val16 =>
            have hsOk := hi.sim.pc_ok q; unfold pcInv at hsOk; rw [hpc] at hsOk
            have hpV := hi.sim.pSeq_le_vSeq_add_two o'
            have hVev := hi.sim.vSeq_even o'
            dsimp only [stepCfgWith] at hyV; rw [hpc] at hyV; dsimp only at hyV
            by_cases hoo : o' = o
            · subst hoo; simp only [Function.update_self] at hyV
              split_ifs at hyV with hltV
              · have hys : y = s15 := by simp only at hyV; omega
                subst hys
                have hw_eq : w = (stAt hn initVal defaultVal false sched k).2.pWinAt o' y := by
                  dsimp only [w]; rw [stAt_succ hn initVal defaultVal false sched hk_lt, hact]
                  dsimp only [stepHist]; rw [hpc]; dsimp only
                  split_ifs with hlt'
                  · simp [Function.update_self]
                  · omega
                obtain ⟨_, _, hw_old, _, _, _, hd13, _⟩ := lemma9_pReg_preceding_casL13 hn initVal
                  defaultVal false sched (by omega) o' hy2 hyev hsOk.2.2.2.2.2.2.2.1
                have hw_old' : w < (stAt hn initVal defaultVal false sched k).1.calls.length := by
                  rw [hw_eq]; exact hw_old
                have hs_act := hs; rw [hact] at hs_act
                have hnd_old : (stAt hn initVal defaultVal false sched k).1.calls[w].endStep = none := by
                  cases he : (stAt hn initVal defaultVal false sched k).1.calls[w].endStep
                  · rfl
                  · exfalso
                    have hm := (hs_act.2.1 w hw_old' hw2).2.2.2.2.2.1 _ he
                    rw [hm, he] at hnd2; cases hnd2
                have hd13' : ((stAt hn initVal defaultVal false sched k).2.callHist w).didL13 = true := by
                  rw [hw_eq]; exact hd13
                have hR_k : (stAt hn initVal defaultVal false sched k).1.R
                    ((stAt hn initVal defaultVal false sched k).1.calls[w].proc) =
                    ⟨((stAt hn initVal defaultVal false sched k).2.callHist w).ci, true⟩ := by
                  have hnd' : (stAt hn initVal defaultVal false sched k).1.calls[
                      (stAt hn initVal defaultVal false sched k).2.pWinAt o' y].endStep = none := by
                    rw [calls_getElem_congr rfl hw_eq.symm hw_old hw_old']; exact hnd_old
                  have h' := ih1 q cid o' s5 ci y val16 hpc hw_old hnd'
                  rw [calls_getElem_congr rfl hw_eq hw_old' hw_old, hw_eq]; exact h'
                exact winner_R_preserved hn initVal defaultVal sched hk_lt hw_old' hd13' hw_orig hnd_orig hR_k
              · omega
            · simp [Function.update_of_ne (Ne.symm hoo)] at hyV; omega
          | _ =>
            rw [stepCfgWith_advance_V_ne false (fun _ _ _ _ _ _ h => by simp [hpc] at h)] at hyV
            omega

/-- **Lemma 13 (`[E3]` Slow-Path `CAS` Exact Return iff `vOwner`):** Under `useStrict = false`,
any slow-path `CAS` reaching Line 20 returns `casAck true` iff `cid = vOwner o (seq5 + 2)`. -/
theorem lemma13_casL20_ret_iff_vOwner {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val))
    {t : ℕ} (ht : t ≤ sched.length) {p : Fin n} {cid : ℕ} {o : Fin m} {seq5 ci : ℕ}
    (hpc : (stAt hn initVal defaultVal false sched t).1.pc p = .casL20 cid o seq5 ci) :
    ((stAt hn initVal defaultVal false sched t).1.R p).ret = true ↔
      cid = (stAt hn initVal defaultVal false sched t).2.vOwner o (seq5 + 2) := by
  constructor
  · intro hret; by_contra hne
    have hf := lemma11_loser_cas_returns_false hn initVal defaultVal false sched ht hpc hne
    rw [hf] at hret; cases hret
  · intro hwin
    have hi := stAt_inv hn initVal defaultVal false sched t
    have hsOk := hi.sim.pc_ok p; unfold pcInv at hsOk; rw [hpc] at hsOk
    have hpOk := hi.pc_ok p; unfold pcHistInv at hpOk; rw [hpc] at hpOk
    rcases hpOk with ⟨hcid, _, hpr, _, hend, _, _, hci, _⟩
    have hv_le := casL20_vSeq_ge hn initVal defaultVal false sched ht hpc
    have h5ev : (seq5 + 2) % 2 = 0 := by have := hsOk.2.2.2.1; omega
    have hv_lt : (stAt hn initVal defaultVal false sched t).2.vOwner o (seq5 + 2) <
        (stAt hn initVal defaultVal false sched t).1.calls.length := by
      rw [← hwin]; exact hcid
    have hv_nd : (stAt hn initVal defaultVal false sched t).1.calls[
        (stAt hn initVal defaultVal false sched t).2.vOwner o (seq5 + 2)].endStep = none := by
      rw [calls_getElem_congr rfl hwin.symm hv_lt hcid]; exact hend
    have hR := (lemma12_cas_winner_sets_R_true hn initVal defaultVal sched t ht).2 o (seq5 + 2)
      (by omega) h5ev hv_le hv_lt hv_nd
    have hv_proc : (stAt hn initVal defaultVal false sched t).1.calls[
        (stAt hn initVal defaultVal false sched t).2.vOwner o (seq5 + 2)].proc = p := by
      rw [calls_getElem_congr rfl hwin.symm hv_lt hcid]; exact hpr
    have hv_ci : ((stAt hn initVal defaultVal false sched t).2.callHist
        ((stAt hn initVal defaultVal false sched t).2.vOwner o (seq5 + 2))).ci = ci := by
      rw [← hwin]; exact hci
    rw [hv_proc, hv_ci] at hR
    simp [hR]

/-- Any pending call (`endStep = none`) has `ret = none`. -/
theorem endStep_none_ret_none {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) :
    ∀ k ≤ sched.length, ∀ i (hi : i < (stAt hn initVal defaultVal useStrict sched k).1.calls.length),
      (stAt hn initVal defaultVal useStrict sched k).1.calls[i].endStep = none →
      (stAt hn initVal defaultVal useStrict sched k).1.calls[i].ret = none := by
  intro k
  induction k with
  | zero => intro _ i hi; simp [stAt, initCfg] at hi
  | succ k ih =>
    intro hk i hi hnd
    have hk_lt : k < sched.length := by omega
    have hi_k := stAt_inv hn initVal defaultVal useStrict sched k
    have hs := stepHist_stable useStrict (defaultVal := defaultVal) hi_k sched[k]
    revert hi hnd
    rw [stAt_succ hn initVal defaultVal useStrict sched hk_lt]
    intro hi hnd
    by_cases hio : i < (stAt hn initVal defaultVal useStrict sched k).1.calls.length
    · obtain ⟨act, hact⟩ : ∃ a, sched[k] = a := ⟨sched[k], rfl⟩
      cases act with
      | invoke p o op =>
        have hi' : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.invoke p o op)).calls.length := by
          rw [← hact]; exact hi
        have heq_c : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            sched[k]).calls =
            (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.invoke p o op)).calls :=
          congrArg (fun a => (stepCfgWith useStrict _ a).calls) hact
        have hm : (stepCfgWith useStrict _ sched[k]).calls[i]'hi =
            (stAt hn initVal defaultVal useStrict sched k).1.calls[i] := by
          rw [calls_getElem_congr heq_c rfl hi hi']
          cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p with
          | idle =>
            cases op with
            | read => simp [stepCfgWith, hpc, List.getElem_append_left hio]
            | cas a b =>
              simp only [stepCfgWith, hpc]
              split_ifs <;> simp [List.getElem_append_left hio]
          | _ =>
            rw [calls_getElem_congr (stepCfgWith_invoke_nonidle_calls useStrict (by rw [hpc]; simp) o op)
              rfl hi' hio]
        rw [hm] at hnd ⊢; exact ih (by omega) i hio hnd
      | advance p =>
        have hi' : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.advance p)).calls.length := by
          rw [← hact]; exact hi
        have heq_c : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            sched[k]).calls =
            (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.advance p)).calls :=
          congrArg (fun a => (stepCfgWith useStrict _ a).calls) hact
        have hpOk := hi_k.pc_ok p; unfold pcHistInv at hpOk
        cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p with
        | casL20 cid o s5 ci =>
          rw [hpc] at hpOk; rcases hpOk with ⟨_, _, _, _, hend, _⟩
          by_cases hic : i = cid
          · subst hic
            have hceq := getElem_finishCall_eq (stAt hn initVal defaultVal useStrict sched k).1.calls i
              (stAt hn initVal defaultVal useStrict sched k).1.stepCount
              (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret)
              hio hi_k.calls_id rfl (by simpa [stepCfgWith, hpc] using hi')
            have hc_aux : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
                (.advance p)).calls =
                finishCall (stAt hn initVal defaultVal useStrict sched k).1.calls i
                  (stAt hn initVal defaultVal useStrict sched k).1.stepCount
                  (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret) := by
              dsimp only [stepCfgWith]; rw [hpc]
            have hc : (stepCfgWith useStrict _ sched[k]).calls[i]'hi =
                { (stAt hn initVal defaultVal useStrict sched k).1.calls[i] with
                  endStep := some (stAt hn initVal defaultVal useStrict sched k).1.stepCount,
                  ret := some (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret) } := by
              rw [calls_getElem_congr (heq_c.trans hc_aux) rfl hi (by simp [hio])]
              exact hceq
            rw [hc] at hnd; cases hnd
          · have hne := getElem_finishCall_ne (stAt hn initVal defaultVal useStrict sched k).1.calls
              cid (stAt hn initVal defaultVal useStrict sched k).1.stepCount
              (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret)
              hio hi_k.calls_id hic
            have hc_aux : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
                (.advance p)).calls =
                finishCall (stAt hn initVal defaultVal useStrict sched k).1.calls cid
                  (stAt hn initVal defaultVal useStrict sched k).1.stepCount
                  (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret) := by
              dsimp only [stepCfgWith]; rw [hpc]
            have hc : (stepCfgWith useStrict _ sched[k]).calls[i]'hi =
                (stAt hn initVal defaultVal useStrict sched k).1.calls[i] := by
              rw [calls_getElem_congr (heq_c.trans hc_aux) rfl hi (by simp [hio])]
              exact hne
            rw [hc] at hnd ⊢; exact ih (by omega) i hio hnd
        | _ =>
          have hsame : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
              (.advance p)).calls =
              (stAt hn initVal defaultVal useStrict sched k).1.calls := by
            dsimp only [stepCfgWith]; rw [hpc]
          have hc : (stepCfgWith useStrict _ sched[k]).calls[i]'hi =
              (stAt hn initVal defaultVal useStrict sched k).1.calls[i] :=
            calls_getElem_congr (heq_c.trans hsame) rfl hi hio
          rw [hc] at hnd ⊢; exact ih (by omega) i hio hnd
    · obtain ⟨act, hact⟩ : ∃ a, sched[k] = a := ⟨sched[k], rfl⟩
      cases act with
      | advance p =>
        have hi' : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.advance p)).calls.length := by
          rw [← hact]; exact hi
        have heq := stepCfgWith_advance_calls_len useStrict
          (stAt hn initVal defaultVal useStrict sched k).1 p; omega
      | invoke p o op =>
        have hi' : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.invoke p o op)).calls.length := by
          rw [← hact]; exact hi
        have heq_c : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            sched[k]).calls =
            (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.invoke p o op)).calls :=
          congrArg (fun a => (stepCfgWith useStrict _ a).calls) hact
        cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p with
        | idle =>
          obtain ⟨hlen_eq, _, _⟩ := stepCfgWith_invoke_idle_calls useStrict hpc o op
          have hie : i = (stAt hn initVal defaultVal useStrict sched k).1.calls.length := by omega
          rw [calls_getElem_congr heq_c hie hi (by rw [hlen_eq]; exact Nat.lt_succ_self _)] at hnd ⊢
          cases op with
          | read => simp [stepCfgWith, hpc, List.getElem_append_right] at hnd
          | cas a b =>
            simp only [stepCfgWith, hpc] at hnd ⊢
            split_ifs at hnd ⊢ <;> simp [List.getElem_append_right] at hnd ⊢
        | _ =>
          rw [stepCfgWith_invoke_nonidle_calls useStrict (by rw [hpc]; simp) o op] at hi'; omega

/-- Any finished slow-path CAS (`1 ≤ ci`, `endStep = some te`) returned via `.casL20` at step
`te < k` with `ret = some (.casAck (R p).ret)`. -/
theorem endStep_slow_witness {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) :
    ∀ k (hk : k ≤ sched.length), ∀ i (hi : i < (stAt hn initVal defaultVal useStrict sched k).1.calls.length),
      1 ≤ ((stAt hn initVal defaultVal useStrict sched k).2.callHist i).ci →
      ∀ te, (stAt hn initVal defaultVal useStrict sched k).1.calls[i].endStep = some te →
        ∃ hte : te < k,
          let st := stAt hn initVal defaultVal useStrict sched te
          let c := (stAt hn initVal defaultVal useStrict sched k).1.calls[i]
          let e := (stAt hn initVal defaultVal useStrict sched k).2.callHist i
          sched[te]'(lt_of_lt_of_le hte hk) = .advance c.proc ∧
          st.1.pc c.proc = .casL20 i c.obj e.seq5 e.ci ∧
          c.ret = some (.casAck (st.1.R c.proc).ret) := by
  intro k
  induction k with
  | zero => intro _ i hi; simp [stAt, initCfg] at hi
  | succ k ih =>
    intro hk i hi hci te hte
    have hk_lt : k < sched.length := by omega
    have hi_k := stAt_inv hn initVal defaultVal useStrict sched k
    have hs := stepHist_stable useStrict (defaultVal := defaultVal) hi_k sched[k]
    have hsc := stAt_stepCount hn initVal defaultVal useStrict sched (show k ≤ sched.length by omega)
    by_cases hio : i < (stAt hn initVal defaultVal useStrict sched k).1.calls.length
    · have hi1 : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
          sched[k]).calls.length := by
        simpa only [stAt_succ hn initVal defaultVal useStrict sched hk_lt] using hi
      have hm := hs.2.1 i hio hi1
      have hfst : (stAt hn initVal defaultVal useStrict sched (k + 1)).1 =
          stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1 sched[k] := by
        rw [stAt_succ hn initVal defaultVal useStrict sched hk_lt]
      have hs5_eq : ((stAt hn initVal defaultVal useStrict sched (k + 1)).2.callHist i).seq5 =
          ((stAt hn initVal defaultVal useStrict sched k).2.callHist i).seq5 := by
        simpa only [stAt_succ hn initVal defaultVal useStrict sched hk_lt] using hm.2.2.2.2.2.2.2.1
      have hci_eq : ((stAt hn initVal defaultVal useStrict sched (k + 1)).2.callHist i).ci =
          ((stAt hn initVal defaultVal useStrict sched k).2.callHist i).ci := by
        simpa only [stAt_succ hn initVal defaultVal useStrict sched hk_lt] using hm.2.2.2.2.2.2.1
      cases hprev : (stAt hn initVal defaultVal useStrict sched k).1.calls[i].endStep with
      | some te' =>
        have hce : (stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls[i]'hi =
            (stAt hn initVal defaultVal useStrict sched k).1.calls[i] := by
          rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hi hi1]
          exact hm.2.2.2.2.2.1 te' hprev
        have hte_eq : te' = te := by rw [hce, hprev] at hte; cases hte; rfl
        subst hte_eq
        have hci' : 1 ≤ ((stAt hn initVal defaultVal useStrict sched k).2.callHist i).ci := by
          rw [← hci_eq]; exact hci
        obtain ⟨hte', hact, hpc, hret⟩ := ih (by omega) i hio hci' te' hprev
        refine ⟨lt_trans hte' (lt_add_one k), ?_, ?_, ?_⟩
        · rw [hce]; exact hact
        · rw [hce, hs5_eq, hci_eq]; exact hpc
        · rw [hce]; exact hret
      | none =>
        have hc_proc : ((stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls[i]'hi).proc =
            (stAt hn initVal defaultVal useStrict sched k).1.calls[i].proc := by
          rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hi hi1]; exact hm.2.1
        have hc_obj : ((stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls[i]'hi).obj =
            (stAt hn initVal defaultVal useStrict sched k).1.calls[i].obj := by
          rw [calls_getElem_congr (congrArg CASSimState.calls hfst) rfl hi hi1]; exact hm.2.2.1
        obtain ⟨act, hact⟩ : ∃ a, sched[k] = a := ⟨sched[k], rfl⟩
        cases act with
        | invoke p o op =>
          have hi2 : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
              (.invoke p o op)).calls.length := by
            rw [← hact]; exact hi1
          have heq_c : (stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls =
              (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
              (.invoke p o op)).calls :=
            (congrArg CASSimState.calls hfst).trans (congrArg (fun a => (stepCfgWith useStrict _ a).calls) hact)
          have hc : (stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls[i]'hi =
              (stAt hn initVal defaultVal useStrict sched k).1.calls[i] := by
            rw [calls_getElem_congr heq_c rfl hi hi2]
            cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p with
            | idle =>
              cases op with
              | read => simp [stepCfgWith, hpc, List.getElem_append_left hio]
              | cas a b =>
                simp only [stepCfgWith, hpc]
                split_ifs <;> simp [List.getElem_append_left hio]
            | _ =>
              rw [calls_getElem_congr (stepCfgWith_invoke_nonidle_calls useStrict (by rw [hpc]; simp) o op)
                rfl hi2 hio]
          rw [hc, hprev] at hte; cases hte
        | advance p =>
          have hi2 : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
              (.advance p)).calls.length := by
            rw [← hact]; exact hi1
          have heq_c : (stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls =
              (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
              (.advance p)).calls :=
            (congrArg CASSimState.calls hfst).trans (congrArg (fun a => (stepCfgWith useStrict _ a).calls) hact)
          have hpOk := hi_k.pc_ok p; unfold pcHistInv at hpOk
          cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p with
          | casL20 cid o s5 ci =>
            rw [hpc] at hpOk; rcases hpOk with ⟨_, _, hpr, ho, hend, _, _, hci_e, hs5_e, _⟩
            by_cases hic : i = cid
            · subst hic
              have hceq := getElem_finishCall_eq (stAt hn initVal defaultVal useStrict sched k).1.calls i
                (stAt hn initVal defaultVal useStrict sched k).1.stepCount
                (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret)
                hio hi_k.calls_id rfl (by simpa [stepCfgWith, hpc] using hi2)
              have hc_aux : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
                  (.advance p)).calls =
                  finishCall (stAt hn initVal defaultVal useStrict sched k).1.calls i
                    (stAt hn initVal defaultVal useStrict sched k).1.stepCount
                    (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret) := by
                dsimp only [stepCfgWith]; rw [hpc]
              have hc : (stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls[i]'hi =
                  { (stAt hn initVal defaultVal useStrict sched k).1.calls[i] with
                    endStep := some (stAt hn initVal defaultVal useStrict sched k).1.stepCount,
                    ret := some (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret) } := by
                rw [calls_getElem_congr (heq_c.trans hc_aux) rfl hi (by simp [hio])]
                exact hceq
              rw [hc] at hte; cases hte; rw [hsc]
              refine ⟨lt_add_one k, ?_, ?_, ?_⟩
              · rw [hc_proc, hpr]; exact hact
              · rw [hc_proc, hpr, hc_obj, ho, hs5_eq, hs5_e, hci_eq, hci_e]; exact hpc
              · rw [hc]; dsimp only; rw [hpr]
            · have hne := getElem_finishCall_ne (stAt hn initVal defaultVal useStrict sched k).1.calls
                cid (stAt hn initVal defaultVal useStrict sched k).1.stepCount
                (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret)
                hio hi_k.calls_id hic
              have hc_aux : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
                  (.advance p)).calls =
                  finishCall (stAt hn initVal defaultVal useStrict sched k).1.calls cid
                    (stAt hn initVal defaultVal useStrict sched k).1.stepCount
                    (.casAck ((stAt hn initVal defaultVal useStrict sched k).1.R p).ret) := by
                dsimp only [stepCfgWith]; rw [hpc]
              have hc : (stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls[i]'hi =
                  (stAt hn initVal defaultVal useStrict sched k).1.calls[i] := by
                rw [calls_getElem_congr (heq_c.trans hc_aux) rfl hi (by simp [hio])]
                exact hne
              rw [hc, hprev] at hte; cases hte
          | _ =>
            have hsame : (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
                (.advance p)).calls =
                (stAt hn initVal defaultVal useStrict sched k).1.calls := by
              dsimp only [stepCfgWith]; rw [hpc]
            have hc : (stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls[i]'hi =
                (stAt hn initVal defaultVal useStrict sched k).1.calls[i] :=
              calls_getElem_congr (heq_c.trans hsame) rfl hi hio
            rw [hc, hprev] at hte; cases hte
    · exfalso
      have hfst : (stAt hn initVal defaultVal useStrict sched (k + 1)).1 =
          stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1 sched[k] := by
        rw [stAt_succ hn initVal defaultVal useStrict sched hk_lt]
      have hi1 : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
          sched[k]).calls.length := hfst ▸ hi
      obtain ⟨act, hact⟩ : ∃ a, sched[k] = a := ⟨sched[k], rfl⟩
      cases act with
      | advance p =>
        have hi2 : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.advance p)).calls.length := by rw [← hact]; exact hi1
        have heq := stepCfgWith_advance_calls_len useStrict
          (stAt hn initVal defaultVal useStrict sched k).1 p; omega
      | invoke p o op =>
        have hi2 : i < (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.invoke p o op)).calls.length := by rw [← hact]; exact hi1
        have heq_c : (stAt hn initVal defaultVal useStrict sched (k + 1)).1.calls =
            (stepCfgWith useStrict (stAt hn initVal defaultVal useStrict sched k).1
            (.invoke p o op)).calls :=
          (congrArg CASSimState.calls hfst).trans (congrArg (fun a => (stepCfgWith useStrict _ a).calls) hact)
        cases hpc : (stAt hn initVal defaultVal useStrict sched k).1.pc p with
        | idle =>
          obtain ⟨hlen_eq, _, _⟩ := stepCfgWith_invoke_idle_calls useStrict hpc o op
          have hie : i = (stAt hn initVal defaultVal useStrict sched k).1.calls.length := by omega
          rw [calls_getElem_congr heq_c hie hi (by rw [hlen_eq]; exact Nat.lt_succ_self _)] at hte
          rw [stAt_succ hn initVal defaultVal useStrict sched hk_lt, hact, hie] at hci
          cases op with
          | read => simp [stepHist, hpc, Function.update_self] at hci
          | cas a b =>
            simp only [stepCfgWith, hpc] at hte
            simp only [stepHist, hpc] at hci
            split_ifs at hte hci <;> simp [List.getElem_append_right, Function.update_self] at hte hci
        | _ =>
          rw [stepCfgWith_invoke_nonidle_calls useStrict (by rw [hpc]; simp) o op] at hi2; omega

/-- **`[E3]` Exact Slow-Path `CAS` Return Equivalence:** Under `useStrict = false`, any finished
slow-path CAS (`1 ≤ ci`, `endStep.isSome`) returns `some (.casAck true)` iff
`i = h.vOwner c.obj (e.seq5 + 2)`, and returns `some (.casAck true)` iff it finished, reached
`e.seq5 + 2 ≤ (s.V c.obj).seq`, and won `vOwner`. -/
theorem cas_ret_true_iff_vOwner {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val))
    {k : ℕ} (hk : k ≤ sched.length) {i : ℕ}
    (hi : i < (stAt hn initVal defaultVal false sched k).1.calls.length)
    (hci : 1 ≤ ((stAt hn initVal defaultVal false sched k).2.callHist i).ci) :
    let st := stAt hn initVal defaultVal false sched k
    let c := st.1.calls[i]
    let e := st.2.callHist i
    (c.endStep.isSome = true →
      c.ret = some (.casAck (decide (i = st.2.vOwner c.obj (e.seq5 + 2))))) ∧
    (c.ret = some (.casAck true) ↔
      c.endStep.isSome = true ∧ e.seq5 + 2 ≤ (st.1.V c.obj).seq ∧
        i = st.2.vOwner c.obj (e.seq5 + 2)) := by
  dsimp only
  have hfinished : ∀ te, (stAt hn initVal defaultVal false sched k).1.calls[i].endStep = some te →
      ((stAt hn initVal defaultVal false sched k).2.callHist i).seq5 + 2 ≤
        ((stAt hn initVal defaultVal false sched k).1.V
          ((stAt hn initVal defaultVal false sched k).1.calls[i].obj)).seq ∧
      (stAt hn initVal defaultVal false sched k).1.calls[i].ret =
        some (.casAck (decide (i = (stAt hn initVal defaultVal false sched k).2.vOwner
          ((stAt hn initVal defaultVal false sched k).1.calls[i].obj)
          (((stAt hn initVal defaultVal false sched k).2.callHist i).seq5 + 2)))) := by
    intro te hte
    obtain ⟨htek, _, hpc20, hret⟩ :=
      endStep_slow_witness hn initVal defaultVal false sched k hk i hi hci te hte
    have hv_te := casL20_vSeq_ge hn initVal defaultVal false sched (by omega : te ≤ sched.length) hpc20
    have hstab := execHist_stable hn initVal defaultVal false sched (le_of_lt htek) hk
    have hv_mono : ((stAt hn initVal defaultVal false sched te).1.V
        ((stAt hn initVal defaultVal false sched k).1.calls[i].obj)).seq ≤
        ((stAt hn initVal defaultVal false sched k).1.V
        ((stAt hn initVal defaultVal false sched k).1.calls[i].obj)).seq := by
      have hm := (execCfgWith_mono hn initVal defaultVal false sched (le_of_lt htek)).1
        ((stAt hn initVal defaultVal false sched k).1.calls[i].obj)
      rw [← stAt_fst, ← stAt_fst] at hm; exact hm
    have hv_k : ((stAt hn initVal defaultVal false sched k).2.callHist i).seq5 + 2 ≤
        ((stAt hn initVal defaultVal false sched k).1.V
        ((stAt hn initVal defaultVal false sched k).1.calls[i].obj)).seq := le_trans hv_te hv_mono
    have hvo_eq : (stAt hn initVal defaultVal false sched k).2.vOwner
        ((stAt hn initVal defaultVal false sched k).1.calls[i].obj)
        (((stAt hn initVal defaultVal false sched k).2.callHist i).seq5 + 2) =
        (stAt hn initVal defaultVal false sched te).2.vOwner
        ((stAt hn initVal defaultVal false sched k).1.calls[i].obj)
        (((stAt hn initVal defaultVal false sched k).2.callHist i).seq5 + 2) :=
      (hstab.2.2.2 _ _ hv_te).1
    have hiff := lemma13_casL20_ret_iff_vOwner hn initVal defaultVal sched
      (by omega : te ≤ sched.length) hpc20
    rw [hret, hvo_eq]
    refine ⟨hv_k, ?_⟩
    cases hrt : ((stAt hn initVal defaultVal false sched te).1.R
        ((stAt hn initVal defaultVal false sched k).1.calls[i].proc)).ret with
    | false =>
      have hne : i ≠ (stAt hn initVal defaultVal false sched te).2.vOwner
          ((stAt hn initVal defaultVal false sched k).1.calls[i].obj)
          (((stAt hn initVal defaultVal false sched k).2.callHist i).seq5 + 2) := by
        intro heq; rw [← heq] at hiff; rw [hiff.mpr rfl] at hrt; cases hrt
      exact congrArg (fun b => some (CASResp.casAck b)) (decide_eq_false hne).symm
    | true =>
      have heq := hiff.mp hrt
      exact congrArg (fun b => some (CASResp.casAck b)) (decide_eq_true heq).symm
  constructor
  · intro his
    cases he : (stAt hn initVal defaultVal false sched k).1.calls[i].endStep with
    | none => rw [he] at his; simp at his
    | some te => exact (hfinished te he).2
  · constructor
    · intro hrt
      cases he : (stAt hn initVal defaultVal false sched k).1.calls[i].endStep with
      | none =>
        have hnone := endStep_none_ret_none hn initVal defaultVal false sched k hk i hi he
        rw [hnone] at hrt; cases hrt
      | some te =>
        obtain ⟨hv_k, hr_eq⟩ := hfinished te he
        rw [hr_eq] at hrt
        simp only [Option.some.injEq, CASResp.casAck.injEq, decide_eq_true_eq] at hrt
        exact ⟨rfl, hv_k, hrt⟩
    · rintro ⟨his, _, hwin⟩
      cases he : (stAt hn initVal defaultVal false sched k).1.calls[i].endStep with
      | none => rw [he] at his; simp at his
      | some te =>
        rw [(hfinished te he).2]
        exact congrArg (fun b => some (CASResp.casAck b)) (decide_eq_true hwin)

end PaperLemmas

end PNP.KhanchandaniW19CASPaperLemmas
