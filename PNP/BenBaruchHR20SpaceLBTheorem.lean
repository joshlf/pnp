/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import PNP.BenBaruchHR20RecoverableModelCore
import PNP.IRT22AnonElectionModelCore
import PNP.ChenWei16RegisterModelCore
import PNP.AspnesHT18AbortableLockCore

/-!
# Space Lower Bound for Detectable CAS (BBHR 2020, Section 4.2)

Formalizes the detectable `CAS` space lower bound and domain-size sharpness guard from:
- Ohad Ben-Baruch, Danny Hendler, and Matan Rusanovsky,
  *"Upper and Lower Bounds on the Space Complexity of Detectable Objects"*,
  `arXiv:2002.11378v1` (Feb 2020) / *PODC 2020* (`https://doi.org/10.1145/3382734.3405725`).

## Contents

1. **Detectable CAS Space Lower Bound (`Theorem 1`, Section 4.2):**
   - `cas_detectable_space_lb`: every `N`-process obstruction-free, durably linearizable, and
     detectable implementation of `casAbsObj Val vInit` (with `1 ≤ N ≤ Fintype.card Val`,
     nonempty `Arg`, and private-only invocation hooks `NoSharedOnInvoke`) has at least
     `2 ^ (N - 1)` pairwise non-memory-equivalent crash-free reachable configurations, forcing
     `N - 1 ≤ ceilLog2 (Fintype.card A.Shared)` (`[BBHR20-P2-3]`).
   - `cas_small_domain_guard`: concrete `N = 2, Val = Fin 1` (`|V| < N`) `1`-state counterexample
     confirming necessity of the `|V| ≥ N` hypothesis.
-/

set_option autoImplicit false

namespace PNP.BenBaruchHR20SpaceLBTheorem

open PNP.BenBaruchHR20RecoverableModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.AspnesHT18AbortableLockCore

/-! ## Section 1: Detectable CAS Space Lower Bound (`Theorem 1`) -/

section Theorem1CASLB

/-- Invocation does not mutate shared NVM (`onInvokeShared p op arg sh = sh`), reflecting the
baseline private-cache model in which invocations initialize only process-private `Ann_p`. -/
def NoSharedOnInvoke {N : ℕ} {O : AbsObj} (A : RecImpl N O) : Prop :=
  ∀ p op arg sh, A.onInvokeShared p op arg sh = sh

/-- Construct an injective enumeration `v : Fin N → Val` with `v 0 = vInit` whenever
`1 ≤ N ≤ Fintype.card Val`. -/
private theorem exists_inj_with_init {N : ℕ} (hN : 1 ≤ N) {Val : Type} [Fintype Val]
    [DecidableEq Val] (hVal : N ≤ Fintype.card Val) (vInit : Val) :
    ∃ v : Fin N → Val, Function.Injective v ∧ v ⟨0, hN⟩ = vInit := by
  have hrest : N - 1 ≤ (Finset.univ.erase vInit : Finset Val).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ vInit), Finset.card_univ]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrest
  let e : Fin (N - 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  refine ⟨fun i => if hi : i.1 = 0 then vInit else (e ⟨i.1 - 1, by omega⟩).1, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (by omega)
    · exfalso; simp only [hi, ↓reduceDIte, hj] at hij
      exact (Finset.mem_erase.1 (hSsub (e ⟨j.1 - 1, by omega⟩).2)).1 hij.symm
    · exfalso; simp only [hi, ↓reduceDIte, hj] at hij
      exact (Finset.mem_erase.1 (hSsub (e ⟨i.1 - 1, by omega⟩).2)).1 hij
    · simp only [hi, ↓reduceDIte, hj] at hij
      have hsub : i.1 - 1 = j.1 - 1 := congrArg Fin.val (e.injective (Subtype.ext hij))
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      exact Fin.ext (by omega)
  · simp

/-- Existence of a first transition index `m < k` along `List.replicate k (.step p)` where
predicate `P` switches from true to false. -/
private theorem exists_step_transition {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {p : Fin N} {P : ExecState A → Prop} :
    ∀ (k : ℕ) {st₀ stEnd : ExecState A},
      runSched A st₀ (List.replicate k (.step p)) = some stEnd →
      P st₀ → ¬ P stEnd →
      ∃ m < k, ∃ stM stM1 : ExecState A,
        runSched A st₀ (List.replicate m (.step p)) = some stM ∧
        execEvent A stM (.step p) = some stM1 ∧ P stM ∧ ¬ P stM1
  | 0, _, _, hrun, hp0, hpEnd => by
      simp only [List.replicate_zero, runSched, Option.some.injEq] at hrun
      subst hrun; exact False.elim (hpEnd hp0)
  | k + 1, st₀, stEnd, hrun, hp0, hpEnd => by
      simp only [List.replicate_succ, runSched] at hrun
      cases hev : execEvent A st₀ (.step p) with
      | none => rw [hev] at hrun; cases hrun
      | some st₁ =>
          rw [hev] at hrun
          by_cases hp1 : P st₁
          · rcases exists_step_transition k hrun hp1 hpEnd with
              ⟨m, hm, stM, stM1, hrm, hevm, hpm, hpm1⟩
            exact ⟨m + 1, Nat.succ_lt_succ hm, stM, stM1,
              by simp only [List.replicate_succ, runSched, hev]; exact hrm, hevm, hpm, hpm1⟩
          · exact ⟨0, Nat.zero_lt_succ k, st₀, st₁, rfl, hev, hp0, hp1⟩

/-- Every `execEvent` advances `time` by `1` and preserves existing history entries' `.op`,
`.invTime`, and completed entries (`endTime.isSome`). -/
theorem execEvent_hist_mono {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st st' : ExecState A} {ev : SchedEvent N O.Op A.Arg}
    (hwf : WellFormedState A st) (hev : execEvent A st ev = some st') :
    st.time < st'.time ∧
    st.hist.length ≤ st'.hist.length ∧
    (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e →
      ∃ e' : OpHistEntry O.Op O.Resp, st'.hist[i]? = some e' ∧ e'.op = e.op ∧ e'.invTime = e.invTime) ∧
    (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e → e.endTime.isSome →
      st'.hist[i]? = some e) ∧
    (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st'.hist[i]? = some e → st.hist.length ≤ i →
      e.invTime = st.time ∧ ∃ p arg, ev = .inv p e.op arg) := by
  have step_mono : ∀ (p : Fin N) (op : O.Op) (arg : A.Arg) (opId : ℕ)
      (mkS : A.PC → ProcStatus O.Op A.Arg A.PC) {RespOut : Type}
      (w : RespOut → RecOutcome O.Resp) (act : StepAction A.Shared A.PrivNVM A.Local A.PC RespOut)
      (hactive : (∃ pc, st.cfg.status p = .running op arg opId pc) ∨
        (∃ pc, st.cfg.status p = .recovering op arg opId pc)),
      let s1 := applyStepAction A st p opId mkS w act
      st.time < s1.time ∧ st.hist.length ≤ s1.hist.length ∧
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e →
        ∃ e' : OpHistEntry O.Op O.Resp, s1.hist[i]? = some e' ∧ e'.op = e.op ∧ e'.invTime = e.invTime) ∧
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e → e.endTime.isSome → s1.hist[i]? = some e) := by
    intro p op arg opId mkS RespOut w act hactive
    cases act with
    | shared _ | priv _ | localStep _ =>
        exact ⟨Nat.lt_succ_self _, le_rfl, fun _ e he => ⟨e, he, rfl, rfl⟩,
          fun _ _ he _ => he⟩
    | ret res =>
        have hsv := hwf.status_valid p
        have hnone : ∃ hi : opId < st.hist.length, st.hist[opId].endTime = none := by
          rcases hactive with ⟨pc, h⟩ | ⟨pc, h⟩ <;> simp only [h] at hsv <;> exact ⟨hsv.1, hsv.2.2.2⟩
        rcases hnone with ⟨hlt, hend⟩
        have hget : st.hist[opId]? = some st.hist[opId] := List.getElem?_eq_getElem hlt
        refine ⟨Nat.lt_succ_self _, by simp [applyStepAction, hget], ?_, ?_⟩
        · intro i e he
          have hi : i < st.hist.length := List.getElem?_eq_some_iff.1 he |>.1
          simp only [applyStepAction, hget]
          by_cases hieq : i = opId
          · subst hieq; rw [hget] at he; cases he
            exact ⟨_, List.getElem?_set_self hlt, rfl, rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm hieq)]; exact ⟨e, he, rfl, rfl⟩
        · intro i e he hsome
          simp only [applyStepAction, hget]
          have hne : opId ≠ i := by
            intro heq; subst heq; rw [hget] at he; cases he
            rw [hend] at hsome; cases hsome
          rw [List.getElem?_set_ne hne]; exact he
  cases ev with
  | inv p op arg =>
      simp only [execEvent] at hev
      cases hsp : st.cfg.status p <;> simp [hsp] at hev
      subst hev
      refine ⟨Nat.lt_succ_self _, by simp, ?_, ?_, ?_⟩
      · intro i e he
        have hi := (List.getElem?_eq_some_iff.1 he).1
        rw [List.getElem?_append_left hi]; exact ⟨e, he, rfl, rfl⟩
      · intro i e he _
        have hi := (List.getElem?_eq_some_iff.1 he).1
        rw [List.getElem?_append_left hi]; exact he
      · intro i e he hge
        have hi := (List.getElem?_eq_some_iff.1 he).1
        simp only [List.length_append, List.length_singleton] at hi
        have hieq : i = st.hist.length := by omega
        subst hieq
        simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_singleton] at he
        cases he; exact ⟨rfl, p, arg, rfl⟩
  | crash =>
      simp only [execEvent, Option.some.injEq] at hev; subst hev
      exact ⟨Nat.lt_succ_self _, le_rfl, fun _ e he => ⟨e, he, rfl, rfl⟩,
        fun _ _ he _ => he, fun _ _ he hge => by
          have hi := (List.getElem?_eq_some_iff.1 he).1; dsimp only at hi; omega⟩
  | recover p =>
      simp only [execEvent] at hev
      cases hsp : st.cfg.status p <;> simp [hsp] at hev
      subst hev
      exact ⟨Nat.lt_succ_self _, le_rfl, fun _ e he => ⟨e, he, rfl, rfl⟩,
        fun _ _ he _ => he, fun _ _ he hge => by
          have hi := (List.getElem?_eq_some_iff.1 he).1; dsimp only at hi; omega⟩
  | step p =>
      simp only [execEvent] at hev
      cases hsp : st.cfg.status p with
      | idle | crashed _ _ _ => simp [hsp] at hev
      | running op arg opId pc =>
          simp only [hsp, Option.some.injEq] at hev; subst hev
          have hm := step_mono p op arg opId (.running op arg opId) .ok
            (A.opStep p op arg pc (st.cfg.localVar p)) (Or.inl ⟨pc, hsp⟩)
          refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, fun i e he hge => ?_⟩
          have hi := (List.getElem?_eq_some_iff.1 he).1
          have hlen : (applyStepAction A st p opId (.running op arg opId) .ok
              (A.opStep p op arg pc (st.cfg.localVar p))).hist.length = st.hist.length := by
            cases A.opStep p op arg pc (st.cfg.localVar p) <;> simp [applyStepAction]
            rename_i res; cases st.hist[opId]? <;> simp
          omega
      | recovering op arg opId pc =>
          simp only [hsp, Option.some.injEq] at hev; subst hev
          have hm := step_mono p op arg opId (.recovering op arg opId) id
            (A.recStep p op arg pc (st.cfg.localVar p)) (Or.inr ⟨pc, hsp⟩)
          refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, fun i e he hge => ?_⟩
          have hi := (List.getElem?_eq_some_iff.1 he).1
          have hlen : (applyStepAction A st p opId (.recovering op arg opId) id
              (A.recStep p op arg pc (st.cfg.localVar p))).hist.length = st.hist.length := by
            cases A.recStep p op arg pc (st.cfg.localVar p) <;> simp [applyStepAction]
            rename_i res; cases st.hist[opId]? <;> simp
          omega

/-- Chain `execEvent_hist_mono` across an arbitrary schedule `s` starting from a reachable state. -/
theorem runSched_hist_mono {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st st' : ExecState A} {s : List (SchedEvent N O.Op A.Arg)}
    (hr : Reachable A st) (hrun : runSched A st s = some st') :
    st.time ≤ st'.time ∧
    st.hist.length ≤ st'.hist.length ∧
    (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e →
      ∃ e', st'.hist[i]? = some e' ∧ e'.op = e.op ∧ e'.invTime = e.invTime) ∧
    (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e → e.endTime.isSome →
      st'.hist[i]? = some e) ∧
    (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st'.hist[i]? = some e → st.hist.length ≤ i →
      st.time ≤ e.invTime ∧ ∃ p arg, SchedEvent.inv p e.op arg ∈ s) := by
  induction s generalizing st with
  | nil =>
      simp only [runSched, Option.some.injEq] at hrun; subst hrun
      exact ⟨le_rfl, le_rfl, fun _ e he => ⟨e, he, rfl, rfl⟩,
        fun _ _ he _ => he, fun _ _ he hge => by have := (List.getElem?_eq_some_iff.1 he).1; omega⟩
  | cons ev rest ih =>
      simp only [runSched] at hrun
      cases hev : execEvent A st ev with
      | none => rw [hev] at hrun; cases hrun
      | some st₁ =>
          rw [hev] at hrun
          have hm1 := execEvent_hist_mono hr.wellFormed hev
          have hr₁ : Reachable A st₁ := hr.extend (s := [ev]) (by simp [runSched, hev])
          have hm2 := ih hr₁ hrun
          refine ⟨le_trans (Nat.le_of_lt hm1.1) hm2.1, le_trans hm1.2.1 hm2.2.1, ?_, ?_, ?_⟩
          · intro i e he
            rcases hm1.2.2.1 i e he with ⟨e₁, he₁, hop1, hinv1⟩
            rcases hm2.2.2.1 i e₁ he₁ with ⟨e₂, he₂, hop2, hinv2⟩
            exact ⟨e₂, he₂, hop2.trans hop1, hinv2.trans hinv1⟩
          · intro i e he hsome
            exact hm2.2.2.2.1 i e (hm1.2.2.2.1 i e he hsome) hsome
          · intro i e he hge
            by_cases hi₁ : i < st₁.hist.length
            · let e₁ := st₁.hist[i]
              have he₁ : st₁.hist[i]? = some e₁ := List.getElem?_eq_getElem hi₁
              rcases hm2.2.2.1 i e₁ he₁ with ⟨e', he', hop', hinv'⟩
              rw [he] at he'; cases he'
              rcases hm1.2.2.2.2 i e₁ he₁ hge with ⟨hinv1, p, arg, rfl⟩
              exact ⟨by rw [hinv', hinv1], p, arg, by simp [hop']⟩
            · rcases hm2.2.2.2.2 i e he (Nat.le_of_not_lt hi₁) with ⟨ht1, p, arg, hmem⟩
              exact ⟨le_trans (Nat.le_of_lt hm1.1) ht1, p, arg, List.mem_cons_of_mem _ hmem⟩

/-- Any crash-free solo execution of `.inv q op arg :: List.replicate k (.step q)` ending at
`status q = .idle` completes entry `st.hist.length` with some `some (.ok resp)` outcome and
`endTime = some _`, while preserving all earlier entries `< st.hist.length`. -/
theorem solo_inv_outcome_ok {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st st_q : ExecState A} {q : Fin N} {op : O.Op} {arg : A.Arg} {k : ℕ}
    (hr : Reachable A st)
    (hrun : runSched A st (.inv q op arg :: List.replicate k (.step q)) = some st_q)
    (hq_idle : st_q.cfg.status q = .idle) :
    st_q.hist.length = st.hist.length + 1 ∧
    (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e → st_q.hist[i]? = some e) ∧
    ∃ (resp : O.Resp) (et : ℕ),
      st_q.hist[st.hist.length]? = some ⟨st.hist.length, q.1, op, st.time, some (.ok resp), some et⟩ ∧
      et ≤ st_q.time := by
  have haux : ∀ (s : ℕ) (x y : ExecState A),
      Reachable A x →
      (∃ pc, x.cfg.status q = .running op arg st.hist.length pc) →
      x.hist.length = st.hist.length + 1 →
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e → x.hist[i]? = some e) →
      x.hist[st.hist.length]? = some ⟨st.hist.length, q.1, op, st.time, none, none⟩ →
      runSched A x (List.replicate s (.step q)) = some y →
      y.cfg.status q = .idle →
      y.hist.length = st.hist.length + 1 ∧
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e → y.hist[i]? = some e) ∧
      ∃ (resp : O.Resp) (et : ℕ),
        y.hist[st.hist.length]? = some ⟨st.hist.length, q.1, op, st.time, some (.ok resp), some et⟩ ∧
        et ≤ y.time := by
    intro s
    induction s with
    | zero =>
        intro x y _ ⟨_, hx⟩ _ _ _ hy hidle
        simp only [List.replicate_zero, runSched, Option.some.injEq] at hy
        subst hy; rw [hidle] at hx; cases hx
    | succ s' ih =>
        intro x y hrx ⟨pc, hx⟩ hlen hpre hxcur hy hidle
        simp only [List.replicate_succ, runSched] at hy
        cases hev : execEvent A x (.step q) with
        | none => rw [hev] at hy; cases hy
        | some x' =>
            rw [hev] at hy; dsimp only at hy
            have hrx' : Reachable A x' := hrx.extend (s := [.step q]) (by simp [runSched, hev])
            have hev' : applyStepAction A x q st.hist.length (.running op arg st.hist.length) .ok
                (A.opStep q op arg pc (x.cfg.localVar q)) = x' := by
              simp only [execEvent, hx, Option.some.injEq] at hev; exact hev
            cases hact : A.opStep q op arg pc (x.cfg.localVar q) with
            | shared fn =>
                rcases hfn : fn x.cfg.shared (x.cfg.localVar q) with ⟨sh', loc', pc'⟩
                rw [hact, applyStepAction, hfn] at hev'; dsimp only at hev'; subst hev'
                exact ih _ y hrx' ⟨pc', by simp [Function.update_self]⟩ hlen hpre hxcur hy hidle
            | priv fn =>
                rcases hfn : fn (x.cfg.priv q) (x.cfg.localVar q) with ⟨pv', loc', pc'⟩
                rw [hact, applyStepAction, hfn] at hev'; dsimp only at hev'; subst hev'
                exact ih _ y hrx' ⟨pc', by simp [Function.update_self]⟩ hlen hpre hxcur hy hidle
            | localStep fn =>
                rcases hfn : fn (x.cfg.localVar q) with ⟨loc', pc'⟩
                rw [hact, applyStepAction, hfn] at hev'; dsimp only at hev'; subst hev'
                exact ih _ y hrx' ⟨pc', by simp [Function.update_self]⟩ hlen hpre hxcur hy hidle
            | ret res =>
                rw [hact, applyStepAction, hxcur] at hev'; subst hev'
                have hs0 : s' = 0 := by
                  by_contra hne
                  obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
                  simp [List.replicate_succ, runSched, execEvent, Function.update_self] at hy
                subst hs0
                simp only [List.replicate_zero, runSched, Option.some.injEq] at hy; subst hy
                refine ⟨by simp [hlen], fun i e he => ?_, res (x.cfg.localVar q), x.time + 1, ?_, le_rfl⟩
                · have hi := (List.getElem?_eq_some_iff.1 he).1
                  rw [List.getElem?_set_ne (by omega)]; exact hpre i e he
                · exact List.getElem?_set_self (by omega)
  simp only [runSched] at hrun
  cases hi : execEvent A st (.inv q op arg) with
  | none => rw [hi] at hrun; cases hrun
  | some st₁ =>
      rw [hi] at hrun; dsimp only at hrun
      have hr₁ : Reachable A st₁ := hr.extend (s := [.inv q op arg]) (by simp [runSched, hi])
      have hsp : st.cfg.status q = .idle := by
        cases hq : st.cfg.status q <;> simp [execEvent, hq] at hi ⊢
      simp only [execEvent, hsp, Option.some.injEq] at hi; subst hi
      exact haux k _ st_q hr₁ ⟨A.opInitPC, by simp [Function.update_self]⟩ (by simp)
        (fun i e he => by
          have hi := (List.getElem?_eq_some_iff.1 he).1
          rw [List.getElem?_append_left hi]; exact he)
        (by simp) hrun hq_idle

/-- Any solo execution of `.recover p :: List.replicate k (.step p)` from a reachable `.crashed`
state ending at `.idle` preserves `hist.length`, preserves all entries `i ≠ opId`, and completes
entry `opId` with `outcome = some out` and `endTime = some _`. -/
theorem solo_recover_outcome_some {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st st' : ExecState A} {p : Fin N} {op : O.Op} {arg : A.Arg} {opId k : ℕ}
    (hr : Reachable A st) (hcr : st.cfg.status p = .crashed op arg opId)
    (hrun : runSched A st (.recover p :: List.replicate k (.step p)) = some st')
    (hp_idle : st'.cfg.status p = .idle) :
    st'.hist.length = st.hist.length ∧
    (∀ (i : ℕ), i ≠ opId → st'.hist[i]? = st.hist[i]?) ∧
    (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e →
      ∃ e', st'.hist[i]? = some e' ∧ e'.op = e.op ∧ e'.invTime = e.invTime) ∧
    ∃ (e₀ e' : OpHistEntry O.Op O.Resp) (out : RecOutcome O.Resp) (et : ℕ),
      st.hist[opId]? = some e₀ ∧
      st'.hist[opId]? = some e' ∧
      e' = { e₀ with outcome := some out, endTime := some et } ∧ et ≤ st'.time := by
  have haux : ∀ (s : ℕ) (x y : ExecState A) (e₀ : OpHistEntry O.Op O.Resp),
      Reachable A x →
      (∃ pc, x.cfg.status p = .recovering op arg opId pc) →
      x.hist.length = st.hist.length →
      x.hist[opId]? = some e₀ →
      (∀ i, i ≠ opId → x.hist[i]? = st.hist[i]?) →
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e →
        ∃ e' : OpHistEntry O.Op O.Resp, x.hist[i]? = some e' ∧ e'.op = e.op ∧ e'.invTime = e.invTime) →
      runSched A x (List.replicate s (.step p)) = some y →
      y.cfg.status p = .idle →
      y.hist.length = st.hist.length ∧
      (∀ i, i ≠ opId → y.hist[i]? = st.hist[i]?) ∧
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e →
        ∃ e' : OpHistEntry O.Op O.Resp, y.hist[i]? = some e' ∧ e'.op = e.op ∧ e'.invTime = e.invTime) ∧
      ∃ (e' : OpHistEntry O.Op O.Resp) (out : RecOutcome O.Resp) (et : ℕ),
        y.hist[opId]? = some e' ∧
        e' = { e₀ with outcome := some out, endTime := some et } ∧ et ≤ y.time := by
    intro s
    induction s with
    | zero =>
        intro x y _ _ ⟨_, hx⟩ _ _ _ _ hy hidle
        simp only [List.replicate_zero, runSched, Option.some.injEq] at hy
        subst hy; rw [hidle] at hx; cases hx
    | succ s' ih =>
        intro x y e₀ hrx ⟨pc, hx⟩ hlen he₀ hpre hmeta hy hidle
        simp only [List.replicate_succ, runSched] at hy
        cases hev : execEvent A x (.step p) with
        | none => rw [hev] at hy; cases hy
        | some x' =>
            rw [hev] at hy; dsimp only at hy
            have hrx' : Reachable A x' := hrx.extend (s := [.step p]) (by simp [runSched, hev])
            have hev' : applyStepAction A x p opId (.recovering op arg opId) id
                (A.recStep p op arg pc (x.cfg.localVar p)) = x' := by
              simp only [execEvent, hx, Option.some.injEq] at hev; exact hev
            cases hact : A.recStep p op arg pc (x.cfg.localVar p) with
            | shared fn =>
                rcases hfn : fn x.cfg.shared (x.cfg.localVar p) with ⟨sh', loc', pc'⟩
                rw [hact, applyStepAction, hfn] at hev'; dsimp only at hev'; subst hev'
                exact ih _ y e₀ hrx' ⟨pc', by simp [Function.update_self]⟩ hlen he₀ hpre hmeta hy hidle
            | priv fn =>
                rcases hfn : fn (x.cfg.priv p) (x.cfg.localVar p) with ⟨pv', loc', pc'⟩
                rw [hact, applyStepAction, hfn] at hev'; dsimp only at hev'; subst hev'
                exact ih _ y e₀ hrx' ⟨pc', by simp [Function.update_self]⟩ hlen he₀ hpre hmeta hy hidle
            | localStep fn =>
                rcases hfn : fn (x.cfg.localVar p) with ⟨loc', pc'⟩
                rw [hact, applyStepAction, hfn] at hev'; dsimp only at hev'; subst hev'
                exact ih _ y e₀ hrx' ⟨pc', by simp [Function.update_self]⟩ hlen he₀ hpre hmeta hy hidle
            | ret res =>
                rw [hact, applyStepAction, he₀] at hev'; subst hev'
                have hs0 : s' = 0 := by
                  by_contra hne
                  obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
                  simp [List.replicate_succ, runSched, execEvent, Function.update_self] at hy
                subst hs0
                simp only [List.replicate_zero, runSched, Option.some.injEq] at hy; subst hy
                have hltx : opId < x.hist.length := (List.getElem?_eq_some_iff.1 he₀).1
                refine ⟨by simp [hlen], fun i hne => ?_, fun i e he => ?_,
                  _, res (x.cfg.localVar p), x.time + 1, List.getElem?_set_self hltx, rfl, le_rfl⟩
                · rw [List.getElem?_set_ne hne.symm]; exact hpre i hne
                · by_cases hieq : i = opId
                  · subst hieq
                    rcases hmeta i e he with ⟨e₁, he₁, hop1, hinv1⟩
                    rw [he₀] at he₁; cases he₁
                    exact ⟨_, List.getElem?_set_self hltx, hop1, hinv1⟩
                  · rw [List.getElem?_set_ne (Ne.symm hieq)]; exact hmeta i e he
  have hwf := hr.wellFormed.status_valid p
  simp only [hcr] at hwf
  have hi_lt : opId < st.hist.length := hwf.1
  have he₀ := List.getElem?_eq_getElem hi_lt
  cases hrec_ev : execEvent A st (.recover p) with
  | none => simp [runSched, hrec_ev] at hrun
  | some mid =>
      simp only [runSched, hrec_ev] at hrun
      have hr₁ : Reachable A mid := hr.extend (s := [.recover p]) (by simp [runSched, hrec_ev])
      simp only [execEvent, hcr, Option.some.injEq] at hrec_ev
      have hmid_len : mid.hist.length = st.hist.length := by rw [← hrec_ev]
      have hmid_e₀ : mid.hist[opId]? = some (st.hist[opId]'hi_lt) := by rw [← hrec_ev]; exact he₀
      have hmid_pc : ∃ pc, mid.cfg.status p = .recovering op arg opId pc :=
        ⟨A.recInitPC, by rw [← hrec_ev]; simp [Function.update_self]⟩
      have hmid_other : ∀ i, i ≠ opId → mid.hist[i]? = st.hist[i]? := fun _ _ => by rw [← hrec_ev]
      have hmid_meta : ∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e →
          ∃ e' : OpHistEntry O.Op O.Resp, mid.hist[i]? = some e' ∧ e'.op = e.op ∧ e'.invTime = e.invTime :=
        fun _ e he => ⟨e, by rw [← hrec_ev]; exact he, rfl, rfl⟩
      rcases haux k mid st' (st.hist[opId]'hi_lt) hr₁ hmid_pc hmid_len hmid_e₀ hmid_other hmid_meta
        hrun hp_idle with ⟨hlen, hother, hmeta, e', out, et, he', heq, het⟩
      exact ⟨hlen, hother, hmeta, st.hist[opId]'hi_lt, e', out, et, he₀, he', heq, het⟩

/-- Level-`j` CAS operation predicate: `.cas (v ⟨j, _⟩) (v ⟨j + 1, hj⟩)`. -/
private def IsLevelCASOp {N : ℕ} {Val : Type} (v : Fin N → Val) (j : ℕ)
    (op : CASObjOp Val) : Prop :=
  ∃ hj : j + 1 < N, op = .cas (v ⟨j, Nat.lt_of_succ_lt hj⟩) (v ⟨j + 1, hj⟩)

/-- Under injective `v : Fin N → Val`, two level-`CAS` operations have equal indices. -/
private theorem isLevelCASOp_inj {N : ℕ} {Val : Type} {v : Fin N → Val}
    (hv : Function.Injective v) {j k : ℕ} {op : CASObjOp Val}
    (hj : IsLevelCASOp v j op) (hk : IsLevelCASOp v k op) : j = k := by
  rcases hj with ⟨hj1, rfl⟩
  rcases hk with ⟨hk1, heq⟩
  injection heq with heqv _
  exact congrArg Fin.val (hv heqv)

/-- Level index transition function for `casIdxStep`. -/
private def casIdxStep {N : ℕ} {Val : Type} [DecidableEq Val] (v : Fin N → Val)
    (m : ℕ) (op : CASObjOp Val) : ℕ :=
  if hm : m + 1 < N then
    if op = .cas (v ⟨m, Nat.lt_of_succ_lt hm⟩) (v ⟨m + 1, hm⟩) then m + 1 else m
  else m

/-- Sequential step soundness connecting `(casAbsObj Val vInit).step` on `v ⟨m, hm⟩` to
`casIdxStep`. -/
private theorem casAbsObj_step_casIdxStep {N : ℕ} {Val : Type} [DecidableEq Val] (vInit : Val)
    {v : Fin N → Val} (hv : Function.Injective v) {m : ℕ} (hm : m < N)
    {op : CASObjOp Val} {j : ℕ} (hop : IsLevelCASOp v j op) :
    ∃ hm' : casIdxStep v m op < N,
      (casAbsObj Val vInit).step (v ⟨m, hm⟩) op =
        (v ⟨casIdxStep v m op, hm'⟩, CASObjResp.casRes (decide (m = j))) := by
  rcases hop with ⟨hj, rfl⟩
  by_cases hmj : m = j
  · subst hmj
    have hstep : casIdxStep v m (.cas (v ⟨m, hm⟩) (v ⟨m + 1, hj⟩)) = m + 1 := by
      simp [casIdxStep, hj]
    refine ⟨by rw [hstep]; exact hj, ?_⟩
    simp only [hstep, casAbsObj, ↓reduceIte, decide_true]
  · have hne : v ⟨m, hm⟩ ≠ v ⟨j, Nat.lt_of_succ_lt hj⟩ := fun heq =>
      hmj (congrArg Fin.val (hv heq))
    have hstep : casIdxStep v m (.cas (v ⟨j, Nat.lt_of_succ_lt hj⟩) (v ⟨j + 1, hj⟩)) = m := by
      unfold casIdxStep
      split_ifs with h1 h2
      · injection h2 with heq1 _; exact False.elim (hne heq1.symm)
      · rfl
      · rfl
    refine ⟨by rw [hstep]; exact hm, ?_⟩
    simp only [hstep, casAbsObj, hne, ↓reduceIte, decide_eq_false hmj]

/-- Level-index folding over a prefix of `L`. -/
private def casFoldIdx {N : ℕ} {Val : Type} [DecidableEq Val] (v : Fin N → Val)
    (getOp : ℕ → CASObjOp Val) (L : List ℕ) : ℕ :=
  L.foldl (fun m id => casIdxStep v m (getOp id)) 0

private theorem casIdxStep_ge {N : ℕ} {Val : Type} [DecidableEq Val] (v : Fin N → Val)
    (m : ℕ) (op : CASObjOp Val) : m ≤ casIdxStep v m op := by
  unfold casIdxStep; split_ifs <;> omega

private theorem casIdxStep_le_of_level {N : ℕ} {Val : Type} [DecidableEq Val] {v : Fin N → Val}
    (hv : Function.Injective v) {m j B : ℕ} {op : CASObjOp Val}
    (hop : IsLevelCASOp v j op) (hjB : j ≤ B) (hmB : m ≤ B + 1) :
    casIdxStep v m op ≤ B + 1 := by
  unfold casIdxStep; split_ifs with h1 h2
  · have : m = j := isLevelCASOp_inj hv ⟨h1, h2⟩ hop
    omega
  · exact hmB
  · exact hmB

private theorem casIdxStep_gt_eq_level {N : ℕ} {Val : Type} [DecidableEq Val]
    (v : Fin N → Val) {m t : ℕ} {op : CASObjOp Val}
    (hlt : m ≤ t) (hge : t + 1 ≤ casIdxStep v m op) :
    m = t ∧ IsLevelCASOp v t op := by
  unfold casIdxStep at hge
  split_ifs at hge with h1 h2
  · have hmt : m = t := by omega
    subst hmt; exact ⟨rfl, h1, h2⟩
  · omega
  · omega

private theorem casFoldIdx_mono_take {N : ℕ} {Val : Type} [DecidableEq Val] (v : Fin N → Val)
    (getOp : ℕ → CASObjOp Val) (L : List ℕ) :
    ∀ {a b : ℕ}, a ≤ b → casFoldIdx v getOp (L.take a) ≤ casFoldIdx v getOp (L.take b) := by
  suffices hstep : ∀ (xs : List ℕ) (m : ℕ),
      m ≤ xs.foldl (fun acc id => casIdxStep v acc (getOp id)) m by
    intro a b hab
    have hsplit : L.take b = L.take a ++ (L.take b).drop a := by
      have : L.take a = (L.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
      rw [this, List.take_append_drop]
    unfold casFoldIdx; rw [hsplit, List.foldl_append]; exact hstep _ _
  intro xs; induction xs with
  | nil => intro m; exact le_rfl
  | cons x xs ih =>
      intro m; simp only [List.foldl_cons]
      exact le_trans (casIdxStep_ge v m (getOp x)) (ih _)

private theorem casFoldIdx_step_take {N : ℕ} {Val : Type} [DecidableEq Val] (v : Fin N → Val)
    (getOp : ℕ → CASObjOp Val) (L : List ℕ) {a : ℕ} (ha : a < L.length) :
    casFoldIdx v getOp (L.take (a + 1)) =
      casIdxStep v (casFoldIdx v getOp (L.take a)) (getOp L[a]) := by
  unfold casFoldIdx
  rw [List.take_add_one, List.getElem?_eq_getElem ha, Option.toList_some, List.foldl_append]; rfl

private theorem casFoldIdx_fold_eq {N : ℕ} {Val : Type} [DecidableEq Val] (vInit : Val)
    {v : Fin N → Val} (hv : Function.Injective v) (hN : 1 ≤ N) (hv0 : v ⟨0, hN⟩ = vInit)
    (getOp : ℕ → CASObjOp Val) (xs : List ℕ)
    (hxs : ∀ id ∈ xs, ∃ k, IsLevelCASOp v k (getOp id)) :
    ∃ hlt : casFoldIdx v getOp xs < N,
      (casAbsObj Val vInit).fold (casAbsObj Val vInit).init (xs.map getOp) =
        v ⟨casFoldIdx v getOp xs, hlt⟩ := by
  have hgen : ∀ (ys : List ℕ) (hys : ∀ id ∈ ys, ∃ k, IsLevelCASOp v k (getOp id))
      {m : ℕ} (hm : m < N),
      ∃ hlt : ys.foldl (fun acc id => casIdxStep v acc (getOp id)) m < N,
        (casAbsObj Val vInit).fold (v ⟨m, hm⟩) (ys.map getOp) =
          v ⟨ys.foldl (fun acc id => casIdxStep v acc (getOp id)) m, hlt⟩ := by
    intro ys
    induction ys with
    | nil => intro _ m hm; exact ⟨hm, rfl⟩
    | cons z zs ih =>
        intro hzs m hm
        rcases hzs z (by simp) with ⟨k, hk⟩
        have hstep := casAbsObj_step_casIdxStep vInit hv hm hk
        have hfst : ((casAbsObj Val vInit).step (v ⟨m, hm⟩) (getOp z)).1 =
            v ⟨casIdxStep v m (getOp z), hstep.1⟩ := congrArg Prod.fst hstep.2
        have hfold_step : (casAbsObj Val vInit).fold (v ⟨m, hm⟩) (List.map getOp (z :: zs)) =
            (casAbsObj Val vInit).fold (v ⟨casIdxStep v m (getOp z), hstep.1⟩) (List.map getOp zs) := by
          change (casAbsObj Val vInit).fold ((casAbsObj Val vInit).step (v ⟨m, hm⟩) (getOp z)).1
            (List.map getOp zs) = _
          rw [hfst]
        rw [hfold_step]
        exact ih (fun w hw => hzs w (by simp [hw])) hstep.1
  have hinit : (casAbsObj Val vInit).init = v ⟨0, hN⟩ := hv0.symm
  rw [hinit]
  exact hgen xs hxs hN

/-- Canonical operation-lookup function for a history of `casAbsObj Val vInit`. -/
@[reducible] private def casGetOp {Val : Type} [DecidableEq Val] (vInit : Val)
    (hist : List (OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp))
    (id : ℕ) : CASObjOp Val :=
  match hist[id]? with
  | some e => e.op
  | none => .read

/-- Extract membership in `seqEval` from `ValidLin` with an arbitrary out-of-bounds default op. -/
private theorem validLin_mem_seqEval {O : AbsObj} {hist : List (OpHistEntry O.Op O.Resp)}
    {L : List ℕ} (hL : ValidLin O hist L) {i : Fin hist.length} {r : O.Resp}
    (hout : hist[i].outcome = some (.ok r)) (defaultOp : O.Op) :
    (i.1, r) ∈ seqEval (fun j => match hist[j]? with | some e => e.op | none => defaultOp)
      O.init L := by
  have hm := hL.2.2.1 i
  rw [hout] at hm; dsimp only at hm
  have hcongr := seqEval_congr
    (fun j => match hist[j]? with | some e => e.op | none => hist[i].op)
    (fun j => match hist[j]? with | some e => e.op | none => defaultOp)
    O.init L (fun id hid => by
      have hlt := hL.2.1 id hid
      simp only [List.getElem?_eq_getElem hlt])
  rw [← hcongr]
  exact hm

/-- Extract the exact `.casRes` boolean from `ValidLin` for any `IsLevelCASOp` entry `id` at
position `a < L.length`. -/
private theorem cas_validLin_resp_at {N : ℕ} {Val : Type} [DecidableEq Val] (vInit : Val)
    {v : Fin N → Val} (hv : Function.Injective v) (hN : 1 ≤ N) (hv0 : v ⟨0, hN⟩ = vInit)
    {hist : List (OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp)} {L : List ℕ}
    (hL : ValidLin (casAbsObj Val vInit) hist L)
    (hall : ∀ e ∈ hist, ∃ j : ℕ, IsLevelCASOp v j e.op)
    {a j : ℕ} (ha : a < L.length)
    (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp)
    (resp : CASObjResp Val) (he : hist[L[a]]? = some e)
    (hop : IsLevelCASOp v j e.op) (hout : e.outcome = some (.ok resp)) :
    resp = CASObjResp.casRes (decide (casFoldIdx v (casGetOp vInit hist) (L.take a) = j)) := by
  let getOp := casGetOp vInit hist
  change resp = CASObjResp.casRes (decide (casFoldIdx v getOp (L.take a) = j))
  have hget_lt : ∀ {id} (hid : id < hist.length), getOp id = hist[id].op := by
    intro id hid; dsimp only [getOp, casGetOp]; erw [List.getElem?_eq_getElem hid]
  have hid_lt : L[a] < hist.length := (List.getElem?_eq_some_iff.1 he).1
  have he_eq : hist[L[a]] = e := List.getElem?_eq_some_iff.1 he |>.2
  have hsplit : L = L.take a ++ L[a] :: L.drop (a + 1) := by
    have := List.take_append_drop a L; rw [List.drop_eq_getElem_cons ha] at this; exact this.symm
  have hnd : (L.take a ++ L[a] :: L.drop (a + 1)).Nodup := by rw [← hsplit]; exact hL.1
  have hmem_seq' : (L[a], resp) ∈
      seqEval getOp (casAbsObj Val vInit).init (L.take a ++ L[a] :: L.drop (a + 1)) := by
    have hout_eq : hist[(⟨L[a], hid_lt⟩ : Fin hist.length)].outcome = some (.ok resp) := by
      erw [he_eq, hout]
    rw [← hsplit]
    dsimp only [getOp]
    have hm := validLin_mem_seqEval hL hout_eq (.read : (casAbsObj Val vInit).Op)
    dsimp only at hm
    erw [seqEval_congr _ (casGetOp vInit hist) (casAbsObj Val vInit).init L (fun id hid => by
      dsimp only [casGetOp]; rw [List.getElem?_eq_getElem (hL.2.1 id hid)])] at hm
    exact hm
  have hresp := mem_seqEval_split hnd hmem_seq'
  have hxs : ∀ id ∈ L.take a, ∃ k, IsLevelCASOp v k (getOp id) := by
    intro id hid
    have hid' := hL.2.1 id (List.take_subset _ _ hid)
    rw [hget_lt hid']; exact hall hist[id] (List.getElem_mem hid')
  rcases casFoldIdx_fold_eq vInit hv hN hv0 getOp (L.take a) hxs with ⟨hlt, hfold⟩
  rw [hfold] at hresp
  have hop' : IsLevelCASOp v j (getOp L[a]) := by rw [hget_lt hid_lt, he_eq]; exact hop
  have hstep := casAbsObj_step_casIdxStep vInit hv hlt hop'
  rw [hstep.2] at hresp
  exact hresp

/-- Existence of a first step index `a < n` where `casFoldIdx` crosses from `≤ t` to `≥ t + 1`. -/
private theorem exists_casFoldIdx_crossing {N : ℕ} {Val : Type} [DecidableEq Val]
    (v : Fin N → Val) (getOp : ℕ → CASObjOp Val) (L : List ℕ) (t : ℕ) :
    ∀ n ≤ L.length,
      t + 1 ≤ casFoldIdx v getOp (L.take n) →
      ∃ a < n, casFoldIdx v getOp (L.take a) ≤ t ∧ t + 1 ≤ casFoldIdx v getOp (L.take (a + 1))
  | 0, _, hge => by simp [casFoldIdx] at hge
  | n + 1, hn, hge => by
      by_cases hprev : t + 1 ≤ casFoldIdx v getOp (L.take n)
      · rcases exists_casFoldIdx_crossing v getOp L t n (Nat.le_of_lt hn) hprev with
          ⟨a, ha, ha1, ha2⟩
        exact ⟨a, Nat.lt_succ_of_lt ha, ha1, ha2⟩
      · exact ⟨n, Nat.lt_succ_self n, Nat.le_of_not_lt hprev, hge⟩

/-- Key index-advancement invariant (`cas_level_chain_prop`): whenever `L` is a `ValidLin` of a
level-CAS history where levels `0 .. t` completed at `qid 0 .. qid t` in real-time order before
any higher-level operations, the sequential state index immediately after `qid j` equals `j + 1`. -/
private theorem cas_level_chain_prop {N : ℕ} (hN : 1 ≤ N) {Val : Type} [DecidableEq Val]
    (vInit : Val) {v : Fin N → Val} (hv : Function.Injective v)
    (hv0 : v ⟨0, hN⟩ = vInit)
    {hist : List (OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp)} {L : List ℕ}
    (hL : ValidLin (casAbsObj Val vInit) hist L)
    (hall : ∀ e ∈ hist, ∃ j : ℕ, IsLevelCASOp v j e.op)
    (t : ℕ) (qid : ℕ → ℕ) (et : ℕ → ℕ) (ok : ℕ → Bool)
    (hq : ∀ j ≤ t, ∃ e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp,
      hist[qid j]? = some e ∧
      IsLevelCASOp v j e.op ∧
      e.outcome = some (.ok (.casRes (ok j))) ∧
      e.endTime = some (et j))
    (hq_rt : ∀ j ≤ t, ∀ e ∈ hist, ∀ k : ℕ, j < k → IsLevelCASOp v k e.op → et j ≤ e.invTime) :
    ∃ idx : ℕ → ℕ,
      (∀ j ≤ t, idx j < L.length ∧ L[idx j]? = some (qid j)) ∧
      (∀ j₁ j₂, j₁ < j₂ → j₂ ≤ t → idx j₁ < idx j₂) ∧
      (∀ j ≤ t, casFoldIdx v (casGetOp vInit hist) (L.take (idx j + 1)) = j + 1) := by
  let getOp := casGetOp vInit hist
  have hmem_idx : ∀ j ≤ t, ∃ idxj, idxj < L.length ∧ L[idxj]? = some (qid j) := by
    intro j hj
    rcases hq j hj with ⟨e, he, _, hout, _⟩
    have hlt := (List.getElem?_eq_some_iff.1 he).1
    have hmem := hL.2.2.1 ⟨qid j, hlt⟩
    have hout_eq : hist[(⟨qid j, hlt⟩ : Fin hist.length)].outcome = some (.ok (.casRes (ok j))) := by
      erw [(List.getElem?_eq_some_iff.1 he).2, hout]
    erw [hout_eq] at hmem
    dsimp only at hmem
    rcases List.mem_iff_getElem.1 (mem_of_mem_seqEval hmem) with ⟨i, hi, hiq⟩
    exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, hiq]⟩
  choose idx hidx_lt hidx_eq using hmem_idx
  have hidx_mono : ∀ j₁ j₂ (h1t : j₁ ≤ t) (h2t : j₂ ≤ t), j₁ < j₂ → idx j₁ h1t < idx j₂ h2t := by
    intro j₁ j₂ h1t h2t h12
    rcases hq j₁ h1t with ⟨e₁, he₁, hop₁, _, hend₁⟩
    rcases hq j₂ h2t with ⟨e₂, he₂, hop₂, _, _⟩
    have hlt₁ := (List.getElem?_eq_some_iff.1 he₁).1
    have hlt₂ := (List.getElem?_eq_some_iff.1 he₂).1
    have he₁_eq := (List.getElem?_eq_some_iff.1 he₁).2
    have he₂_eq := (List.getElem?_eq_some_iff.1 he₂).2
    have hrt := hq_rt j₁ h1t e₂ (he₂_eq ▸ List.getElem_mem hlt₂) j₂ h12 hop₂
    rcases List.getElem?_eq_some_iff.1 (hidx_eq j₁ h1t) with ⟨_, hL1⟩
    rcases List.getElem?_eq_some_iff.1 (hidx_eq j₂ h2t) with ⟨_, hL2⟩
    have hne : L[idx j₂ h2t]'(hidx_lt j₂ h2t) ≠ L[idx j₁ h1t]'(hidx_lt j₁ h1t) := by
      rw [hL2, hL1]; intro heq
      rw [heq, he₁] at he₂; cases he₂
      have := isLevelCASOp_inj hv hop₁ hop₂; omega
    exact validLin_precedes hL (hidx_lt j₂ h2t) (hidx_lt j₁ h1t)
      (by rw [hL2]; exact hlt₂) (by rw [hL1]; exact hlt₁)
      (by
        have h_eq : hist[L[idx j₁ h1t]]'(hL.2.1 _ (List.getElem_mem (hidx_lt j₁ h1t))) = e₁ :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (by rw [hL1]; exact he₁))
        erw [h_eq]; exact hend₁)
      (by
        have h_eq : hist[L[idx j₂ h2t]]'(hL.2.1 _ (List.getElem_mem (hidx_lt j₂ h2t))) = e₂ :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (by rw [hL2]; exact he₂))
        erw [h_eq]; exact hrt) hne
  have hle_lvl : ∀ j (hj : j ≤ t) a (ha : a ≤ idx j hj),
      ∃ k ≤ j, IsLevelCASOp v k (getOp (L[a]'(Nat.lt_of_le_of_lt ha (hidx_lt j hj)))) := by
    intro j hj a ha
    have halt : a < L.length := Nat.lt_of_le_of_lt ha (hidx_lt j hj)
    have hid_lt : L[a] < hist.length := hL.2.1 L[a] (List.getElem_mem halt)
    dsimp only [getOp, casGetOp]; rw [List.getElem?_eq_getElem hid_lt]
    rcases hall hist[L[a]] (List.getElem_mem hid_lt) with ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    by_contra hgt
    have hkj : j < k := Nat.lt_of_not_ge hgt
    rcases hq j hj with ⟨ej, hej, hopj, _, hendj⟩
    have hltj := (List.getElem?_eq_some_iff.1 hej).1
    have hej_eq := (List.getElem?_eq_some_iff.1 hej).2
    rcases List.getElem?_eq_some_iff.1 (hidx_eq j hj) with ⟨_, hLj⟩
    have hrt := hq_rt j hj hist[L[a]] (List.getElem_mem hid_lt) k hkj hk
    rcases Nat.eq_or_lt_of_le ha with heq | hlt
    · subst heq
      have hk' : IsLevelCASOp v k ej.op := by simpa only [hLj, hej_eq] using hk
      have := isLevelCASOp_inj hv hopj hk'; omega
    · exact hL.2.2.2 a (idx j hj) halt (hidx_lt j hj) hlt hid_lt (hLj ▸ hltj)
        ⟨et j, (by
          have h_eq : hist[L[idx j hj]]'(hL.2.1 _ (List.getElem_mem (hidx_lt j hj))) = ej :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (by rw [hLj]; exact hej))
          erw [h_eq]; exact hendj), hrt⟩
  have hm_bound : ∀ j (hj : j ≤ t) a (ha : a ≤ idx j hj + 1),
      casFoldIdx v getOp (L.take a) ≤ j + 1 := by
    intro j hj a
    induction a with
    | zero => intro _; simp [casFoldIdx]
    | succ a' iha =>
        intro ha
        have ha' : a' ≤ idx j hj := Nat.le_of_lt_succ ha
        have halt' : a' < L.length := Nat.lt_of_le_of_lt ha' (hidx_lt j hj)
        rw [casFoldIdx_step_take v getOp L halt']
        rcases hle_lvl j hj a' ha' with ⟨k, hkj, hkop⟩
        exact casIdxStep_le_of_level hv hkop hkj (iha (Nat.le_succ_of_le ha'))
  have hresp_at : ∀ j (hj : j ≤ t),
      decide (casFoldIdx v getOp (L.take (idx j hj)) = j) = ok j := by
    intro j hj
    rcases hq j hj with ⟨ej, hej, hopj, houtj, _⟩
    rcases List.getElem?_eq_some_iff.1 (hidx_eq j hj) with ⟨_, hLj⟩
    have hcas := cas_validLin_resp_at vInit hv hN hv0 hL hall (hidx_lt j hj) ej (.casRes (ok j))
      (by rw [hLj]; exact hej) hopj houtj
    exact (CASObjResp.casRes.inj hcas).symm
  have hmain : ∀ j (hj : j ≤ t), casFoldIdx v getOp (L.take (idx j hj + 1)) = j + 1 := by
    intro j
    induction j with
    | zero =>
        intro hj
        have hbd := hm_bound 0 hj (idx 0 hj + 1) le_rfl
        have hbd_pre := hm_bound 0 hj (idx 0 hj) (Nat.le_add_right _ 1)
        have hresp := hresp_at 0 hj
        have hge := casFoldIdx_mono_take v getOp L (Nat.le_add_right (idx 0 hj) 1)
        cases hok : ok 0
        · rw [hok, decide_eq_false_iff_not] at hresp; omega
        · rw [hok, decide_eq_true_eq] at hresp
          rw [casFoldIdx_step_take v getOp L (hidx_lt 0 hj), hresp]
          rcases hq 0 hj with ⟨e0, he0, ⟨hj1, hop0⟩, _, _⟩
          rcases List.getElem?_eq_some_iff.1 (hidx_eq 0 hj) with ⟨_, hL0⟩
          dsimp only [getOp, casGetOp]; rw [hL0, he0]; dsimp only; erw [hop0]; simp [casIdxStep, hj1]
    | succ j' ih =>
        intro hj
        have hj' : j' ≤ t := Nat.le_of_lt hj
        have hprev := ih hj'
        have hmono_idx : idx j' hj' < idx (j' + 1) hj :=
          hidx_mono j' (j' + 1) hj' hj (Nat.lt_succ_self _)
        have hge_prev : j' + 1 ≤ casFoldIdx v getOp (L.take (idx (j' + 1) hj)) :=
          le_trans (le_of_eq hprev.symm) (casFoldIdx_mono_take v getOp L hmono_idx)
        have hbd := hm_bound (j' + 1) hj (idx (j' + 1) hj + 1) le_rfl
        have hbd_pre := hm_bound (j' + 1) hj (idx (j' + 1) hj) (Nat.le_add_right _ 1)
        have hge_step := casFoldIdx_mono_take v getOp L (Nat.le_add_right (idx (j' + 1) hj) 1)
        have hresp := hresp_at (j' + 1) hj
        cases hok : ok (j' + 1)
        · rw [hok, decide_eq_false_iff_not] at hresp; omega
        · rw [hok, decide_eq_true_eq] at hresp
          rw [casFoldIdx_step_take v getOp L (hidx_lt (j' + 1) hj), hresp]
          rcases hq (j' + 1) hj with ⟨ej, hej, ⟨hj1, hopj⟩, _, _⟩
          rcases List.getElem?_eq_some_iff.1 (hidx_eq (j' + 1) hj) with ⟨_, hLj⟩
          dsimp only [getOp, casGetOp]; rw [hLj, hej]; dsimp only; erw [hopj]; simp [casIdxStep, hj1]
  refine ⟨fun j => if hj : j ≤ t then idx j hj else 0, ?_, ?_, ?_⟩
  · intro j hj; simp only [hj, ↓reduceDIte]; exact ⟨hidx_lt j hj, hidx_eq j hj⟩
  · intro j₁ j₂ h12 h2t
    have h1t : j₁ ≤ t := le_trans (Nat.le_of_lt h12) h2t
    simp only [h1t, ↓reduceDIte, h2t]; exact hidx_mono j₁ j₂ h1t h2t h12
  · intro j hj; simp only [hj, ↓reduceDIte]; exact hmain j hj

/-- Solo execution of `.cas (v ⟨t, _⟩) (v ⟨t + 1, _⟩)` from a state where all existing entries
in `hist` have level `< t` (with completed levels `0 .. t - 1`) returns `.ok (.casRes true)`. -/
private theorem cas_solo_before_p_true {N : ℕ} {Val : Type} [DecidableEq Val] (vInit : Val)
    {v : Fin N → Val} (hv : Function.Injective v) (hN : 1 ≤ N) (hv0 : v ⟨0, hN⟩ = vInit)
    {A : RecImpl N (casAbsObj Val vInit)} (hdlin : DLinAndDetectable A)
    {st st_q : ExecState A} {q : Fin N} (arg₀ : A.Arg)
    {t : ℕ} (ht1 : t + 1 < N)
    (hall : ∀ e ∈ st.hist, ∃ j < t, IsLevelCASOp v j e.op)
    (hq_prev : ∀ j < t, ∃ (qid et : ℕ) (ok : Bool)
        (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      st.hist[qid]? = some e ∧
      IsLevelCASOp v j e.op ∧ e.outcome = some (.ok (.casRes ok)) ∧ e.endTime = some et ∧
      (∀ e' ∈ st.hist, ∀ k, j < k → IsLevelCASOp v k e'.op → et ≤ e'.invTime))
    {k : ℕ} (hr_st : Reachable A st)
    (hrun : runSched A st (.inv q (.cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩)) arg₀ ::
        List.replicate k (.step q)) = some st_q)
    (hq_idle : st_q.cfg.status q = .idle) :
    (st_q.hist[st.hist.length]?).bind OpHistEntry.outcome = some (.ok (.casRes true)) := by
  let op_t := CASObjOp.cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩)
  have hreach_q : Reachable A st_q := hr_st.extend hrun
  rcases solo_inv_outcome_ok hr_st hrun hq_idle with ⟨hlen_q, hpre_q, resp, et_q, hq_entry, _⟩
  have hall_q : ∀ e ∈ st_q.hist, ∃ j ≤ t, IsLevelCASOp v j e.op := by
    intro e he
    rcases List.mem_iff_getElem.1 he with ⟨i, hi, rfl⟩
    have hi' : i < st.hist.length + 1 := hlen_q ▸ hi
    by_cases hilt : i < st.hist.length
    · have heq := Option.some.inj
        ((List.getElem?_eq_getElem hi).symm.trans (hpre_q i st.hist[i] (List.getElem?_eq_getElem hilt)))
      rw [heq]
      rcases hall st.hist[i] (List.getElem_mem hilt) with ⟨j, hjt, hjop⟩
      exact ⟨j, Nat.le_of_lt hjt, hjop⟩
    · have hieq : i = st.hist.length := by omega
      subst hieq
      have heq := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hq_entry)
      rw [heq]
      exact ⟨t, le_rfl, ht1, rfl⟩
  have hall_ex : ∀ e ∈ st_q.hist, ∃ j, IsLevelCASOp v j e.op := fun e he =>
    let ⟨j, _, hj⟩ := hall_q e he; ⟨j, hj⟩
  rcases hdlin st_q hreach_q with ⟨L, hL⟩
  have hq_inv : st.hist.length < st_q.hist.length := by omega
  have hmem_q : st.hist.length ∈ L := by
    have hmem := hL.2.2.1 ⟨st.hist.length, hq_inv⟩
    have he := (List.getElem?_eq_some_iff.1 hq_entry).2
    have hout_eq : st_q.hist[(⟨st.hist.length, hq_inv⟩ : Fin st_q.hist.length)].outcome =
        some (.ok resp) := by erw [he]
    erw [hout_eq] at hmem
    dsimp only at hmem
    exact mem_of_mem_seqEval hmem
  rcases List.mem_iff_getElem.1 hmem_q with ⟨idx_q, hidx_q, hL_q⟩
  have hresp_eq := cas_validLin_resp_at vInit hv hN hv0 hL hall_ex hidx_q _ resp
    (by rw [hL_q]; exact hq_entry) ⟨ht1, rfl⟩ rfl
  let getOp := casGetOp vInit st_q.hist
  have hidx_fold_ub : casFoldIdx v getOp (L.take idx_q) ≤ t := by
    have haux : ∀ a (ha : a ≤ idx_q), casFoldIdx v getOp (L.take a) ≤ t := by
      intro a
      induction a with
      | zero => intro _; simp [casFoldIdx]
      | succ a' iha =>
          intro ha
          have ha' : a' < idx_q := ha
          have halt' : a' < L.length := Nat.lt_trans ha' hidx_q
          have hid' : L[a'] < st_q.hist.length := hL.2.1 L[a'] (List.getElem_mem halt')
          have hne_q : L[a'] ≠ st.hist.length := by
            intro heq
            have hL_eq : L[a'] = L[idx_q] := by rw [heq, hL_q]
            have hfin_eq := (List.nodup_iff_injective_getElem.1 hL.1)
              (a₁ := ⟨a', halt'⟩) (a₂ := ⟨idx_q, hidx_q⟩) hL_eq
            have hidx_eq' : a' = idx_q := congrArg Fin.val hfin_eq
            omega
          have halt_st : L[a'] < st.hist.length := by omega
          rcases hall st.hist[L[a']] (List.getElem_mem halt_st) with ⟨j, hjt, hjop⟩
          have heq_e := hpre_q L[a'] st.hist[L[a']] (List.getElem?_eq_getElem halt_st)
          have hjop' : IsLevelCASOp v j (getOp L[a']) := by
            dsimp only [getOp, casGetOp]; rw [heq_e]; exact hjop
          rw [casFoldIdx_step_take v getOp L halt']
          have hle_prev := iha (Nat.le_of_lt ha')
          rcases Nat.eq_zero_or_pos t with rfl | ht_pos
          · omega
          · have hstep_le := casIdxStep_le_of_level hv (m := casFoldIdx v getOp (L.take a'))
              hjop' (B := t - 1) (by omega) (by omega)
            omega
    exact haux idx_q le_rfl
  have hidx_fold_lb : t ≤ casFoldIdx v getOp (L.take idx_q) := by
    cases t with
    | zero => exact Nat.zero_le _
    | succ t' =>
        choose qid et' ok' e' hqid_e hqid_op hqid_out hqid_end hqid_rt using hq_prev
        have hchain := cas_level_chain_prop hN vInit hv hv0 hL hall_ex t'
          (fun j => if hj : j ≤ t' then qid j (by omega) else 0)
          (fun j => if hj : j ≤ t' then et' j (by omega) else 0)
          (fun j => if hj : j ≤ t' then ok' j (by omega) else false)
          (fun j hj => by
            simp only [hj, ↓reduceDIte]
            exact ⟨e' j (by omega), hpre_q _ _ (hqid_e j (by omega)), hqid_op j (by omega),
              hqid_out j (by omega), hqid_end j (by omega)⟩)
          (fun j hj e he k hkj hkop => by
            simp only [hj, ↓reduceDIte]
            rcases List.mem_iff_getElem.1 he with ⟨i, hi, rfl⟩
            have hi' : i < st.hist.length + 1 := hlen_q ▸ hi
            by_cases hilt : i < st.hist.length
            · have heq := Option.some.inj
                ((List.getElem?_eq_getElem hi).symm.trans
                  (hpre_q i st.hist[i] (List.getElem?_eq_getElem hilt)))
              have hrt_sub := hqid_rt j (by omega) st.hist[i] (List.getElem_mem hilt) k hkj
                (by rw [← heq]; exact hkop)
              simpa only [heq] using hrt_sub
            · have hieq : i = st.hist.length := by omega
              subst hieq
              have hqlt := (List.getElem?_eq_some_iff.1 (hqid_e j (by omega))).1
              have hqeq := (List.getElem?_eq_some_iff.1 (hqid_e j (by omega))).2
              have hwf := hr_st.wellFormed.hist_valid (qid j (by omega)) hqlt
              have he_inv : (st_q.hist[st.hist.length]'hi).invTime = st.time :=
                congrArg OpHistEntry.invTime
                  (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hq_entry))
              erw [he_inv]
              exact (hwf.2.2 (et' j (by omega)) (by rw [hqeq]; exact hqid_end j (by omega))).2.1)
        rcases hchain with ⟨idx_fn, hfn_eq, _, hfn_fold⟩
        rcases hfn_eq t' le_rfl with ⟨hidx_t', heq_t'⟩
        have hLt : L[idx_fn t'] = qid t' (by omega) := by
          have := (List.getElem?_eq_some_iff.1 heq_t').2
          simp only [le_rfl, ↓reduceDIte] at this; exact this
        have hqlt := (List.getElem?_eq_some_iff.1 (hqid_e t' (by omega))).1
        have hqeq := (List.getElem?_eq_some_iff.1 (hqid_e t' (by omega))).2
        have hwf := hr_st.wellFormed.hist_valid _ hqlt
        have hend_le : et' t' (by omega) ≤ st.time :=
          (hwf.2.2 _ (by rw [hqeq]; exact hqid_end t' (by omega))).2.1
        have hfix_t' := hpre_q _ _ (hqid_e t' (by omega))
        have hne : L[idx_q] ≠ L[idx_fn t'] := by rw [hL_q, hLt]; omega
        have hlt_q : idx_fn t' < idx_q := validLin_precedes hL hidx_q hidx_t'
          (by rw [hL_q]; exact hq_inv) (by rw [hLt]; exact (List.getElem?_eq_some_iff.1 hfix_t').1)
          (by
            have h_eq : st_q.hist[L[idx_fn t']]'(hL.2.1 _ (List.getElem_mem hidx_t')) =
                e' t' (by omega) :=
              Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (by rw [hLt]; exact hfix_t'))
            erw [h_eq]; exact hqid_end t' (by omega))
          (by
            simp only [hL_q]
            have h1 : st_q.hist[st.hist.length]? = some (st_q.hist[st.hist.length]'hq_inv) :=
              List.getElem?_eq_getElem hq_inv
            rw [hq_entry] at h1
            have h_inv : (st_q.hist[st.hist.length]'hq_inv).invTime = st.time :=
              congrArg OpHistEntry.invTime (Option.some.inj h1).symm
            erw [h_inv]; exact hend_le) hne
        have hlt_q1 : idx_fn t' + 1 ≤ idx_q := hlt_q
        have hle := casFoldIdx_mono_take v getOp L hlt_q1
        rw [hfn_fold t' le_rfl] at hle; exact hle
  have hfold_eq : casFoldIdx v getOp (L.take idx_q) = t := by omega
  rw [hfold_eq, decide_eq_true rfl] at hresp_eq
  erw [hq_entry, Option.bind_some, hresp_eq]

/-- Solo execution of `.cas (v ⟨t, _⟩) (v ⟨t + 1, _⟩)` by `q` immediately after `p` has completed
`.cas (v ⟨t, _⟩) (v ⟨t + 1, _⟩)` returns `.ok (.casRes false)`. -/
private theorem cas_solo_after_p_false {N : ℕ} {Val : Type} [DecidableEq Val] (vInit : Val)
    {v : Fin N → Val} (hv : Function.Injective v) (hN : 1 ≤ N) (hv0 : v ⟨0, hN⟩ = vInit)
    {A : RecImpl N (casAbsObj Val vInit)} (hdlin : DLinAndDetectable A)
    {st st_p st_pq : ExecState A} {p q : Fin N} (hqp : q ≠ p) (arg₀ : A.Arg)
    {t : ℕ} (ht1 : t + 1 < N)
    (hall : ∀ e ∈ st.hist, ∃ j < t, IsLevelCASOp v j e.op)
    (hq_prev : ∀ j < t, ∃ (qid et : ℕ) (ok : Bool)
        (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      st.hist[qid]? = some e ∧
      IsLevelCASOp v j e.op ∧ e.outcome = some (.ok (.casRes ok)) ∧ e.endTime = some et ∧
      (∀ e' ∈ st.hist, ∀ k, j < k → IsLevelCASOp v k e'.op → et ≤ e'.invTime))
    {k_p k_q : ℕ} (hr_st : Reachable A st)
    (hrun_p : runSched A st (.inv p (.cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩)) arg₀ ::
        List.replicate k_p (.step p)) = some st_p)
    (hp_idle : st_p.cfg.status p = .idle)
    (hrun_q : runSched A st_p (.inv q (.cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩)) arg₀ ::
        List.replicate k_q (.step q)) = some st_pq)
    (hq_idle : st_pq.cfg.status q = .idle) :
    (st_pq.hist[st_p.hist.length]?).bind OpHistEntry.outcome = some (.ok (.casRes false)) := by
  let _ := hqp
  let op_t := CASObjOp.cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩)
  have hr_p : Reachable A st_p := hr_st.extend hrun_p
  have hr_pq : Reachable A st_pq := hr_p.extend hrun_q
  have hp_true := cas_solo_before_p_true vInit hv hN hv0 hdlin arg₀ ht1 hall hq_prev hr_st hrun_p hp_idle
  rcases solo_inv_outcome_ok hr_st hrun_p hp_idle with ⟨hlen_p, hpre_p, resp_p, et_p, hp_entry, hp_et⟩
  have hp_resp_true : resp_p = .casRes true := by
    rw [hp_entry, Option.bind_some] at hp_true; cases hp_true; rfl
  subst hp_resp_true
  rcases solo_inv_outcome_ok hr_p hrun_q hq_idle with ⟨hlen_q, hpre_q, resp_q, _, hq_entry, _⟩
  have hall_pq : ∀ e ∈ st_pq.hist, ∃ j ≤ t, IsLevelCASOp v j e.op := by
    intro e he
    rcases List.mem_iff_getElem.1 he with ⟨i, hi, rfl⟩
    have hi' : i < st.hist.length + 2 := by omega
    by_cases hilt : i < st.hist.length
    · have he1 := hpre_p i st.hist[i] (List.getElem?_eq_getElem hilt)
      have he2 := Option.some.inj
        ((List.getElem?_eq_getElem hi).symm.trans (hpre_q i st.hist[i] he1))
      rw [he2]
      rcases hall st.hist[i] (List.getElem_mem hilt) with ⟨j, hjt, hjop⟩
      exact ⟨j, Nat.le_of_lt hjt, hjop⟩
    · by_cases hip : i = st.hist.length
      · subst hip
        have he2 := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (hpre_q _ _ hp_entry))
        rw [he2]
        exact ⟨t, le_rfl, ht1, rfl⟩
      · have hiq : i = st_p.hist.length := by omega
        subst hiq
        have he2 := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hq_entry)
        rw [he2]
        exact ⟨t, le_rfl, ht1, rfl⟩
  have hall_ex : ∀ e ∈ st_pq.hist, ∃ j, IsLevelCASOp v j e.op := fun e he =>
    let ⟨j, _, hj⟩ := hall_pq e he; ⟨j, hj⟩
  rcases hdlin st_pq hr_pq with ⟨L, hL⟩
  have hq_exists : ∀ j < t, ∃ (qid et : ℕ) (ok : Bool)
        (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      st.hist[qid]? = some e ∧
      IsLevelCASOp v j e.op ∧ e.outcome = some (.ok (.casRes ok)) ∧ e.endTime = some et ∧
      (∀ e' ∈ st.hist, ∀ k, j < k → IsLevelCASOp v k e'.op → et ≤ e'.invTime) := hq_prev
  let qid_pre : ℕ → ℕ := fun j => if hj : j < t then (hq_exists j hj).choose else st.hist.length
  let et_pre : ℕ → ℕ := fun j => if hj : j < t then (hq_exists j hj).choose_spec.choose else et_p
  let ok_pre : ℕ → Bool := fun j =>
    if hj : j < t then (hq_exists j hj).choose_spec.choose_spec.choose else true
  have hchain := cas_level_chain_prop hN vInit hv hv0 hL hall_ex t qid_pre et_pre ok_pre
    (fun j hj => by
      by_cases hjt : j < t
      · simp only [qid_pre, et_pre, ok_pre, hjt, ↓reduceDIte]
        rcases (hq_exists j hjt).choose_spec.choose_spec.choose_spec with ⟨e, he, hop, hout, hend, _⟩
        exact ⟨e, hpre_q _ _ (hpre_p _ _ he), hop, hout, hend⟩
      · have hjeq : j = t := by omega
        subst hjeq
        simp only [qid_pre, et_pre, ok_pre, lt_irrefl, ↓reduceDIte]
        exact ⟨_, hpre_q _ _ hp_entry, ⟨ht1, rfl⟩, rfl, rfl⟩)
    (fun j hj e he k hkj hkop => by
      by_cases hjt : j < t
      · simp only [et_pre, hjt, ↓reduceDIte]
        rcases (hq_exists j hjt).choose_spec.choose_spec.choose_spec with ⟨ej, hej, _, _, hendj, hrtj⟩
        have hltj := (List.getElem?_eq_some_iff.1 hej).1
        have heqj := (List.getElem?_eq_some_iff.1 hej).2
        have hend_st : (hq_exists j hjt).choose_spec.choose ≤ st.time :=
          ((hr_st.wellFormed.hist_valid _ hltj).2.2 _ (by rw [heqj]; exact hendj)).2.1
        rcases List.mem_iff_getElem.1 he with ⟨i, hi, rfl⟩
        by_cases hilt : i < st.hist.length
        · have he2 := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
            (hpre_q i st.hist[i] (hpre_p i st.hist[i] (List.getElem?_eq_getElem hilt))))
          have hrt_sub := hrtj st.hist[i] (List.getElem_mem hilt) k hkj (by rw [← he2]; exact hkop)
          simpa only [he2] using hrt_sub
        · by_cases hip : i = st.hist.length
          · subst hip
            have he2 := congrArg OpHistEntry.invTime (Option.some.inj
              ((List.getElem?_eq_getElem hi).symm.trans (hpre_q _ _ hp_entry)))
            simpa only [he2] using hend_st
          · have hiq : i = st_p.hist.length := by
              have hlt2 : i < st_pq.hist.length := hi
              omega
            subst hiq
            have he2 := congrArg OpHistEntry.invTime
              (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hq_entry))
            have hm_p := runSched_hist_mono hr_st hrun_p
            simpa only [he2] using le_trans hend_st hm_p.1
      · exfalso
        rcases hall_pq e he with ⟨k', hk't, hk'op⟩
        have := isLevelCASOp_inj hv hkop hk'op; omega)
  rcases hchain with ⟨idx_fn, hfn_eq, _, hfn_fold⟩
  rcases hfn_eq t le_rfl with ⟨hidx_t, heq_t⟩
  have hqid_t_eq : qid_pre t = st.hist.length := by simp [qid_pre]
  have hq_inv : st_p.hist.length < st_pq.hist.length := by omega
  have hmem_q : st_p.hist.length ∈ L := by
    have hmem := hL.2.2.1 ⟨st_p.hist.length, hq_inv⟩
    have he := (List.getElem?_eq_some_iff.1 hq_entry).2
    have hout_eq : st_pq.hist[(⟨st_p.hist.length, hq_inv⟩ : Fin st_pq.hist.length)].outcome =
        some (.ok resp_q) := by erw [he]
    erw [hout_eq] at hmem
    dsimp only at hmem
    exact mem_of_mem_seqEval hmem
  rcases List.mem_iff_getElem.1 hmem_q with ⟨idx_q, hidx_q, hL_q⟩
  have hLt : L[idx_fn t] = st.hist.length := by
    have h1 := (List.getElem?_eq_some_iff.1 heq_t).2
    simpa only [hqid_t_eq] using h1
  have hfix_p := hpre_q _ _ hp_entry
  have hne : L[idx_q] ≠ L[idx_fn t] := by rw [hL_q, hLt]; omega
  have hlt_tq : idx_fn t < idx_q := validLin_precedes hL hidx_q hidx_t
    (by rw [hL_q]; exact hq_inv) (by rw [hLt]; exact (List.getElem?_eq_some_iff.1 hfix_p).1)
    (by
      have hp_inv : st.hist.length < st_pq.hist.length := (List.getElem?_eq_some_iff.1 hfix_p).1
      simp only [hLt]
      have h1 : st_pq.hist[st.hist.length]? = some (st_pq.hist[st.hist.length]'hp_inv) :=
        List.getElem?_eq_getElem hp_inv
      rw [hfix_p] at h1
      have h_end : (st_pq.hist[st.hist.length]'hp_inv).endTime = some et_p :=
        congrArg OpHistEntry.endTime (Option.some.inj h1).symm
      erw [h_end])
    (by
      simp only [hL_q]
      have h1 : st_pq.hist[st_p.hist.length]? = some (st_pq.hist[st_p.hist.length]'hq_inv) :=
        List.getElem?_eq_getElem hq_inv
      rw [hq_entry] at h1
      have h_inv : (st_pq.hist[st_p.hist.length]'hq_inv).invTime = st_p.time :=
        congrArg OpHistEntry.invTime (Option.some.inj h1).symm
      erw [h_inv]; exact hp_et) hne
  have hresp_eq := cas_validLin_resp_at vInit hv hN hv0 hL hall_ex hidx_q _ resp_q
    (by rw [hL_q]; exact hq_entry) ⟨ht1, rfl⟩ rfl
  let getOp := casGetOp vInit st_pq.hist
  have hge_fold : t + 1 ≤ casFoldIdx v getOp (L.take idx_q) := by
    have hlt_tq1 : idx_fn t + 1 ≤ idx_q := hlt_tq
    have hle := casFoldIdx_mono_take v getOp L hlt_tq1
    rw [hfn_fold t le_rfl] at hle; exact hle
  have hne_t : casFoldIdx v getOp (L.take idx_q) ≠ t := by omega
  rw [decide_eq_false hne_t] at hresp_eq
  erw [hq_entry, Option.bind_some, hresp_eq]

/-- Inductive tree invariant at level `t` (`t ≤ N - 1`). -/
private structure CASLevelNode {N : ℕ} {Val : Type} [DecidableEq Val] (v : Fin N → Val)
    {vInit : Val} (A : RecImpl N (casAbsObj Val vInit)) (t : ℕ) (st : ExecState A) : Prop where
  cf : CrashFreeReachable A st
  idle_ge : ∀ r : Fin N, t ≤ r.val → st.cfg.status r = .idle
  all_lt : ∀ e ∈ st.hist, ∃ j < t, IsLevelCASOp v j e.op
  completed_lt : ∀ j < t, ∃ (qid et : ℕ) (ok : Bool)
      (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
    st.hist[qid]? = some e ∧
    IsLevelCASOp v j e.op ∧ e.outcome = some (.ok (.casRes ok)) ∧ e.endTime = some et ∧
    (∀ e' ∈ st.hist, ∀ k, j < k → IsLevelCASOp v k e'.op → et ≤ e'.invTime)

/-- Helper: running `q` solo preserves `priv r` and `status r` for all `r ≠ q`. -/
theorem solo_inv_frame {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st st' : ExecState A} {q : Fin N} {op : O.Op} {arg : A.Arg} {k : ℕ}
    (hrun : runSched A st (.inv q op arg :: List.replicate k (.step q)) = some st') :
    ∀ r : Fin N, r ≠ q → st'.cfg.priv r = st.cfg.priv r ∧ st'.cfg.status r = st.cfg.status r := by
  have hstep : ∀ (s : ℕ) (x y : ExecState A),
      runSched A x (List.replicate s (.step q)) = some y →
      ∀ r, r ≠ q → y.cfg.priv r = x.cfg.priv r ∧ y.cfg.status r = x.cfg.status r := by
    intro s
    induction s with
    | zero =>
        intro x y hy r _
        simp only [List.replicate_zero, runSched, Option.some.injEq] at hy
        subst hy; exact ⟨rfl, rfl⟩
    | succ s' ih =>
        intro x y hy r hrq
        simp only [List.replicate_succ, runSched] at hy
        cases hev : execEvent A x (.step q) with
        | none => rw [hev] at hy; cases hy
        | some x' =>
            rw [hev] at hy
            have h1 : x'.cfg.priv r = x.cfg.priv r ∧ x'.cfg.status r = x.cfg.status r := by
              cases hxq : x.cfg.status q <;> simp [execEvent, hxq] at hev
              · subst hev; cases A.opStep q _ _ _ _ <;>
                  simp [applyStepAction, Function.update_of_ne hrq]
              · subst hev; cases A.recStep q _ _ _ _ <;>
                  simp [applyStepAction, Function.update_of_ne hrq]
            have h2 := ih x' y hy r hrq
            exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  simp only [runSched] at hrun
  cases hi : execEvent A st (.inv q op arg) with
  | none => rw [hi] at hrun; cases hrun
  | some st₁ =>
      rw [hi] at hrun
      intro r hrq
      have h1 : st₁.cfg.priv r = st.cfg.priv r ∧ st₁.cfg.status r = st.cfg.status r := by
        cases hsq : st.cfg.status q <;> simp [execEvent, hsq] at hi
        subst hi; simp [Function.update_of_ne hrq]
      have h2 := hstep k st₁ st' hrun r hrq
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Helper: running `p` through `.inv p op arg :: List.replicate m (.step p)` keeps `p`
`.running op arg st.hist.length pc` whenever a subsequent `.step p` exists. -/
theorem solo_prefix_running {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st st_m st_m1 : ExecState A} {p : Fin N} {op : O.Op} {arg : A.Arg} {m : ℕ}
    (hinv : ∃ st₁, execEvent A st (.inv p op arg) = some st₁ ∧
      runSched A st₁ (List.replicate m (.step p)) = some st_m)
    (hstep : execEvent A st_m (.step p) = some st_m1) :
    (∃ pc, st_m.cfg.status p = .running op arg st.hist.length pc) ∧
    (∀ r : Fin N, r ≠ p → st_m.cfg.priv r = st.cfg.priv r ∧ st_m.cfg.status r = st.cfg.status r) ∧
    (∀ r : Fin N, r ≠ p → st_m1.cfg.priv r = st.cfg.priv r ∧ st_m1.cfg.status r = st.cfg.status r) ∧
    st_m.hist.length = st.hist.length + 1 ∧
    (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e → st_m.hist[i]? = some e) ∧
    st_m.hist[st.hist.length]? = some ⟨st.hist.length, p.1, op, st.time, none, none⟩ := by
  have haux : ∀ (s : ℕ) (x y : ExecState A),
      (∃ pc, x.cfg.status p = .running op arg st.hist.length pc) →
      x.hist.length = st.hist.length + 1 →
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e → x.hist[i]? = some e) →
      x.hist[st.hist.length]? = some ⟨st.hist.length, p.1, op, st.time, none, none⟩ →
      (∀ r, r ≠ p → x.cfg.priv r = st.cfg.priv r ∧ x.cfg.status r = st.cfg.status r) →
      runSched A x (List.replicate s (.step p)) = some y →
      execEvent A y (.step p) = some st_m1 →
      (∃ pc, y.cfg.status p = .running op arg st.hist.length pc) ∧
      (∀ r, r ≠ p → y.cfg.priv r = st.cfg.priv r ∧ y.cfg.status r = st.cfg.status r) ∧
      y.hist.length = st.hist.length + 1 ∧
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st.hist[i]? = some e → y.hist[i]? = some e) ∧
      y.hist[st.hist.length]? = some ⟨st.hist.length, p.1, op, st.time, none, none⟩ := by
    intro s
    induction s with
    | zero =>
        intro x y hx hlen hpre hxcur hfr hy _
        simp only [List.replicate_zero, runSched, Option.some.injEq] at hy
        subst hy; exact ⟨hx, hfr, hlen, hpre, hxcur⟩
    | succ s' ih =>
        intro x y ⟨pc, hx⟩ hlen hpre hxcur hfr hy hst1
        simp only [List.replicate_succ, runSched] at hy
        cases hev : execEvent A x (.step p) with
        | none => rw [hev] at hy; cases hy
        | some x' =>
            rw [hev] at hy; dsimp only at hy
            have hev' : applyStepAction A x p st.hist.length (.running op arg st.hist.length) .ok
                (A.opStep p op arg pc (x.cfg.localVar p)) = x' := by
              simp only [execEvent, hx, Option.some.injEq] at hev; exact hev
            cases hact : A.opStep p op arg pc (x.cfg.localVar p) with
            | shared fn =>
                rcases hfn : fn x.cfg.shared (x.cfg.localVar p) with ⟨sh', loc', pc'⟩
                rw [hact, applyStepAction, hfn] at hev'; dsimp only at hev'; subst hev'
                refine ih _ y ⟨pc', by simp [Function.update_self]⟩ ?_ ?_ ?_ ?_ hy hst1
                · exact hlen
                · exact hpre
                · exact hxcur
                · intro r hrp; have := hfr r hrp; simp [Function.update_of_ne hrp, this.1, this.2]
            | priv fn =>
                rcases hfn : fn (x.cfg.priv p) (x.cfg.localVar p) with ⟨pv', loc', pc'⟩
                rw [hact, applyStepAction, hfn] at hev'; dsimp only at hev'; subst hev'
                refine ih _ y ⟨pc', by simp [Function.update_self]⟩ ?_ ?_ ?_ ?_ hy hst1
                · exact hlen
                · exact hpre
                · exact hxcur
                · intro r hrp; have := hfr r hrp; simp [Function.update_of_ne hrp, this.1, this.2]
            | localStep fn =>
                rcases hfn : fn (x.cfg.localVar p) with ⟨loc', pc'⟩
                rw [hact, applyStepAction, hfn] at hev'; dsimp only at hev'; subst hev'
                refine ih _ y ⟨pc', by simp [Function.update_self]⟩ ?_ ?_ ?_ ?_ hy hst1
                · exact hlen
                · exact hpre
                · exact hxcur
                · intro r hrp; have := hfr r hrp; simp [Function.update_of_ne hrp, this.1, this.2]
            | ret res =>
                rw [hact, applyStepAction] at hev'; subst hev'
                exfalso
                cases s' with
                | zero =>
                    simp only [List.replicate_zero, runSched, Option.some.injEq] at hy
                    subst hy; simp [execEvent, Function.update_self] at hst1
                | succ s'' =>
                    simp [List.replicate_succ, runSched, execEvent, Function.update_self] at hy
  rcases hinv with ⟨st₁, hi, hrest⟩
  have hsp : st.cfg.status p = .idle := by
    cases hp : st.cfg.status p <;> simp [execEvent, hp] at hi ⊢
  simp only [execEvent, hsp, Option.some.injEq] at hi; subst hi
  rcases haux m _ st_m ⟨A.opInitPC, by simp [Function.update_self]⟩ (by simp)
    (fun i e he => by
      have hi := (List.getElem?_eq_some_iff.1 he).1
      rw [List.getElem?_append_left hi]; exact he)
    (by simp)
    (fun r hrp => by simp [Function.update_of_ne hrp]) hrest hstep with
    ⟨hpc, hfr, hlen, hpre, hcur⟩
  refine ⟨hpc, hfr, ?_, hlen, hpre, hcur⟩
  intro r hrp
  rcases hpc with ⟨pc, hpc⟩
  have hfr_r := hfr r hrp
  simp only [execEvent, hpc, Option.some.injEq] at hstep; subst hstep
  cases A.opStep p op arg pc (st_m.cfg.localVar p) <;>
    simp [applyStepAction, Function.update_of_ne hrp, hfr_r.1, hfr_r.2]

/-- Leaf invariant carried through the inductive subtree construction of `Theorem 1`. -/
private structure CASLeafData {N : ℕ} {Val : Type} [DecidableEq Val] (v : Fin N → Val)
    {vInit : Val} (A : RecImpl N (casAbsObj Val vInit)) (t : ℕ) (anc D : ExecState A) : Prop where
  cf : CrashFreeReachable A D
  frame_lt : ∀ r : Fin N, r.val < t → D.cfg.priv r = anc.cfg.priv r ∧ D.cfg.status r = anc.cfg.status r
  hist_ext : anc.hist.length ≤ D.hist.length ∧
    (∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      anc.hist[i]? = some e →
      ∃ e' : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp,
        D.hist[i]? = some e' ∧ e'.op = e.op ∧ e'.invTime = e.invTime) ∧
    (∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      anc.hist[i]? = some e → e.endTime.isSome → D.hist[i]? = some e) ∧
    (∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      D.hist[i]? = some e → anc.hist.length ≤ i → ∃ k, t ≤ k ∧ IsLevelCASOp v k e.op)
  all_lt : ∀ e ∈ D.hist, ∃ j < N - 1, IsLevelCASOp v j e.op
  completed_lt : ∀ j < N - 1, ∃ (qid et : ℕ) (ok : Bool)
      (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
    D.hist[qid]? = some e ∧
    IsLevelCASOp v j e.op ∧ e.outcome = some (.ok (.casRes ok)) ∧ e.endTime = some et ∧
    (∀ e' ∈ D.hist, ∀ k, j < k → IsLevelCASOp v k e'.op → et ≤ e'.invTime)

/-- Helper lifting `C_mid` (`st -> mid -> C_mid`) to `CASLevelNode v A (t + 1) C_mid`. -/
private theorem cas_build_child_node {N : ℕ} {Val : Type} [DecidableEq Val] {v : Fin N → Val}
    (hv : Function.Injective v) {vInit : Val} {A : RecImpl N (casAbsObj Val vInit)}
    {t : ℕ} (ht1 : t + 1 < N) {st mid C_mid : ExecState A} (ok_mid : Bool)
    (arg₀ : A.Arg) {k_mid : ℕ}
    (hnode : CASLevelNode v A t st) (hcf_mid : CrashFreeReachable A mid)
    (hmid_len : mid.hist.length = st.hist.length + 1)
    (hmid_time : st.time ≤ mid.time)
    (hmid_pre : ∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      st.hist[i]? = some e → mid.hist[i]? = some e)
    (hmid_cur : mid.hist[st.hist.length]? =
      some ⟨st.hist.length, t, .cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩),
        st.time, none, none⟩)
    (hmid_frame : ∀ r : Fin N, r ≠ ⟨t, Nat.lt_of_succ_lt ht1⟩ →
      mid.cfg.priv r = st.cfg.priv r ∧ mid.cfg.status r = st.cfg.status r)
    (hrun_q : runSched A mid
      (.inv ⟨t + 1, ht1⟩ (.cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩))
        arg₀ :: List.replicate k_mid (.step ⟨t + 1, ht1⟩)) = some C_mid)
    (hC_idle : C_mid.cfg.status ⟨t + 1, ht1⟩ = .idle)
    (hC_out : (C_mid.hist[mid.hist.length]?).bind OpHistEntry.outcome =
      some (.ok (.casRes ok_mid))) :
    CASLevelNode v A (t + 1) C_mid ∧
    C_mid.hist.length = st.hist.length + 2 ∧
    C_mid.cfg.priv ⟨t, Nat.lt_of_succ_lt ht1⟩ = mid.cfg.priv ⟨t, Nat.lt_of_succ_lt ht1⟩ ∧
    C_mid.cfg.status ⟨t, Nat.lt_of_succ_lt ht1⟩ = mid.cfg.status ⟨t, Nat.lt_of_succ_lt ht1⟩ ∧
    (∀ r : Fin N, r.val < t → C_mid.cfg.priv r = st.cfg.priv r ∧ C_mid.cfg.status r = st.cfg.status r) ∧
    (∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      st.hist[i]? = some e → C_mid.hist[i]? = some e) ∧
    C_mid.hist[st.hist.length]? =
      some ⟨st.hist.length, t, .cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩),
        st.time, none, none⟩ ∧
    ∃ et, C_mid.hist[st.hist.length + 1]? =
      some ⟨st.hist.length + 1, t + 1, .cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩),
        mid.time, some (.ok (.casRes ok_mid)), some et⟩ ∧ et ≤ C_mid.time := by
  let p : Fin N := ⟨t, Nat.lt_of_succ_lt ht1⟩
  let q : Fin N := ⟨t + 1, ht1⟩
  have hqp : q ≠ p := by simp [Fin.ext_iff, p, q]
  have hcf_C : CrashFreeReachable A C_mid := hcf_mid.extend (by simp) hrun_q
  rcases solo_inv_outcome_ok hcf_mid.toReachable hrun_q hC_idle with
    ⟨hC_len_m, hC_pre_m, resp_mid, et_mid, hq_entry, hq_et_le⟩
  have hC_len : C_mid.hist.length = st.hist.length + 2 := by omega
  have hresp_eq : resp_mid = .casRes ok_mid := by
    rw [hq_entry, Option.bind_some] at hC_out; cases hC_out; rfl
  subst hresp_eq
  have hC_frame := solo_inv_frame hrun_q
  have hC_idle_ge : ∀ r : Fin N, t + 1 ≤ r.val → C_mid.cfg.status r = .idle := by
    intro r hr
    by_cases hrq : r = q
    · subst hrq; exact hC_idle
    · have hrp : r ≠ p := by simp [Fin.ext_iff, p]; omega
      rw [(hC_frame r hrq).2, (hmid_frame r hrp).2]
      exact hnode.idle_ge r (Nat.le_of_succ_le hr)
  have hC_pre_st : ∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      st.hist[i]? = some e → C_mid.hist[i]? = some e := fun i e he =>
    hC_pre_m i e (hmid_pre i e he)
  have hC_p_entry := hC_pre_m st.hist.length _ hmid_cur
  have hC_q_entry : C_mid.hist[st.hist.length + 1]? =
      some ⟨st.hist.length + 1, t + 1, .cas (v p) (v q), mid.time,
        some (.ok (.casRes ok_mid)), some et_mid⟩ := by
    simpa [hmid_len] using hq_entry
  have hC_all_lt : ∀ e ∈ C_mid.hist, ∃ j < t + 1, IsLevelCASOp v j e.op := by
    intro e he
    rcases List.mem_iff_getElem.1 he with ⟨i, hi, rfl⟩
    have hi2 : i < st.hist.length + 2 := hC_len ▸ hi
    by_cases hi_st : i < st.hist.length
    · have heq := Option.some.inj
        ((List.getElem?_eq_getElem hi).symm.trans (hC_pre_st i st.hist[i] (List.getElem?_eq_getElem hi_st)))
      rw [heq]
      rcases hnode.all_lt st.hist[i] (List.getElem_mem hi_st) with ⟨j, hjt, hjop⟩
      exact ⟨j, Nat.lt_succ_of_lt hjt, hjop⟩
    · by_cases hi_p : i = st.hist.length
      · subst hi_p
        have heq := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hC_p_entry)
        rw [heq]
        exact ⟨t, Nat.lt_succ_self t, ht1, rfl⟩
      · have hi_q : i = st.hist.length + 1 := by omega
        subst hi_q
        have heq := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hC_q_entry)
        rw [heq]
        exact ⟨t, Nat.lt_succ_self t, ht1, rfl⟩
  have hC_comp_lt : ∀ j < t + 1, ∃ (qid et : ℕ) (ok : Bool)
        (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      C_mid.hist[qid]? = some e ∧
      IsLevelCASOp v j e.op ∧ e.outcome = some (.ok (.casRes ok)) ∧ e.endTime = some et ∧
      (∀ e' ∈ C_mid.hist, ∀ k, j < k → IsLevelCASOp v k e'.op → et ≤ e'.invTime) := by
    intro j hj
    by_cases hjt : j < t
    · rcases hnode.completed_lt j hjt with ⟨qid, et, ok, e, he, hop, hout, hend, hrt⟩
      have hqid_lt := (List.getElem?_eq_some_iff.1 he).1
      have he_eq := (List.getElem?_eq_some_iff.1 he).2
      have het_le : et ≤ st.time :=
        ((hnode.cf.toReachable.wellFormed.hist_valid qid hqid_lt).2.2 et (by rw [he_eq]; exact hend)).2.1
      refine ⟨qid, et, ok, e, hC_pre_st qid e he, hop, hout, hend, ?_⟩
      intro e' he' k hkj hkop
      rcases List.mem_iff_getElem.1 he' with ⟨i, hi, rfl⟩
      have hi2 : i < st.hist.length + 2 := hC_len ▸ hi
      by_cases hi_st : i < st.hist.length
      · have heq := Option.some.inj
          ((List.getElem?_eq_getElem hi).symm.trans (hC_pre_st i st.hist[i] (List.getElem?_eq_getElem hi_st)))
        have hrt_sub := hrt st.hist[i] (List.getElem_mem hi_st) k hkj (by rw [← heq]; exact hkop)
        simpa only [heq] using hrt_sub
      · by_cases hi_p : i = st.hist.length
        · subst hi_p
          have heq := congrArg OpHistEntry.invTime
            (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hC_p_entry))
          rw [heq]; exact het_le
        · have hi_q : i = st.hist.length + 1 := by omega
          subst hi_q
          have heq := congrArg OpHistEntry.invTime
            (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hC_q_entry))
          rw [heq]; exact le_trans het_le hmid_time
    · have hjeq : j = t := by omega
      subst hjeq
      refine ⟨st.hist.length + 1, et_mid, ok_mid, _, hC_q_entry, ⟨ht1, rfl⟩, rfl, rfl, ?_⟩
      intro e' he' k hkj hkop
      exfalso
      rcases hC_all_lt e' he' with ⟨k', hk't, hk'op⟩
      have := isLevelCASOp_inj hv hkop hk'op; omega
  have hfr_lt : ∀ r : Fin N, r.val < t → C_mid.cfg.priv r = st.cfg.priv r ∧
      C_mid.cfg.status r = st.cfg.status r := by
    intro r hr
    have hrp : r ≠ p := by simp [Fin.ext_iff, p]; omega
    have hrq : r ≠ q := by simp [Fin.ext_iff, q]; omega
    have h1 := hC_frame r hrq; have h2 := hmid_frame r hrp
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  exact ⟨⟨hcf_C, hC_idle_ge, hC_all_lt, hC_comp_lt⟩, hC_len,
    (hC_frame p hqp.symm).1, (hC_frame p hqp.symm).2, hfr_lt, hC_pre_st, hC_p_entry,
    et_mid, hC_q_entry, hq_et_le⟩

/-- Deterministic solo execution lemma for `q` from a fixed state `x`. -/
private theorem solo_inv_det {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {x : ExecState A} {q : Fin N} {op : O.Op} {arg : A.Arg} {k₁ k₂ : ℕ} {x₁ x₂ : ExecState A}
    (hx₁ : runSched A x (.inv q op arg :: List.replicate k₁ (.step q)) = some x₁)
    (hx₂ : runSched A x (.inv q op arg :: List.replicate k₂ (.step q)) = some x₂)
    (hi₁ : x₁.cfg.status q = .idle) (hi₂ : x₂.cfg.status q = .idle) : x₁ = x₂ := by
  simp only [runSched] at hx₁ hx₂
  cases hi : execEvent A x (.inv q op arg) with
  | none => rw [hi] at hx₁; cases hx₁
  | some mid =>
      rw [hi] at hx₁ hx₂
      have hdet_rep : ∀ a b (y y₁ y₂ : ExecState A),
          runSched A y (List.replicate a (.step q)) = some y₁ →
          runSched A y (List.replicate b (.step q)) = some y₂ →
          y₁.cfg.status q = .idle → y₂.cfg.status q = .idle → y₁ = y₂ := by
        intro a
        induction a with
        | zero =>
            intro b y y₁ y₂ hy₁ hy₂ hy1i hy2i
            simp only [List.replicate_zero, runSched, Option.some.injEq] at hy₁; subst hy₁
            cases b with
            | zero => simpa [runSched] using hy₂
            | succ b' => simp [List.replicate_succ, runSched, execEvent, hy1i] at hy₂
        | succ a' iha =>
            intro b y y₁ y₂ hy₁ hy₂ hy1i hy2i
            cases b with
            | zero =>
                simp only [List.replicate_zero, runSched, Option.some.injEq] at hy₂; subst hy₂
                simp [List.replicate_succ, runSched, execEvent, hy2i] at hy₁
            | succ b' =>
                simp only [List.replicate_succ, runSched] at hy₁ hy₂
                cases hs : execEvent A y (.step q) with
                | none => rw [hs] at hy₁; cases hy₁
                | some y' => rw [hs] at hy₁ hy₂; exact iha b' y' y₁ y₂ hy₁ hy₂ hy1i hy2i
      exact hdet_rep k₁ k₂ mid x₁ x₂ hx₁ hx₂ hi₁ hi₂

/-- Extract level-`t` chain properties for `D_done` after `.crash` + solo recovery of `p`. -/
private theorem cas_leaf_post_recover_facts {N : ℕ} {Val : Type} [DecidableEq Val] {v : Fin N → Val}
    (hv : Function.Injective v) {vInit : Val} {A : RecImpl N (casAbsObj Val vInit)}
    {t : ℕ} (ht1 : t + 1 < N) {st C_mid D D_cr D_done : ExecState A} (ok_mid : Bool)
    (arg₀ : A.Arg) (midTime : ℕ)
    (hnode : CASLevelNode v A t st) (hL : CASLeafData v A (t + 1) C_mid D)
    (hD_p : ∃ pc, D.cfg.status ⟨t, Nat.lt_of_succ_lt ht1⟩ =
      .running (.cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩)) arg₀ st.hist.length pc)
    (hC_len : C_mid.hist.length = st.hist.length + 2)
    (hC_pre : ∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      st.hist[i]? = some e → C_mid.hist[i]? = some e)
    (hC_q : ∃ et, C_mid.hist[st.hist.length + 1]? =
      some ⟨st.hist.length + 1, t + 1,
        .cas (v ⟨t, Nat.lt_of_succ_lt ht1⟩) (v ⟨t + 1, ht1⟩),
        midTime, some (.ok (.casRes ok_mid)), some et⟩)
    (hc_ev : execEvent A D .crash = some D_cr)
    (hrec_len : D_done.hist.length = D_cr.hist.length)
    (hrec_other : ∀ i, i ≠ st.hist.length → D_done.hist[i]? = D_cr.hist[i]?)
    (hrec_meta : ∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      D_cr.hist[i]? = some e →
      ∃ e' : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp,
        D_done.hist[i]? = some e' ∧ e'.op = e.op ∧ e'.invTime = e.invTime) :
    (∀ e ∈ D_done.hist, ∃ j, IsLevelCASOp v j e.op) ∧
    (∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      D_done.hist[i]? = some e → IsLevelCASOp v t e.op →
      i = st.hist.length ∨ i = st.hist.length + 1) ∧
    (∃ (qid : ℕ → ℕ) (et : ℕ → ℕ) (ok : ℕ → Bool),
      (∀ j ≤ t, ∃ e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp,
        D_done.hist[qid j]? = some e ∧ IsLevelCASOp v j e.op ∧
        e.outcome = some (.ok (.casRes (ok j))) ∧ e.endTime = some (et j)) ∧
      (∀ j ≤ t, ∀ e ∈ D_done.hist, ∀ k, j < k → IsLevelCASOp v k e.op → et j ≤ e.invTime) ∧
      qid t = st.hist.length + 1 ∧ ok t = ok_mid) := by
  have hcr_hist : D_cr.hist = D.hist := by
    simp only [execEvent, Option.some.injEq] at hc_ev; subst hc_ev; rfl
  have hall_done : ∀ e ∈ D_done.hist, ∃ j, IsLevelCASOp v j e.op := by
    intro e he
    rcases List.mem_iff_getElem.1 he with ⟨i, hi, rfl⟩
    have hi' : i < D_cr.hist.length := hrec_len ▸ hi
    rcases hrec_meta i D_cr.hist[i] (List.getElem?_eq_getElem hi') with ⟨e', he', hop, _⟩
    have he'_eq := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he')
    rw [he'_eq]
    have hiD : i < D.hist.length := hcr_hist ▸ hi'
    rcases hL.all_lt D.hist[i] (List.getElem_mem hiD) with ⟨j, _, hjop⟩
    exact ⟨j, by simp only [hop, hcr_hist]; exact hjop⟩
  have honly_t_D : ∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      D.hist[i]? = some e → IsLevelCASOp v t e.op →
      i = st.hist.length ∨ i = st.hist.length + 1 := by
    intro i e he hoptD
    have hi := (List.getElem?_eq_some_iff.1 he).1
    by_cases hiC : i < C_mid.hist.length
    · have heC : C_mid.hist[i]? = some C_mid.hist[i] := List.getElem?_eq_getElem hiC
      rcases hL.hist_ext.2.1 i C_mid.hist[i] heC with ⟨e', he', hopC, _⟩
      have he'_eq := Option.some.inj (he'.symm.trans he)
      by_cases hi_st : i < st.hist.length
      · exfalso
        have hest : st.hist[i]? = some st.hist[i] := List.getElem?_eq_getElem hi_st
        have heC' := hC_pre i st.hist[i] hest
        have h_eq := Option.some.inj (heC'.symm.trans heC)
        rcases hnode.all_lt st.hist[i] (List.getElem_mem hi_st) with ⟨j, hjt, hjop⟩
        have hopt_st : IsLevelCASOp v t st.hist[i].op := by
          rw [h_eq, ← hopC, he'_eq]; exact hoptD
        have := isLevelCASOp_inj hv hopt_st hjop; omega
      · omega
    · exfalso
      rcases hL.hist_ext.2.2.2 i e he (Nat.le_of_not_lt hiC) with ⟨k, hkt1, hkop⟩
      have := isLevelCASOp_inj hv hoptD hkop; omega
  have honly_t : ∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      D_done.hist[i]? = some e → IsLevelCASOp v t e.op →
      i = st.hist.length ∨ i = st.hist.length + 1 := by
    intro i e he hopt
    have hi' : i < D_cr.hist.length := hrec_len ▸ (List.getElem?_eq_some_iff.1 he).1
    have heD : D_cr.hist[i]? = some D_cr.hist[i] := List.getElem?_eq_getElem hi'
    rcases hrec_meta i D_cr.hist[i] heD with ⟨e', he', hop, _⟩
    have he'_eq := Option.some.inj (he'.symm.trans he)
    exact honly_t_D i D_cr.hist[i] (by rw [← hcr_hist]; exact heD) (by rw [← hop, he'_eq]; exact hopt)
  have hD_p_end : ∃ e_p, D.hist[st.hist.length]? = some e_p ∧ e_p.endTime = none := by
    have hsv := hL.cf.toReachable.wellFormed.status_valid ⟨t, Nat.lt_of_succ_lt ht1⟩
    rcases hD_p with ⟨pc, hD_p⟩
    rw [hD_p] at hsv
    rcases hsv with ⟨hi_p, _, _, hnone⟩
    exact ⟨D.hist[st.hist.length], List.getElem?_eq_getElem hi_p, hnone⟩
  have hcomp_ex : ∀ j ≤ t, ∃ (qid et : ℕ) (ok : Bool)
        (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
      qid ≠ st.hist.length ∧
      D.hist[qid]? = some e ∧ IsLevelCASOp v j e.op ∧
      e.outcome = some (.ok (.casRes ok)) ∧ e.endTime = some et ∧
      (∀ e' ∈ D.hist, ∀ k, j < k → IsLevelCASOp v k e'.op → et ≤ e'.invTime) ∧
      (j = t → qid = st.hist.length + 1 ∧ ok = ok_mid) := by
    intro j hj
    rcases hL.completed_lt j (by omega) with ⟨qid, et, ok, e, he, hop, hout, hend, hrt⟩
    have hne_p : qid ≠ st.hist.length := by
      intro heq; subst heq
      rcases hD_p_end with ⟨ep, hep, hnone⟩
      rw [he] at hep; cases hep; rw [hnone] at hend; cases hend
    refine ⟨qid, et, ok, e, hne_p, he, hop, hout, hend, hrt, fun hjt => ?_⟩
    subst hjt
    rcases honly_t_D qid e he hop with h0 | h1
    · exact False.elim (hne_p h0)
    · subst h1
      rcases hC_q with ⟨etC, heqC⟩
      have heD := hL.hist_ext.2.2.1 (st.hist.length + 1) _ heqC rfl
      rw [he] at heD; cases heD
      have hok_eq := CASObjResp.casRes.inj (RecOutcome.ok.inj (Option.some.inj hout))
      exact ⟨rfl, hok_eq.symm⟩
  choose qid_f et_f ok_f e_f hne_f he_f hop_f hout_f hend_f hrt_f ht_f using hcomp_ex
  refine ⟨hall_done, honly_t, fun j => if hj : j ≤ t then qid_f j hj else 0,
    fun j => if hj : j ≤ t then et_f j hj else 0,
    fun j => if hj : j ≤ t then ok_f j hj else false, ?_, ?_, ?_, ?_⟩
  · intro j hj; simp only [hj, ↓reduceDIte]
    refine ⟨e_f j hj, ?_, hop_f j hj, hout_f j hj, hend_f j hj⟩
    rw [hrec_other (qid_f j hj) (hne_f j hj), hcr_hist]; exact he_f j hj
  · intro j hj e he k hkj hkop
    simp only [hj, ↓reduceDIte]
    rcases List.mem_iff_getElem.1 he with ⟨i, hi, rfl⟩
    have hi_cr : i < D_cr.hist.length := hrec_len ▸ hi
    let ecr := D_cr.hist[i]
    have hecr : D_cr.hist[i]? = some ecr := List.getElem?_eq_getElem hi_cr
    rcases hrec_meta i ecr hecr with ⟨e', he', hop, hinv⟩
    have he'_eq := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he')
    have heD_mem : ecr ∈ D.hist := by
      have hiD : i < D.hist.length := hcr_hist ▸ hi_cr
      have h_eq : D.hist[i] = ecr := Option.some.inj
        ((List.getElem?_eq_getElem hiD).symm.trans (by rw [← hcr_hist]; exact hecr))
      have hmemD : D.hist[i] ∈ D.hist := List.getElem_mem hiD
      rwa [h_eq] at hmemD
    rw [he'_eq, hinv]
    exact hrt_f j hj ecr heD_mem k hkj (by rw [← hop, ← he'_eq]; exact hkop)
  · simp only [le_rfl, ↓reduceDIte]; exact (ht_f t le_rfl rfl).1
  · simp only [le_rfl, ↓reduceDIte]; exact (ht_f t le_rfl rfl).2

/-- Main inductive tree construction for `Theorem 1`. -/
private theorem cas_lb_subtree {N : ℕ} (hN : 1 ≤ N) {Val : Type} [DecidableEq Val]
    (vInit : Val) {v : Fin N → Val} (hv : Function.Injective v) (hv0 : v ⟨0, hN⟩ = vInit)
    {A : RecImpl N (casAbsObj Val vInit)} [Nonempty A.Arg] (hnoSh : NoSharedOnInvoke A)
    (hof : ObstructionFree A) (hdlin : DLinAndDetectable A) :
    ∀ (rem : ℕ) (t : ℕ), t + rem = N - 1 → ∀ (st : ExecState A),
      CASLevelNode v A t st →
      ∃ S : List (ExecState A),
        S.length = 2 ^ rem ∧
        (∀ D ∈ S, CASLeafData v A t st D) ∧
        S.Pairwise (fun D₁ D₂ => ¬ MemEquiv D₁.cfg D₂.cfg)
  | 0, t, ht, st, hnode => by
      have hteq : t = N - 1 := by omega
      subst hteq
      refine ⟨[st], rfl, ?_, List.pairwise_singleton _ _⟩
      intro D hD; simp only [List.mem_singleton] at hD; subst hD
      exact ⟨hnode.cf, fun _ _ => ⟨rfl, rfl⟩,
        ⟨le_rfl, fun _ e he => ⟨e, he, rfl, rfl⟩, fun _ _ he _ => he,
          fun _ _ he hge => by have := (List.getElem?_eq_some_iff.1 he).1; omega⟩,
        hnode.all_lt, hnode.completed_lt⟩
  | rem + 1, t, ht, st, hnode => by
      have ht1 : t + 1 < N := by omega
      let arg₀ : A.Arg := Classical.arbitrary A.Arg
      let p : Fin N := ⟨t, Nat.lt_of_succ_lt ht1⟩
      let q : Fin N := ⟨t + 1, ht1⟩
      have hqp : q ≠ p := by simp [Fin.ext_iff, p, q]
      let op_t : CASObjOp Val := .cas (v p) (v q)
      have hp_idle : st.cfg.status p = .idle := hnode.idle_ge p le_rfl
      have hq_idle : st.cfg.status q = .idle := hnode.idle_ge q (Nat.le_succ t)
      have hr_st : Reachable A st := hnode.cf.toReachable
      rcases (hof st hr_st p).1 hp_idle op_t arg₀ with ⟨k_p, _, st_p_end, hrun_p, hp_end_idle⟩
      have hcf_inv_p : ∃ st₁, execEvent A st (.inv p op_t arg₀) = some st₁ ∧
          runSched A st₁ (List.replicate k_p (.step p)) = some st_p_end := by
        simp only [runSched] at hrun_p
        cases hi : execEvent A st (.inv p op_t arg₀) with
        | none => rw [hi] at hrun_p; cases hrun_p
        | some st₁ => rw [hi] at hrun_p; exact ⟨st₁, rfl, hrun_p⟩
      rcases hcf_inv_p with ⟨st_p0, hinv_p, hrest_p⟩
      let QReturnsTrue : ExecState A → Prop := fun x =>
        Reachable A x ∧ x.cfg.status q = .idle ∧
        ∀ k_q x_q, runSched A x (.inv q op_t arg₀ :: List.replicate k_q (.step q)) = some x_q →
          x_q.cfg.status q = .idle →
          (x_q.hist[x.hist.length]?).bind OpHistEntry.outcome = some (.ok (.casRes true))
      have hr_p0 : Reachable A st_p0 := hr_st.extend (s := [.inv p op_t arg₀]) (by simp [runSched, hinv_p])
      have hst_p0_q : st_p0.cfg.status q = .idle := by
        simp only [execEvent, hp_idle, Option.some.injEq] at hinv_p; subst hinv_p
        simp [Function.update_of_ne hqp, hq_idle]
      have hQ_p0 : QReturnsTrue st_p0 := by
        refine ⟨hr_p0, hst_p0_q, fun k_q x_q hrun_q hq_q => ?_⟩
        have hind : IndistOn st.cfg st_p0.cfg (fun r => r ≠ p) := by
          simp only [execEvent, hp_idle, Option.some.injEq] at hinv_p; subst hinv_p
          refine ⟨(hnoSh p op_t arg₀ st.cfg.shared).symm, fun r hrp => ?_⟩
          simp [Function.update_of_ne hrp]
        rcases indistOn_runSched (Q := fun r => r ≠ p) (by
            intro ev hev; simp only [List.mem_cons, List.mem_replicate] at hev
            rcases hev with rfl | ⟨_, rfl⟩ <;> exact ⟨q, rfl, hqp⟩)
          hind.symm hrun_q with ⟨st_q0, hrun_q0, hind_q0, _⟩
        have hq_0_idle : st_q0.cfg.status q = .idle := by
          have := (hind_q0.2 q hqp).2.2
          cases h2 : st_q0.cfg.status q <;> simp [hq_q, h2, ProcStatus.visible] at this ⊢
        have heq_out := indistOn_solo_inv_outcome (Q := fun r => r ≠ p) hqp op_t arg₀ k_q
          hind hrun_q0 hrun_q hq_0_idle
        rw [← heq_out]
        exact cas_solo_before_p_true vInit hv hN hv0 hdlin arg₀ ht1 hnode.all_lt hnode.completed_lt
          hr_st hrun_q0 hq_0_idle
      have hr_pend : Reachable A st_p_end := hr_st.extend hrun_p
      have hq_pend_idle : st_p_end.cfg.status q = .idle := by
        rw [(solo_inv_frame hrun_p q hqp).2]; exact hq_idle
      have hnotQ_pend : ¬ QReturnsTrue st_p_end := by
        intro ⟨_, _, htrue⟩
        rcases (hof st_p_end hr_pend q).1 hq_pend_idle op_t arg₀ with ⟨k_q, _, st_pq, hrun_q, hq_pq⟩
        have ht := htrue k_q st_pq hrun_q hq_pq
        have hf := cas_solo_after_p_false vInit hv hN hv0 hdlin hqp arg₀ ht1 hnode.all_lt
          hnode.completed_lt hr_st hrun_p hp_end_idle hrun_q hq_pq
        rw [ht] at hf; cases hf
      rcases exists_step_transition k_p hrest_p hQ_p0 hnotQ_pend with
        ⟨m, _, st_m, st_m1, hrun_m, hstep_m, hQm, hnotQm1⟩
      rcases solo_prefix_running ⟨st_p0, hinv_p, hrun_m⟩ hstep_m with
        ⟨⟨pc_m, hpm_run⟩, hm_frame, hm1_frame, hm_hlen, hm_pre, hm_cur⟩
      have hqm_idle : st_m.cfg.status q = .idle := (hm_frame q hqp).2.trans hq_idle
      have hqm1_idle : st_m1.cfg.status q = .idle := (hm1_frame q hqp).2.trans hq_idle
      have hrm : Reachable A st_m := hQm.1
      have hrm1 : Reachable A st_m1 := hrm.extend (s := [.step p]) (by simp [runSched, hstep_m])
      rcases (hof st_m hrm q).1 hqm_idle op_t arg₀ with ⟨k_q1, _, C_ns, hrun_ns, hq_ns_idle⟩
      rcases (hof st_m1 hrm1 q).1 hqm1_idle op_t arg₀ with ⟨k_q2, _, C_s, hrun_s, hq_s_idle⟩
      have hns_out := hQm.2.2 k_q1 C_ns hrun_ns hq_ns_idle
      rcases solo_inv_outcome_ok hrm1 hrun_s hq_s_idle with
        ⟨hq2_len, hq2_pre, resp_s, _, hq2_entry, _⟩
      have hresp_s_false : resp_s = .casRes false := by
        have hr_s : Reachable A C_s := hrm1.extend hrun_s
        have hall_s : ∀ e ∈ C_s.hist, ∃ j, IsLevelCASOp v j e.op := by
          intro e he
          rcases List.mem_iff_getElem.1 he with ⟨i, hi, rfl⟩
          have hm1_sched : runSched A st (.inv p op_t arg₀ :: List.replicate m (.step p) ++ [.step p]) =
              some st_m1 := by
            rw [runSched_append, show runSched A st (.inv p op_t arg₀ :: List.replicate m (.step p)) =
              some st_m from by simp only [runSched, hinv_p]; exact hrun_m]
            simp [runSched, hstep_m]
          have hm1_mono := runSched_hist_mono hr_st hm1_sched
          have hs_mono := runSched_hist_mono hrm1 hrun_s
          by_cases hilt : i < st.hist.length
          · rcases hm1_mono.2.2.1 i st.hist[i] (List.getElem?_eq_getElem hilt) with ⟨e1, he1, hop1, _⟩
            rcases hs_mono.2.2.1 i e1 he1 with ⟨e2, he2, hop2, _⟩
            rw [List.getElem?_eq_getElem hi] at he2; cases he2
            rcases hnode.all_lt st.hist[i] (List.getElem_mem hilt) with ⟨j, _, hjop⟩
            exact ⟨j, by rw [hop2, hop1]; exact hjop⟩
          · by_cases him1 : i < st_m1.hist.length
            · let e1 := st_m1.hist[i]
              have he1 : st_m1.hist[i]? = some e1 := List.getElem?_eq_getElem him1
              rcases hs_mono.2.2.1 i e1 he1 with ⟨e2, he2, hop2, _⟩
              have he2_eq := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he2)
              rw [he2_eq]
              rcases hm1_mono.2.2.2.2 i e1 he1 (Nat.le_of_not_lt hilt) with ⟨_, _, _, hmem⟩
              rcases List.mem_cons.1 hmem with heq | hmem'
              · injection heq with _ hop_eq _
                exact ⟨t, ht1, by rw [hop2, hop_eq]⟩
              · rcases List.mem_append.1 hmem' with hrep | hsng
                · cases (List.mem_replicate.1 hrep).2
                · cases (List.mem_singleton.1 hsng)
            · rcases hs_mono.2.2.2.2 i C_s.hist[i] (List.getElem?_eq_getElem hi)
                (Nat.le_of_not_lt him1) with ⟨_, _, _, hmem⟩
              rcases List.mem_cons.1 hmem with heq | hmem'
              · injection heq with _ hop_eq _
                exact ⟨t, ht1, hop_eq⟩
              · cases (List.mem_replicate.1 hmem').2
        rcases hdlin C_s hr_s with ⟨Ls, hLs⟩
        have hq2_lt : st_m1.hist.length < C_s.hist.length := by omega
        have hmem_Ls : st_m1.hist.length ∈ Ls := by
          have hm := hLs.2.2.1 ⟨st_m1.hist.length, hq2_lt⟩
          have he := (List.getElem?_eq_some_iff.1 hq2_entry).2
          have hout_eq : C_s.hist[(⟨st_m1.hist.length, hq2_lt⟩ : Fin C_s.hist.length)].outcome =
              some (.ok resp_s) := by erw [he]
          erw [hout_eq] at hm
          dsimp only at hm
          exact mem_of_mem_seqEval hm
        rcases List.mem_iff_getElem.1 hmem_Ls with ⟨idx_s, hidx_s, hLs_eq⟩
        have hresp_cas := cas_validLin_resp_at vInit hv hN hv0 hLs hall_s hidx_s _ resp_s
          (by rw [hLs_eq]; exact hq2_entry) ⟨ht1, rfl⟩ rfl
        let getOp_s := casGetOp vInit C_s.hist
        cases hresp_bool : decide (casFoldIdx v getOp_s (Ls.take idx_s) = t)
        · rw [hresp_bool] at hresp_cas; exact hresp_cas
        · exfalso; apply hnotQm1
          refine ⟨hrm1, hqm1_idle, fun k_q' x_q' hx_q' hqi' => ?_⟩
          have heq := solo_inv_det hx_q' hrun_s hqi' hq_s_idle
          subst heq; rw [hresp_bool] at hresp_cas
          erw [hq2_entry, Option.bind_some, hresp_cas]
      have hdiff_ns_s : (C_ns.hist[st_m.hist.length]?).bind OpHistEntry.outcome ≠
          (C_s.hist[st_m1.hist.length]?).bind OpHistEntry.outcome := by
        rw [hns_out, hq2_entry, Option.bind_some, hresp_s_false]; intro h; cases h
      have hmod := modifying_step_is_shared hqp hpm_run hstep_m op_t arg₀ hrun_ns hrun_s
        hq_ns_idle hq_s_idle hdiff_ns_s
      have hpriv_eq_p : st_m1.cfg.priv p = st_m.cfg.priv p := hmod.2
      have hst_m1_run : ∃ pc1, st_m1.cfg.status p = .running op_t arg₀ st.hist.length pc1 := by
        have hs := hstep_m
        simp only [execEvent, hpm_run, Option.some.injEq] at hs
        cases hact : A.opStep p op_t arg₀ pc_m (st_m.cfg.localVar p) with
        | shared fn =>
            rcases hfn : fn st_m.cfg.shared (st_m.cfg.localVar p) with ⟨sh', loc', pc'⟩
            rw [hact, applyStepAction, hfn] at hs; dsimp only at hs; subst hs
            exact ⟨pc', by simp [Function.update_self]⟩
        | priv _ | localStep _ | ret _ => have hsh := hmod.1; simp [hact, StepAction.isShared] at hsh
      have hm1_step_fields : st_m1.hist = st_m.hist := by
        have hs := hstep_m
        simp only [execEvent, hpm_run, Option.some.injEq] at hs
        cases hact : A.opStep p op_t arg₀ pc_m (st_m.cfg.localVar p) with
        | shared fn =>
            rcases hfn : fn st_m.cfg.shared (st_m.cfg.localVar p) with ⟨sh', loc', pc'⟩
            rw [hact, applyStepAction, hfn] at hs; dsimp only at hs; subst hs; rfl
        | priv _ | localStep _ | ret _ => have hsh := hmod.1; simp [hact, StepAction.isShared] at hsh
      have hm_sched : runSched A st (.inv p op_t arg₀ :: List.replicate m (.step p)) = some st_m := by
        simp only [runSched, hinv_p]; exact hrun_m
      have hm_time_le : st.time ≤ st_m.time := (runSched_hist_mono hr_st hm_sched).1
      have hm1_time_le : st.time ≤ st_m1.time :=
        le_trans hm_time_le (Nat.le_of_lt (execEvent_hist_mono hrm.wellFormed hstep_m).1)
      have hcf_m : CrashFreeReachable A st_m := hnode.cf.extend (by simp) hm_sched
      have hcf_m1 : CrashFreeReachable A st_m1 :=
        hcf_m.extend (s := [.step p]) (by simp) (by simp [runSched, hstep_m])
      have hnode_ns := cas_build_child_node hv ht1 true arg₀ hnode hcf_m hm_hlen hm_time_le
        hm_pre hm_cur hm_frame hrun_ns hq_ns_idle hns_out
      have hnode_s := cas_build_child_node hv ht1 false arg₀ hnode hcf_m1
        (hm1_step_fields ▸ hm_hlen) hm1_time_le
        (fun i e he => by rw [hm1_step_fields]; exact hm_pre i e he)
        (by rw [hm1_step_fields]; exact hm_cur) hm1_frame hrun_s hq_s_idle
        (by rw [hq2_entry, Option.bind_some, hresp_s_false])
      rcases cas_lb_subtree hN vInit hv hv0 hnoSh hof hdlin rem (t + 1) (by omega) C_ns hnode_ns.1 with
        ⟨S₁, hS₁_len, hS₁_leaf, hS₁_pw⟩
      rcases cas_lb_subtree hN vInit hv hv0 hnoSh hof hdlin rem (t + 1) (by omega) C_s hnode_s.1 with
        ⟨S₂, hS₂_len, hS₂_leaf, hS₂_pw⟩
      have hdisj : ∀ D₁ ∈ S₁, ∀ D₂ ∈ S₂, ¬ MemEquiv D₁.cfg D₂.cfg := by
        intro D₁ hD₁ D₂ hD₂ hmeq
        have hL₁ := hS₁_leaf D₁ hD₁
        have hL₂ := hS₂_leaf D₂ hD₂
        have hpriv_D : D₁.cfg.priv p = D₂.cfg.priv p := by
          rw [(hL₁.frame_lt p (Nat.lt_succ_self t)).1,
            (hL₂.frame_lt p (Nat.lt_succ_self t)).1,
            hnode_ns.2.2.1, hnode_s.2.2.1, hpriv_eq_p]
        have hst_D₁_p : D₁.cfg.status p = st_m.cfg.status p := by
          rw [(hL₁.frame_lt p (Nat.lt_succ_self t)).2, hnode_ns.2.2.2.1]
        have hst_D₂_p : D₂.cfg.status p = st_m1.cfg.status p := by
          rw [(hL₂.frame_lt p (Nat.lt_succ_self t)).2, hnode_s.2.2.2.1]
        rcases hst_m1_run with ⟨pc_s, hps_run⟩
        cases hc₁ : execEvent A D₁ .crash with
        | none => simp [execEvent] at hc₁
        | some D₁_cr =>
            cases hc₂ : execEvent A D₂ .crash with
            | none => simp [execEvent] at hc₂
            | some D₂_cr =>
                have hr_D₁_cr : Reachable A D₁_cr :=
                  hL₁.cf.toReachable.extend (s := [.crash]) (by simp [runSched, hc₁])
                have hr_D₂_cr : Reachable A D₂_cr :=
                  hL₂.cf.toReachable.extend (s := [.crash]) (by simp [runSched, hc₂])
                have hcr_D₁_p : D₁_cr.cfg.status p = .crashed op_t arg₀ st.hist.length := by
                  simp only [execEvent, Option.some.injEq] at hc₁; subst hc₁
                  simp [hst_D₁_p, hpm_run]
                have hcr_D₂_p : D₂_cr.cfg.status p = .crashed op_t arg₀ st.hist.length := by
                  simp only [execEvent, Option.some.injEq] at hc₂; subst hc₂
                  simp [hst_D₂_p, hps_run]
                have hind_cr : IndistOn D₁_cr.cfg D₂_cr.cfg (fun r => r = p) := by
                  simp only [execEvent, Option.some.injEq] at hc₁ hc₂; subst hc₁ hc₂
                  refine ⟨hmeq, fun r hr => ?_⟩; subst hr
                  exact ⟨hpriv_D, rfl, by simp [hst_D₁_p, hst_D₂_p, hpm_run, hps_run, ProcStatus.visible]⟩
                rcases (hof D₁_cr hr_D₁_cr p).2.2 ⟨op_t, arg₀, st.hist.length, hcr_D₁_p⟩ with
                  ⟨k_rec, _, D₁_done, hrun_rec1, hp_done1⟩
                have honly_p : IsOnlyOn (Op := (casAbsObj Val vInit).Op) (Arg := A.Arg)
                    (fun r => r = p) (.recover p :: List.replicate k_rec (.step p)) := by
                  intro ev hev; simp only [List.mem_cons, List.mem_replicate] at hev
                  rcases hev with rfl | ⟨_, rfl⟩ <;> exact ⟨p, rfl, rfl⟩
                rcases indistOn_runSched honly_p hind_cr hrun_rec1 with
                  ⟨D₂_done, hrun_rec2, hind_done, _⟩
                have hp_done2 : D₂_done.cfg.status p = .idle := by
                  have := (hind_done.2 p rfl).2.2
                  cases h2 : D₂_done.cfg.status p <;> simp [hp_done1, h2, ProcStatus.visible] at this ⊢
                have hr_done1 : Reachable A D₁_done := hr_D₁_cr.extend hrun_rec1
                have hr_done2 : Reachable A D₂_done := hr_D₂_cr.extend hrun_rec2
                have heq_rec_out : (D₁_done.hist[st.hist.length]?).bind OpHistEntry.outcome =
                    (D₂_done.hist[st.hist.length]?).bind OpHistEntry.outcome := by
                  simp only [runSched] at hrun_rec1 hrun_rec2
                  cases hr1 : execEvent A D₁_cr (.recover p) with
                  | none => rw [hr1] at hrun_rec1; cases hrun_rec1
                  | some mid₁ =>
                      rw [hr1] at hrun_rec1
                      rcases indistOn_execEvent hind_cr (p := p) rfl rfl hr1 with
                        ⟨mid₂, hr2, hind_mid, _, _, _⟩
                      rw [hr2] at hrun_rec2
                      have hwf1 := hr_D₁_cr.wellFormed.status_valid p
                      have hwf2 := hr_D₂_cr.wellFormed.status_valid p
                      simp only [hcr_D₁_p] at hwf1; simp only [hcr_D₂_p] at hwf2
                      simp only [execEvent, hcr_D₁_p, Option.some.injEq] at hr1; subst hr1
                      simp only [execEvent, hcr_D₂_p, Option.some.injEq] at hr2; subst hr2
                      exact indistOn_solo_replicate_outcome (Q := fun r => r = p) rfl k_rec hind_mid
                        (by simp [Function.update_self, ProcStatus.opId?])
                        (by simp [Function.update_self, ProcStatus.opId?])
                        hwf1.1 hwf2.1 hrun_rec1 hrun_rec2 hp_done1
                rcases solo_recover_outcome_some hr_D₁_cr hcr_D₁_p hrun_rec1 hp_done1 with
                  ⟨hrec1_len, hrec1_other, hrec1_meta, e₀1, e'1, out_rec, et_r1, he₀1, hp_rec1_e,
                    hp_rec1_eq, _⟩
                rcases solo_recover_outcome_some hr_D₂_cr hcr_D₂_p hrun_rec2 hp_done2 with
                  ⟨hrec2_len, hrec2_other, hrec2_meta, e₀2, e'2, out_rec2, et_r2, he₀2, hp_rec2_e,
                    hp_rec2_eq, _⟩
                have hout_eq : out_rec2 = out_rec := by
                  rw [hp_rec1_e, hp_rec2_e, Option.bind_some, Option.bind_some,
                    hp_rec1_eq, hp_rec2_eq] at heq_rec_out
                  cases heq_rec_out; rfl
                rcases hout_eq.symm with rfl
                have hf1 := cas_leaf_post_recover_facts hv ht1 true arg₀ st_m.time hnode hL₁
                  (by rw [hst_D₁_p]; exact ⟨pc_m, hpm_run⟩) hnode_ns.2.1 hnode_ns.2.2.2.2.2.1
                  (hnode_ns.2.2.2.2.2.2.2.elim fun et h => ⟨et, h.1⟩) hc₁ hrec1_len hrec1_other
                  hrec1_meta
                have hf2 := cas_leaf_post_recover_facts hv ht1 false arg₀ st_m1.time hnode hL₂
                  (by rw [hst_D₂_p]; exact ⟨pc_s, hps_run⟩) hnode_s.2.1 hnode_s.2.2.2.2.2.1
                  (hnode_s.2.2.2.2.2.2.2.elim fun et h => ⟨et, h.1⟩) hc₂ hrec2_len hrec2_other
                  hrec2_meta
                rcases hf1 with ⟨hall1, honly1, qid1, et1, ok1, hq1_e, hq1_rt, hq1_t, hok1_t⟩
                rcases hf2 with ⟨hall2, honly2, qid2, et2, ok2, hq2_e, hq2_rt, hq2_t, hok2_t⟩
                have hnot_true : out_rec ≠ .ok (.casRes true) := by
                  intro htrue
                  rcases hdlin D₁_done hr_done1 with ⟨L₁, hL₁_lin⟩
                  have hchain1 := cas_level_chain_prop hN vInit hv hv0 hL₁_lin hall1 t qid1 et1 ok1
                    hq1_e hq1_rt
                  rcases hchain1 with ⟨idx1, hidx1_eq, _, hidx1_fold⟩
                  rcases hidx1_eq t le_rfl with ⟨hidx1_t, heq1_t⟩
                  have hp_lt1 : st.hist.length < D₁_done.hist.length :=
                    (List.getElem?_eq_some_iff.1 hp_rec1_e).1
                  have hmem_p : st.hist.length ∈ L₁ := by
                    have hm := hL₁_lin.2.2.1 ⟨st.hist.length, hp_lt1⟩
                    have hhe := (List.getElem?_eq_some_iff.1 hp_rec1_e).2
                    have hget_fin : D₁_done.hist[(⟨st.hist.length, hp_lt1⟩ : Fin D₁_done.hist.length)].outcome =
                        some (.ok (.casRes true)) := by erw [hhe, hp_rec1_eq, htrue]
                    erw [hget_fin] at hm
                    dsimp only at hm; exact mem_of_mem_seqEval hm
                  rcases List.mem_iff_getElem.1 hmem_p with ⟨ap, hap_lt, hL1_p⟩
                  have hcr1 : D₁_cr.hist = D₁.hist := by
                    simp only [execEvent, Option.some.injEq] at hc₁; subst hc₁; rfl
                  have hop_p1 : IsLevelCASOp v t e'1.op := by
                    rcases hrec1_meta st.hist.length e₀1 he₀1 with ⟨e'1', he'1', hop_r, _⟩
                    rw [hp_rec1_e] at he'1'; cases he'1'
                    rcases hL₁.hist_ext.2.1 st.hist.length _ hnode_ns.2.2.2.2.2.2.1 with
                      ⟨eD1, heD1, hopD1, _⟩
                    rw [hcr1, heD1] at he₀1; cases he₀1
                    rw [hop_r, hopD1]; exact ⟨ht1, rfl⟩
                  have hresp_p1 := cas_validLin_resp_at vInit hv hN hv0 hL₁_lin hall1 hap_lt e'1
                    (.casRes true) (by rw [hL1_p]; exact hp_rec1_e) hop_p1 (by rw [hp_rec1_eq, htrue])
                  let getOp1 := casGetOp vInit D₁_done.hist
                  have hfold_ap : casFoldIdx v getOp1 (L₁.take ap) = t := by
                    have hd : decide (casFoldIdx v getOp1 (L₁.take ap) = t) = true :=
                      (CASObjResp.casRes.inj hresp_p1).symm
                    exact of_decide_eq_true hd
                  have hLt1 : L₁[idx1 t] = st.hist.length + 1 := by
                    rw [(List.getElem?_eq_some_iff.1 heq1_t).2, hq1_t]
                  have hne_ap : ap ≠ idx1 t := by
                    intro heq; subst heq; rw [hLt1] at hL1_p; omega
                  rcases Nat.lt_or_gt_of_ne hne_ap with hlt | hgt
                  · have hstep_ap : casFoldIdx v getOp1 (L₁.take (ap + 1)) = t + 1 := by
                      rw [casFoldIdx_step_take v getOp1 L₁ hap_lt, hfold_ap]
                      rcases hop_p1 with ⟨hj, hop_eq⟩
                      have : getOp1 L₁[ap] = e'1.op := by
                        dsimp only [getOp1, casGetOp]; erw [hL1_p, hp_rec1_e]
                      rw [this, hop_eq]; simp [casIdxStep, hj]
                    rcases hq1_e t le_rfl with ⟨e1_t, he1_t, hop1_t, hout1_t, _⟩
                    have hidx1_resp := cas_validLin_resp_at vInit hv hN hv0 hL₁_lin hall1 hidx1_t
                      e1_t (.casRes true) (by rw [hLt1, ← hq1_t]; exact he1_t) hop1_t
                      (by rw [hout1_t, hok1_t])
                    have hfold_idx : casFoldIdx v getOp1 (L₁.take (idx1 t)) = t := by
                      have hd : decide (casFoldIdx v getOp1 (L₁.take (idx1 t)) = t) = true :=
                        (CASObjResp.casRes.inj hidx1_resp).symm
                      exact of_decide_eq_true hd
                    have hmono := casFoldIdx_mono_take v getOp1 L₁ hlt
                    rw [hstep_ap, hfold_idx] at hmono; omega
                  · have hmono := casFoldIdx_mono_take v getOp1 L₁ hgt
                    rw [hidx1_fold t le_rfl, hfold_ap] at hmono; omega
                rcases hdlin D₂_done hr_done2 with ⟨L₂, hL₂_lin⟩
                have hchain2 := cas_level_chain_prop hN vInit hv hv0 hL₂_lin hall2 t qid2 et2 ok2
                  hq2_e hq2_rt
                rcases hchain2 with ⟨idx2, hidx2_eq, hidx2_mono, hidx2_fold⟩
                rcases hidx2_eq t le_rfl with ⟨hidx2_t, heq2_t⟩
                have hLt2 : L₂[idx2 t] = st.hist.length + 1 := by
                  rw [(List.getElem?_eq_some_iff.1 heq2_t).2, hq2_t]
                let getOp2 := casGetOp vInit D₂_done.hist
                rcases hq2_e t le_rfl with ⟨e2_t, he2_t, hop2_t, hout2_t, _⟩
                have hresp_idx2 := cas_validLin_resp_at vInit hv hN hv0 hL₂_lin hall2 hidx2_t
                  e2_t (.casRes false) (by rw [hLt2, ← hq2_t]; exact he2_t) hop2_t
                  (by rw [hout2_t, hok2_t])
                have hne_t : casFoldIdx v getOp2 (L₂.take (idx2 t)) ≠ t := by
                  intro heq
                  have hresp_idx2' : CASObjResp.casRes false =
                      CASObjResp.casRes (decide (casFoldIdx v getOp2 (L₂.take (idx2 t)) = t)) :=
                    hresp_idx2
                  rw [heq, decide_eq_true rfl] at hresp_idx2'; cases hresp_idx2'
                have hge_t : t ≤ casFoldIdx v getOp2 (L₂.take (idx2 t)) := by
                  cases t with
                  | zero => exact Nat.zero_le _
                  | succ t' =>
                      have hlt' : idx2 t' < idx2 (t' + 1) := hidx2_mono t' (t' + 1) (Nat.lt_succ_self _) le_rfl
                      have hle := casFoldIdx_mono_take v getOp2 L₂ hlt'
                      rw [hidx2_fold t' (Nat.le_succ t')] at hle; exact hle
                have hgt_t : t + 1 ≤ casFoldIdx v getOp2 (L₂.take (idx2 t)) := by omega
                rcases exists_casFoldIdx_crossing v getOp2 L₂ t (idx2 t) (Nat.le_of_lt hidx2_t) hgt_t with
                  ⟨a₂, ha₂_lt, ha₂_le_t, ha₂_ge⟩
                have ha₂_len : a₂ < L₂.length := Nat.lt_trans ha₂_lt hidx2_t
                rw [casFoldIdx_step_take v getOp2 L₂ ha₂_len] at ha₂_ge
                rcases casIdxStep_gt_eq_level v ha₂_le_t ha₂_ge with ⟨ha₂_eq_t, ha₂_lvl⟩
                have ha₂_id_lt : L₂[a₂] < D₂_done.hist.length := hL₂_lin.2.1 L₂[a₂] (List.getElem_mem ha₂_len)
                have ha₂_lvl' : IsLevelCASOp v t D₂_done.hist[L₂[a₂]].op := by
                  have h1 : getOp2 L₂[a₂] = D₂_done.hist[L₂[a₂]].op := by
                    dsimp only [getOp2, casGetOp]; erw [List.getElem?_eq_getElem ha₂_id_lt]
                  erw [← h1]; exact ha₂_lvl
                have ha₂_mem_t := honly2 L₂[a₂] _ (List.getElem?_eq_getElem ha₂_id_lt) ha₂_lvl'
                have ha₂_ne_q : L₂[a₂] ≠ st.hist.length + 1 := by
                  intro heq
                  have hL2_eq : L₂[a₂] = L₂[idx2 t] := by rw [heq, hLt2]
                  have hfin := (List.nodup_iff_injective_getElem.1 hL₂_lin.1)
                    (a₁ := ⟨a₂, ha₂_len⟩) (a₂ := ⟨idx2 t, hidx2_t⟩) hL2_eq
                  have h_idx_eq : a₂ = idx2 t := congrArg Fin.val hfin
                  omega
                have ha₂_eq_p : L₂[a₂] = st.hist.length := by omega
                have hp_lt2 : st.hist.length < D₂_done.hist.length :=
                  (List.getElem?_eq_some_iff.1 hp_rec2_e).1
                have hp_in_L2 : st.hist.length ∈ L₂ := by
                  rw [← ha₂_eq_p]; exact List.getElem_mem ha₂_len
                have hpe2 : D₂_done.hist[L₂[a₂]]? = some e'2 := by rw [ha₂_eq_p]; exact hp_rec2_e
                have hpe2_eq : D₂_done.hist[L₂[a₂]] = e'2 := (List.getElem?_eq_some_iff.1 hpe2).2
                cases out_rec with
                | fail =>
                    have hmem2 := hL₂_lin.2.2.1 ⟨st.hist.length, hp_lt2⟩
                    have hhe := (List.getElem?_eq_some_iff.1 hp_rec2_e).2
                    have hget_fin : D₂_done.hist[(⟨st.hist.length, hp_lt2⟩ : Fin D₂_done.hist.length)].outcome =
                        some .fail := by erw [hhe, hp_rec2_eq]
                    erw [hget_fin] at hmem2
                    dsimp only at hmem2
                    exact hmem2 hp_in_L2
                | ok resp2 =>
                    have hcas := cas_validLin_resp_at vInit hv hN hv0 hL₂_lin hall2 ha₂_len e'2
                      resp2 hpe2 (hpe2_eq ▸ ha₂_lvl') (by rw [hp_rec2_eq])
                    have hcas' : resp2 = CASObjResp.casRes (decide (casFoldIdx v getOp2 (L₂.take a₂) = t)) :=
                      hcas
                    rw [ha₂_eq_t, decide_eq_true rfl] at hcas'
                    exact hnot_true (by rw [hcas'])
      have hlift_leaf : ∀ (C_mid : ExecState A) (D : ExecState A),
          CASLeafData v A (t + 1) C_mid D →
          C_mid.hist.length = st.hist.length + 2 →
          (∀ r : Fin N, r.val < t → C_mid.cfg.priv r = st.cfg.priv r ∧ C_mid.cfg.status r = st.cfg.status r) →
          (∀ (i : ℕ) (e : OpHistEntry (casAbsObj Val vInit).Op (casAbsObj Val vInit).Resp),
            st.hist[i]? = some e → C_mid.hist[i]? = some e) →
          (∃ e, C_mid.hist[st.hist.length]? = some e ∧ e.op = op_t) →
          (∃ e, C_mid.hist[st.hist.length + 1]? = some e ∧ e.op = op_t) →
          CASLeafData v A t st D := by
        intro C_mid D hL hC_len hC_fr hC_pre hC_p hC_q
        refine ⟨hL.cf, ?_, ?_, hL.all_lt, hL.completed_lt⟩
        · intro r hr
          have h1 := hL.frame_lt r (Nat.lt_succ_of_lt hr)
          have h2 := hC_fr r hr
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        · refine ⟨by have := hL.hist_ext.1; omega, ?_, ?_, ?_⟩
          · intro i e he
            rcases hL.hist_ext.2.1 i e (hC_pre i e he) with ⟨e', he', hop, hinv⟩
            exact ⟨e', he', hop, hinv⟩
          · intro i e he hsome
            exact hL.hist_ext.2.2.1 i e (hC_pre i e he) hsome
          · intro i e he hi_ge
            have hiD := (List.getElem?_eq_some_iff.1 he).1
            by_cases hiC : i < C_mid.hist.length
            · have hi_eq : i = st.hist.length ∨ i = st.hist.length + 1 := by omega
              rcases hi_eq with rfl | rfl
              · rcases hC_p with ⟨eC, heC, hopC⟩
                rcases hL.hist_ext.2.1 st.hist.length eC heC with ⟨e', he', hop', _⟩
                rw [he] at he'; cases he'; exact ⟨t, le_rfl, ht1, by rw [hop', hopC]⟩
              · rcases hC_q with ⟨eC, heC, hopC⟩
                rcases hL.hist_ext.2.1 (st.hist.length + 1) eC heC with ⟨e', he', hop', _⟩
                rw [he] at he'; cases he'; exact ⟨t, le_rfl, ht1, by rw [hop', hopC]⟩
            · rcases hL.hist_ext.2.2.2 i e he (Nat.le_of_not_lt hiC) with ⟨k, hk, hop⟩
              exact ⟨k, Nat.le_of_succ_le hk, hop⟩
      refine ⟨S₁ ++ S₂, ?_, ?_, ?_⟩
      · simp only [List.length_append, hS₁_len, hS₂_len, Nat.pow_succ]; omega
      · intro D hD
        rcases List.mem_append.1 hD with hD1 | hD2
        · exact hlift_leaf C_ns D (hS₁_leaf D hD1) hnode_ns.2.1 hnode_ns.2.2.2.2.1
            hnode_ns.2.2.2.2.2.1 ⟨_, hnode_ns.2.2.2.2.2.2.1, rfl⟩
            (hnode_ns.2.2.2.2.2.2.2.elim fun _ h => ⟨_, h.1, rfl⟩)
        · exact hlift_leaf C_s D (hS₂_leaf D hD2) hnode_s.2.1 hnode_s.2.2.2.2.1
            hnode_s.2.2.2.2.2.1 ⟨_, hnode_s.2.2.2.2.2.2.1, rfl⟩
            (hnode_s.2.2.2.2.2.2.2.elim fun _ h => ⟨_, h.1, rfl⟩)
      · exact List.pairwise_append.2 ⟨hS₁_pw, hS₂_pw, hdisj⟩

/-- **Theorem 1 (Ben-Baruch, Hendler, Rusanovsky 2020 — Detectable CAS Space Lower Bound):**
Every `N`-process (`1 ≤ N`) obstruction-free, durably linearizable, and detectable implementation
`A` of `casAbsObj Val vInit` over a domain `|Val| ≥ N` with nonempty `Arg` and private-only
invocations (`NoSharedOnInvoke A`) has at least `2 ^ (N - 1)` pairwise non-memory-equivalent
crash-free reachable configurations, forcing `2 ^ (N - 1) ≤ Fintype.card A.Shared` and
`N - 1 ≤ ceilLog2 (Fintype.card A.Shared)` whenever `A.Shared` is finite (`[BBHR20-P2-3]`). -/
theorem cas_detectable_space_lb {N : ℕ} (hN : 1 ≤ N) {Val : Type} [Fintype Val] [DecidableEq Val]
    (hVal : N ≤ Fintype.card Val) (vInit : Val)
    (A : RecImpl N (casAbsObj Val vInit)) [Nonempty A.Arg] (hnoSh : NoSharedOnInvoke A)
    (hof : ObstructionFree A) (hdlin : DLinAndDetectable A) :
    (∃ S : List (ExecState A),
      S.length = 2 ^ (N - 1) ∧
      (∀ st ∈ S, CrashFreeReachable A st) ∧
      S.Pairwise (fun st₁ st₂ => ¬ MemEquiv st₁.cfg st₂.cfg)) ∧
    (∀ [Fintype A.Shared],
      2 ^ (N - 1) ≤ Fintype.card A.Shared ∧ N - 1 ≤ ceilLog2 (Fintype.card A.Shared)) := by
  obtain ⟨v, hv, hv0⟩ := exists_inj_with_init hN hVal vInit
  have hroot : CASLevelNode v A 0 (initExecState A) :=
    ⟨⟨[], by simp, rfl⟩, fun _ _ => rfl, fun _ he => by simp [initExecState] at he,
      fun _ hj => by omega⟩
  rcases cas_lb_subtree hN vInit hv hv0 hnoSh hof hdlin (N - 1) 0 (by omega)
      (initExecState A) hroot with ⟨S, hlen, hleaf, hpw⟩
  refine ⟨⟨S, hlen, fun st hst => (hleaf st hst).cf, hpw⟩, ?_⟩
  intro hfin
  classical
  have hpw_sh : (S.map (fun st => st.cfg.shared)).Pairwise (fun s₁ s₂ => s₁ ≠ s₂) :=
    List.pairwise_map.2 (hpw.imp (fun h => h))
  have hpw_to_nodup : ∀ xs : List A.Shared, xs.Pairwise (· ≠ ·) → xs.Nodup := by
    intro xs hpw_xs
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
        rw [List.pairwise_cons] at hpw_xs
        exact List.nodup_cons.2 ⟨fun hx => hpw_xs.1 x hx rfl, ih hpw_xs.2⟩
  have hnd : (S.map (fun st => st.cfg.shared)).Nodup := hpw_to_nodup _ hpw_sh
  have hpow : 2 ^ (N - 1) ≤ Fintype.card A.Shared := by
    have hsub : ∀ x ∈ S.map (fun st => st.cfg.shared),
        x ∈ (Finset.univ : Finset A.Shared).toList := fun x _ => Finset.mem_toList.2 (Finset.mem_univ x)
    have hle := nodup_length_le_of_subset hnd hsub
    simpa [hlen, Finset.length_toList, Finset.card_univ] using hle
  exact ⟨hpow, sub_one_le_ceilLog2_of_pow_le hN hpow⟩

/-- Trivial `1`-state detectable `CAS` implementation over a singleton domain `Val = Fin 1`,
witnessing sharpness of the `|Val| ≥ N` hypothesis in `Theorem 1` (`[BBHR20-P2-3]`). -/
def smallDomainCASImpl (N : ℕ) : RecImpl N (casAbsObj (Fin 1) 0) where
  Shared := Unit
  PrivNVM := Unit
  Local := Unit
  PC := Unit
  Arg := Unit
  initShared := ()
  initPrivNVM := ()
  initLocal := ()
  opInitPC := ()
  recInitPC := ()
  onInvokeShared := fun _ _ _ sh => sh
  onInvokePriv := fun _ _ _ pv => pv
  opStep := fun _ op _ _ _ => .ret fun _ => match op with
    | .read => .readVal 0
    | .cas _ _ => .casRes true
  recStep := fun _ _ _ _ _ => .ret fun _ => .fail

instance (N : ℕ) : Fintype (smallDomainCASImpl N).Shared := inferInstanceAs (Fintype Unit)

/-- Every reachable state of `smallDomainCASImpl N` assigns `.ok (.readVal 0)` to every completed
`.read`, `.ok (.casRes true)` to every completed `.cas`, and only `.fail` to any recovered op. -/
private theorem smallDomainCAS_hist_inv (N : ℕ) :
    ∀ {st : ExecState (smallDomainCASImpl N)}, Reachable (smallDomainCASImpl N) st →
      ∀ (i : ℕ) (e : OpHistEntry (CASObjOp (Fin 1)) (CASObjResp (Fin 1))),
        st.hist[i]? = some e →
        ∀ r, e.outcome = some (.ok r) →
          (e.op = .read ∧ r = .readVal 0) ∨ (∃ a b, e.op = .cas a b ∧ r = .casRes true) := by
  intro st ⟨s, hs⟩
  have hgen : ∀ (s' : List (SchedEvent N (CASObjOp (Fin 1)) Unit))
      (st₀ : ExecState (smallDomainCASImpl N)),
      WellFormedState _ st₀ →
      (∀ (i : ℕ) (e : OpHistEntry (CASObjOp (Fin 1)) (CASObjResp (Fin 1))),
        st₀.hist[i]? = some e → ∀ (r : CASObjResp (Fin 1)), e.outcome = some (.ok r) →
        (e.op = .read ∧ r = .readVal 0) ∨ (∃ a b, e.op = .cas a b ∧ r = .casRes true)) →
      runSched (smallDomainCASImpl N) st₀ s' = some st →
      ∀ (i : ℕ) (e : OpHistEntry (CASObjOp (Fin 1)) (CASObjResp (Fin 1))),
        st.hist[i]? = some e → ∀ (r : CASObjResp (Fin 1)), e.outcome = some (.ok r) →
        (e.op = .read ∧ r = .readVal 0) ∨ (∃ a b, e.op = .cas a b ∧ r = .casRes true) := by
    intro s'
    induction s' with
    | nil =>
        intro st₀ _ hinv hrun; simp [runSched] at hrun; subst hrun; exact hinv
    | cons ev rest ih =>
        intro st₀ hwf hinv hrun
        simp only [runSched] at hrun
        cases hev : execEvent (smallDomainCASImpl N) st₀ ev with
        | none => rw [hev] at hrun; cases hrun
        | some st₁ =>
            rw [hev] at hrun
            refine ih st₁ (execEvent_wellFormed hwf hev) ?_ hrun
            cases ev with
            | inv p op arg =>
                simp only [execEvent] at hev
                cases hsp : st₀.cfg.status p <;> simp [hsp] at hev; subst hev
                intro i e he r hr
                by_cases hi : i < st₀.hist.length
                · rw [List.getElem?_append_left hi] at he; exact hinv i e he r hr
                · have hieq : i = st₀.hist.length := by
                    have := (List.getElem?_eq_some_iff.1 he).1; simp at this; omega
                  subst hieq; simp only [List.getElem?_append_right le_rfl, Nat.sub_self,
                    List.getElem?_singleton] at he
                  cases he; cases hr
            | crash =>
                simp only [execEvent, Option.some.injEq] at hev; subst hev; exact hinv
            | recover p =>
                simp only [execEvent] at hev
                cases hsp : st₀.cfg.status p <;> simp [hsp] at hev; subst hev; exact hinv
            | step p =>
                simp only [execEvent] at hev
                cases hsp : st₀.cfg.status p with
                | idle | crashed _ _ _ => simp [hsp] at hev
                | running op arg opId pc =>
                    simp only [hsp, Option.some.injEq] at hev; subst hev
                    intro i e he r hr
                    dsimp only [smallDomainCASImpl, applyStepAction] at he
                    cases hop_st : st₀.hist[opId]? with
                    | none => rw [hop_st] at he; exact hinv i e he r hr
                    | some eo =>
                        rw [hop_st] at he
                        by_cases hi : i = opId
                        · subst hi
                          have hlt := (List.getElem?_eq_some_iff.1 hop_st).1
                          rw [List.getElem?_set_self hlt] at he; cases he
                          have hop_eq := (hwf.status_valid p)
                          simp only [hsp] at hop_eq
                          have heq_eo := (List.getElem?_eq_some_iff.1 hop_st).2
                          have hop_eo : eo.op = op := by rw [← heq_eo]; exact hop_eq.2.2.1
                          cases op with
                          | read => cases hr; exact Or.inl ⟨hop_eo, rfl⟩
                          | cas a b => cases hr; exact Or.inr ⟨a, b, hop_eo, rfl⟩
                        · rw [List.getElem?_set_ne (Ne.symm hi)] at he
                          exact hinv i e he r hr
                | recovering op arg opId pc =>
                    simp only [hsp, Option.some.injEq] at hev; subst hev
                    intro i e he r hr
                    dsimp only [smallDomainCASImpl, applyStepAction] at he
                    cases hop_st : st₀.hist[opId]? with
                    | none => rw [hop_st] at he; exact hinv i e he r hr
                    | some eo =>
                        rw [hop_st] at he
                        by_cases hi : i = opId
                        · subst hi
                          have hlt := (List.getElem?_eq_some_iff.1 hop_st).1
                          rw [List.getElem?_set_self hlt] at he; cases he; cases hr
                        · rw [List.getElem?_set_ne (Ne.symm hi)] at he
                          exact hinv i e he r hr
  exact hgen s (initExecState _) (wellFormed_init _)
    (fun _ _ he => by simp [initExecState] at he) hs

/-- In any reachable state, `invTime` is strictly increasing with operation `id` in `hist`. -/
private theorem reachable_invTime_mono {N : ℕ} {O : AbsObj} {A : RecImpl N O} :
    ∀ {st : ExecState A}, Reachable A st →
      ∀ {i j : ℕ} (hi : i < st.hist.length) (hj : j < st.hist.length),
        i < j → st.hist[i].invTime < st.hist[j].invTime := by
  intro st ⟨s, hs⟩
  have hgen : ∀ (s' : List (SchedEvent N O.Op A.Arg)) (st₀ : ExecState A),
      WellFormedState A st₀ →
      (∀ i j (hi : i < st₀.hist.length) (hj : j < st₀.hist.length),
        i < j → st₀.hist[i].invTime < st₀.hist[j].invTime) →
      runSched A st₀ s' = some st →
      ∀ i j (hi : i < st.hist.length) (hj : j < st.hist.length),
        i < j → st.hist[i].invTime < st.hist[j].invTime := by
    intro s'
    induction s' with
    | nil => intro st₀ _ hmono hrun; simp [runSched] at hrun; subst hrun; exact hmono
    | cons ev rest ih =>
        intro st₀ hwf hmono hrun
        simp only [runSched] at hrun
        cases hev : execEvent A st₀ ev with
        | none => rw [hev] at hrun; cases hrun
        | some st₁ =>
            rw [hev] at hrun
            have hm1 := execEvent_hist_mono hwf hev
            refine ih st₁ (execEvent_wellFormed hwf hev) ?_ hrun
            intro i j hi hj hij
            by_cases hj₀ : j < st₀.hist.length
            · have hi₀ : i < st₀.hist.length := Nat.lt_trans hij hj₀
              rcases hm1.2.2.1 i _ (List.getElem?_eq_getElem hi₀) with ⟨ei, hei, _, hinv_i⟩
              rcases hm1.2.2.1 j _ (List.getElem?_eq_getElem hj₀) with ⟨ej, hej, _, hinv_j⟩
              rw [List.getElem?_eq_getElem hi] at hei; cases hei
              rw [List.getElem?_eq_getElem hj] at hej; cases hej
              rw [hinv_i, hinv_j]; exact hmono i j hi₀ hj₀ hij
            · have hj_ge : st₀.hist.length ≤ j := Nat.le_of_not_lt hj₀
              have hi_lt : i < st₀.hist.length := by
                rcases hm1.2.2.2.2 j _ (List.getElem?_eq_getElem hj) hj_ge with ⟨_, p, arg, rfl⟩
                have hlen : st₁.hist.length = st₀.hist.length + 1 := by
                  cases hsp : st₀.cfg.status p <;> simp [execEvent, hsp] at hev
                  rw [← hev]; simp
                omega
              rcases hm1.2.2.1 i _ (List.getElem?_eq_getElem hi_lt) with ⟨ei, hei, _, hinv_i⟩
              rw [List.getElem?_eq_getElem hi] at hei; cases hei
              rcases hm1.2.2.2.2 j _ (List.getElem?_eq_getElem hj) hj_ge with ⟨hinv_j, _⟩
              have hinv_lt := (hwf.hist_valid i hi_lt).2.1
              omega
  exact hgen s (initExecState A) (wellFormed_init A)
    (fun _ _ hi => by simp [initExecState] at hi) hs

/-- **`[BBHR20-P2-3]` `|V| < N` Boundary Guard:**
At `N = 2` and `Val = Fin 1` (`Fintype.card Val = 1 < 2`), `smallDomainCASImpl 2` is wait-free
(hence obstruction-free), durably linearizable and detectable, and uses only `1` shared state
(`Fintype.card Shared = 1 < 2 ^ (2 - 1)` and `ceilLog2 (Fintype.card Shared) = 0 < 2 - 1`). -/
theorem cas_small_domain_guard :
    NoSharedOnInvoke (smallDomainCASImpl 2) ∧
    BoundedWaitFree (smallDomainCASImpl 2) 1 ∧
    ObstructionFree (smallDomainCASImpl 2) ∧
    DLinAndDetectable (smallDomainCASImpl 2) ∧
    Fintype.card (smallDomainCASImpl 2).Shared = 1 ∧
    Fintype.card (smallDomainCASImpl 2).Shared < 2 ^ (2 - 1) ∧
    ceilLog2 (Fintype.card (smallDomainCASImpl 2).Shared) < 2 - 1 := by
  let A := smallDomainCASImpl 2
  have hnoSh : NoSharedOnInvoke A := fun _ _ _ _ => rfl
  have hwf : BoundedWaitFree A 1 := by
    refine ⟨⟨fun st p => match st.cfg.status p with | .idle => 0 | _ => 1, ?_, ?_, ?_, ?_⟩⟩
    · intro st _ p; cases st.cfg.status p <;> simp
    · intro st _ p; cases st.cfg.status p <;> simp
    · intro st _ p st' hstep
      cases h : st.cfg.status p <;> simp [execEvent, h] at hstep
      · subst hstep; simp [A, smallDomainCASImpl, applyStepAction, Function.update_self]
      · subst hstep; simp [A, smallDomainCASImpl, applyStepAction, Function.update_self]
    · intro st _ p ev st' hnc hnp hev
      cases ev with
      | crash => exact False.elim (hnc rfl)
      | inv q op arg =>
          have hqp : q ≠ p := fun h => hnp (by simp [SchedEvent.proc?, h])
          cases hsq : st.cfg.status q <;> simp [execEvent, hsq] at hev; subst hev
          simp [Function.update_of_ne hqp.symm]
      | recover q =>
          have hqp : q ≠ p := fun h => hnp (by simp [SchedEvent.proc?, h])
          cases hsq : st.cfg.status q <;> simp [execEvent, hsq] at hev; subst hev
          simp [Function.update_of_ne hqp.symm]
      | step q =>
          have hqp : q ≠ p := fun h => hnp (by simp [SchedEvent.proc?, h])
          cases hsq : st.cfg.status q <;> simp [execEvent, hsq] at hev <;> subst hev <;>
            simp [A, smallDomainCASImpl, applyStepAction, Function.update_of_ne hqp.symm]
  have hdlin : DLinAndDetectable A := by
    intro st hr
    let L := (List.range st.hist.length).filter (fun i =>
      match st.hist[i]? with
      | some e => match e.outcome with | some (.ok _) => true | _ => false
      | none => false)
    have hL_nodup : L.Nodup := List.Nodup.filter _ List.nodup_range
    have hL_lt : ∀ id ∈ L, id < st.hist.length := fun id hid => by
      simp only [L, List.mem_filter, List.mem_range] at hid; exact hid.1
    refine ⟨L, hL_nodup, hL_lt, ?_, ?_⟩
    · intro i
      cases hout : st.hist[i].outcome with
      | none => trivial
      | some out => cases out with
        | fail =>
            intro hmem
            simp only [L, List.mem_filter, List.mem_range, List.getElem?_eq_getElem i.isLt] at hmem
            have h2 := hmem.2
            change (match st.hist[i].outcome with | some (.ok _) => true | _ => false) = true at h2
            rw [hout] at h2; cases h2
        | ok r =>
            have hmem_L : i.1 ∈ L := by
              simp only [L, List.mem_filter, List.mem_range, i.isLt, List.getElem?_eq_getElem i.isLt,
                true_and]
              change (match st.hist[i].outcome with | some (.ok _) => true | _ => false) = true
              rw [hout]
            let getOp : ℕ → (casAbsObj (Fin 1) 0).Op := fun j =>
              match st.hist[j]? with | some e => e.op | none => st.hist[i].op
            have hget_i : getOp i.1 = st.hist[i].op := by
              dsimp only [getOp]
              erw [List.getElem?_eq_getElem i.isLt]
              rfl
            have hseq_ok : ∀ {s : Fin 1} {ys : List ℕ} (hi : i.1 ∈ ys),
                (∀ j ∈ ys, j < st.hist.length) →
                (i.1, r) ∈ seqEval (O := casAbsObj (Fin 1) 0) getOp s ys := by
              intro s ys hi hys
              induction ys generalizing s with
              | nil => cases hi
              | cons y ys' ih =>
                  simp only [seqEval, List.mem_cons] at hi ⊢
                  rcases hi with rfl | hy
                  · left; congr 1
                    have hc := smallDomainCAS_hist_inv 2 hr i.1 st.hist[i]
                      (List.getElem?_eq_getElem i.isLt) r hout
                    have hs0 : s = 0 := Subsingleton.elim s 0
                    rw [hget_i, hs0]
                    rcases hc with ⟨hop, hr0⟩ | ⟨a, b, hop, hrt⟩
                    · erw [hop, hr0]; rfl
                    · erw [hop, hrt]; have ha0 : a = 0 := Subsingleton.elim a 0
                      subst ha0; simp [casAbsObj]
                  · right; exact ih hy (fun z hz => hys z (List.mem_cons_of_mem _ hz))
            have hres := hseq_ok (s := (casAbsObj (Fin 1) 0).init) hmem_L hL_lt
            dsimp only [getOp] at hres
            dsimp only
            convert hres
            · rename_i x
              cases hx : st.hist[x]? <;> dsimp only
    · intro a b ha hb hab h₁ h₂ ⟨et, het, hle⟩
      have hmono : L[a] < L[b] := by
        have hsorted : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
        exact List.pairwise_iff_getElem.1 hsorted a b ha hb hab
      have hwf_s := hr.wellFormed
      have het_lt := ((hwf_s.hist_valid L[b] h₂).2.2 et het).1
      have hinv_lt := reachable_invTime_mono hr h₁ h₂ hmono
      omega
  have hcard : Fintype.card (smallDomainCASImpl 2).Shared = 1 :=
    Fintype.card_eq_one_iff.2 ⟨(), fun u => by cases u; rfl⟩
  refine ⟨hnoSh, hwf, hwf.toObstructionFree, hdlin, hcard, by omega, by rw [hcard]; simp [ceilLog2]⟩

end Theorem1CASLB

end PNP.BenBaruchHR20SpaceLBTheorem