/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import PNP.Ovens23SwapModelCore
import PNP.Qadri16AsyncObjectModelCore
import PNP.Qadri16TraceExtractionCore
import PNP.Qadri16CompositionalCore
import PNP.Qadri16ConsensusReductionCore
import PNP.Qadri16QrTournamentTheorem
import PNP.Qadri16CappedFAITheorem
import PNP.Qadri16QrCoreTheorem

/-!
# Q_r Implementation and Exact Consensus Number Theorem (Qadri 2016, Section 3.1)

Completes Qadri's wait-free linearizable implementation of `Q_r` from `(r + 2)`-consensus
objects and registers for any finite process count `n`, establishes Observations 3–4, Lemmas 5–11,
and Corollaries 9 & 12 on `qrImplCore`, proves linearizability via `isLinearization_of_lp` and
bounded wait-freedom (`n + 2` steps), and bootstraps `qrImplZero` (`r = 0`) to
`cappedFAIImplFull` (`r ≥ 0`) to `qrImpl` (`Theorem 13`):
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70,
  Art. 27 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version in *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

1. **Algorithm 2 Structural Properties (`Section 3`):**
   - `qrImplCore_obs3_at_most_n_compete_gate_writes`, `qrImplCore_obs4_gate_nonnone_iff`,
     `qrImplCore_lem5_query_some_implies_gate_written_before`,
     `qrImplCore_lem6_c7_at_most_two_per_cons`, `qrImplCore_lem7_q6_passed_le_r`,
     `qrImplCore_lem8_q11_at_most_r_per_cons`, `qrImplCore_lem9_cons_accesses_le_r_add_2`,
     `qrImplCore_cor9_cons_never_exhausted`, `qrImplCore_lem10_prefix_agreement`,
     `qrImplCore_lem11_completed_compete_winner`, `qrImplCore_cor12_query_consistency`,
     `qrImplCore_linearizable`, `qrImplCore_boundedWaitFree`, `qrImplCore_boundedWaitFreeLinImpl`.
2. **Full Composed `Q_r` Implementation & Exact Consensus Number (`Section 4`):**
   - `qrImplZero`, `cappedFAIImplFull`, `qrImpl`, `IsQrOrReg`, `not_waitFreeConsensus_qr_succ`,
     and `qr_exact_consensus_number_and_waitfree_impl` (Theorem 13).
-/

set_option autoImplicit false

namespace PNP.Qadri16QrImplementationTheorem

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16TraceExtractionCore
open PNP.Qadri16CompositionalCore
open PNP.Qadri16ConsensusReductionCore
open PNP.Qadri16QrTournamentTheorem
open PNP.Qadri16CappedFAITheorem
open PNP.Qadri16QrCoreTheorem

/-! ## Section 3: Core `Q_r` Properties, Linearizability, and Bounded Wait-Freedom -/

section QrCoreProperties

/-- **Observation 3 (Qadri 2016):** At most `n` `compete` gate writes (`C5`) execute in any
valid schedule of `qrImplCore`, and each process writes `gate` at most once. -/
theorem qrImplCore_obs3_at_most_n_compete_gate_writes {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) :
    let st := execTrace (qrImplCore r M n) sched
    ((st.log.filterMap isQrC5Step).map (fun x => x.2.2)).Nodup ∧
    (st.log.filterMap isQrC5Step).length ≤ n := by
  have hinv := qrCoreInv_exec hrM sched hs
  have hnodup := hinv.c5_nodup_proc
  refine ⟨hnodup, ?_⟩
  have hlen := hnodup.length_le_card
  rw [Fintype.card_fin] at hlen
  simpa using hlen

/-- **Observation 4 (Qadri 2016):** The register `gate` is non-empty if and only if at least
one `compete` gate write (`C5`) has executed. -/
theorem qrImplCore_obs4_gate_nonnone_iff {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) :
    let st := execTrace (qrImplCore r M n) sched
    qrGateVal st ≠ none ↔ st.log.filterMap isQrC5Step ≠ [] := by
  have hinv := qrCoreInv_exec hrM sched hs
  exact not_iff_not.2 hinv.gate_none_iff

/-- **Lemma 5 (Qadri 2016):** Every `query` reaching `Q6` previously read a non-`none` value
`some i0` from `gate`, strictly after process `i0` wrote `gate` in `C5`. -/
theorem qrImplCore_lem5_query_some_implies_gate_written_before {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) :
    let st := execTrace (qrImplCore r M n) sched
    ∀ q6 ∈ st.log.filterMap isQrQ6Step, ∃ i0,
      ∃ q2 ∈ st.log.filterMap isQrQ2Step, ∃ c5 ∈ st.log.filterMap isQrC5Step,
        q2.2.1 = q6.2.1 ∧ q2.2.2.2 = some i0 ∧ c5.2.2 = i0 ∧
        c5.1 < q2.1 ∧ q2.1 < q6.1 := by
  intro st q6 hq6
  have hinv := qrCoreInv_exec hrM sched hs
  obtain ⟨i0, q2, hq2, hqid, hqr, hql⟩ := hinv.q6_has_q2_some q6 hq6
  obtain ⟨c5, hc5, hc5p, hc5t⟩ := hinv.q2_time_some q2 hq2 i0 hqr
  exact ⟨i0, q2, hq2, c5, hc5, hqid, hqr, hc5p, hc5t, hql⟩

/-- **Lemma 6 (Qadri 2016):** For each consensus index `j : Fin n`, at most two `compete`
operations access `cons[j]` (`C7`). -/
theorem qrImplCore_lem6_c7_at_most_two_per_cons {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) (j : Fin n) :
    ((execTrace (qrImplCore r M n) sched).log.filterMap (isQrC7Step j)).length ≤ 2 :=
  qr_c7_length_le_two (qrCoreInv_exec hrM sched hs) j

/-- **Lemma 7 (Qadri 2016):** At most `r` `query` operations pass `Q6` with counter value
`≤ r`, and any `query` receiving `> r` finds `r` earlier passing `Q6` steps. -/
theorem qrImplCore_lem7_q6_passed_le_r {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) :
    let st := execTrace (qrImplCore r M n) sched
    (q6PassedSteps st).length ≤ r ∧
    (∀ x ∈ st.log.filterMap isQrQ6Step, r < x.2.2.2 →
      (q6PassedSteps st).length = r ∧ ∀ y ∈ q6PassedSteps st, y.1 < x.1) := by
  have hinv := qrCoreInv_exec hrM sched hs
  exact ⟨hinv.q6_passed_le, hinv.q6_failed_full⟩

/-- **Lemma 8 (Qadri 2016):** For each consensus index `j : Fin n`, at most `r` `query`
operations access `cons[j]` (`Q11`). -/
theorem qrImplCore_lem8_q11_at_most_r_per_cons {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) (j : Fin n) :
    ((execTrace (qrImplCore r M n) sched).log.filterMap (isQrQ11Step j)).length ≤ r :=
  qr_q11_length_le_r (qrCoreInv_exec hrM sched hs) j

/-- **Lemma 9 (Qadri 2016):** Every consensus object `cons[j]` is accessed at most `r + 2` times,
within its `M`-consensus capacity `M ≥ r + 2`. -/
theorem qrImplCore_lem9_cons_accesses_le_r_add_2 {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) (j : Fin n) :
    ((execTrace (qrImplCore r M n) sched).log.filterMap (isQrConsStep j)).length ≤ r + 2 :=
  (qrCoreInv_exec hrM sched hs).cons_steps_le j

/-- **Corollary 9 (Qadri 2016):** Every access to `cons[j]` receives a non-`none` agreed
decision matching `consDecision st j`. -/
theorem qrImplCore_cor9_cons_never_exhausted {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) (j : Fin n) :
    let st := execTrace (qrImplCore r M n) sched
    ∀ x ∈ st.log.filterMap (isQrConsStep j), x.2.2.2.2 = consDecision st j ∧ x.2.2.2.2.isSome :=
  (qrCoreInv_exec hrM sched hs).cons_steps_resp j

/-- **Lemma 10 (Qadri 2016):** If `cons[j]` has decided `w`, then `w ≤ j`, process `w` wrote
`gate` in `C5`, and `cons[m]` has also decided `w` for all `w ≤ m ≤ j`. -/
theorem qrImplCore_lem10_prefix_agreement {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) :
    let st := execTrace (qrImplCore r M n) sched
    ∀ j w : Fin n, consDecision st j = some w →
      w.val ≤ j.val ∧ (∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.2 = w) ∧
      ∀ m : Fin n, w.val ≤ m.val → m.val ≤ j.val → consDecision st m = some w :=
  (qrCoreInv_exec hrM sched hs).cons_prefix_agree

/-- **Lemma 11 (Qadri 2016):** A completed `compete p` returns `true` iff `cons[n - 1]` decided
`p` (so at most one winner can return `true`), and any `compete` returning `false` ends strictly
after some `C5` gate write. -/
theorem qrImplCore_lem11_completed_compete_winner {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) :
    let st := execTrace (qrImplCore r M n) sched
    ∀ rec ∈ st.records, ∀ p tEnd r', rec.op = .compete p → rec.retInfo = some (tEnd, r') →
      p = rec.proc ∧
      ((r' = .compete true ∧
          (∃ nPos : 0 < n, consDecision st ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some p) ∧
          ∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.1 = rec.opId ∧ c5.2.2 = p ∧ c5.1 < tEnd) ∨
        (r' = .compete false ∧ ∃ c5 ∈ st.log.filterMap isQrC5Step, c5.1 < tEnd)) := by
  intro st rec hrec p tEnd r' hop hret
  obtain ⟨hp, hdisj⟩ := (qrCoreInv_exec hrM sched hs).rec_compete_ret rec hrec p tEnd r' hop hret
  refine ⟨hp, ?_⟩
  rcases hdisj with htrue | ⟨hf, hc5, _⟩
  · exact Or.inl htrue
  · exact Or.inr ⟨hf, hc5⟩

/-- **Corollary 12 (Qadri 2016):** Every completed `query` returning `some w` agrees on
`cons[n - 1] = some w` and has an earlier passing `Q6` step (so at most `r` queries return `some`). -/
theorem qrImplCore_cor12_query_consistency {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) :
    let st := execTrace (qrImplCore r M n) sched
    ∀ rec ∈ st.records, ∀ tEnd w, rec.op = .query → rec.retInfo = some (tEnd, .query (some w)) →
      (∃ nPos : 0 < n, consDecision st ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some w) ∧
      ∃ q6 ∈ st.log.filterMap isQrQ6Step, q6.2.1 = rec.opId ∧ q6.2.2.2 ≤ r ∧ q6.1 < tEnd := by
  intro st rec hrec tEnd w hop hret
  rcases (qrCoreInv_exec hrM sched hs).rec_query_ret rec hrec tEnd (.query (some w)) hop hret with
    ⟨w', hw', hdec, hq6⟩ | ⟨hnone, _⟩
  · cases hw'; exact ⟨hdec, hq6⟩
  · cases hnone

private def qrActiveNotDone {n : ℕ} : QrCoreState n → Prop
  | .done _ => False
  | _ => True

private def qrLocalOpOk {n : ℕ} (p : Fin n) (op : QrOp n) : QrCoreState n → Prop
  | .cReadGate | .cWriteGate | .cLoop _ => op = .compete p
  | .qReadGate | .qFai _ | .qLoop _ _ => op = .query
  | .done _ => False

private def qrStateStage {n : ℕ} : QrCoreState n → ℕ
  | .cReadGate => 0
  | .cWriteGate => 1
  | .cLoop j => j.val + 2
  | .qReadGate => 0
  | .qFai _ => 1
  | .qLoop _ j => j.val + 2
  | .done _ => n + 2

private theorem qrStateStage_le {n : ℕ} :
    ∀ s : QrCoreState n, qrActiveNotDone s → qrStateStage s ≤ n + 1
  | .cReadGate, _ => Nat.zero_le _
  | .cWriteGate, _ => by dsimp [qrStateStage]; omega
  | .cLoop j, _ => by have := j.isLt; dsimp [qrStateStage]; omega
  | .qReadGate, _ => Nat.zero_le _
  | .qFai _, _ => by dsimp [qrStateStage]; omega
  | .qLoop _ j, _ => by have := j.isLt; dsimp [qrStateStage]; omega
  | .done _, h => False.elim h

private theorem qrStepObj_preserves {r M n : ℕ} (p : Fin n) (op : QrOp n)
    (s : QrCoreState n) (hnd : qrActiveNotDone s) (hok : qrLocalOpOk p op s)
    (o : Fin (n + 2)) (resp : (qrBaseObj r M n o).Resp) :
    let s' := (qrImplCore r M n).stepObj p s o resp
    (qrImplCore r M n).result s' = none →
    qrActiveNotDone s' ∧ qrLocalOpOk p op s' ∧ qrStateStage s + 1 ≤ qrStateStage s' := by
  intro s' hret
  cases s with
  | done _ => exact False.elim hnd
  | cReadGate =>
    dsimp only [s', qrImplCore] at hret ⊢
    cases hgv : qrReadGate resp <;> simp only [hgv] at hret ⊢
    · exact ⟨trivial, hok, by dsimp [qrStateStage]; omega⟩
    · cases hret
  | cWriteGate =>
    dsimp only [s', qrImplCore] at hret ⊢
    exact ⟨trivial, hok, by dsimp [qrStateStage]; omega⟩
  | cLoop j =>
    dsimp only [s', qrImplCore] at hret ⊢
    by_cases hwin : qrReadCons resp = some p
    · by_cases hj : j.val + 1 < n
      · simp only [hwin, ↓reduceIte, hj, ↓reduceDIte] at hret ⊢
        exact ⟨trivial, hok, by dsimp [qrStateStage]; omega⟩
      · simp only [hwin, ↓reduceIte, hj, ↓reduceDIte] at hret; cases hret
    · simp only [hwin, ↓reduceIte] at hret; cases hret
  | qReadGate =>
    dsimp only [s', qrImplCore] at hret ⊢
    cases hgv : qrReadGate resp <;> simp only [hgv] at hret ⊢
    · cases hret
    · exact ⟨trivial, hok, by dsimp [qrStateStage]; omega⟩
  | qFai i0 =>
    dsimp only [s', qrImplCore] at hret ⊢
    by_cases hle : qrReadCount resp ≤ r
    · simp only [hle, ↓reduceIte] at hret ⊢
      exact ⟨trivial, hok, by dsimp [qrStateStage]; omega⟩
    · simp only [hle, ↓reduceIte] at hret; cases hret
  | qLoop cur j =>
    dsimp only [s', qrImplCore] at hret ⊢
    cases hcr : qrReadCons resp <;> simp only [hcr] at hret ⊢
    · cases hret
    · by_cases hj : j.val + 1 < n
      · simp only [hj, ↓reduceDIte] at hret ⊢
        exact ⟨trivial, hok, by dsimp [qrStateStage]; omega⟩
      · simp only [hj, ↓reduceDIte] at hret; cases hret

private theorem qrImplCore_log_op_matches_rec {r M n : ℕ}
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) :
    ∀ e ∈ (execTrace (qrImplCore r M n) sched).log,
      match e with
      | .objStep _ opId p _ _ _ s0 _ _ =>
        ∃ rec ∈ (execTrace (qrImplCore r M n) sched).records,
          rec.opId = opId ∧ rec.proc = p ∧
          ((match s0 with | .cReadGate | .cWriteGate | .cLoop _ => True | _ => False) →
            rec.op = .compete p) ∧
          ((match s0 with | .qReadGate | .qFai _ | .qLoop _ _ => True | _ => False) →
            rec.op = .query)
      | _ => True := by
  suffices ∀ (sc : List (ImplAction n (qrObjSpec r n)))
      (st : ImplTraceState (qrImplCore r M n)),
      TraceInv (I := qrImplCore r M n) (validQrOp (n := n)) st →
      (∀ p inv, st.proc p = some inv →
        qrActiveNotDone (n := n) inv.localSt ∧ qrLocalOpOk p inv.op inv.localSt) →
      (∀ e ∈ st.log, match e with
        | .objStep _ opId p _ _ _ s0 _ _ =>
          ∃ rec ∈ st.records, rec.opId = opId ∧ rec.proc = p ∧
            ((match s0 with | .cReadGate | .cWriteGate | .cLoop _ => True | _ => False) →
              rec.op = .compete p) ∧
            ((match s0 with | .qReadGate | .qFai _ | .qLoop _ _ => True | _ => False) →
              rec.op = .query)
        | _ => True) →
      ValidScheduleFrom (qrImplCore r M n) (validQrOp (n := n)) st sc →
      ∀ e ∈ (execTraceFrom (qrImplCore r M n) st sc).log,
        match e with
        | .objStep _ opId p _ _ _ s0 _ _ =>
          ∃ rec ∈ (execTraceFrom (qrImplCore r M n) st sc).records,
            rec.opId = opId ∧ rec.proc = p ∧
            ((match s0 with | .cReadGate | .cWriteGate | .cLoop _ => True | _ => False) →
              rec.op = .compete p) ∧
            ((match s0 with | .qReadGate | .qFai _ | .qLoop _ _ => True | _ => False) →
              rec.op = .query)
        | _ => True from
    this sched (initTraceState (qrImplCore r M n))
      (traceInv_init (qrImplCore r M n) (validQrOp (n := n)))
      (fun _ _ h => by simp [initTraceState] at h)
      (fun _ h => by simp [initTraceState] at h) hs
  intro sc
  induction sc with
  | nil => intro st _ _ hlog _ e he; exact hlog e he
  | cons a rest ih =>
    intro st htr hproc hlog hv e he
    have htr' := traceInv_step htr hv.1
    apply ih (stepTrace (qrImplCore r M n) st a) htr' _ _ hv.2 e he
    · intro q invq hq
      cases a with
      | invoke p0 op0 =>
        have ⟨hp0n, hval⟩ := hv.1
        dsimp only [stepTrace] at hq
        rw [hp0n] at hq
        by_cases hqp : q = p0
        · subst hqp
          simp only [Function.update_self, Option.some.injEq] at hq; subst hq
          cases op0 with
          | compete pid =>
            have hpeq : pid = q := hval
            subst hpeq; exact ⟨trivial, rfl⟩
          | query => exact ⟨trivial, rfl⟩
        · dsimp only [Function.update] at hq
          split at hq
          · contradiction
          · exact hproc q invq hq
      | step p0 =>
        obtain ⟨inv0, hp0⟩ : ∃ inv0, st.proc p0 = some inv0 := by
          cases hpr : st.proc p0 with
          | none => have ha := hv.1; simp [ValidAction, hpr] at ha
          | some x => exact ⟨x, rfl⟩
        obtain ⟨hnd0, hok0⟩ := hproc p0 inv0 hp0
        by_cases hqp : q = p0
        · subst hqp
          cases hact0 : (qrImplCore r M n).nextAct q inv0.localSt with
          | none =>
            cases hs0 : (inv0.localSt : QrCoreState n) <;>
              (dsimp only [qrImplCore] at hact0; rw [hs0] at hact0; try cases hact0)
            dsimp only [qrActiveNotDone] at hnd0; rw [hs0] at hnd0; exact False.elim hnd0
          | some act0 =>
            rw [stepTrace_step_some_act (qrImplCore r M n) st q inv0 hp0 act0.1 act0.2 hact0] at hq
            dsimp only at hq
            cases hret : (qrImplCore r M n).result
                ((qrImplCore r M n).stepObj q inv0.localSt act0.1 _) with
            | some _ => rw [hret] at hq; simp at hq
            | none =>
              rw [hret] at hq
              simp only [Function.update_self, Option.some.injEq] at hq
              subst hq
              have hpr := qrStepObj_preserves q inv0.op inv0.localSt hnd0 hok0 act0.1 _ hret
              exact ⟨hpr.1, hpr.2.1⟩
        · cases hact0 : (qrImplCore r M n).nextAct p0 inv0.localSt with
          | none =>
            rw [stepTrace_step_none_act (qrImplCore r M n) st p0 inv0 hp0 hact0] at hq
            dsimp only at hq
            cases hret : (qrImplCore r M n).result ((qrImplCore r M n).stepLocal p0 inv0.localSt) <;>
              (rw [hret] at hq; dsimp only [Function.update] at hq
               split at hq <;> first | contradiction | exact hproc q invq hq)
          | some act0 =>
            rw [stepTrace_step_some_act (qrImplCore r M n) st p0 inv0 hp0 act0.1 act0.2 hact0] at hq
            dsimp only at hq
            cases hret : (qrImplCore r M n).result
                ((qrImplCore r M n).stepObj p0 inv0.localSt act0.1 _) <;>
              (rw [hret] at hq; dsimp only [Function.update] at hq
               split at hq <;> first | contradiction | exact hproc q invq hq)
    · intro e' he'
      have hrec_up : ∀ rec ∈ st.records, ∃ rec' ∈ (stepTrace (qrImplCore r M n) st a).records,
          rec'.opId = rec.opId ∧ rec'.proc = rec.proc ∧ rec'.op = rec.op := by
        intro rec hrec
        cases a with
        | invoke p0 _ =>
          have hp0n : st.proc p0 = none := hv.1.1
          dsimp only [stepTrace]; rw [hp0n]
          exact ⟨rec, List.mem_append_left _ hrec, rfl, rfl, rfl⟩
        | step p0 =>
          obtain ⟨inv0, hp0⟩ : ∃ inv0, st.proc p0 = some inv0 := by
            cases hpr : st.proc p0 with
            | none => have ha := hv.1; simp [ValidAction, hpr] at ha
            | some x => exact ⟨x, rfl⟩
          cases hact0 : (qrImplCore r M n).nextAct p0 inv0.localSt with
          | none =>
            rw [stepTrace_step_none_act (qrImplCore r M n) st p0 inv0 hp0 hact0]
            dsimp only
            cases (qrImplCore r M n).result _ with
            | none => exact ⟨rec, hrec, rfl, rfl, rfl⟩
            | some rval =>
              refine ⟨completeRec inv0.opId st.stepIdx rval rec, List.mem_map_of_mem hrec, ?_⟩
              dsimp only [completeRec]
              split <;> exact ⟨rfl, rfl, rfl⟩
          | some act0 =>
            rw [stepTrace_step_some_act (qrImplCore r M n) st p0 inv0 hp0 act0.1 act0.2 hact0]
            dsimp only
            cases (qrImplCore r M n).result _ with
            | none => exact ⟨rec, hrec, rfl, rfl, rfl⟩
            | some rval =>
              refine ⟨completeRec inv0.opId st.stepIdx rval rec, List.mem_map_of_mem hrec, ?_⟩
              dsimp only [completeRec]
              split <;> exact ⟨rfl, rfl, rfl⟩
      cases a with
      | invoke p0 op0 =>
        have hp0n : st.proc p0 = none := hv.1.1
        dsimp only [stepTrace] at he'; rw [hp0n] at he'
        rcases List.mem_append.1 he' with hm | hm
        · have old := hlog e' hm
          cases e' with
          | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => trivial
          | objStep t opId p b bop bresp s0 s1 ret =>
            obtain ⟨rec, hrec, h1, h2, h3, h4⟩ := old
            obtain ⟨rec', hrec', r1, r2, r3⟩ := hrec_up rec hrec
            exact ⟨rec', hrec', r1.trans h1, r2.trans h2,
              fun hc => r3.trans (h3 hc), fun hq => r3.trans (h4 hq)⟩
        · rcases List.mem_singleton.1 hm with rfl; trivial
      | step p0 =>
        obtain ⟨inv0, hp0⟩ : ∃ inv0, st.proc p0 = some inv0 := by
          cases hpr : st.proc p0 with
          | none => have ha := hv.1; simp [ValidAction, hpr] at ha
          | some x => exact ⟨x, rfl⟩
        have hstep_log : ∀ s0 t opId q b bop br s1 rt,
            (stepTrace (qrImplCore r M n) st (.step p0)).log =
              st.log ++ [.objStep t opId q b bop br s0 s1 rt] →
            q = p0 ∧ opId = inv0.opId ∧ s0 = inv0.localSt := by
          intro s0 t opId q b bop br s1 rt hleq
          cases hact0 : (qrImplCore r M n).nextAct p0 inv0.localSt with
          | none =>
            rw [stepTrace_step_none_act (qrImplCore r M n) st p0 inv0 hp0 hact0] at hleq
            dsimp only at hleq
            have hl := congrArg List.getLast? hleq
            simp at hl
          | some act0 =>
            rw [stepTrace_step_some_act (qrImplCore r M n) st p0 inv0 hp0 act0.1 act0.2 hact0] at hleq
            dsimp only at hleq
            have hl := congrArg List.getLast? hleq
            simp at hl
            exact ⟨hl.2.2.1.symm, hl.2.1.symm, hl.2.2.2.2.2.2.1.symm⟩
        have he'_mem : e' ∈ st.log ∨ ∃ eNew,
            (stepTrace (qrImplCore r M n) st (.step p0)).log = st.log ++ [eNew] ∧ e' = eNew := by
          cases hact0 : (qrImplCore r M n).nextAct p0 inv0.localSt with
          | none =>
            rw [stepTrace_step_none_act (qrImplCore r M n) st p0 inv0 hp0 hact0] at he' ⊢
            dsimp only at he' ⊢
            rcases List.mem_append.1 he' with hm | hm
            · exact Or.inl hm
            · exact Or.inr ⟨_, rfl, List.mem_singleton.1 hm⟩
          | some act0 =>
            rw [stepTrace_step_some_act (qrImplCore r M n) st p0 inv0 hp0 act0.1 act0.2 hact0] at he' ⊢
            dsimp only at he' ⊢
            rcases List.mem_append.1 he' with hm | hm
            · exact Or.inl hm
            · exact Or.inr ⟨_, rfl, List.mem_singleton.1 hm⟩
        rcases he'_mem with hm | ⟨eNew, hleq, rfl⟩
        · have old := hlog e' hm
          cases e' with
          | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => trivial
          | objStep t opId p b bop bresp s0 s1 ret =>
            obtain ⟨rec, hrec, h1, h2, h3, h4⟩ := old
            obtain ⟨rec', hrec', r1, r2, r3⟩ := hrec_up rec hrec
            exact ⟨rec', hrec', r1.trans h1, r2.trans h2,
              fun hc => r3.trans (h3 hc), fun hq => r3.trans (h4 hq)⟩
        · cases e' with
          | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => trivial
          | objStep t opId p b bop bresp s0 s1 ret =>
            obtain ⟨rfl, rfl, rfl⟩ := hstep_log s0 t opId p b bop bresp s1 ret hleq
            obtain ⟨_, rec, hrec, hid, hp, hop, _⟩ := htr.proc_active p inv0 hp0
            obtain ⟨rec', hrec', r1, r2, r3⟩ := hrec_up rec hrec
            obtain ⟨_, hok0⟩ := hproc p inv0 hp0
            dsimp only [qrLocalOpOk] at hok0
            refine ⟨rec', hrec', r1.trans hid, r2.trans hp, ?_, ?_⟩
            · intro hc; rw [r3, hop]
              cases hs0 : (inv0.localSt : QrCoreState n) <;> rw [hs0] at hc hok0 <;>
                simp at hc <;> exact hok0
            · intro hq; rw [r3, hop]
              cases hs0 : (inv0.localSt : QrCoreState n) <;> rw [hs0] at hq hok0 <;>
                simp at hq <;> exact hok0

private theorem log_stepIdx_eq_of_mem {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} {I : ObjImpl n numBase baseObj Target} {validOp : Fin n → Target.Op → Prop}
    {st : ImplTraceState I} (htr : TraceInv validOp st)
    {e₁ e₂ : StepLog I} (h₁ : e₁ ∈ st.log) (h₂ : e₂ ∈ st.log)
    (heq : e₁.stepIdx = e₂.stepIdx) : e₁ = e₂ := by
  rw [List.mem_iff_getElem] at h₁ h₂
  rcases h₁ with ⟨i, hi, rfl⟩
  rcases h₂ with ⟨j, hj, rfl⟩
  have h1 := (htr.log_indices i hi).1
  have h2 := (htr.log_indices j hj).1
  rw [h1, h2] at heq
  subst heq; rfl

private theorem filterMap_stepIdx_pairwise {r M n : ℕ}
    {st : ImplTraceState (qrImplCore r M n)}
    (htr : TraceInv (I := qrImplCore r M n) (validQrOp (n := n)) st)
    {α : Type} (f : StepLog (qrImplCore r M n) → Option (ℕ × α))
    (hf : ∀ e x, f e = some x → x.1 = e.stepIdx) :
    ((st.log.filterMap f).map (·.1)).Pairwise (· < ·) := by
  have hlog : ∀ (l : List (StepLog (qrImplCore r M n))),
      (∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j →
        l[i].stepIdx < l[j].stepIdx) →
      ((l.filterMap f).map (·.1)).Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => intro _; exact List.Pairwise.nil
    | cons e es ih =>
      intro hp
      have hp' : ∀ i j (hi : i < es.length) (hj : j < es.length), i < j →
          es[i].stepIdx < es[j].stepIdx := fun i j hi hj hij => by
        simpa using hp (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_lt_succ hij)
      have hes := ih hp'
      cases hfe : f e with
      | none => simpa [List.filterMap_cons, hfe] using hes
      | some x =>
        rw [List.filterMap_cons, hfe, List.map_cons, List.pairwise_cons]
        refine ⟨fun y hy => ?_, hes⟩
        rw [List.mem_map] at hy
        rcases hy with ⟨z, hz, rfl⟩
        obtain ⟨e', he', hfe'⟩ := List.mem_filterMap.1 hz
        rw [hf e x hfe, hf e' z hfe']
        rw [List.mem_iff_getElem] at he'
        rcases he' with ⟨j, hj, rfl⟩
        exact hp 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)
  apply hlog st.log
  intro i j hi hj hij
  rw [(htr.log_indices i hi).1, (htr.log_indices j hj).1]
  exact hij

private theorem validSeqHistory_qr_all_none (r n : ℕ)
    (L : List (LinEntry (qrObjSpec r n)))
    (hL : ∀ e ∈ L, e.op = .query ∧ e.resp = .query none) :
    ValidSeqHistory (qrObjSpec r n) (qrObjSpec r n).init L := by
  induction L with
  | nil => trivial
  | cons e es ih =>
    rcases hL e List.mem_cons_self with ⟨hop, hresp⟩
    dsimp only [ValidSeqHistory]
    rw [hop, hresp]
    exact ⟨rfl, ih (fun x hx => hL x (List.mem_cons_of_mem e hx))⟩

private def isQrSomeResp {n : ℕ} : QrResp n → Bool
  | .query (some _) => true
  | _ => false

private theorem validSeqHistory_qr_phase (r n : ℕ) (w : Fin n)
    (L : List (LinEntry (qrObjSpec r n))) (used : ℕ)
    (hL : ∀ e ∈ L,
      ((∃ p : Fin n, e.op = .compete p) ∧ e.resp = .compete false) ∨
      (e.op = .query ∧ e.resp = .query (some w)) ∨
      (e.op = .query ∧ e.resp = .query none))
    (hbound : used + (L.filter (fun e => isQrSomeResp e.resp)).length ≤ r)
    (hfull : ∀ (xs ys : List (LinEntry (qrObjSpec r n))) (e : LinEntry (qrObjSpec r n)),
      L = xs ++ e :: ys → e.op = .query → e.resp = .query none →
      used + (xs.filter (fun z => isQrSomeResp z.resp)).length = r) :
    ValidSeqHistory (qrObjSpec r n) ⟨some w, used⟩ L := by
  induction L generalizing used with
  | nil => trivial
  | cons e es ih =>
    dsimp only [ValidSeqHistory]
    have he := hL e List.mem_cons_self
    have hes : ∀ z ∈ es,
        ((∃ p : Fin n, z.op = .compete p) ∧ z.resp = .compete false) ∨
        (z.op = .query ∧ z.resp = .query (some w)) ∨
        (z.op = .query ∧ z.resp = .query none) := fun z hz => hL z (List.mem_cons_of_mem e hz)
    have hcomp : ∀ (k : ℕ) (p : Fin n),
        (qrObjSpec r n).spec ⟨some w, k⟩ (.compete p) = (⟨some w, k⟩, .compete false) :=
      fun _ _ => rfl
    rcases he with ⟨⟨p, hop⟩, hresp⟩ | ⟨hop, hresp⟩ | ⟨hop, hresp⟩
    · rw [hop, hresp, hcomp]
      have hflt : isQrSomeResp (QrResp.compete (n := n) false) = false := rfl
      rw [List.filter_cons, hresp, hflt] at hbound
      refine ⟨rfl, ih used hes hbound (fun xs ys z hz hzx hzy => ?_)⟩
      have hfull' := hfull (e :: xs) ys z (by simp [hz]) hzx hzy
      rw [List.filter_cons, hresp, hflt] at hfull'
      exact hfull'
    · rw [List.filter_cons] at hbound
      have hdec : isQrSomeResp (QrResp.query (some w)) = true := rfl
      rw [hresp, hdec] at hbound
      simp only [↓reduceIte, List.length_cons] at hbound
      have hlt : used < r := by omega
      rw [hop, hresp]
      dsimp only [qrObjSpec]
      simp only [hlt, ↓reduceIte]
      refine ⟨trivial, ih (used + 1) hes (by omega) (fun xs ys z hz hzx hzy => ?_)⟩
      have hfull' := hfull (e :: xs) ys z (by simp [hz]) hzx hzy
      rw [List.filter_cons, hresp, hdec] at hfull'
      simp only [↓reduceIte, List.length_cons] at hfull'
      omega
    · have hf0 := hfull [] es e rfl hop hresp
      simp only [List.filter_nil, List.length_nil, Nat.add_zero] at hf0
      rw [hop, hresp]
      dsimp only [qrObjSpec]
      have hnlt : ¬ used < r := by omega
      simp only [hnlt, ↓reduceIte]
      have hdec : isQrSomeResp (QrResp.query (n := n) none) = false := rfl
      rw [List.filter_cons, hresp, hdec] at hbound
      simp only [Bool.false_eq_true, ↓reduceIte] at hbound
      refine ⟨trivial, ih used hes hbound (fun xs ys z hz hzx hzy => ?_)⟩
      have hfull' := hfull (e :: xs) ys z (by simp [hz]) hzx hzy
      rw [List.filter_cons, hresp, hdec] at hfull'
      simp only [Bool.false_eq_true, ↓reduceIte] at hfull'
      exact hfull'

private theorem validSeqHistory_qr_with_winner (r n : ℕ) (w : Fin n)
    (lPre lPost : List (LinEntry (qrObjSpec r n))) (winEntry : LinEntry (qrObjSpec r n))
    (hwin : winEntry.op = .compete w ∧ winEntry.resp = .compete true)
    (hpre : ∀ e ∈ lPre, e.op = .query ∧ e.resp = .query none)
    (hpost : ∀ e ∈ lPost,
      ((∃ p : Fin n, e.op = .compete p) ∧ e.resp = .compete false) ∨
      (e.op = .query ∧ e.resp = .query (some w)) ∨
      (e.op = .query ∧ e.resp = .query none))
    (hbound : (lPost.filter (fun e => isQrSomeResp e.resp)).length ≤ r)
    (hfull : ∀ (xs ys : List (LinEntry (qrObjSpec r n))) (e : LinEntry (qrObjSpec r n)),
      lPost = xs ++ e :: ys → e.op = .query → e.resp = .query none →
      (xs.filter (fun z => isQrSomeResp z.resp)).length = r) :
    ValidSeqHistory (qrObjSpec r n) (qrObjSpec r n).init (lPre ++ winEntry :: lPost) := by
  induction lPre with
  | nil =>
    dsimp only [List.nil_append, ValidSeqHistory]
    rw [hwin.1, hwin.2]
    exact ⟨rfl, validSeqHistory_qr_phase r n w lPost 0 hpost (by simpa using hbound)
      (fun xs ys e h h1 h2 => by simpa using hfull xs ys e h h1 h2)⟩
  | cons e es ih =>
    rcases hpre e List.mem_cons_self with ⟨hop, hresp⟩
    dsimp only [List.cons_append, ValidSeqHistory]
    rw [hop, hresp]
    exact ⟨rfl, ih (fun z hz => hpre z (List.mem_cons_of_mem e hz))⟩

private theorem sortByKey_split_at_t0 {α : Type} (key : α → ℕ) (t0 : ℕ)
    (xs : List α) (hp : List.Pairwise (fun a b => key a ≤ key b) xs)
    (hw : α) (hmw : hw ∈ xs) (hkw : key hw = t0)
    (hnd : (xs.map key).Nodup) :
    ∃ pre post, xs = pre ++ hw :: post ∧
      (∀ a ∈ pre, key a < t0) ∧ (∀ b ∈ post, t0 < key b) := by
  induction xs with
  | nil => cases hmw
  | cons x rest ih =>
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hmw with rfl | hmr
    · refine ⟨[], rest, rfl, fun _ h => (by cases h), fun b hb => ?_⟩
      have hle := hp.1 b hb
      have hne : key b ≠ key hw := fun h => hnd.1 (h ▸ List.mem_map_of_mem hb)
      omega
    · obtain ⟨pre, post, hrest, hlt, hgt⟩ := ih hp.2 hmr hnd.2
      refine ⟨x :: pre, post, congrArg (x :: ·) hrest, fun a ha => ?_, hgt⟩
      rcases List.mem_cons.1 ha with rfl | ha'
      · have hle : key a ≤ key hw := hp.1 hw hmr
        have hne : key a ≠ key hw := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmr)
        omega
      · exact hlt a ha'

private theorem qr_find_max_decided {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    (k : ℕ) (hk : k ≤ n) :
    (∀ j : Fin n, j.val < k → consDecision st j = none) ∨
    ∃ j : Fin n, j.val < k ∧ (consDecision st j).isSome ∧
      ∀ j' : Fin n, j.val < j'.val → j'.val < k → consDecision st j' = none := by
  induction k with
  | zero => exact Or.inl (fun j hj => False.elim (Nat.not_lt_zero _ hj))
  | succ k ih =>
    cases hdk : consDecision st ⟨k, hk⟩ with
    | some w =>
      refine Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, by simp [hdk], fun j' hj1 hj2 => ?_⟩
      dsimp only at hj1
      omega
    | none =>
      rcases ih (Nat.le_of_lt hk) with hall | ⟨j, hjk, hjs, hmax⟩
      · refine Or.inl (fun j hj => ?_)
        by_cases hlt : j.val < k
        · exact hall j hlt
        · have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only at *; omega)
          rw [heq, hdk]
      · refine Or.inr ⟨j, Nat.lt_succ_of_lt hjk, hjs, fun j' hj1 hj2 => ?_⟩
        by_cases hlt : j'.val < k
        · exact hmax j' hj1 hlt
        · have heq : j' = ⟨k, hk⟩ := Fin.ext (by dsimp only at *; omega)
          rw [heq, hdk]

private theorem nodup_map_filter {α β : Type} (f : α → β) (p : α → Bool) :
    ∀ l : List α, (l.map f).Nodup → ((l.filter p).map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact nodup_map_filter f p as hn.2
    · simp only [↓reduceIte]
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hn.1 ?_, nodup_map_filter f p as hn.2⟩
      rw [List.mem_map] at hm ⊢
      rcases hm with ⟨z, hz, hzf⟩
      exact ⟨z, (List.mem_filter.1 hz).1, hzf⟩

private theorem nodup_card_le_map {α β : Type} [DecidableEq α]
    (xs : List α) (ys : List β) (g : β → α)
    (hnx : xs.Nodup) (hsubx : ∀ x ∈ xs, x ∈ ys.map g) : xs.length ≤ ys.length := by
  have hmain : ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro l₂ hn hsub
      rw [List.nodup_cons] at hn
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hlt : as.length ≤ (l₂.erase a).length := by
        apply ih (l₂.erase a) hn.2
        intro z hz
        have hne : z ≠ a := fun h => hn.1 (h ▸ hz)
        exact (List.mem_erase_of_ne hne).2 (hsub z (List.mem_cons_of_mem a hz))
      have hpos : 0 < l₂.length := List.length_pos_iff.2 (List.ne_nil_of_mem ha)
      have hlen_er := List.length_erase_of_mem ha
      simp only [List.length_cons] at *
      omega
  simpa [List.length_map] using hmain xs (ys.map g) hnx hsubx

/-- `qrImplCore r M n` is linearizable to `qrObjSpec r n` whenever `r + 2 ≤ M` (Cases 1–3). -/
theorem qrImplCore_linearizable {r M n : ℕ} (hrM : r + 2 ≤ M) :
    LinearizableImpl (qrImplCore r M n) (validQrOp (n := n)) := by
  intro sched hs
  let st := execTrace (qrImplCore r M n) sched
  have hinv := qrCoreInv_exec hrM sched hs
  have hlog_op := qrImplCore_log_op_matches_rec sched hs
  have hlen : st.stepIdx = sched.length := by
    simpa [st, execTrace, initTraceState] using
      execTraceFrom_stepIdx (qrImplCore r M n) (initTraceState (qrImplCore r M n)) sched
  cases hc5 : st.log.filterMap isQrC5Step with
  | nil =>
    let lps : List (LPEntry (qrObjSpec r n)) :=
      st.records.filterMap (fun rec =>
        match rec.retInfo with
        | none => none
        | some (tEnd, _) => some ⟨tEnd, ⟨rec.opId, .query, .query none⟩⟩)
    have hq6_nil : st.log.filterMap isQrQ6Step = [] := by
      cases hq : st.log.filterMap isQrQ6Step with
      | nil => rfl
      | cons q6 _ =>
        obtain ⟨i0, q2, hq2, _, hqr, _⟩ := hinv.q6_has_q2_some q6 (by rw [hq]; exact List.mem_cons_self)
        obtain ⟨c5, hc5m, _⟩ := hinv.q2_time_some q2 hq2 i0 hqr
        rw [hc5] at hc5m; cases hc5m
    have hrec_none_info : ∀ rec ∈ st.records, ∀ tEnd resp,
        rec.retInfo = some (tEnd, resp) →
        rec.op = .query ∧ resp = .query none ∧
        ∃ q2 ∈ st.log.filterMap isQrQ2Step,
          q2.1 = tEnd ∧ q2.2.1 = rec.opId ∧ q2.2.2.2 = none := by
      intro rec hrec tEnd resp hri
      cases hop : rec.op with
      | compete p =>
        obtain ⟨_, hdisj⟩ := hinv.rec_compete_ret rec hrec p tEnd resp hop hri
        rcases hdisj with ⟨_, _, c5, hc5m, _⟩ | ⟨_, ⟨c5, hc5m, _⟩, _⟩ <;>
          (rw [hc5] at hc5m; cases hc5m)
      | query =>
        rcases hinv.rec_query_ret rec hrec tEnd resp hop hri with
          ⟨w, _, _, q6, hq6m, _⟩ | ⟨rfl, hqdisj⟩
        · rw [hq6_nil] at hq6m; cases hq6m
        · rcases hqdisj with hq2 | ⟨q6, hq6m, _⟩
          · exact ⟨rfl, rfl, hq2⟩
          · rw [hq6_nil] at hq6m; cases hq6m
    have hnd_id : (lps.map (fun x => x.entry.opId)).Nodup := by
      have hsub : ∀ (recs : List (OpRecord n (qrObjSpec r n))),
          (recs.map OpRecord.opId).Nodup →
          ((recs.filterMap (fun rec =>
            match rec.retInfo with
            | none => none
            | some (tEnd, _) =>
              some (⟨tEnd, ⟨rec.opId, .query, .query none⟩⟩ : LPEntry (qrObjSpec r n)))).map
              (fun x => x.entry.opId)).Nodup := by
        intro recs hnd
        induction recs with
        | nil => exact List.nodup_nil
        | cons rec rest ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          have hih := ih hnd.2
          dsimp only [List.filterMap_cons]
          cases rec.retInfo with
          | none => exact hih
          | some p0 =>
            rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => hnd.1 ?_, hih⟩
            rw [List.mem_map] at hm
            rcases hm with ⟨y, hy, hyid⟩
            obtain ⟨rec', hrec', hfy⟩ := List.mem_filterMap.1 hy
            cases hri' : rec'.retInfo with
            | none => rw [hri'] at hfy; cases hfy
            | some p1 =>
              rw [hri'] at hfy; cases hfy
              dsimp only at hyid
              exact hyid ▸ List.mem_map_of_mem hrec'
      exact hsub st.records hinv.trace.records_nodup
    have hnd_lp : (lps.map LPEntry.lp).Nodup := by
      have hinj : ∀ x ∈ lps, ∀ y ∈ lps, x.lp = y.lp → x = y := by
        intro x hx y hy hxy
        obtain ⟨rx, hrx, hfx⟩ := List.mem_filterMap.1 hx
        obtain ⟨ry, hry, hfy⟩ := List.mem_filterMap.1 hy
        cases hrxr : rx.retInfo with
        | none => rw [hrxr] at hfx; cases hfx
        | some px =>
          cases hryr : ry.retInfo with
          | none => rw [hryr] at hfy; cases hfy
          | some py =>
            rw [hrxr] at hfx; rw [hryr] at hfy
            cases hfx; cases hfy
            obtain ⟨_, _, q2x, hq2xm, hq2xt, hq2xid, _⟩ := hrec_none_info rx hrx px.1 px.2 hrxr
            obtain ⟨_, _, q2y, hq2ym, hq2yt, hq2yid, _⟩ := hrec_none_info ry hry py.1 py.2 hryr
            obtain ⟨ex, hex, hfex⟩ := List.mem_filterMap.1 hq2xm
            obtain ⟨ey, hey, hfey⟩ := List.mem_filterMap.1 hq2ym
            have hstep_x : ex.stepIdx = px.1 := by
              cases ex with
              | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ2Step] at hfex
              | objStep _ _ _ _ _ _ s0 _ _ =>
                cases s0 <;> simp [isQrQ2Step] at hfex; rcases hfex with rfl; exact hq2xt
            have hstep_y : ey.stepIdx = py.1 := by
              cases ey with
              | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ2Step] at hfey
              | objStep _ _ _ _ _ _ s0 _ _ =>
                cases s0 <;> simp [isQrQ2Step] at hfey; rcases hfey with rfl; exact hq2yt
            have he_eq := log_stepIdx_eq_of_mem hinv.trace hex hey
              (hstep_x.trans (hxy.trans hstep_y.symm))
            subst he_eq
            have hq2eq : q2x = q2y := by rw [hfex] at hfey; exact Option.some.inj hfey
            have hid_eq : rx.opId = ry.opId := by
              rw [← hq2xid, ← hq2yid, hq2eq]
            have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrx hry hid_eq
            subst hreq; rw [hrxr] at hryr; cases hryr; rfl
      have huniq : ∀ (xs : List (LPEntry (qrObjSpec r n))),
          (xs.map (fun x => x.entry.opId)).Nodup →
          (∀ x ∈ xs, ∀ y ∈ xs, x.lp = y.lp → x = y) →
          (xs.map LPEntry.lp).Nodup := by
        intro xs hid hin
        induction xs with
        | nil => exact List.nodup_nil
        | cons x rest ih =>
          rw [List.map_cons, List.nodup_cons] at hid ⊢
          refine ⟨fun hm => hid.1 ?_,
            ih hid.2 (fun a ha b hb => hin a (List.mem_cons_of_mem x ha)
              b (List.mem_cons_of_mem x hb))⟩
          rw [List.mem_map] at hm
          rcases hm with ⟨y, hy, hly⟩
          have heq := hin x List.mem_cons_self y (List.mem_cons_of_mem x hy) hly.symm
          subst heq; exact List.mem_map_of_mem hy
      exact huniq lps hnd_id hinj
    have hbounds : ∀ x ∈ lps, ∃ rec ∈ st.records,
        x.entry.opId = rec.opId ∧ x.entry.op = rec.op ∧
        (∀ t rv, rec.retInfo = some (t, rv) → x.entry.resp = rv) ∧
        rec.startTime ≤ x.lp ∧ x.lp ≤ rec.endTime sched.length := by
      intro x hx
      obtain ⟨rec, hrec, hfx⟩ := List.mem_filterMap.1 hx
      cases hri : rec.retInfo with
      | none => rw [hri] at hfx; cases hfx
      | some p0 =>
        rw [hri] at hfx; cases hfx
        obtain ⟨hop, hrp, _⟩ := hrec_none_info rec hrec p0.1 p0.2 hri
        obtain ⟨_, hs_lt, _, hrb⟩ := hinv.trace.records_bounds rec hrec
        obtain ⟨hs_t, _⟩ := hrb p0.1 p0.2 hri
        refine ⟨rec, hrec, rfl, hop.symm, fun t rv htr => ?_, Nat.le_of_lt hs_t, ?_⟩
        · rw [hri] at htr; cases htr; exact hrp.symm
        · dsimp only [OpRecord.endTime]; rw [hri]
    have hcompl : ∀ rec ∈ st.records, rec.retInfo.isSome →
        rec.opId ∈ lps.map (fun x => x.entry.opId) := by
      intro rec hrec his
      cases hri : rec.retInfo with
      | none => rw [hri] at his; simp at his
      | some p0 =>
        exact List.mem_map.2 ⟨⟨p0.1, ⟨rec.opId, .query, .query none⟩⟩,
          List.mem_filterMap.2 ⟨rec, hrec, by simp [hri]⟩, rfl⟩
    let sorted := sortByKey LPEntry.lp lps
    refine ⟨sorted.map LPEntry.entry, isLinearization_of_lp (qrObjSpec r n) sched.length
      st.records lps hinv.trace.records_nodup hnd_id hnd_lp hbounds hcompl ?_⟩
    apply validSeqHistory_qr_all_none
    intro e he
    rw [List.mem_map] at he
    rcases he with ⟨x, hx, rfl⟩
    rw [mem_sortByKey] at hx
    obtain ⟨rec, _, hfx⟩ := List.mem_filterMap.1 hx
    cases hri : rec.retInfo with
    | none => rw [hri] at hfx; cases hfx
    | some p0 => rw [hri] at hfx; cases hfx; exact ⟨rfl, rfl⟩
  | cons c5First c5Rest =>
    let t0 : ℕ := c5First.1
    have hc5First_mem : c5First ∈ st.log.filterMap isQrC5Step := by
      rw [hc5]; exact List.mem_cons_self
    have ht0_min : ∀ c5 ∈ st.log.filterMap isQrC5Step, t0 ≤ c5.1 := by
      intro c5 hc5m
      have hp := filterMap_stepIdx_pairwise hinv.trace isQrC5Step (fun el x hx => by
        cases el with
        | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC5Step] at hx
        | objStep _ _ _ _ _ _ s0 _ _ =>
          cases s0 <;> simp [isQrC5Step] at hx; rcases hx with rfl; rfl)
      rw [hc5, List.map_cons, List.pairwise_cons] at hp
      rw [hc5] at hc5m
      rcases List.mem_cons.1 hc5m with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hp.1 c5.1 (List.mem_map_of_mem hrest))
    have hc5First_obj : ∃ el ∈ st.log, el.stepIdx = t0 ∧
        ∃ p b bop br s1 rt, el = .objStep t0 c5First.2.1 p b bop br .cWriteGate s1 rt := by
      obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc5First_mem
      cases el with
      | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC5Step] at hfel
      | objStep t opId p b bop bresp s0 s1 rt =>
        cases s0 <;> simp [isQrC5Step] at hfel
        rcases hfel with rfl
        exact ⟨_, hel, rfl, p, b, bop, bresp, s1, rt, rfl⟩
    have hnodup_proj_eq : ∀ {α β : Type} (proj : α → β) (l : List α),
        (l.map proj).Nodup → ∀ a ∈ l, ∀ b ∈ l, proj a = proj b → a = b := by
      intro α β proj l hn a ha b hb hab
      induction l with
      | nil => cases ha
      | cons z zs ih =>
        rw [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.1 ha with rfl | ha' <;>
        rcases List.mem_cons.1 hb with rfl | hb'
        · rfl
        · exact False.elim (hn.1 (hab ▸ List.mem_map_of_mem hb'))
        · exact False.elim (hn.1 (hab.symm ▸ List.mem_map_of_mem ha'))
        · exact ih hn.2 ha' hb'
    have hc5_eq_of_id := hnodup_proj_eq (fun x : ℕ × ℕ × Fin n => x.2.1)
      (st.log.filterMap isQrC5Step) hinv.c5_nodup_id
    have hc5_eq_of_proc := hnodup_proj_eq (fun x : ℕ × ℕ × Fin n => x.2.2)
      (st.log.filterMap isQrC5Step) hinv.c5_nodup_proc
    have hq2_eq_of_id := hnodup_proj_eq (fun x : ℕ × ℕ × Fin n × Option (Fin n) => x.2.1)
      (st.log.filterMap isQrQ2Step) hinv.q2_nodup_id
    have hq6_eq_of_id := hnodup_proj_eq (fun x : ℕ × ℕ × Fin n × ℕ => x.2.1)
      (st.log.filterMap isQrQ6Step) hinv.q6_nodup_id
    have hn_pos : 0 < n := c5First.2.2.pos
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
    have hc5_rec : ∀ c5 ∈ st.log.filterMap isQrC5Step,
        ∃ rec ∈ st.records, rec.opId = c5.2.1 ∧ rec.proc = c5.2.2 ∧
          rec.op = .compete c5.2.2 ∧ rec.startTime < c5.1 ∧ c5.1 ≤ rec.endTime st.stepIdx := by
      intro c5 hc5m
      obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc5m
      cases el with
      | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC5Step] at hfel
      | objStep t opId p b bop br s0 s1 rt =>
        cases s0 <;> simp [isQrC5Step] at hfel
        rcases hfel with rfl
        obtain ⟨_, rec, hrec, hid, hp, hst, hend, _, _⟩ := hinv.trace.log_records _ hel
        obtain ⟨rec', hrec', hid', hp', hc', _⟩ := hlog_op _ hel
        have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrec' hrec (hid'.trans hid.symm)
        subst hreq
        exact ⟨rec', hrec', hid', hp', hc' trivial, hst, hend⟩
    have hwin_ex : ∃ w : Fin n, ∃ c5w ∈ st.log.filterMap isQrC5Step, c5w.2.2 = w ∧
        (∀ w0 : Fin n, consDecision st lastIdx = some w0 → w0 = w) ∧
        (consDecision st lastIdx = none →
          ∀ rec ∈ st.records, rec.opId = c5w.2.1 → rec.retInfo = none) := by
      rcases qr_find_max_decided st n (Nat.le_refl n) with hall | ⟨jStar, _, hjs, hmax⟩
      · refine ⟨c5First.2.2, c5First, hc5First_mem, rfl, ?_, ?_⟩
        · intro w0 hw0
          rw [hall lastIdx (by dsimp [lastIdx]; omega)] at hw0; cases hw0
        · intro _ rec hrec hid
          by_cases hri : rec.retInfo = none
          · exact hri
          · obtain ⟨⟨tEnd, r'⟩, hrie⟩ : ∃ p, rec.retInfo = some p := by
              cases h : rec.retInfo with
              | none => exact False.elim (hri h)
              | some p => exact ⟨p, rfl⟩
            obtain ⟨rec0, hrec0, hid0, _, hop0, _, _⟩ := hc5_rec c5First hc5First_mem
            have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrec hrec0 (hid.trans hid0.symm)
            subst hreq
            rcases hinv.rec_compete_ret rec hrec c5First.2.2 tEnd r' hop0 hrie with
              ⟨_, ⟨_, ⟨_, hdec⟩, _⟩ | ⟨_, _, hc2f | ⟨j0, c7, hc7m, _, _, _⟩⟩⟩
            · rw [hall _ (by dsimp [lastIdx]; omega)] at hdec; cases hdec
            · obtain ⟨_, hc2m, _, hc2id, hc2s⟩ := hc2f
              obtain ⟨c2a, hc2am, hc2aid, _, hc2an, _⟩ := hinv.c5_has_c2 c5First hc5First_mem
              have hceq := hnodup_proj_eq (fun x : ℕ × ℕ × Fin n × Option (Fin n) => x.2.1)
                _ hinv.c2_nodup_id c2a hc2am _ hc2m (hc2aid.trans (hid0.symm.trans hc2id.symm))
              rw [← hceq, hc2an] at hc2s; simp at hc2s
            · obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc7m
              cases el with
              | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC7Step] at hfel
              | objStep t' opId' p' b' bop' bresp' s0' s1' rt' =>
                cases s0' <;> simp [isQrC7Step] at hfel
                rename_i j'
                rcases hfel with ⟨rfl, rfl⟩
                have hcm : (t', opId', p', p', qrReadCons bresp') ∈
                    st.log.filterMap (isQrConsStep j') :=
                  List.mem_filterMap.2 ⟨_, hel, by simp [isQrConsStep]⟩
                have hresp := hinv.cons_steps_resp j' _ hcm
                have h2 := hresp.2
                rw [hresp.1, hall j' j'.isLt] at h2; simp at h2
      · obtain ⟨w, hdw⟩ : ∃ w, consDecision st jStar = some w := by
          cases h : consDecision st jStar with
          | none => rw [h] at hjs; simp at hjs
          | some w => exact ⟨w, rfl⟩
        obtain ⟨_, ⟨c5w, hc5wm, hc5wp⟩, _⟩ := hinv.cons_prefix_agree jStar w hdw
        refine ⟨w, c5w, hc5wm, hc5wp, ?_, ?_⟩
        · intro w0 hw0
          by_cases hlt : jStar.val < lastIdx.val
          · have heq := hmax lastIdx hlt (by dsimp [lastIdx]; omega)
            rw [heq] at hw0; cases hw0
          · have hjeq : jStar = lastIdx := Fin.ext (by
              have := jStar.isLt; change jStar.val = n - 1
              dsimp [lastIdx] at hlt; omega)
            rw [hjeq, hw0] at hdw; exact Option.some.inj hdw
        · intro hdl rec hrec hid
          by_cases hri : rec.retInfo = none
          · exact hri
          · exfalso
            obtain ⟨⟨tEnd, r'⟩, hrie⟩ : ∃ p, rec.retInfo = some p := by
              cases h : rec.retInfo with
              | none => exact False.elim (hri h)
              | some p => exact ⟨p, rfl⟩
            obtain ⟨rec0, hrec0, hid0, _, hop0, _, _⟩ := hc5_rec c5w hc5wm
            have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrec hrec0 (hid.trans hid0.symm)
            subst hreq
            rcases hinv.rec_compete_ret rec hrec w tEnd r' (hc5wp ▸ hop0) hrie with
              ⟨_, ⟨_, ⟨nPos, hdec⟩, _⟩ | ⟨_, _, hc2f | ⟨j0, c7, hc7m, _, hc7id, hc7ne⟩⟩⟩
            · have hlast_eq : (⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ : Fin n) = lastIdx := rfl
              rw [hlast_eq, hdl] at hdec; cases hdec
            · obtain ⟨_, hc2m, _, hc2id, hc2s⟩ := hc2f
              obtain ⟨c2a, hc2am, hc2aid, _, hc2an, _⟩ := hinv.c5_has_c2 c5w hc5wm
              have hceq := hnodup_proj_eq (fun x : ℕ × ℕ × Fin n × Option (Fin n) => x.2.1)
                _ hinv.c2_nodup_id c2a hc2am _ hc2m (hc2aid.trans (hid0.symm.trans hc2id.symm))
              rw [← hceq, hc2an] at hc2s; simp at hc2s
            · obtain ⟨c5', hc5'm, hc5'id, hc5'p, _⟩ := hinv.c7_in_c5 j0 c7 hc7m
              have hc5_eq := hc5_eq_of_id c5' hc5'm c5w hc5wm (hc5'id.trans (hc7id.trans hid))
              have hcp : c7.2.2.1 = w := by rw [← hc5'p, hc5_eq, hc5wp]
              obtain ⟨hle, _⟩ := hinv.c7_eligible j0 c7 hc7m
              rw [hcp] at hle
              obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc7m
              cases el with
              | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC7Step] at hfel
              | objStep t' opId' p' b' bop' bresp' s0' s1' rt' =>
                cases s0' <;> simp [isQrC7Step] at hfel
                rename_i j'
                rcases hfel with ⟨rfl, rfl⟩
                have hcm : (t', opId', p', p', qrReadCons bresp') ∈
                    st.log.filterMap (isQrConsStep j') :=
                  List.mem_filterMap.2 ⟨_, hel, by simp [isQrConsStep]⟩
                have hresp := hinv.cons_steps_resp j' _ hcm
                have hjle : j'.val ≤ jStar.val := by
                  by_contra hgt
                  have hne_none := hmax j' (Nat.lt_of_not_ge hgt) j'.isLt
                  have h2 := hresp.2
                  rw [hresp.1, hne_none] at h2; simp at h2
                have hdec0 := (hinv.cons_prefix_agree jStar w hdw).2.2 j' hle hjle
                rw [hdec0] at hresp
                exact hc7ne hresp.1
    obtain ⟨w, c5w, hc5wm, hc5wp, hdl_eq, hdl_none⟩ := hwin_ex
    obtain ⟨recW, hrecW, hrecW_id0, _, hrecW_op0, _, hrecW_end⟩ := hc5_rec c5w hc5wm
    let winId : ℕ := c5w.2.1
    have hrecW_id : recW.opId = winId := hrecW_id0
    have hrecW_op : recW.op = .compete w := hc5wp ▸ hrecW_op0
    have hq6_op : ∀ q6 ∈ st.log.filterMap isQrQ6Step,
        ∃ rec ∈ st.records, rec.opId = q6.2.1 ∧ rec.op = .query ∧
          rec.startTime < q6.1 ∧ q6.1 ≤ rec.endTime st.stepIdx ∧
          t0 < q6.1 ∧ rec.opId ≠ winId := by
      intro q6 hq6m
      obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hq6m
      cases el with
      | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ6Step] at hfel
      | objStep t opId p b bop br s0 s1 rt =>
        cases s0 <;> simp [isQrQ6Step] at hfel
        rcases hfel with rfl
        obtain ⟨_, rec, hrec, hid, _, hst, hend, _, _⟩ := hinv.trace.log_records _ hel
        obtain ⟨rec', hrec', hid', _, _, hq⟩ := hlog_op _ hel
        have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrec' hrec (hid'.trans hid.symm)
        subst hreq
        have hop_q : rec'.op = .query := hq trivial
        obtain ⟨i0, q2, hq2m, _, hq2r, hq2_lt⟩ := hinv.q6_has_q2_some _ hq6m
        obtain ⟨c5', hc5'm, _, hc5'_lt⟩ := hinv.q2_time_some q2 hq2m i0 hq2r
        have ht0_lt : t0 < t := Nat.lt_of_le_of_lt (ht0_min c5' hc5'm) (Nat.lt_trans hc5'_lt hq2_lt)
        have hne_w : rec'.opId ≠ winId := by
          intro heq
          have hrw := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrec' hrecW
            (heq.trans hrecW_id.symm)
          rw [hrw, hrecW_op] at hop_q; cases hop_q
        exact ⟨rec', hrec', hid', hop_q, hst, hend, ht0_lt, hne_w⟩
    let lpOfRec : OpRecord n (qrObjSpec r n) → Option (LPEntry (qrObjSpec r n)) := fun rec =>
      if rec.opId = winId then some ⟨t0, ⟨rec.opId, .compete w, .compete true⟩⟩
      else match (q6PassedSteps st).find? (fun y => decide (y.2.1 = rec.opId)) with
      | some q6 => some ⟨q6.1, ⟨rec.opId, .query, .query (some w)⟩⟩
      | none => match rec.retInfo with
        | none => none
        | some p0 => match rec.op with
          | .compete p => some ⟨p0.1, ⟨rec.opId, .compete p, .compete false⟩⟩
          | .query => some ⟨p0.1, ⟨rec.opId, .query, .query none⟩⟩
    let lps : List (LPEntry (qrObjSpec r n)) := st.records.filterMap lpOfRec
    have hnd_id : (lps.map (fun x => x.entry.opId)).Nodup := by
      have hsub : ∀ (recs : List (OpRecord n (qrObjSpec r n))),
          (recs.map OpRecord.opId).Nodup →
          ((recs.filterMap lpOfRec).map (fun x => x.entry.opId)).Nodup := by
        intro recs hnd
        induction recs with
        | nil => exact List.nodup_nil
        | cons rec rest ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          have hih := ih hnd.2
          dsimp only [List.filterMap_cons]
          cases hfx : lpOfRec rec with
          | none => exact hih
          | some x =>
            have hxid : x.entry.opId = rec.opId := by
              dsimp only [lpOfRec] at hfx
              by_cases hw : rec.opId = winId
              · simp [hw] at hfx; rcases hfx with rfl; exact hw.symm
              · simp only [hw, ↓reduceIte] at hfx
                cases hqf : (q6PassedSteps st).find? (fun y => decide (y.2.1 = rec.opId)) with
                | some q6 => rw [hqf] at hfx; cases hfx; rfl
                | none =>
                  rw [hqf] at hfx
                  cases hri : rec.retInfo with
                  | none => rw [hri] at hfx; cases hfx
                  | some p0 =>
                    rw [hri] at hfx
                    cases hop : rec.op <;> (rw [hop] at hfx; cases hfx; rfl)
            rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => hnd.1 ?_, hih⟩
            rw [List.mem_map] at hm
            rcases hm with ⟨y, hy, hyid⟩
            obtain ⟨rec', hrec', hfy⟩ := List.mem_filterMap.1 hy
            have hyid' : y.entry.opId = rec'.opId := by
              dsimp only [lpOfRec] at hfy
              by_cases hw : rec'.opId = winId
              · simp [hw] at hfy; rcases hfy with rfl; exact hw.symm
              · simp only [hw, ↓reduceIte] at hfy
                cases hqf : (q6PassedSteps st).find? (fun y => decide (y.2.1 = rec'.opId)) with
                | some q6 => rw [hqf] at hfy; cases hfy; rfl
                | none =>
                  rw [hqf] at hfy
                  cases hri : rec'.retInfo with
                  | none => rw [hri] at hfy; cases hfy
                  | some p0 =>
                    rw [hri] at hfy
                    cases hop : rec'.op <;> (rw [hop] at hfy; cases hfy; rfl)
            have hid_eq : rec'.opId = rec.opId := hyid'.symm.trans (hyid.trans hxid)
            exact hid_eq ▸ List.mem_map_of_mem hrec'
      exact hsub st.records hinv.trace.records_nodup
    have hx_info : ∀ x ∈ lps, ∃ rec ∈ st.records, lpOfRec rec = some x ∧
        x.entry.opId = rec.opId ∧ x.entry.op = rec.op ∧
        (∀ t rv, rec.retInfo = some (t, rv) → x.entry.resp = rv) ∧
        rec.startTime ≤ x.lp ∧ x.lp ≤ rec.endTime sched.length ∧
        (∃ el ∈ st.log, el.stepIdx = x.lp ∧
          ((x.entry.opId = winId ∧
              ∃ t opId p b bop br s1 rt, el = .objStep t opId p b bop br .cWriteGate s1 rt) ∨
           (x.entry.opId ≠ winId ∧
              ∃ t p b bop br s0 s1 rt, el = .objStep t rec.opId p b bop br s0 s1 rt ∧
                (match s0 with | .cWriteGate => False | _ => True)))) ∧
        (x.entry.opId = winId → x.lp = t0 ∧ x.entry.op = .compete w ∧ x.entry.resp = .compete true) ∧
        (x.lp < t0 → x.entry.op = .query ∧ x.entry.resp = .query none) ∧
        (t0 < x.lp →
          ((∃ p, x.entry.op = .compete p) ∧ x.entry.resp = .compete false) ∨
          (x.entry.op = .query ∧ x.entry.resp = .query (some w) ∧
            x.entry.opId ∈ (q6PassedSteps st).map (·.2.1)) ∨
          (x.entry.op = .query ∧ x.entry.resp = .query none ∧
            (q6PassedSteps st).length = r ∧ ∀ y ∈ q6PassedSteps st, y.1 < x.lp)) := by
      intro x hx
      obtain ⟨rec, hrec, hfx⟩ := List.mem_filterMap.1 hx
      by_cases hwid : rec.opId = winId
      · dsimp only [lpOfRec] at hfx
        rw [ite_eq_left hwid, Option.some.injEq] at hfx
        subst hfx
        have hreq : rec = recW :=
          opRecord_eq_of_opId_eq hinv.trace.records_nodup hrec hrecW (hwid.trans hrecW_id.symm)
        subst rec
        obtain ⟨c2p, hc2pm, hc2pid, _, hc2pn, _⟩ := hinv.c5_has_c2 c5w hc5wm
        have hc2_lt_t0 : c2p.1 < t0 := hinv.c2_time_none c2p hc2pm hc2pn c5First hc5First_mem
        obtain ⟨e2, he2, hfe2⟩ := List.mem_filterMap.1 hc2pm
        have hst_lt_c2 : recW.startTime < c2p.1 := by
          cases e2 with
          | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC2Step] at hfe2
          | objStep _ _ _ _ _ _ s0 _ _ =>
            cases s0 <;> simp [isQrC2Step] at hfe2
            rcases hfe2 with rfl
            obtain ⟨_, rec', hrec', hid', _, hst, _, _, _⟩ := hinv.trace.log_records _ he2
            have heq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrec' hrecW
              (hid'.trans (hc2pid.trans hrecW_id.symm))
            rw [heq] at hst; exact hst
        have ht0_le_end : t0 ≤ recW.endTime sched.length := by
          have ht0w := ht0_min c5w hc5wm
          have hle' : c5w.1 ≤ recW.endTime st.stepIdx := hrecW_end
          rw [hlen] at hle'
          exact Nat.le_trans ht0w hle'
        refine ⟨recW, hrecW, by dsimp only [lpOfRec]; rw [ite_eq_left hwid], rfl, hrecW_op.symm,
          fun t rv hri => ?_, Nat.le_of_lt (Nat.lt_trans hst_lt_c2 hc2_lt_t0), ht0_le_end,
          ?_, ?_, ?_, ?_⟩
        · cases hdl : consDecision st lastIdx with
          | none =>
            exfalso
            have hnone := hdl_none hdl recW hrecW hrecW_id
            rw [hnone] at hri; cases hri
          | some w0 =>
            have hw0eq := hdl_eq w0 hdl
            subst w0
            rcases hinv.rec_compete_ret recW hrecW w t rv hrecW_op hri with
              ⟨_, ⟨hr_true, _, _, _⟩ | ⟨_, _, hc2f | ⟨j0, c7, hc7m, _, hc7id, hc7ne⟩⟩⟩
            · exact hr_true.symm
            · exfalso
              obtain ⟨_, hc2m, _, hc2id, hc2r⟩ := hc2f
              obtain ⟨c2a, hc2am, hc2aid, _, hc2an, _⟩ := hinv.c5_has_c2 c5w hc5wm
              have hceq := hnodup_proj_eq (fun x : ℕ × ℕ × Fin n × Option (Fin n) => x.2.1)
                _ hinv.c2_nodup_id c2a hc2am _ hc2m
                (hc2aid.trans (hrecW_id.symm.trans hc2id.symm))
              rw [← hceq, hc2an] at hc2r; simp at hc2r
            · exfalso
              obtain ⟨c5', hc5'm, hc5'id, hc5'p, _⟩ := hinv.c7_in_c5 j0 c7 hc7m
              have hc5_eq := hc5_eq_of_id c5' hc5'm c5w hc5wm (hc5'id.trans (hc7id.trans hrecW_id))
              have hcp : c7.2.2.1 = w := by rw [← hc5'p, hc5_eq, hc5wp]
              obtain ⟨hle, _⟩ := hinv.c7_eligible j0 c7 hc7m
              rw [hcp] at hle
              have hlast : j0.val ≤ lastIdx.val := by
                have := j0.isLt; dsimp [lastIdx]; omega
              have hdec0 := (hinv.cons_prefix_agree lastIdx w hdl).2.2 j0 hle hlast
              obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc7m
              cases el with
              | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC7Step] at hfel
              | objStep t' opId' p' b' bop' bresp' s0' s1' rt' =>
                cases s0' <;> simp [isQrC7Step] at hfel
                rename_i j'
                rcases hfel with ⟨rfl, rfl⟩
                have hcm : (t', opId', p', p', qrReadCons bresp') ∈
                    st.log.filterMap (isQrConsStep j') :=
                  List.mem_filterMap.2 ⟨_, hel, by simp [isQrConsStep]⟩
                have hresp := (hinv.cons_steps_resp j' _ hcm).1
                rw [hdec0] at hresp
                exact hc7ne hresp
        · obtain ⟨el, hel, hst0, p, b, bop, br, s1, rt, rfl⟩ := hc5First_obj
          exact ⟨_, hel, rfl, Or.inl ⟨hrecW_id, t0, _, p, b, bop, br, s1, rt, rfl⟩⟩
        · intro _; exact ⟨rfl, rfl, rfl⟩
        · intro hlt; exact False.elim (Nat.lt_irrefl t0 hlt)
        · intro hlt; exact False.elim (Nat.lt_irrefl t0 hlt)
      · dsimp only [lpOfRec] at hfx
        simp only [hwid, ↓reduceIte] at hfx
        cases hqf : (q6PassedSteps st).find? (fun y => decide (y.2.1 = rec.opId)) with
        | some q6 =>
          rw [hqf] at hfx
          cases hfx
          have hq6_pass : q6 ∈ q6PassedSteps st :=
            List.mem_of_find?_eq_some hqf
          have hq6_dec : q6.2.1 = rec.opId := by
            have := List.find?_some hqf
            simpa using this
          have hq6_filt := List.mem_filter.1 hq6_pass
          have hq6_mem : q6 ∈ st.log.filterMap isQrQ6Step := hq6_filt.1
          have hq6_le : q6.2.2.2 ≤ r := of_decide_eq_true hq6_filt.2
          obtain ⟨rec', hrec', hid', hop', hst', hle', ht0_lt, _⟩ := hq6_op q6 hq6_mem
          have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrec hrec'
            (hq6_dec.symm.trans hid'.symm)
          subst hreq
          obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hq6_mem
          have hlog_q6 : ∃ t p b bop br i0 s1 rt,
              el = .objStep t rec.opId p b bop br (.qFai i0) s1 rt ∧ t = q6.1 := by
            cases el with
            | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ6Step] at hfel
            | objStep t opId p b bop br s0 s1 rt =>
              cases s0 <;> simp [isQrQ6Step] at hfel
              rename_i i0
              rcases hfel with rfl
              exact ⟨t, p, b, bop, br, i0, s1, rt, by rw [← hq6_dec], rfl⟩
          obtain ⟨t', p', b', bop', br', i0', s1', rt', rfl, rfl⟩ := hlog_q6
          refine ⟨rec, hrec, by simp [lpOfRec, hwid, hqf], rfl, hop'.symm, fun t rv hri => ?_,
            Nat.le_of_lt hst', hlen ▸ hle', ?_, fun heq => False.elim (hwid heq),
            fun hlt => False.elim (by dsimp only at hlt; omega), fun _ => ?_⟩
          · rcases hinv.rec_query_ret rec hrec t rv hop' hri with
              ⟨w', hw', ⟨_, hdec⟩, _⟩ | ⟨_, hdisj⟩
            · have hw_eq := hdl_eq w' hdec
              subst hw_eq; exact hw'.symm
            · exfalso
              rcases hdisj with ⟨q2', hq2'm, _, hq2'id, hq2'n⟩ | ⟨q6', hq6'm, _, hq6'id, hq6'gt⟩
              · obtain ⟨i0'', q2'', hq2''m, hq2''id, hq2''r, _⟩ := hinv.q6_has_q2_some q6 hq6_mem
                have hq2eq := hq2_eq_of_id q2'' hq2''m q2' hq2'm
                  (hq2''id.trans (hq6_dec.trans hq2'id.symm))
                rw [← hq2eq, hq2''r] at hq2'n; cases hq2'n
              · have hq6eq := hq6_eq_of_id q6 hq6_mem q6' hq6'm
                  (hq6_dec.trans hq6'id.symm)
                rw [← hq6eq] at hq6'gt; omega
          · exact ⟨_, hel, rfl, Or.inr ⟨hwid, q6.1, p', b', bop', br', .qFai i0', s1', rt', rfl, trivial⟩⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl, List.mem_map.2 ⟨q6, hq6_pass, hq6_dec⟩⟩)
        | none =>
          rw [hqf] at hfx
          cases hri : rec.retInfo with
          | none => rw [hri] at hfx; cases hfx
          | some p0 =>
            rw [hri] at hfx
            obtain ⟨_, _, _, hrb⟩ := hinv.trace.records_bounds rec hrec
            obtain ⟨hst_lt, hpend⟩ := hrb p0.1 p0.2 hri
            have hend_eq : p0.1 = rec.endTime sched.length := by
              dsimp only [OpRecord.endTime]; rw [hri]
            cases hop : rec.op with
            | compete pid =>
              rw [hop] at hfx; cases hfx
              obtain ⟨hp_eq, hdisj⟩ := hinv.rec_compete_ret rec hrec pid p0.1 p0.2 hop hri
              rcases hdisj with ⟨_, ⟨_, hdl⟩, c5', hc5'm, hc5'id, hc5'p, _⟩ |
                ⟨hc_resp, ⟨c5', hc5'm, hc5'lt⟩, hc_ev⟩
              · exfalso
                have hpid_w := hdl_eq pid hdl
                subst hpid_w
                have hc5_eq := hc5_eq_of_proc c5' hc5'm c5w hc5wm (hc5'p.trans hc5wp.symm)
                rw [hc5_eq] at hc5'id
                exact hwid (hc5'id.symm)
              · have ht0_lt : t0 < p0.1 := Nat.lt_of_le_of_lt (ht0_min c5' hc5'm) hc5'lt
                have he_step : ∃ el ∈ st.log, el.stepIdx = p0.1 ∧
                    ∃ p b bop br s0 s1 rt, el = .objStep p0.1 rec.opId p b bop br s0 s1 rt ∧
                      (match s0 with | .cWriteGate => False | _ => True) := by
                  rcases hc_ev with ⟨c2, hc2m, hc2t, hc2id, _⟩ | ⟨j0, c7, hc7m, hc7t, hc7id, _⟩
                  · obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc2m
                    cases el with
                    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC2Step] at hfel
                    | objStep t opId p b bop br s0 s1 rt =>
                      cases s0 <;> simp [isQrC2Step] at hfel
                      rcases hfel with rfl
                      exact ⟨_, hel, hc2t, p, b, bop, br, (.cReadGate : QrCoreState n), s1, rt,
                        by dsimp only at hc2t hc2id; rw [hc2t, hc2id], trivial⟩
                  · obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc7m
                    cases el with
                    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC7Step] at hfel
                    | objStep t opId p b bop br s0 s1 rt =>
                      cases s0 <;> simp [isQrC7Step] at hfel
                      rename_i j'
                      rcases hfel with ⟨rfl, rfl⟩
                      exact ⟨_, hel, hc7t, p, b, bop, br, (.cLoop j' : QrCoreState n), s1, rt,
                        by dsimp only at hc7t hc7id; rw [hc7t, hc7id], trivial⟩
                obtain ⟨el, hel, hel_t, p', b', bop', br', s0', s1', rt', rfl, hs0_ok⟩ := he_step
                refine ⟨rec, hrec, by simp [lpOfRec, hwid, hqf, hri, hop], rfl, hop.symm,
                  fun t rv hri' => by rw [hri] at hri'; cases hri'; exact hc_resp.symm,
                  Nat.le_of_lt hst_lt, by rw [hend_eq],
                  ⟨_, hel, hel_t, Or.inr ⟨hwid, p0.1, p', b', bop', br', s0', s1', rt', rfl, hs0_ok⟩⟩,
                  fun heq => False.elim (hwid heq), fun hlt => False.elim (by dsimp only at hlt; omega),
                  fun _ => Or.inl ⟨⟨pid, rfl⟩, rfl⟩⟩
            | query =>
              rw [hop] at hfx; cases hfx
              rcases hinv.rec_query_ret rec hrec p0.1 p0.2 hop hri with
                ⟨w', _, _, q6, hq6m, hq6id, hq6le, _⟩ | ⟨hq_resp, hqdisj⟩
              · exfalso
                have hq6_in : q6 ∈ q6PassedSteps st :=
                  List.mem_filter.2 ⟨hq6m, by simpa using hq6le⟩
                have hnot := List.find?_eq_none.1 hqf q6 hq6_in
                simp [hq6id] at hnot
              · rcases hqdisj with ⟨q2, hq2m, hq2t, hq2id, hq2n⟩ | ⟨q6, hq6m, hq6t, hq6id, hq6gt⟩
                · have hlt_t0 : p0.1 < t0 := by
                    rw [← hq2t]
                    exact hinv.q2_time_none q2 hq2m hq2n c5First hc5First_mem
                  obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hq2m
                  have hel_eq : ∃ p b bop br s1 rt,
                      el = .objStep p0.1 rec.opId p b bop br .qReadGate s1 rt := by
                    cases el with
                    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ2Step] at hfel
                    | objStep t opId p b bop br s0 s1 rt =>
                      cases s0 <;> simp [isQrQ2Step] at hfel
                      rcases hfel with rfl
                      exact ⟨p, b, bop, br, s1, rt,
                        by dsimp only at hq2t hq2id; rw [hq2t, hq2id]⟩
                  obtain ⟨p', b', bop', br', s1', rt', rfl⟩ := hel_eq
                  refine ⟨rec, hrec, by simp [lpOfRec, hwid, hqf, hri, hop], rfl, hop.symm,
                    fun t rv hri' => by rw [hri] at hri'; cases hri'; exact hq_resp.symm,
                    Nat.le_of_lt hst_lt, by rw [hend_eq],
                    ⟨_, hel, rfl, Or.inr ⟨hwid, p0.1, p', b', bop', br', .qReadGate, s1', rt',
                      rfl, trivial⟩⟩,
                    fun heq => False.elim (hwid heq), fun _ => ⟨rfl, rfl⟩,
                    fun hlt => False.elim (by dsimp only at hlt; omega)⟩
                · obtain ⟨rec', hrec', hid', _, _, _, ht0_lt, _⟩ := hq6_op q6 hq6m
                  have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrec hrec'
                    (hq6id.symm.trans hid'.symm)
                  subst hreq
                  obtain ⟨hfull_len, hfull_lt⟩ := hinv.q6_failed_full q6 hq6m hq6gt
                  obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hq6m
                  have hel_eq : ∃ p b bop br i0 s1 rt,
                      el = .objStep p0.1 rec.opId p b bop br (.qFai i0) s1 rt := by
                    cases el with
                    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ6Step] at hfel
                    | objStep t opId p b bop br s0 s1 rt =>
                      cases s0 <;> simp [isQrQ6Step] at hfel
                      rename_i i0
                      rcases hfel with rfl
                      exact ⟨p, b, bop, br, i0, s1, rt,
                        by dsimp only at hq6t hq6id; rw [hq6t, hq6id]⟩
                  obtain ⟨p', b', bop', br', i0', s1', rt', rfl⟩ := hel_eq
                  refine ⟨rec, hrec, by simp [lpOfRec, hwid, hqf, hri, hop], rfl, hop.symm,
                    fun t rv hri' => by rw [hri] at hri'; cases hri'; exact hq_resp.symm,
                    Nat.le_of_lt hst_lt, by rw [hend_eq],
                    ⟨_, hel, rfl, Or.inr ⟨hwid, p0.1, p', b', bop', br', .qFai i0', s1', rt',
                      rfl, trivial⟩⟩,
                    fun heq => False.elim (hwid heq),
                    fun hlt => False.elim (by dsimp only at hlt; rw [← hq6t] at hlt; omega),
                    fun _ => Or.inr (Or.inr ⟨rfl, rfl, hfull_len, fun y hy => hq6t ▸ hfull_lt y hy⟩)⟩
    have hnd_lp : (lps.map LPEntry.lp).Nodup := by
      have hinj : ∀ x ∈ lps, ∀ y ∈ lps, x.lp = y.lp → x = y := by
        intro x hx y hy hxy
        obtain ⟨rx, hrx, hfx, hxid, _, _, _, _, ⟨ex, hex, hext, hxcat⟩, _, _, _⟩ := hx_info x hx
        obtain ⟨ry, hry, hfy, hyid, _, _, _, _, ⟨ey, hey, heyt, hycat⟩, _, _, _⟩ := hx_info y hy
        have he_eq := log_stepIdx_eq_of_mem hinv.trace hex hey
          (hext.trans (hxy.trans heyt.symm))
        subst he_eq
        rcases hxcat with ⟨hxw, t1, op1, p1, b1, bop1, br1, s1, rt1, rfl⟩ |
            ⟨hxnw, t1, p1, b1, bop1, br1, s01, s11, rt1, rfl, hs1ok⟩ <;>
        rcases hycat with ⟨hyw, t2, op2, p2, b2, bop2, br2, s2, rt2, he2⟩ |
            ⟨hynw, t2, p2, b2, bop2, br2, s02, s12, rt2, he2, hs2ok⟩
        · have hid_eq : rx.opId = ry.opId := by rw [← hxid, hxw, ← hyid, hyw]
          have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrx hry hid_eq
          subst hreq; rw [hfx] at hfy; exact Option.some.inj hfy
        · cases he2; exact False.elim hs2ok
        · cases he2; exact False.elim hs1ok
        · obtain ⟨_, hid_eq, _⟩ := StepLog.objStep.inj he2
          have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrx hry hid_eq
          subst hreq; rw [hfx] at hfy; exact Option.some.inj hfy
      have huniq : ∀ (xs : List (LPEntry (qrObjSpec r n))),
          (xs.map (fun x => x.entry.opId)).Nodup →
          (∀ x ∈ xs, ∀ y ∈ xs, x.lp = y.lp → x = y) →
          (xs.map LPEntry.lp).Nodup := by
        intro xs hid hin
        induction xs with
        | nil => exact List.nodup_nil
        | cons x rest ih =>
          rw [List.map_cons, List.nodup_cons] at hid ⊢
          refine ⟨fun hm => hid.1 ?_,
            ih hid.2 (fun a ha b hb => hin a (List.mem_cons_of_mem x ha)
              b (List.mem_cons_of_mem x hb))⟩
          rw [List.mem_map] at hm
          rcases hm with ⟨y, hy, hly⟩
          have heq := hin x List.mem_cons_self y (List.mem_cons_of_mem x hy) hly.symm
          subst heq; exact List.mem_map_of_mem hy
      exact huniq lps hnd_id hinj
    have hbounds : ∀ x ∈ lps, ∃ rec ∈ st.records,
        x.entry.opId = rec.opId ∧ x.entry.op = rec.op ∧
        (∀ t rv, rec.retInfo = some (t, rv) → x.entry.resp = rv) ∧
        rec.startTime ≤ x.lp ∧ x.lp ≤ rec.endTime sched.length := by
      intro x hx
      obtain ⟨rec, hrec, _, h1, h2, h3, h4, h5, _, _, _, _⟩ := hx_info x hx
      exact ⟨rec, hrec, h1, h2, h3, h4, h5⟩
    have hcompl : ∀ rec ∈ st.records, rec.retInfo.isSome →
        rec.opId ∈ lps.map (fun x => x.entry.opId) := by
      intro rec hrec his
      by_cases hwid : rec.opId = winId
      · exact List.mem_map.2 ⟨⟨t0, ⟨rec.opId, .compete w, .compete true⟩⟩,
          List.mem_filterMap.2 ⟨rec, hrec, by simp [lpOfRec, hwid]⟩, rfl⟩
      · cases hfx : lpOfRec rec with
        | some x =>
          have hid : x.entry.opId = rec.opId := by
            obtain ⟨rec', _, _, h1, _⟩ := hx_info x (List.mem_filterMap.2 ⟨rec, hrec, hfx⟩)
            dsimp only [lpOfRec] at hfx
            simp only [hwid, ↓reduceIte] at hfx
            cases hqf : (q6PassedSteps st).find? (fun y => decide (y.2.1 = rec.opId)) with
            | some q6 => rw [hqf] at hfx; cases hfx; rfl
            | none =>
              rw [hqf] at hfx
              cases hri : rec.retInfo with
              | none => rw [hri] at hfx; cases hfx
              | some p0 =>
                rw [hri] at hfx
                cases hop : rec.op <;> (rw [hop] at hfx; cases hfx; rfl)
          exact List.mem_map.2 ⟨x, List.mem_filterMap.2 ⟨rec, hrec, hfx⟩, hid⟩
        | none =>
          dsimp only [lpOfRec] at hfx
          simp only [hwid, ↓reduceIte] at hfx
          cases hqf : (q6PassedSteps st).find? (fun y => decide (y.2.1 = rec.opId)) with
          | some q6 => rw [hqf] at hfx; cases hfx
          | none =>
            rw [hqf] at hfx
            cases hri : rec.retInfo with
            | none => rw [hri] at his; simp at his
            | some p0 =>
              rw [hri] at hfx
              cases hop : rec.op <;> (rw [hop] at hfx; cases hfx)
    let sorted := sortByKey LPEntry.lp lps
    refine ⟨sorted.map LPEntry.entry, isLinearization_of_lp (qrObjSpec r n) sched.length
      st.records lps hinv.trace.records_nodup hnd_id hnd_lp hbounds hcompl ?_⟩
    let winLP : LPEntry (qrObjSpec r n) := ⟨t0, ⟨recW.opId, .compete w, .compete true⟩⟩
    have hwin_in_lps : winLP ∈ lps :=
      List.mem_filterMap.2 ⟨recW, hrecW, by dsimp only [lpOfRec, winLP]; rw [ite_eq_left hrecW_id]⟩
    have hwin_in_sorted : winLP ∈ sorted := (mem_sortByKey LPEntry.lp winLP lps).2 hwin_in_lps
    have hpair_s : List.Pairwise (fun a b : LPEntry (qrObjSpec r n) => a.lp ≤ b.lp) sorted :=
      pairwise_sortByKey LPEntry.lp lps
    have hnd_lp_s : (sorted.map LPEntry.lp).Nodup :=
      nodup_map_sortByKey LPEntry.lp LPEntry.lp lps hnd_lp
    have hnd_id_s : (sorted.map (fun x => x.entry.opId)).Nodup :=
      nodup_map_sortByKey LPEntry.lp (fun x => x.entry.opId) lps hnd_id
    obtain ⟨preLP, postLP, hsplit, hpre_lt, hpost_gt⟩ :=
      sortByKey_split_at_t0 LPEntry.lp t0 sorted hpair_s winLP hwin_in_sorted rfl hnd_lp_s
    have hsorted_eq : sorted.map LPEntry.entry =
        preLP.map LPEntry.entry ++ winLP.entry :: postLP.map LPEntry.entry := by
      rw [hsplit, List.map_append, List.map_cons]
    rw [hsorted_eq]
    have hmem_s : ∀ x, x ∈ sorted → x ∈ lps := fun x hx => (mem_sortByKey LPEntry.lp x lps).1 hx
    apply validSeqHistory_qr_with_winner r n w _ _ winLP.entry ⟨rfl, rfl⟩
    · intro e he
      rcases List.mem_map.1 he with ⟨x, hx, rfl⟩
      have hxs := hmem_s x (by rw [hsplit]; exact List.mem_append_left _ hx)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hpre, _⟩ := hx_info x hxs
      exact hpre (hpre_lt x hx)
    · intro e he
      rcases List.mem_map.1 he with ⟨x, hx, rfl⟩
      have hxs := hmem_s x (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpost⟩ := hx_info x hxs
      rcases hpost (hpost_gt x hx) with h1 | ⟨h2a, h2b, _⟩ | ⟨h3a, h3b, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨h3a, h3b⟩)
    · have hnd_post_id : (postLP.map (fun x => x.entry.opId)).Nodup := by
        rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd_id_s
        exact hnd_id_s.2.1.2
      let filt := postLP.filter (fun x => isQrSomeResp x.entry.resp)
      have hfilt_len : (postLP.map LPEntry.entry |>.filter
          (fun e => isQrSomeResp e.resp)).length = filt.length := by
        simp [filt, List.filter_map, Function.comp_def]
      rw [hfilt_len]
      have hnd_filt : (filt.map (fun x => x.entry.opId)).Nodup :=
        nodup_map_filter (fun x => x.entry.opId) (fun x => isQrSomeResp x.entry.resp)
          postLP hnd_post_id
      have hsub_q6 : ∀ id ∈ filt.map (fun x => x.entry.opId),
          id ∈ (q6PassedSteps st).map (·.2.1) := by
        intro id hid
        rcases List.mem_map.1 hid with ⟨x, hx, rfl⟩
        have hxf := List.mem_filter.1 hx
        have hxs := hmem_s x (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hxf.1))
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpost⟩ := hx_info x hxs
        rcases hpost (hpost_gt x hxf.1) with ⟨_, hrf⟩ | ⟨_, _, hin⟩ | ⟨_, hrn, _⟩
        · have heq := hxf.2; rw [hrf] at heq; cases heq
        · exact hin
        · have heq := hxf.2; rw [hrn] at heq; cases heq
      have hnodup_len := nodup_card_le_map (filt.map (fun x => x.entry.opId))
        (q6PassedSteps st) (·.2.1) hnd_filt hsub_q6
      rw [List.length_map] at hnodup_len
      exact le_trans hnodup_len hinv.q6_passed_le
    · intro xs ys e hpost_eq he_op he_resp
      have hxs_map : ∀ {α β : Type} (f : α → β) (l : List α) (as bs : List β) (b : β),
          l.map f = as ++ b :: bs →
          ∃ la lb : List α, ∃ a : α,
            l = la ++ a :: lb ∧ la.map f = as ∧ f a = b ∧ lb.map f = bs := by
        intro α β f l
        induction l with
        | nil => intro as _ _ h; simp at h
        | cons a ls ih =>
          intro as bs b h
          cases as with
          | nil =>
            rw [List.nil_append, List.map_cons] at h
            cases h
            exact ⟨[], ls, a, rfl, rfl, rfl, rfl⟩
          | cons a' as' =>
            rw [List.cons_append, List.map_cons] at h
            have ⟨ha_eq, hrest⟩ := List.cons.inj h
            obtain ⟨la, lb, a0, hl, hla, ha0, hlb⟩ := ih as' bs b hrest
            exact ⟨a :: la, lb, a0, congrArg (a :: ·) hl, by simp [hla, ha_eq], ha0, hlb⟩
      obtain ⟨lx, ly, x0, hpost_split, hlx_map, hx0_eq, _⟩ := hxs_map LPEntry.entry postLP xs ys e hpost_eq
      have hx0_in : x0 ∈ lps := by
        apply hmem_s
        rw [hsplit, hpost_split]
        simp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpostx⟩ := hx_info x0 hx0_in
      have hx0_gt : t0 < x0.lp := hpost_gt x0 (by rw [hpost_split]; exact List.mem_append_right _ List.mem_cons_self)
      rcases hpostx hx0_gt with ⟨_, hrf⟩ | ⟨_, hrs, _⟩ | ⟨_, _, hq6_len, hq6_all_lt⟩
      · rw [← hx0_eq] at he_resp; rw [hrf] at he_resp; cases he_resp
      · rw [← hx0_eq] at he_resp; rw [hrs] at he_resp; cases he_resp
      · have hq6_in_lx : ∀ q6 ∈ q6PassedSteps st,
            ∃ z ∈ lx, z.entry.opId = q6.2.1 ∧ z.entry.resp = .query (some w) := by
          intro q6 hq6p
          have hq6_filt := List.mem_filter.1 hq6p
          obtain ⟨rec, hrec, hid, _, _, _, ht0_q6, hne_w⟩ := hq6_op q6 hq6_filt.1
          obtain ⟨q6', hq6'm⟩ : ∃ q6',
              (q6PassedSteps st).find? (fun y => decide (y.2.1 = rec.opId)) = some q6' := by
            cases h : (q6PassedSteps st).find? (fun y => decide (y.2.1 = rec.opId)) with
            | some q => exact ⟨q, rfl⟩
            | none =>
              have hnot := List.find?_eq_none.1 h q6 hq6p
              simp [hid] at hnot
          have hq6'eq : q6' = q6 := by
            have hq6'p := List.mem_of_find?_eq_some hq6'm
            have hq6'id : q6'.2.1 = rec.opId := by simpa using List.find?_some hq6'm
            exact hq6_eq_of_id q6' (List.mem_filter.1 hq6'p).1 q6 hq6_filt.1
              (hq6'id.trans hid)
          subst hq6'eq
          let z : LPEntry (qrObjSpec r n) := ⟨q6'.1, ⟨rec.opId, .query, .query (some w)⟩⟩
          have hz_lps : z ∈ lps :=
            List.mem_filterMap.2 ⟨rec, hrec, by simp [lpOfRec, hne_w, hq6'm, z]⟩
          have hz_sorted : z ∈ sorted := (mem_sortByKey LPEntry.lp z lps).2 hz_lps
          have hz_post : z ∈ postLP := by
            rw [hsplit] at hz_sorted
            rcases List.mem_append.1 hz_sorted with hpre | hrest
            · exfalso; have := hpre_lt z hpre; dsimp [z] at this; omega
            · rcases List.mem_cons.1 hrest with heqz | hpost
              · exfalso
                have heqlp := congrArg LPEntry.lp heqz
                dsimp [z, winLP] at heqlp; omega
              · exact hpost
          have hz_lx : z ∈ lx := by
            rw [hpost_split] at hz_post
            rcases List.mem_append.1 hz_post with hl | hrem
            · exact hl
            · exfalso
              have hpair_post : List.Pairwise (fun a b : LPEntry (qrObjSpec r n) => a.lp ≤ b.lp)
                  (lx ++ x0 :: ly) := by
                rw [← hpost_split]
                rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpair_s
                exact hpair_s.2.1.2
              have hpair_tail : List.Pairwise (fun a b : LPEntry (qrObjSpec r n) => a.lp ≤ b.lp)
                  (x0 :: ly) := (List.pairwise_append.1 hpair_post).2.1
              rw [List.pairwise_cons] at hpair_tail
              have hle : x0.lp ≤ z.lp := by
                rcases List.mem_cons.1 hrem with rfl | hly
                · exact Nat.le_refl _
                · exact hpair_tail.1 z hly
              have hlt := hq6_all_lt q6' hq6p
              dsimp [z] at hle; omega
          exact ⟨z, hz_lx, hid, rfl⟩
        have hnd_lx : (lx.map (fun x => x.entry.opId)).Nodup := by
          have hnd_p := hnd_id_s
          rw [hsplit, hpost_split, List.map_append, List.map_cons, List.nodup_append,
            List.nodup_cons, List.map_append, List.nodup_append] at hnd_p
          exact hnd_p.2.1.2.1
        let lxFilt := lx.filter (fun z => isQrSomeResp z.entry.resp)
        have hlen_filt_xs : (xs.filter (fun z => isQrSomeResp z.resp)).length =
            lxFilt.length := by
          rw [← hlx_map]; simp [lxFilt, List.filter_map, Function.comp_def]
        rw [hlen_filt_xs]
        have hnd_lxFilt : (lxFilt.map (fun z => z.entry.opId)).Nodup :=
          nodup_map_filter (fun z => z.entry.opId) (fun z => isQrSomeResp z.entry.resp)
            lx hnd_lx
        have hsub_ge : ∀ id ∈ (q6PassedSteps st).map (·.2.1),
            id ∈ lxFilt.map (fun z => z.entry.opId) := by
          intro id hid
          rcases List.mem_map.1 hid with ⟨q6, hq6p, rfl⟩
          obtain ⟨z, hz_lx, hzid, hzresp⟩ := hq6_in_lx q6 hq6p
          exact List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz_lx, by simp [hzresp, isQrSomeResp]⟩, hzid⟩
        have hsub_le : ∀ id ∈ lxFilt.map (fun z => z.entry.opId),
            id ∈ (q6PassedSteps st).map (·.2.1) := by
          intro id hid
          rcases List.mem_map.1 hid with ⟨z, hzf, rfl⟩
          have hz1 := List.mem_filter.1 hzf
          have hz_lps : z ∈ lps := by
            apply hmem_s; rw [hsplit, hpost_split]; simp [hz1.1]
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpostz⟩ := hx_info z hz_lps
          have hz_gt : t0 < z.lp :=
            hpost_gt z (by rw [hpost_split]; exact List.mem_append_left _ hz1.1)
          rcases hpostz hz_gt with ⟨_, hrf⟩ | ⟨_, _, hin⟩ | ⟨_, hrn, _⟩
          · have heq := hz1.2; rw [hrf] at heq; cases heq
          · exact hin
          · have heq := hz1.2; rw [hrn] at heq; cases heq
        have hnd_q6 : ((q6PassedSteps st).map (·.2.1)).Nodup :=
          nodup_map_filter (·.2.1) (fun x => x.2.2.2 ≤ r)
            (st.log.filterMap isQrQ6Step) hinv.q6_nodup_id
        have hge := nodup_card_le_map ((q6PassedSteps st).map (·.2.1))
          lxFilt (fun z => z.entry.opId) hnd_q6 hsub_ge
        have hle := nodup_card_le_map (lxFilt.map (fun z => z.entry.opId))
          (q6PassedSteps st) (·.2.1) hnd_lxFilt hsub_le
        simp only [List.length_map] at hge hle
        omega

private theorem qr_step_ne {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    {q0 u : Fin n} (huq : u ≠ q0) {inv0 : ActiveInv (qrImplCore r M n)} (hp0 : st.proc q0 = some inv0) :
    (stepTrace (qrImplCore r M n) st (.step q0)).proc u = st.proc u ∧
    (stepTrace (qrImplCore r M n) st (.step q0)).activeSteps u = st.activeSteps u := by
  cases hact0 : (qrImplCore r M n).nextAct q0 inv0.localSt with
  | none =>
    rw [stepTrace_step_none_act (qrImplCore r M n) st q0 inv0 hp0 hact0]
    cases (qrImplCore r M n).result ((qrImplCore r M n).stepLocal q0 inv0.localSt) <;>
      simp [Function.update, huq]
  | some act0 =>
    rw [stepTrace_step_some_act (qrImplCore r M n) st q0 inv0 hp0 act0.1 act0.2 hact0]
    cases (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj q0 inv0.localSt act0.1 _) <;>
      simp [Function.update, huq]

private theorem qr_step_some_self {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    {u : Fin n} {inv0 : ActiveInv (qrImplCore r M n)} (hp0 : st.proc u = some inv0)
    {act0 : (o : Fin (n + 2)) × (qrBaseObj r M n o).Op}
    (hact0 : (qrImplCore r M n).nextAct u inv0.localSt = some act0) :
    let resp := ((qrBaseObj r M n act0.1).spec (st.baseVal act0.1) act0.2).2
    let s' := (qrImplCore r M n).stepObj u inv0.localSt act0.1 resp
    ((qrImplCore r M n).result s' = none →
      (stepTrace (qrImplCore r M n) st (.step u)).proc u = some ⟨inv0.opId, inv0.op, s'⟩ ∧
      (stepTrace (qrImplCore r M n) st (.step u)).activeSteps u = st.activeSteps u + 1) ∧
    (∀ rv, (qrImplCore r M n).result s' = some rv →
      (stepTrace (qrImplCore r M n) st (.step u)).proc u = none) := by
  intro resp s'
  refine ⟨fun hret => ?_, fun rv hret => ?_⟩
  · rw [stepTrace_step_some_act (qrImplCore r M n) st u inv0 hp0 act0.1 act0.2 hact0]
    simp only [show (qrImplCore r M n).result ((qrImplCore r M n).stepObj u inv0.localSt act0.1
      ((qrBaseObj r M n act0.1).spec (st.baseVal act0.1) act0.2).2) = none from hret,
      Function.update_self]
    exact ⟨rfl, trivial⟩
  · rw [stepTrace_step_some_act (qrImplCore r M n) st u inv0 hp0 act0.1 act0.2 hact0]
    simp only [show (qrImplCore r M n).result ((qrImplCore r M n).stepObj u inv0.localSt act0.1
      ((qrBaseObj r M n act0.1).spec (st.baseVal act0.1) act0.2).2) = some rv from hret,
      Function.update_self]

/-- `qrImplCore r M n` is bounded wait-free with step bound `n + 2` per invocation. -/
theorem qrImplCore_boundedWaitFree (r M n : ℕ) :
    BoundedWaitFreeImpl (qrImplCore r M n) (validQrOp (n := n)) := by
  refine ⟨n + 2, fun sched hs p hact => ?_⟩
  have hmain : ∀ (sc : List (ImplAction n (qrObjSpec r n)))
      (st : ImplTraceState (qrImplCore r M n)),
      (∀ q inv, st.proc q = some inv →
        qrActiveNotDone (n := n) inv.localSt ∧
        qrLocalOpOk q inv.op inv.localSt ∧
        st.activeSteps q ≤ qrStateStage inv.localSt) →
      ValidScheduleFrom (qrImplCore r M n) (validQrOp (n := n)) st sc →
      ∀ q inv, (execTraceFrom (qrImplCore r M n) st sc).proc q = some inv →
        qrActiveNotDone (n := n) inv.localSt ∧
        qrLocalOpOk q inv.op inv.localSt ∧
        (execTraceFrom (qrImplCore r M n) st sc).activeSteps q ≤ qrStateStage inv.localSt := by
    intro sc
    induction sc with
    | nil => intro st h _ q inv hq; exact h q inv hq
    | cons a rest ih =>
      intro st h hv q inv' hq
      apply ih (stepTrace (qrImplCore r M n) st a) _ hv.2 q inv' hq
      intro u invu hu
      cases a with
      | invoke q0 op0 =>
        have hp0n : st.proc q0 = none := hv.1.1
        dsimp only [stepTrace] at hu ⊢
        rw [hp0n] at hu ⊢
        dsimp only at hu ⊢
        by_cases huq : u = q0
        · subst huq
          simp only [Function.update_self, Option.some.injEq] at hu; subst hu
          rw [show Function.update st.activeSteps u 0 u = 0 from by simp [Function.update_self]]
          have hval : validQrOp u op0 := hv.1.2
          cases op0 with
          | compete pid =>
            have hpeq : pid = u := hval
            subst hpeq; exact ⟨trivial, rfl, Nat.zero_le _⟩
          | query => exact ⟨trivial, rfl, Nat.zero_le _⟩
        · simp only [Function.update, huq, ↓reduceDIte] at hu
          rw [show Function.update st.activeSteps q0 0 u = st.activeSteps u from by
            simp [Function.update, huq]]
          exact h u invu hu
      | step q0 =>
        obtain ⟨inv0, hp0⟩ : ∃ inv0, st.proc q0 = some inv0 := by
          cases hpr : st.proc q0 with
          | none => have ha := hv.1; simp [ValidAction, hpr] at ha
          | some x => exact ⟨x, rfl⟩
        obtain ⟨hnd0, hok0, hle0⟩ := h q0 inv0 hp0
        by_cases huq : u = q0
        · subst huq
          cases hact0 : (qrImplCore r M n).nextAct u inv0.localSt with
          | none =>
            cases hs0 : (inv0.localSt : QrCoreState n) <;>
              (dsimp only [qrImplCore] at hact0; rw [hs0] at hact0; try cases hact0)
            dsimp only [qrActiveNotDone] at hnd0; rw [hs0] at hnd0; exact False.elim hnd0
          | some act0 =>
            have hs_self := qr_step_some_self st hp0 hact0
            cases hret : (qrImplCore r M n).result
                ((qrImplCore r M n).stepObj u inv0.localSt act0.1
                  ((qrBaseObj r M n act0.1).spec (st.baseVal act0.1) act0.2).2) with
            | some rv => rw [hs_self.2 rv hret] at hu; cases hu
            | none =>
              obtain ⟨hp_eq, has_eq⟩ := hs_self.1 hret
              rw [hp_eq] at hu; cases hu
              rw [has_eq]
              have hpr := qrStepObj_preserves u inv0.op inv0.localSt hnd0 hok0 act0.1 _ hret
              exact ⟨hpr.1, hpr.2.1, Nat.le_trans (Nat.succ_le_succ hle0) hpr.2.2⟩
        · obtain ⟨hp_eq, has_eq⟩ := qr_step_ne st huq hp0
          rw [hp_eq] at hu; rw [has_eq]
          exact h u invu hu
  cases hpr : (execTrace (qrImplCore r M n) sched).proc p with
  | none => rw [hpr] at hact; simp at hact
  | some inv =>
    have ⟨hnd, _, hle⟩ := hmain sched (initTraceState (qrImplCore r M n))
      (fun _ _ h => by simp [initTraceState] at h) hs p inv hpr
    exact lt_of_le_of_lt (le_trans hle (qrStateStage_le inv.localSt hnd)) (Nat.lt_succ_self _)

/-- `qrImplCore r M n` is a bounded wait-free linearizable implementation of `qrObjSpec r n`
whenever `r + 2 ≤ M`. -/
theorem qrImplCore_boundedWaitFreeLinImpl {r M n : ℕ} (hrM : r + 2 ≤ M) :
    BoundedWaitFreeLinImpl (qrImplCore r M n) (validQrOp (n := n)) where
  linearizable := qrImplCore_linearizable hrM
  boundedWaitFree := qrImplCore_boundedWaitFree r M n

end QrCoreProperties

/-! ## Section 4: Composed `Q_r` Implementation (`Q_0` Bootstrap) and Theorem 13 -/

section FullQrImplementation

private def qrTransportImpl {n num₁ num₂ : ℕ}
    {b₁ : Fin num₁ → ObjSpec} {b₂ : Fin num₂ → ObjSpec} {T₁ T₂ : ObjSpec}
    (I : ObjImpl n num₁ b₁ T₁)
    (hn : num₁ = num₂) (hb : ∀ j : Fin num₂, b₂ j = b₁ ⟨j.val, hn ▸ j.isLt⟩) (ht : T₁ = T₂) :
    ObjImpl n num₂ b₂ T₂ := by
  subst hn; subst ht
  have hbeq : b₁ = b₂ := funext fun j => (hb j).symm
  subst hbeq; exact I

private theorem qrTransportImpl_boundedWaitFreeLinImpl {n num₁ num₂ : ℕ}
    {b₁ : Fin num₁ → ObjSpec} {b₂ : Fin num₂ → ObjSpec} {T₁ T₂ : ObjSpec}
    (I : ObjImpl n num₁ b₁ T₁) (validOp : Fin n → T₁.Op → Prop)
    (hn : num₁ = num₂) (hb : ∀ j : Fin num₂, b₂ j = b₁ ⟨j.val, hn ▸ j.isLt⟩) (ht : T₁ = T₂)
    (hbwf : BoundedWaitFreeLinImpl I validOp) :
    BoundedWaitFreeLinImpl (qrTransportImpl I hn hb ht)
      (fun p op => validOp p (cast (congrArg ObjSpec.Op ht.symm) op)) := by
  subst hn; subst ht
  have hbeq : b₁ = b₂ := funext fun j => (hb j).symm
  subst hbeq
  simpa [qrTransportImpl] using hbwf

/-- Sub-implementation base counts for `qrImplZero`: `0` base objects for `count` (`Q_0` uses no
base objects when `r = 0`) and `1` for `cons[j]` and `gate`. -/
def qrZeroSubNum (n : ℕ) (b : Fin (n + 2)) : ℕ :=
  if b = qrCountIdx n then 0 else 1

/-- Sub-implementation base-object array for `qrImplZero`: every non-empty slot holds either an
`M`-consensus object (`b < n`) or the announce register (`b = n`). -/
def qrZeroSubBase (M n : ℕ) (b : Fin (n + 2)) : Fin (qrZeroSubNum n b) → ObjSpec :=
  fun _ => qrBaseObj 0 M n b

private def qrZeroSub (M n : ℕ) (b : Fin (n + 2)) :
    ObjImpl n (qrZeroSubNum n b) (qrZeroSubBase M n b) (qrBaseObj 0 M n b) :=
  if hb : b = qrCountIdx n then
    qrTransportImpl (cappedFAIImpl 0 n)
      (by symm; simp [qrZeroSubNum, hb])
      (fun j => False.elim (by
        have hj := j.isLt; simp [qrZeroSubNum, hb] at hj))
      ((hb ▸ qrBase_count_eq 0 M n).symm)
  else
    qrTransportImpl (idObjImpl n (qrBaseObj 0 M n b))
      (by symm; simp [qrZeroSubNum, hb])
      (fun _ => rfl) rfl

/-- Wait-free implementation `Q_0` built solely from `M`-consensus objects (`2 ≤ M`) and registers
by eliminating the vacuous `cappedFAIObjSpec 0` slot via `cappedFAIImpl 0 n`. -/
def qrImplZero (M n : ℕ) :
    ObjImpl n (flatSum (qrZeroSubNum n)) (flatBaseObj (qrZeroSubNum n) (qrZeroSubBase M n))
      (qrObjSpec 0 n) :=
  composeImpl (qrImplCore 0 M n) (qrZeroSubNum n) (qrZeroSubBase M n) (qrZeroSub M n)

/-- Every base object of `qrImplZero M n` is an `M`-consensus object or a register. -/
theorem qrImplZero_isConsOrReg (M n : ℕ) (idx : Fin (flatSum (qrZeroSubNum n))) :
    IsConsOrReg M (flatBaseObj (qrZeroSubNum n) (qrZeroSubBase M n) idx) := by
  have hmem : (flatUnpack idx).2.val < qrZeroSubNum n (flatUnpack idx).1 := (flatUnpack idx).2.isLt
  have hne : (flatUnpack idx).1 ≠ qrCountIdx n := by
    intro heq; simp [qrZeroSubNum, heq] at hmem
  change IsConsOrReg M (qrZeroSubBase M n (flatUnpack idx).1 (flatUnpack idx).2)
  dsimp only [qrZeroSubBase, qrBaseObj]
  by_cases hlt : (flatUnpack idx).1.val < n
  · simp [hlt]; exact Or.inr ⟨Fin n, rfl⟩
  · by_cases heq : (flatUnpack idx).1.val = n
    · simp [heq]; exact Or.inl ⟨Fin n, rfl⟩
    · exfalso; apply hne; exact Fin.ext (show (flatUnpack idx).1.val = n + 1 by
        have := (flatUnpack idx).1.isLt; omega)

/-- `qrImplZero M n` is a bounded wait-free linearizable implementation of `qrObjSpec 0 n`
whenever `2 ≤ M`. -/
theorem qrImplZero_boundedWaitFreeLinImpl (M n : ℕ) (hM : 2 ≤ M) :
    BoundedWaitFreeLinImpl (qrImplZero M n) (validQrOp (n := n)) := by
  apply composeImpl_boundedWaitFreeLinImpl (qrImplCore 0 M n) (qrZeroSubNum n)
    (qrZeroSubBase M n) (qrZeroSub M n) (validQrOp (n := n)) (fun _ _ _ => True)
    (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (qrImplCore_boundedWaitFreeLinImpl (by omega))
  intro b
  dsimp only [qrZeroSub]
  by_cases hb : b = qrCountIdx n
  · simp only [hb, ↓reduceDIte]
    exact qrTransportImpl_boundedWaitFreeLinImpl (cappedFAIImpl 0 n) (fun _ _ => True) _ _ _
      (cappedFAIImpl_boundedWaitFreeLinImpl 0 n)
  · simp only [hb, ↓reduceDIte]
    exact qrTransportImpl_boundedWaitFreeLinImpl (idObjImpl n (qrBaseObj 0 M n b))
      (fun _ _ => True) _ _ _ (idObjImpl_boundedWaitFreeLinImpl n (qrBaseObj 0 M n b) _)

/-- Full implementation of `cappedFAIObjSpec r` from `M`-consensus objects (`2 ≤ M`) and registers
obtained by composing `cappedFAIImpl r n` with `qrImplZero M n`. -/
def cappedFAIImplFull (r M n : ℕ) :
    ObjImpl n (flatSum (fun _ : Fin r => flatSum (qrZeroSubNum n)))
      (flatBaseObj (fun _ : Fin r => flatSum (qrZeroSubNum n))
        (fun _ => flatBaseObj (qrZeroSubNum n) (qrZeroSubBase M n)))
      (cappedFAIObjSpec r) :=
  composeImpl (cappedFAIImpl r n) (fun _ => flatSum (qrZeroSubNum n))
    (fun _ => flatBaseObj (qrZeroSubNum n) (qrZeroSubBase M n))
    (fun _ => qrImplZero M n)

/-- Every base object of `cappedFAIImplFull r M n` is an `M`-consensus object or a register. -/
theorem cappedFAIImplFull_isConsOrReg (r M n : ℕ)
    (idx : Fin (flatSum (fun _ : Fin r => flatSum (qrZeroSubNum n)))) :
    IsConsOrReg M (flatBaseObj (fun _ : Fin r => flatSum (qrZeroSubNum n))
      (fun _ => flatBaseObj (qrZeroSubNum n) (qrZeroSubBase M n)) idx) :=
  composeImpl_isConsOrReg (fun _ j => qrImplZero_isConsOrReg M n j) idx

/-- `cappedFAIImplFull r M n` is a bounded wait-free linearizable implementation of
`cappedFAIObjSpec r` whenever `2 ≤ M`. -/
theorem cappedFAIImplFull_boundedWaitFreeLinImpl (r M n : ℕ) (hM : 2 ≤ M) :
    BoundedWaitFreeLinImpl (cappedFAIImplFull r M n) (fun _ _ => True) := by
  apply composeImpl_boundedWaitFreeLinImpl (cappedFAIImpl r n)
    (fun _ => flatSum (qrZeroSubNum n))
    (fun _ => flatBaseObj (qrZeroSubNum n) (qrZeroSubBase M n))
    (fun _ => qrImplZero M n) (fun _ _ => True) (fun _ => validQrOp (n := n))
    (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) _
    (cappedFAIImpl_boundedWaitFreeLinImpl r n)
    (fun _ => qrImplZero_boundedWaitFreeLinImpl M n hM)
  intro p s b mop _ hna
  cases s with
  | run idx =>
    dsimp only [cappedFAIImpl] at hna
    by_cases hlt : idx < r
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hna
      have hmop : mop = .compete p := by cases hna; rfl
      rw [hmop]; rfl
    · simp [hlt] at hna
  | done _ => simp [cappedFAIImpl] at hna

/-- Sub-implementation base counts for the full `qrImpl`: `1` for each consensus/register slot
and the flattened count of `cappedFAIImplFull r M n` for `qrCountIdx n`. -/
def qrFullSubNum (r n : ℕ) (b : Fin (n + 2)) : ℕ :=
  if b = qrCountIdx n then flatSum (fun _ : Fin r => flatSum (qrZeroSubNum n)) else 1

/-- Sub-implementation base-object array for `qrImpl`. -/
def qrFullSubBase (r M n : ℕ) (b : Fin (n + 2)) : Fin (qrFullSubNum r n b) → ObjSpec :=
  if hb : b = qrCountIdx n then
    fun j =>
      flatBaseObj (fun _ : Fin r => flatSum (qrZeroSubNum n))
        (fun _ => flatBaseObj (qrZeroSubNum n) (qrZeroSubBase M n))
        ⟨j.val, by have := j.isLt; simp [qrFullSubNum, hb] at this; exact this⟩
  else
    fun _ => qrBaseObj r M n b

private def qrFullSub (r M n : ℕ) (b : Fin (n + 2)) :
    ObjImpl n (qrFullSubNum r n b) (qrFullSubBase r M n b) (qrBaseObj r M n b) :=
  if hb : b = qrCountIdx n then
    qrTransportImpl (cappedFAIImplFull r M n)
      (by symm; simp [qrFullSubNum, hb])
      (fun j => by simp [qrFullSubBase, hb])
      ((hb ▸ qrBase_count_eq r M n).symm)
  else
    qrTransportImpl (idObjImpl n (qrBaseObj r M n b))
      (by symm; simp [qrFullSubNum, hb])
      (fun j => by simp [qrFullSubBase, hb])
      rfl

/-- Full wait-free linearizable implementation of `Q_r` (`qrObjSpec r n`) on `n` processes using
only `M`-consensus objects (`r + 2 ≤ M`) and registers, with no external FAI primitive. -/
def qrImpl (r M n : ℕ) :
    ObjImpl n (flatSum (qrFullSubNum r n)) (flatBaseObj (qrFullSubNum r n) (qrFullSubBase r M n))
      (qrObjSpec r n) :=
  composeImpl (qrImplCore r M n) (qrFullSubNum r n) (qrFullSubBase r M n) (qrFullSub r M n)

/-- Every base object of `qrImpl r M n` is an `M`-consensus object or a register. -/
theorem qrImpl_isConsOrReg (r M n : ℕ) (idx : Fin (flatSum (qrFullSubNum r n))) :
    IsConsOrReg M (flatBaseObj (qrFullSubNum r n) (qrFullSubBase r M n) idx) := by
  have hb : ∀ (b : Fin (n + 2)) (j : Fin (qrFullSubNum r n b)),
      IsConsOrReg M (qrFullSubBase r M n b j) := by
    intro b j
    dsimp only [qrFullSubBase]
    by_cases hbc : b = qrCountIdx n
    · simp only [hbc, ↓reduceDIte]
      exact cappedFAIImplFull_isConsOrReg r M n _
    · simp only [hbc, ↓reduceDIte, qrBaseObj]
      by_cases hlt : b.val < n
      · simp [hlt]; exact Or.inr ⟨Fin n, rfl⟩
      · by_cases heq : b.val = n
        · simp [heq]; exact Or.inl ⟨Fin n, rfl⟩
        · exfalso; apply hbc; exact Fin.ext (show b.val = n + 1 by have := b.isLt; omega)
  exact composeImpl_isConsOrReg hb idx

/-- `qrImpl r M n` is a bounded wait-free linearizable implementation of `qrObjSpec r n`
whenever `r + 2 ≤ M`. -/
theorem qrImpl_boundedWaitFreeLinImpl {r M n : ℕ} (hrM : r + 2 ≤ M) :
    BoundedWaitFreeLinImpl (qrImpl r M n) (validQrOp (n := n)) := by
  apply composeImpl_boundedWaitFreeLinImpl (qrImplCore r M n) (qrFullSubNum r n)
    (qrFullSubBase r M n) (qrFullSub r M n) (validQrOp (n := n)) (fun _ _ _ => True)
    (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (qrImplCore_boundedWaitFreeLinImpl hrM)
  intro b
  dsimp only [qrFullSub]
  by_cases hb : b = qrCountIdx n
  · simp only [hb, ↓reduceDIte]
    exact qrTransportImpl_boundedWaitFreeLinImpl (cappedFAIImplFull r M n) (fun _ _ => True) _ _ _
      (cappedFAIImplFull_boundedWaitFreeLinImpl r M n (by omega))
  · simp only [hb, ↓reduceDIte]
    exact qrTransportImpl_boundedWaitFreeLinImpl (idObjImpl n (qrBaseObj r M n b))
      (fun _ _ => True) _ _ _ (idObjImpl_boundedWaitFreeLinImpl n (qrBaseObj r M n b) _)

/-- `qrImpl r M n` is a wait-free linearizable implementation of `qrObjSpec r n`
whenever `r + 2 ≤ M`. -/
theorem qrImpl_waitFreeLinImpl {r M n : ℕ} (hrM : r + 2 ≤ M) :
    WaitFreeLinImpl (qrImpl r M n) (validQrOp (n := n)) :=
  boundedWaitFreeLinImpl_implies_waitFreeLinImpl (qrImpl_boundedWaitFreeLinImpl hrM)

/-- Object specification predicate: `S` is either an atomic register or a `Q_r` object for `n`
processes (`qrObjSpec r n`). -/
def IsQrOrReg (r n : ℕ) (S : ObjSpec) : Prop :=
  (∃ V : Type, S = registerObjSpec V) ∨ S = qrObjSpec r n

/-- Upper bound for `Q_r` consensus power: `Q_r` objects and registers cannot solve wait-free
consensus for `n ≥ r + 3` processes (when invocations respect `validQrOp` on `Q_r`). -/
theorem not_waitFreeConsensus_qr_succ (r n numObj : ℕ) (hn : r + 3 ≤ n)
    (obj : Fin numObj → ObjSpec) (hobj : ∀ o : Fin numObj, IsQrOrReg r n (obj o))
    (A : DetAlgo n numObj obj Bool Bool)
    (hvalid : ∀ p s o (mop : (obj o).Op), A.nextAct p s = some ⟨o, mop⟩ →
      ∀ h : obj o = qrObjSpec r n, validQrOp p (cast (congrArg ObjSpec.Op h) mop)) :
    ¬ SolvesWaitFreeConsensus A := by
  classical
  let subNum : Fin numObj → ℕ := fun o =>
    if obj o = qrObjSpec r n then flatSum (qrFullSubNum r n) else 1
  let subBase : (o : Fin numObj) → Fin (subNum o) → ObjSpec := fun o =>
    if h : obj o = qrObjSpec r n then
      fun j => flatBaseObj (qrFullSubNum r n) (qrFullSubBase r (r + 2) n)
        ⟨j.val, by have := j.isLt; simp [subNum, h] at this; exact this⟩
    else fun _ => obj o
  let Sub : ∀ o : Fin numObj, ObjImpl n (subNum o) (subBase o) (obj o) := fun o =>
    if h : obj o = qrObjSpec r n then
      qrTransportImpl (qrImpl r (r + 2) n)
        (by symm; simp [subNum, h])
        (fun j => by simp [subBase, h]) h.symm
    else
      qrTransportImpl (idObjImpl n (obj o))
        (by symm; simp [subNum, h])
        (fun j => by simp [subBase, h]) rfl
  let validSubOp : ∀ o : Fin numObj, Fin n → (obj o).Op → Prop := fun o p mop =>
    ∀ h : obj o = qrObjSpec r n, validQrOp p (cast (congrArg ObjSpec.Op h) mop)
  have hsub_base : ∀ o j, IsConsOrReg (r + 2) (subBase o j) := by
    intro o j
    dsimp only [subBase]
    by_cases h : obj o = qrObjSpec r n
    · simp only [h, ↓reduceDIte]
      exact qrImpl_isConsOrReg r (r + 2) n _
    · simp only [h, ↓reduceDIte]
      rcases hobj o with hreg | hqr
      · exact Or.inl hreg
      · exact False.elim (h hqr)
  have hsub_bwf : ∀ o, BoundedWaitFreeLinImpl (Sub o) (validSubOp o) := by
    intro o
    dsimp only [Sub]
    by_cases h : obj o = qrObjSpec r n
    · simp only [h, ↓reduceDIte]
      have hbwf := qrTransportImpl_boundedWaitFreeLinImpl
        (num₂ := subNum o) (b₂ := subBase o) (T₂ := obj o)
        (qrImpl r (r + 2) n) (validQrOp (n := n))
        (by symm; simp [subNum, h])
        (fun j => by simp [subBase, h]) h.symm
        (qrImpl_boundedWaitFreeLinImpl (Nat.le_refl (r + 2)))
      refine ⟨fun sched hs => hbwf.linearizable sched ?_, ?_⟩
      · refine validScheduleFrom_mono _ ?_ hs
        intro p mop hval
        exact hval h
      · obtain ⟨B, hB⟩ := hbwf.boundedWaitFree
        exact ⟨B, fun sched hs p hp => hB sched (validScheduleFrom_mono _ (fun p' op' hv => hv h) hs) p hp⟩
    · simp only [h, ↓reduceDIte]
      exact qrTransportImpl_boundedWaitFreeLinImpl (idObjImpl n (obj o))
        (fun p mop => ∀ hq : obj o = qrObjSpec r n,
          validQrOp p (cast (congrArg ObjSpec.Op hq) mop))
        _ _ rfl (idObjImpl_boundedWaitFreeLinImpl n (obj o) _)
  exact not_waitFreeConsensus_via_impl r n numObj hn obj subNum subBase Sub validSubOp
    hsub_base (fun o => (hsub_bwf o).linearizable) (fun o => (hsub_bwf o).boundedWaitFree)
    A (fun _ _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun p s o mop _ _ hna h => hvalid p s o mop hna h)

/-- **Theorem 13 (Qadri 2016):** For any `r ≥ 1`, the object `Q_r` has exact consensus number
`r + 2`:
1. `Q_r` solves bounded wait-free consensus for `r + 2` processes (`alg1Consensus r`);
2. `Q_r` cannot be implemented (linearizably, bounded wait-free) from `(r + 1)`-consensus
   objects and registers (`lem2_qr_consensus_number_ge`);
3. `Q_r` and registers cannot solve wait-free consensus for `n ≥ r + 3` processes
   (`not_waitFreeConsensus_qr_succ`);
4. For every `M ≥ r + 2` and `n`, `Q_r` has a bounded wait-free linearizable implementation
   `qrImpl r M n` using only `M`-consensus objects and registers (`qrImpl_boundedWaitFreeLinImpl`). -/
theorem qr_exact_consensus_number_and_waitfree_impl (r : ℕ) (hr : 1 ≤ r) :
    (SolvesBoundedWaitFreeConsensus (alg1Consensus r Bool)) ∧
    (∀ (numBase : ℕ) (baseObj : Fin numBase → ObjSpec)
      (SubQ : ObjImpl (r + 2) numBase baseObj (qrObjSpec r (r + 2))),
      (∀ j, IsConsOrReg (r + 1) (baseObj j)) →
      LinearizableImpl SubQ validQrOp → BoundedWaitFreeImpl SubQ validQrOp → False) ∧
    (∀ (n numObj : ℕ) (_hn : r + 3 ≤ n) (obj : Fin numObj → ObjSpec),
      (∀ o, IsQrOrReg r n (obj o)) →
      ∀ (A : DetAlgo n numObj obj Bool Bool),
      (∀ p s o mop, A.nextAct p s = some ⟨o, mop⟩ →
        ∀ h : obj o = qrObjSpec r n, validQrOp p (cast (congrArg ObjSpec.Op h) mop)) →
      ¬ SolvesWaitFreeConsensus A) ∧
    (∀ (M n : ℕ) (_hrM : r + 2 ≤ M),
      (∀ idx, IsConsOrReg M (flatBaseObj (qrFullSubNum r n) (qrFullSubBase r M n) idx)) ∧
      BoundedWaitFreeLinImpl (qrImpl r M n) (validQrOp (n := n)) ∧
      WaitFreeLinImpl (qrImpl r M n) (validQrOp (n := n))) :=
  ⟨obs1_alg1_solvesBoundedWaitFreeConsensus r Bool,
   fun numBase baseObj SubQ hb hlin hbwf =>
     lem2_qr_consensus_number_ge r hr numBase baseObj SubQ hb hlin hbwf,
   fun n numObj hn obj hobj A hvalid =>
     not_waitFreeConsensus_qr_succ r n numObj hn obj hobj A hvalid,
   fun M n hrM =>
     ⟨qrImpl_isConsOrReg r M n, qrImpl_boundedWaitFreeLinImpl hrM, qrImpl_waitFreeLinImpl hrM⟩⟩

end FullQrImplementation

end PNP.Qadri16QrImplementationTheorem
