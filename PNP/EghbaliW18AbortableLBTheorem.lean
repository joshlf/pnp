/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.EghbaliW18RoundStepCore
import PNP.EGWZ19GeneralQuadLBAndTwoProcBarrierTheorem

/-!
# Almost Tight RMR Lower Bound for Abortable TAS (Eghbali–Woelfel 2018)

Formalization of Sections 2 and 3.4 of:
- Aryaz Eghbali and Philipp Woelfel,
  *An Almost Tight RMR Lower Bound for Abortable Test-And-Set*,
  32nd International Symposium on Distributed Computing (*DISC 2018*),
  LIPIcs Vol. 121, Art. 21, pp. 21:1–21:18, `doi:10.4230/LIPIcs.DISC.2018.21`
  (full technical report: `https://arxiv.org/abs/1805.04840v1`).

## Main Components

1. **`Lemma 27` (`lemma27_high_contention`, `lemma27_high_contention_init`):**
   Iterated `Claim 26` across writer registers in both active (`allTook = true`) and Round-1
   (`allTook = false`) modes (`8ℓ + 3` loss per register, preserving `|P'| ≥ |P| / 10`).
2. **`Claim 28` and Round-1 Initial Zero Step (`claim28_poised_rmr`, `lemma25_init_zero`):**
   `Claim 28` advances unlost processes to poised-RMR states via `Claim 15`, `Claim 17`,
   `Claim 18`, and `Claim 14`; `lemma25_init_zero` handles unstepped `t_p = 0` processes at `Γ`.
3. **Round Induction (`(I1)–(I6)`) and `Theorem 3` (`theorem3_abortable_le_rmr_lb`,
   `theorem3_abortable_tas_rmr_lb`):**
   Constructs `σ_{ℓ-1}` (`c = 12`, `n ≥ 2^192`, `Eq.(49)–(51)`) proving the
   `Ω(log n / log log n)` RMR lower bound for deadlock-free abortable LE and abortable TAS in
   both DSM (`dsmRMRProc`) and CC (`ccRMRProc`) models.
4. **Abortable `CAS` in the CC Model (`Theorem 1`, `theorem1_abortable_cas_cc_constant_rmr`):**
   Small-step Figure 1 `NameDecide()` / `CAS(cmp, new)` / `Read()` state machine in the CC
   model with `O(1)` (`≤ 8`) CC RMRs, bounded aborts, and failed-abort non-interference.
5. **Structural `EGWZ19` Bridge (`egwz19_signal_detection_eghbali18_bridge`):**
   Joint lower bound and schedule-projection bridge to `EGWZ19GeneralQuadLBAndTwoProcBarrierTheorem`.
-/

set_option autoImplicit false

namespace PNP.EghbaliW18AbortableLBTheorem

open PNP.EghbaliW18SignalModelCore
open PNP.EghbaliW18SignalModelCore.AbortableLEAlg
open PNP.EghbaliW18RoundReductionCore
open PNP.EghbaliW18RoundReductionCore.AbortableLEAlg
open PNP.EghbaliW18RoundStepCore

/-! ## Section 1: `Lemma 27` High-Contention Round Reduction -/

-- Unified internal high-contention writer-register loop covering both `allTook = true` (`i ≥ 1`)
-- and `allTook = false` (`i = 0`, `t_p = 0`).
private theorem lemma27_core {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    [DecidableEq V] (hcor : A.AbortableLECorrect) (ℓ : Nat) (hℓ : 1 ≤ ℓ)
    (h_all_le : ∀ σ q, rmrProc A.owner q (A.execTrace A.initConfig σ) ≤ ℓ)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {P : Finset (Fin n)}
    (hdisj : Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀))) (allTook : Bool)
    (htook_true : allTook = true → ∀ p ∈ P, tookSharedStep p (A.execTrace A.initConfig σ₀) = true)
    (hinit_inv : allTook = false →
      (∀ p ∈ P, ∀ act ∈ σ₀, schedProc act ≠ p) ∧
      (∀ ev ∈ A.execTrace A.initConfig σ₀, ev.proc ∈ P → ∀ r' v, ev.op = .write r' v → A.owner r' ∉ P) ∧
      (∀ ev ∈ A.execTrace A.initConfig σ₀, ∀ r' v, ev.op = .read r' v → A.owner r' ∉ P))
    (hpoised : ∀ p ∈ P, PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p)
    (hno_ab : ∀ p ∈ P, SchedAct.abort p ∉ σ₀)
    (hhighR : ¬ P.card / 2 ≤ (P.filter (fun p =>
      (poisedReadReg A (A.execCfg A.initConfig σ₀) p).isSome)).card)
    (hhighReg : ¬ P.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r : Fin R =>
      ∃ p ∈ P, poisedReg A (A.execCfg A.initConfig σ₀) p = some r)).card) :
    ∃ (σ' : Schedule n) (P' : Finset (Fin n)),
      P' ⊆ P ∧ P.card / 10 ≤ P'.card ∧ A.SafeSched σ' ∧
      Disjoint P' (A.lostSet (A.execCfg A.initConfig σ')) ∧
      (∀ p ∈ P', rmrProc A.owner p (A.execTrace A.initConfig σ') =
        rmrProc A.owner p (A.execTrace A.initConfig σ₀) + 1) ∧
      (∀ p ∈ P', tookSharedStep p (A.execTrace A.initConfig σ') = true) ∧
      (∀ p ∈ P', SchedAct.abort p ∉ σ') := by
  classical
  set C₀ := A.execCfg A.initConfig σ₀; set E₀ := A.execTrace A.initConfig σ₀
  let P_read := P.filter (fun p => (poisedReadReg A C₀ p).isSome)
  let P_write := P.filter (fun p => (poisedWriteReg A C₀ p).isSome)
  let RegsW : Finset (Fin R) := Finset.univ.filter (fun r => ∃ p ∈ P_write, poisedWriteReg A C₀ p = some r)
  have hPw_sub : P_write ⊆ P := Finset.filter_subset _ _
  have hPw_card : (P.card + 1) / 2 ≤ P_write.card := by
    have hsub : P ⊆ P_read ∪ P_write := fun p hp => by
      have hpo := hpoised p hp; simp only [PoisedRMR] at hpo
      cases hact : A.action p (C₀.proc p) with
      | halted _ => simp [hact] at hpo
      | read _ _ => exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, by simp [poisedReadReg, hact]⟩)
      | write _ _ _ => exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, by simp [poisedWriteReg, hact]⟩)
    have hlt : P_read.card < P.card / 2 := Nat.lt_of_not_le hhighR
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  have hRegs_lt : RegsW.card < P.card / (30 * max ℓ 2) := by
    refine lt_of_le_of_lt (Finset.card_le_card fun r hr => ?_) (Nat.lt_of_not_le hhighReg)
    simp only [RegsW, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨p, hp, hwr⟩ := hr; exact ⟨p, hPw_sub hp, (poisedReg_cases A C₀ p r).2 (Or.inr hwr)⟩
  let Inv : List (Fin R) → Schedule n → Finset (Fin n) → Finset (Fin n) → Prop :=
    fun rs σ Done Rem =>
      A.SafeSched σ ∧ Disjoint Done Rem ∧ Done ∪ Rem ⊆ P_write ∧
      P_write.card ≤ (Done ∪ Rem).card + (RegsW.card - rs.length) * (8 * ℓ + 3) ∧
      Disjoint (Done ∪ Rem) (A.lostSet (A.execCfg A.initConfig σ)) ∧
      (allTook = true → ∀ p ∈ Done ∪ Rem, tookSharedStep p (A.execTrace A.initConfig σ) = true) ∧
      (allTook = false → (∀ p ∈ Done, tookSharedStep p (A.execTrace A.initConfig σ) = true) ∧
        (∀ p ∈ Rem, ∀ act ∈ σ, schedProc act ≠ p) ∧
        (∀ ev ∈ A.execTrace A.initConfig σ, ev.proc ∈ Done ∪ Rem →
          ∀ r' v, ev.op = .write r' v → A.owner r' ∉ Done ∪ Rem) ∧
        (∀ ev ∈ A.execTrace A.initConfig σ, ∀ r' v, ev.op = .read r' v → A.owner r' ∉ Rem)) ∧
      (∀ p ∈ Done ∪ Rem, SchedAct.abort p ∉ σ) ∧
      (∀ p ∈ Done, rmrProc A.owner p (A.execTrace A.initConfig σ) = rmrProc A.owner p E₀ + 1) ∧
      (∀ p ∈ Rem, rmrProc A.owner p (A.execTrace A.initConfig σ) = rmrProc A.owner p E₀ ∧
        (A.execCfg A.initConfig σ).proc p = C₀.proc p ∧
        PoisedRMR A (A.execTrace A.initConfig σ) (A.execCfg A.initConfig σ) p ∧
        (poisedWriteReg A (A.execCfg A.initConfig σ) p).isSome = true ∧
        ∃ r ∈ rs, poisedWriteReg A (A.execCfg A.initConfig σ) p = some r)
  have hstep_rs : ∀ (rs : List (Fin R)), rs.Nodup → (∀ r ∈ rs, r ∈ RegsW) →
      (∃ σ Done Rem, Inv rs σ Done Rem) → ∃ σ Done Rem, Inv [] σ Done Rem := fun rs => by
    induction rs with
    | nil => intro _ _ h; exact h
    | cons r rs ih =>
        intro hnd hsub ⟨σ, Done, Rem, hs, hDR, hsubPw, hcard, hdisjL_s,
            htook_s, hinit_s, hnoab_s, hDone_rmr, hRem_props⟩
        let P_r := Rem.filter (fun p => poisedWriteReg A (A.execCfg A.initConfig σ) p == some r)
        have hPr_sub : P_r ⊆ Rem := Finset.filter_subset _ _
        obtain ⟨σ', Done', Rem', hs', hDR', hD'sub, hR'sub, hcard', hdisjL',
            htook', hinit', hnoab', hDone_stay, hDone_add, hRem'⟩ :=
          claim26_high_contention_reg A hcor ℓ hℓ h_all_le hs hDR hdisjL_s allTook htook_s hinit_s hnoab_s
            (fun p hp => ⟨(hRem_props p hp).2.2.1, (hRem_props p hp).2.2.2.1⟩) r hPr_sub
            (fun p hp => beq_iff_eq.1 (Finset.mem_filter.1 hp).2)
        have hlen_le : (r :: rs).length ≤ RegsW.card := by
          rw [← List.toFinset_card_of_nodup hnd]
          exact Finset.card_le_card (fun x hx => hsub x (List.mem_toFinset.1 hx))
        refine ih (List.nodup_cons.1 hnd).2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          ⟨σ', Done', Rem', hs', hDR', fun p hp => ?_, ?_, hdisjL', htook', hinit', hnoab',
            fun p hp => ?_, fun p hp => ?_⟩
        · exact (Finset.mem_union.1 hp).elim
            (fun h1 => (Finset.mem_union.1 (hD'sub h1)).elim
              (fun hD => hsubPw (Finset.mem_union_left _ hD))
              (fun hPr => hsubPw (Finset.mem_union_right _ (hPr_sub hPr))))
            fun h2 => hsubPw (Finset.mem_union_right _ (Finset.mem_sdiff.1 (hR'sub h2)).1)
        · have hsub1 : RegsW.card - rs.length = (RegsW.card - (rs.length + 1)) + 1 := by
            simp only [List.length_cons] at hlen_le; omega
          calc P_write.card ≤ (Done ∪ Rem).card + (RegsW.card - (r :: rs).length) * (8 * ℓ + 3) := hcard
            _ ≤ ((Done' ∪ Rem').card + (8 * ℓ + 3)) + (RegsW.card - (rs.length + 1)) * (8 * ℓ + 3) :=
              Nat.add_le_add_right hcard' _
            _ = (Done' ∪ Rem').card + (RegsW.card - rs.length) * (8 * ℓ + 3) := by
              rw [hsub1, Nat.add_mul, Nat.one_mul]; ring
        · exact (Finset.mem_union.1 (hD'sub hp)).elim
            (fun hD => by rw [hDone_stay p hp hD, hDone_rmr p hD])
            (fun hPr => by rw [hDone_add p hp hPr, (hRem_props p (hPr_sub hPr)).1])
        · have hpR_sub := hR'sub hp; have hpR := (Finset.mem_sdiff.1 hpR_sub).1
          obtain ⟨hrmr1, hproc1, hpo1, hwr1⟩ := hRem' p hp
          obtain ⟨hrmr0, hproc0, _, _, rw0, hrw0_mem, hrw0_eq⟩ := hRem_props p hpR
          have hpw_eq : poisedWriteReg A (A.execCfg A.initConfig σ') p = some rw0 := by
            simp only [poisedWriteReg] at hrw0_eq ⊢; rwa [hproc1]
          have hrw0_ne : rw0 ≠ r := fun heq => (Finset.mem_sdiff.1 hpR_sub).2
            (Finset.mem_filter.2 ⟨hpR, by simp only [beq_iff_eq]; rwa [heq] at hrw0_eq⟩)
          refine ⟨hrmr1.trans hrmr0, hproc1.trans hproc0, hpo1, hwr1, rw0, ?_, hpw_eq⟩
          rcases List.mem_cons.1 hrw0_mem with rfl | htl; exact absurd rfl hrw0_ne; exact htl
  have hinit : Inv RegsW.toList σ₀ ∅ P_write := by
    refine ⟨hsafe, Finset.disjoint_empty_left _, by simp, by simp [Finset.length_toList],
      by simpa using Finset.disjoint_of_subset_left hPw_sub hdisj,
      fun hat p hp => htook_true hat p (hPw_sub (by simpa using hp)),
      fun haf => have hi := hinit_inv haf; ⟨fun _ hp => False.elim ((Finset.notMem_empty _) hp),
        fun p hp => hi.1 p (hPw_sub hp),
        fun ev hev hevp r' v hop hown => hi.2.1 ev hev (hPw_sub (by simpa using hevp)) r' v hop
          (hPw_sub (by simpa using hown)),
        fun ev hev r' v hop hown => hi.2.2 ev hev r' v hop (hPw_sub hown)⟩,
      fun p hp => hno_ab p (hPw_sub (by simpa using hp)),
      fun _ hp => False.elim ((Finset.notMem_empty _) hp), fun p hp => ?_⟩
    obtain ⟨rw, hrw⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hp).2
    exact ⟨rfl, rfl, hpoised p (hPw_sub hp), (Finset.mem_filter.1 hp).2,
      rw, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, hrw⟩), hrw⟩
  obtain ⟨σ', Done', Rem', hs', hDR', hsubPw', hcard', hdisjL', htook', hinit', hnoab', hDone_rmr, hRem_emp⟩ :=
    hstep_rs RegsW.toList (Finset.nodup_toList _) (fun r hr => Finset.mem_toList.1 hr) ⟨σ₀, ∅, P_write, hinit⟩
  have hRem_empty : Rem' = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp => by
    obtain ⟨_, _, _, _, _, hbad, _⟩ := hRem_emp p hp; cases hbad
  subst hRem_empty
  simp only [List.length_nil, Nat.sub_zero, Finset.union_empty] at hcard' hsubPw' hdisjL' htook' hnoab'
  have hcard_final : P.card / 10 ≤ Done'.card := by
    by_cases hP0 : P.card = 0; · simp [hP0]
    · have hPw_pos : 1 ≤ P_write.card := by omega
      have hRegs_pos : 1 ≤ RegsW.card := by
        obtain ⟨p, hp⟩ := Finset.card_pos.1 hPw_pos
        obtain ⟨rw, hrw⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hp).2
        exact Finset.card_pos.2 ⟨rw, Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, hrw⟩⟩
      have hP_ge60 : 60 ≤ P.card := by
        have h1 : 1 ≤ P.card / (30 * max ℓ 2) := Nat.le_of_lt (Nat.lt_of_le_of_lt hRegs_pos hRegs_lt)
        have h2 : 30 * max ℓ 2 ≤ P.card := (Nat.le_div_iff_mul_le (by positivity)).1 h1 |>.trans' (by omega)
        have : 2 ≤ max ℓ 2 := le_max_right _ _; omega
      have h30 : (RegsW.card + 1) * (30 * max ℓ 2) ≤ P.card := (Nat.le_div_iff_mul_le (by positivity)).1 hRegs_lt
      have h8_10 : 8 * ℓ + 3 ≤ 10 * max ℓ 2 := by omega
      have h3_bound : 3 * (RegsW.card * (8 * ℓ + 3)) ≤ P.card := calc
        3 * (RegsW.card * (8 * ℓ + 3)) ≤ 3 * (RegsW.card * (10 * max ℓ 2)) := by nlinarith
        _ = RegsW.card * (30 * max ℓ 2) := by ring
        _ ≤ (RegsW.card + 1) * (30 * max ℓ 2) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ P.card := h30
      omega
  have htook_fin : ∀ p ∈ Done', tookSharedStep p (A.execTrace A.initConfig σ') = true := by
    cases allTook with | true => exact htook' rfl | false => exact (hinit' rfl).1
  exact ⟨σ', Done', Finset.Subset.trans hsubPw' hPw_sub, hcard_final, hs', hdisjL', hDone_rmr, htook_fin, hnoab'⟩

/-- **`Lemma 27` (`lem:highContention`):** Case 2 high-contention step for active rounds (`i ≥ 1`):
if fewer than `|P|/2` poised processes read and fewer than `|P| / (30 * max ℓ 2)` distinct
registers are covered, iterating `Claim 26` yields `P' ⊆ P` with `|P'| ≥ |P|/10` where every
`p ∈ P'` gains `+1` RMR while remaining safe, unlost, and abort-free. -/
theorem lemma27_high_contention {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    [DecidableEq V] (hcor : A.AbortableLECorrect) (ℓ : Nat) (hℓ : 1 ≤ ℓ)
    (h_all_le : ∀ σ q, rmrProc A.owner q (A.execTrace A.initConfig σ) ≤ ℓ)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {P : Finset (Fin n)}
    (hdisj : Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀)))
    (htook : ∀ p ∈ P, tookSharedStep p (A.execTrace A.initConfig σ₀) = true)
    (hpoised : ∀ p ∈ P, PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p)
    (hno_ab : ∀ p ∈ P, SchedAct.abort p ∉ σ₀)
    (hhighR : ¬ P.card / 2 ≤ (P.filter (fun p =>
      (poisedReadReg A (A.execCfg A.initConfig σ₀) p).isSome)).card)
    (hhighReg : ¬ P.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r : Fin R =>
      ∃ p ∈ P, poisedReg A (A.execCfg A.initConfig σ₀) p = some r)).card) :
    ∃ (σ' : Schedule n) (P' : Finset (Fin n)),
      P' ⊆ P ∧ P.card / 10 ≤ P'.card ∧ A.SafeSched σ' ∧
      Disjoint P' (A.lostSet (A.execCfg A.initConfig σ')) ∧
      (∀ p ∈ P', rmrProc A.owner p (A.execTrace A.initConfig σ') =
        rmrProc A.owner p (A.execTrace A.initConfig σ₀) + 1) ∧
      (∀ p ∈ P', tookSharedStep p (A.execTrace A.initConfig σ') = true) ∧
      (∀ p ∈ P', SchedAct.abort p ∉ σ') :=
  lemma27_core A hcor ℓ hℓ h_all_le hsafe hdisj true (fun _ => htook) (fun h => by cases h)
    hpoised hno_ab hhighR hhighReg

/-- **`Lemma 27` (`lem:highContention`, Round-1 `t_p = 0` specialization):** Case 2 step for
unstepped initial-RMR processes (`allTook = false`), still yielding exact `(8 * ℓ + 3)` shrinkage
and `|P'| ≥ |P|/10` with `tookSharedStep = true` on `P'`. -/
theorem lemma27_high_contention_init {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    [DecidableEq V] (hcor : A.AbortableLECorrect) (ℓ : Nat) (hℓ : 1 ≤ ℓ)
    (h_all_le : ∀ σ q, rmrProc A.owner q (A.execTrace A.initConfig σ) ≤ ℓ)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {P : Finset (Fin n)}
    (hdisj : Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀)))
    (hinit_inv : (∀ p ∈ P, ∀ act ∈ σ₀, schedProc act ≠ p) ∧
      (∀ ev ∈ A.execTrace A.initConfig σ₀, ev.proc ∈ P → ∀ r' v, ev.op = .write r' v → A.owner r' ∉ P) ∧
      (∀ ev ∈ A.execTrace A.initConfig σ₀, ∀ r' v, ev.op = .read r' v → A.owner r' ∉ P))
    (hpoised : ∀ p ∈ P, PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p)
    (hno_ab : ∀ p ∈ P, SchedAct.abort p ∉ σ₀)
    (hhighR : ¬ P.card / 2 ≤ (P.filter (fun p =>
      (poisedReadReg A (A.execCfg A.initConfig σ₀) p).isSome)).card)
    (hhighReg : ¬ P.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r : Fin R =>
      ∃ p ∈ P, poisedReg A (A.execCfg A.initConfig σ₀) p = some r)).card) :
    ∃ (σ' : Schedule n) (P' : Finset (Fin n)),
      P' ⊆ P ∧ P.card / 10 ≤ P'.card ∧ A.SafeSched σ' ∧
      Disjoint P' (A.lostSet (A.execCfg A.initConfig σ')) ∧
      (∀ p ∈ P', rmrProc A.owner p (A.execTrace A.initConfig σ') =
        rmrProc A.owner p (A.execTrace A.initConfig σ₀) + 1) ∧
      (∀ p ∈ P', tookSharedStep p (A.execTrace A.initConfig σ') = true) ∧
      (∀ p ∈ P', SchedAct.abort p ∉ σ') :=
  lemma27_core A hcor ℓ hℓ h_all_le hsafe hdisj false (fun h => by cases h) (fun _ => hinit_inv)
    hpoised hno_ab hhighR hhighReg

/-! ## Section 2: `Claim 28` (Poised-RMR Extension) and `Lemma 25` Init-Zero Specialization -/

-- Monotonicity of `foldl (stepCache q r)` in the initial cached Boolean.
private theorem stepCache_foldl_mono {n R : Nat} {V : Type} (q : Fin n) (r : Fin R)
    (E : List (ExecEvent n R V)) : ∀ (b₁ b₂ : Bool), (b₁ = true → b₂ = true) →
    E.foldl (stepCache q r) b₁ = true → E.foldl (stepCache q r) b₂ = true := by
  induction E with
  | nil => intro b₁ b₂ h hb₁; exact h hb₁
  | cons ev E ih =>
      intro b₁ b₂ h hb₁
      refine ih (stepCache q r b₁ ev) (stepCache q r b₂ ev) (fun h1 => ?_) hb₁
      cases hop : ev.op with
      | abort => rw [stepCache, hop] at h1 ⊢; exact h h1
      | read r' _ =>
          by_cases hq : ev.proc = q <;> by_cases hr : r' = r
          · subst hq hr; simp [stepCache, hop]
          · simp [stepCache, hop, hq, beq_false_of_ne hr] at h1 ⊢; exact h h1
          · simp [stepCache, hop, beq_false_of_ne hq] at h1 ⊢; exact h h1
          · simp [stepCache, hop, beq_false_of_ne hq] at h1 ⊢; exact h h1
      | write r' _ =>
          by_cases hr : r' = r
          · subst hr; simp [stepCache, hop] at h1 ⊢; exact h1
          · simp [stepCache, hop, beq_false_of_ne hr] at h1 ⊢; exact h h1

-- If `hasValidCache q r (E₁ ++ E₂) = true` and `E₂` contains no access to `r` by `q`,
-- then `hasValidCache q r E₁ = true`.
private theorem hasValidCache_left_of_no_access {n R : Nat} {V : Type} (q : Fin n) (r : Fin R)
    (E₁ E₂ : List (ExecEvent n R V)) (hno : ∀ ev ∈ E₂, ev.proc = q → opAccessReg ev.op ≠ some r)
    (hc : hasValidCache q r (E₁ ++ E₂) = true) : hasValidCache q r E₁ = true := by
  have hstep : ∀ (E : List (ExecEvent n R V)) (b : Bool),
      (∀ ev ∈ E, ev.proc = q → opAccessReg ev.op ≠ some r) →
      E.foldl (stepCache q r) b = true → b = true := by
    intro E b hE hfold
    induction E generalizing b with
    | nil => exact hfold
    | cons ev E ih =>
        have h1 := hE ev List.mem_cons_self
        have h2 := ih (stepCache q r b ev) (fun e he => hE e (List.mem_cons_of_mem _ he)) hfold
        cases hop : ev.op with
        | abort => simpa [stepCache, hop] using h2
        | write r' _ =>
            by_cases hr' : r' = r
            · subst hr'; by_cases hpq : ev.proc = q
              · exact absurd (by simp [opAccessReg, hop]) (h1 hpq)
              · simp [stepCache, hop, beq_false_of_ne hpq] at h2
            · simpa [stepCache, hop, beq_false_of_ne hr'] using h2
        | read r' _ =>
            by_cases hpq : ev.proc = q <;> by_cases hrr : r' = r
            · subst hrr; exact absurd (by simp [opAccessReg, hop]) (h1 hpq)
            · simpa [stepCache, hop, hpq, beq_false_of_ne hrr] using h2
            · simpa [stepCache, hop, beq_false_of_ne hpq] using h2
            · simpa [stepCache, hop, beq_false_of_ne hpq] using h2
  rw [hasValidCache, List.foldl_append] at hc
  exact hstep E₂ (hasValidCache q r E₁) hno hc

-- Safe projection onto `P_sub` (`lostSet ⊆ P_sub`) preserves `mem r` whenever `r` is owned by
-- `q ∈ P_sub \ L` or validly cached by `q ∈ P_sub \ L`.
private theorem mem_eq_proj_of_owner_or_cached {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ : Schedule n} (hsafe : A.SafeSched σ) {P_sub : Finset (Fin n)}
    (hlost : A.lostSet (A.execCfg A.initConfig σ) ⊆ P_sub) {q : Fin n} (hqS : q ∈ P_sub)
    (hqL : q ∉ A.lostSet (A.execCfg A.initConfig σ))
    (htook : tookSharedStep q (A.execTrace A.initConfig σ) = true)
    (r : Fin R) (hcond : A.owner r = q ∨ hasValidCache q r (A.execTrace A.initConfig σ) = true) :
    (A.execCfg A.initConfig (projSched P_sub σ)).mem r = (A.execCfg A.initConfig σ).mem r := by
  refine mem_eq_of_proj_safe_writer A hsafe hlost r fun z tag hmem => ?_
  rcases hcond with hown | hcache
  · by_cases hzq : z = q
    · exact hzq ▸ hqS
    · have hhid : isHidden A.owner (A.lostSet (A.execCfg A.initConfig σ)) q
          (A.execTrace A.initConfig σ) = true := by
        cases hH : isHidden A.owner (A.lostSet (A.execCfg A.initConfig σ)) q (A.execTrace A.initConfig σ)
        · exact ((hsafe.2 q hH).elim (fun hl => absurd hl hqL) (fun ht => by rw [htook] at ht; cases ht))
        · rfl
      have hha := (List.all_eq_true.1 hhid) r (List.mem_finRange r)
      simp only [isHiddenAt, beq_iff_eq.2 hown, ↓reduceIte, List.all_eq_true] at hha
      rw [← lastWriteVal_execTrace] at hmem
      obtain ⟨_, _, b, hA, hEeq, _⟩ := lastWriteVal_some_spec A.owner r _ hmem
      have hbm : (⟨b, .write r (z, some tag), hA⟩ : ExecEvent n R V) ∈ A.execTrace A.initConfig σ := by
        rw [hEeq]; simp
      have hbz := execTrace_write_proc_eq A A.initConfig σ _ hbm r _ rfl
      dsimp only at hbz; rw [hbz] at hbm
      have hcheck := hha ⟨z, .write r (z, some tag), hA⟩ hbm
      simp only [beq_self_eq_true, Bool.true_and, Bool.not_and, Bool.not_not,
        Bool.or_eq_true, decide_eq_true_eq] at hcheck
      cases Decidable.em (z ∈ A.lostSet (A.execCfg A.initConfig σ)) with
      | inl hzl => exact hlost hzl
      | inr hznl =>
          by_contra _
          have hb1 : !(z != q) = true := by simpa [hznl] using hcheck
          exact hzq (by simpa using hb1)
  · by_cases hzq : z = q
    · exact hzq ▸ hqS
    · obtain ⟨ev, hev, hevp, hop⟩ := execTrace_hasValidCache_read_lastWrite A σ hzq hcache hmem
      have hk1 : inK1 q z (A.execTrace A.initConfig σ) = true := by
        simp only [inK1, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
        exact ⟨fun h => hzq h.symm, ev, hev, by simp [hevp, hop]⟩
      have hk : inK A.owner q z (A.execTrace A.initConfig σ) = true := by simp [inK, hk1]
      exact hlost (hsafe.1 q z hk)

-- Inductively lift a `0`-RMR solo run prefix of `q ∈ P_sub \ L` from `σ` to `projSched P_sub σ`.
private theorem zeroRMR_solo_proj_eq {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ : Schedule n} (hsafe : A.SafeSched σ) {P_sub : Finset (Fin n)}
    (hlost : A.lostSet (A.execCfg A.initConfig σ) ⊆ P_sub) {q : Fin n} (hqS : q ∈ P_sub)
    (hqL : q ∉ A.lostSet (A.execCfg A.initConfig σ))
    (htook : tookSharedStep q (A.execTrace A.initConfig σ) = true) :
    ∀ k : Nat,
      (∀ m < k, A.isHalted (A.execCfg (A.execCfg A.initConfig σ) (List.replicate m (.step q))) q = false) →
      rmrAfter A.owner (A.execTrace A.initConfig σ)
        (A.execTrace (A.execCfg A.initConfig σ) (List.replicate k (.step q))) q = 0 →
      let C := A.execCfg A.initConfig σ; let E := A.execTrace A.initConfig σ
      let C' := A.execCfg A.initConfig (projSched P_sub σ); let E' := A.execTrace A.initConfig (projSched P_sub σ)
      A.execTrace C' (List.replicate k (.step q)) = A.execTrace C (List.replicate k (.step q)) ∧
      (A.execCfg C' (List.replicate k (.step q))).proc q = (A.execCfg C (List.replicate k (.step q))).proc q ∧
      (A.execCfg C' (List.replicate k (.step q))).aborted q = (A.execCfg C (List.replicate k (.step q))).aborted q ∧
      (A.execCfg C' (List.replicate k (.step q))).writeSeq q = (A.execCfg C (List.replicate k (.step q))).writeSeq q ∧
      (∀ r, (A.owner r = q ∨ hasValidCache q r (E ++ A.execTrace C (List.replicate k (.step q))) = true) →
        (A.execCfg C' (List.replicate k (.step q))).mem r =
          (A.execCfg C (List.replicate k (.step q))).mem r) ∧
      rmrAfter A.owner E' (A.execTrace C' (List.replicate k (.step q))) q = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ _
      obtain ⟨_, hPr, _⟩ := cor11_proj_safe A hsafe hlost
      exact ⟨rfl, (hPr q hqS).1, (hPr q hqS).2.1, (hPr q hqS).2.2,
        (fun r hc => by
          simp only [List.replicate_zero, execTrace_nil, List.append_nil] at hc ⊢
          exact mem_eq_proj_of_owner_or_cached A hsafe hlost hqS hqL htook r hc),
        (by simp [rmrAfter, List.replicate_zero, execTrace_nil, runRMRState, List.foldl_nil])⟩
  | succ k ih =>
      intro hhalt hrmr
      have hrep : List.replicate (k + 1) (SchedAct.step q) = List.replicate k (.step q) ++ [.step q] :=
        List.replicate_succ'
      have hrmr_split :
          rmrAfter A.owner (A.execTrace A.initConfig σ)
            (A.execTrace (A.execCfg A.initConfig σ) (List.replicate k (.step q))) q +
          rmrAfter A.owner (A.execTrace A.initConfig σ ++
              A.execTrace (A.execCfg A.initConfig σ) (List.replicate k (.step q)))
            (A.execTrace (A.execCfg (A.execCfg A.initConfig σ) (List.replicate k (.step q))) [.step q]) q = 0 := by
        rw [hrep, execTrace_append, rmrAfter_append] at hrmr; exact hrmr
      have hrmr_k : rmrAfter A.owner (A.execTrace A.initConfig σ)
          (A.execTrace (A.execCfg A.initConfig σ) (List.replicate k (.step q))) q = 0 := by omega
      have hrmr_one : rmrAfter A.owner (A.execTrace A.initConfig σ ++
            A.execTrace (A.execCfg A.initConfig σ) (List.replicate k (.step q)))
          (A.execTrace (A.execCfg (A.execCfg A.initConfig σ) (List.replicate k (.step q))) [.step q]) q = 0 := by
        omega
      obtain ⟨htr, hproc, hab, hws, hmem, hrmr'⟩ := ih (fun m hm => hhalt m (Nat.lt_succ_of_lt hm)) hrmr_k
      set C := A.execCfg A.initConfig σ; set E := A.execTrace A.initConfig σ
      set C' := A.execCfg A.initConfig (projSched P_sub σ); set E' := A.execTrace A.initConfig (projSched P_sub σ)
      set Ck := A.execCfg C (List.replicate k (.step q))
      set Ck' := A.execCfg C' (List.replicate k (.step q))
      set trk := A.execTrace C (List.replicate k (.step q))
      have hk_nf : A.isHalted Ck q = false := hhalt k (Nat.lt_succ_self k)
      have hcache_ne_own : ∀ r, A.owner r ≠ q →
          hasValidCache q r (E' ++ A.execTrace C' (List.replicate k (.step q))) =
            hasValidCache q r (E ++ trk) := fun r hne_own => by
        have hbase : hasValidCache q r E' = hasValidCache q r E := by
          have hc12 := claim12_proj_cache A hsafe hlost hqS r
          obtain ⟨_, hPr, _⟩ := cor11_proj_safe A hsafe hlost
          have hhq0 : A.isHalted C q = false := by
            have := hhalt 0 (Nat.zero_lt_succ k); simpa [C] using this
          have hhq0' : A.isHalted C' q = false := by
            simp only [isHalted, C', (hPr q hqS).1]; exact hhq0
          change inCacheSet A.owner q (A.isHalted C q) E r = inCacheSet A.owner q (A.isHalted C' q) E' r at hc12
          simp only [inCacheSet, hhq0, hhq0', Bool.not_false, Bool.true_and,
            beq_false_of_ne hne_own, Bool.false_or] at hc12
          exact hc12.symm
        rw [hasValidCache_append, hasValidCache_append, htr, hbase]
      cases hact : A.action q (Ck.proc q) with
      | halted _ => simp [isHalted, hact, RegAction.isHalted] at hk_nf
      | write r pay nxt =>
          let val : RegVal n V := (q, some (Ck.writeSeq q, pay))
          let ev : ExecEvent n R V := ⟨q, .write r val, (A.action q nxt).isHalted⟩
          have hev_C : A.stepEvent Ck (.step q) = some ev := by simp [stepEvent, hact, val, ev]
          have hev_C' : A.stepEvent Ck' (.step q) = some ev := by
            simp [stepEvent, hproc, hact, hws, val, ev]
          have hown_r : A.owner r = q := by
            have h0 := hrmr_one
            rw [show A.execTrace Ck [.step q] = [ev] by simp [execTrace, hev_C]] at h0
            simp only [rmrAfter, runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState,
              evIncursRMR, ev] at h0
            cases ho : (A.owner r != q) <;> simp [ho] at h0; simpa using ho
          have htr_next : A.execTrace C' (List.replicate (k + 1) (.step q)) =
              A.execTrace C (List.replicate (k + 1) (.step q)) := by
            rw [hrep, execTrace_append, execTrace_append, htr]
            rw [show A.execTrace Ck [.step q] = [ev] by simp [execTrace, hev_C],
                show A.execTrace Ck' [.step q] = [ev] by simp [execTrace, hev_C']]
          refine ⟨htr_next, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hrep, execCfg_append, execCfg_append]
            change (A.stepCfg Ck' (.step q)).proc q = (A.stepCfg Ck (.step q)).proc q
            simp [stepCfg, hproc, hact]
          · rw [hrep, execCfg_append, execCfg_append]
            change (A.stepCfg Ck' (.step q)).aborted q = (A.stepCfg Ck (.step q)).aborted q
            simp [stepCfg, hproc, hact, hab]
          · rw [hrep, execCfg_append, execCfg_append]
            change (A.stepCfg Ck' (.step q)).writeSeq q = (A.stepCfg Ck (.step q)).writeSeq q
            simp [stepCfg, hproc, hact, hws]
          · intro r' hr'; rw [hrep, execCfg_append, execCfg_append]
            change (A.stepCfg Ck' (.step q)).mem r' = (A.stepCfg Ck (.step q)).mem r'
            simp only [stepCfg, hproc, hact]
            by_cases hrr' : r' = r
            · subst hrr'; simp [Function.update_self, hws]
            · simp only [Function.update_of_ne hrr']
              refine hmem r' (hr'.elim Or.inl fun hc => ?_)
              rw [hrep, execTrace_append, show A.execTrace Ck [.step q] = [ev] by simp [execTrace, hev_C],
                ← List.append_assoc] at hc
              exact Or.inr (hasValidCache_left_of_no_access q r' (E ++ trk) [ev]
                (fun e he _ hap => by
                  rw [List.mem_singleton.1 he] at hap; simp [ev, opAccessReg] at hap
                  exact hrr' hap.symm) hc)
          · rw [hrep, execTrace_append, rmrAfter_append]
            rw [hrmr', Nat.zero_add, show A.execTrace Ck' [.step q] = [ev] by simp [execTrace, hev_C']]
            simp [rmrAfter, runRMRState, stepRMRState, evIncursRMR, ev, hown_r]
      | read r cont =>
          let ev : ExecEvent n R V := ⟨q, .read r (Ck.mem r), (A.action q (cont (Ck.mem r))).isHalted⟩
          have hev_C : A.stepEvent Ck (.step q) = some ev := by simp [stepEvent, hact, ev]
          have hcond_r : A.owner r = q ∨ hasValidCache q r (E ++ trk) = true := by
            by_cases ho : A.owner r = q
            · exact Or.inl ho
            · refine Or.inr ?_
              by_contra hcf
              have hfc : hasValidCache q r (E ++ trk) = false := Bool.eq_false_iff.2 hcf
              have h0 := hrmr_one
              rw [show A.execTrace Ck [.step q] = [ev] by simp [execTrace, hev_C]] at h0
              dsimp only [E, C, trk] at h0 hfc
              rw [rmrAfter, runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState] at h0
              simp only [evIncursRMR, ev, bne_iff_ne.2 ho, Bool.true_and] at h0
              rw [runRMRState_cache_init, hfc] at h0
              simp [Function.update_self] at h0
          have hmem_r : Ck'.mem r = Ck.mem r := hmem r hcond_r
          have hev_C' : A.stepEvent Ck' (.step q) = some ev := by simp [stepEvent, hproc, hact, hmem_r, ev]
          have htr_next : A.execTrace C' (List.replicate (k + 1) (.step q)) =
              A.execTrace C (List.replicate (k + 1) (.step q)) := by
            rw [hrep, execTrace_append, execTrace_append, htr]
            rw [show A.execTrace Ck [.step q] = [ev] by simp [execTrace, hev_C],
                show A.execTrace Ck' [.step q] = [ev] by simp [execTrace, hev_C']]
          refine ⟨htr_next, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hrep, execCfg_append, execCfg_append]
            change (A.stepCfg Ck' (.step q)).proc q = (A.stepCfg Ck (.step q)).proc q
            simp [stepCfg, hproc, hact, hmem_r]
          · rw [hrep, execCfg_append, execCfg_append]
            change (A.stepCfg Ck' (.step q)).aborted q = (A.stepCfg Ck (.step q)).aborted q
            simp [stepCfg, hproc, hact, hab]
          · rw [hrep, execCfg_append, execCfg_append]
            change (A.stepCfg Ck' (.step q)).writeSeq q = (A.stepCfg Ck (.step q)).writeSeq q
            simp [stepCfg, hproc, hact, hws]
          · intro r' hr'; rw [hrep, execCfg_append, execCfg_append]
            change (A.stepCfg Ck' (.step q)).mem r' = (A.stepCfg Ck (.step q)).mem r'
            simp only [stepCfg, hproc, hact]
            refine hmem r' (hr'.elim Or.inl fun hc => ?_)
            by_cases hrr' : r' = r
            · subst hrr'; exact hcond_r
            · rw [hrep, execTrace_append, show A.execTrace Ck [.step q] = [ev] by simp [execTrace, hev_C],
                ← List.append_assoc] at hc
              exact Or.inr (hasValidCache_left_of_no_access q r' (E ++ trk) [ev]
                (fun e he _ hap => by
                  rw [List.mem_singleton.1 he] at hap; simp [ev, opAccessReg] at hap
                  exact hrr' hap.symm) hc)
          · rw [hrep, execTrace_append, rmrAfter_append]
            rw [hrmr', Nat.zero_add, show A.execTrace Ck' [.step q] = [ev] by simp [execTrace, hev_C']]
            simp only [rmrAfter, runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState,
              evIncursRMR, ev]
            by_cases hown : A.owner r = q
            · simp [hown]
            · have hc' : (runRMRState A.owner (initRMRState n R)
                  (E' ++ A.execTrace C' (List.replicate k (.step q)))).cache q r = true := by
                rw [runRMRState_cache_init, hcache_ne_own r hown]; exact hcond_r.resolve_left hown
              dsimp only [runRMRState] at hc'
              rw [hc']; simp

-- Step-by-step `claim14_zeroRMR_safe` lift across a zero-RMR solo suffix `List.replicate m (.step q)`.
private theorem safeSched_append_zeroRMR_solo {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ_base τ₀ : Schedule n} (hsafe : A.SafeSched (σ_base ++ τ₀)) {q : Fin n}
    (htook : tookSharedStep q (A.execTrace A.initConfig (σ_base ++ τ₀)) = true) :
    ∀ m : Nat,
      rmrAfter A.owner (A.execTrace A.initConfig (σ_base ++ τ₀))
        (A.execTrace (A.execCfg A.initConfig (σ_base ++ τ₀)) (List.replicate m (.step q))) q = 0 →
      A.SafeSched (σ_base ++ τ₀ ++ List.replicate m (.step q)) := by
  intro m
  induction m with
  | zero => intro _; simpa using hsafe
  | succ m ih =>
      intro hrmr
      have hrep : List.replicate (m + 1) (SchedAct.step q) = List.replicate m (.step q) ++ [.step q] :=
        List.replicate_succ'
      have hsplit : rmrAfter A.owner (A.execTrace A.initConfig (σ_base ++ τ₀))
          (A.execTrace (A.execCfg A.initConfig (σ_base ++ τ₀)) (List.replicate m (.step q))) q +
        rmrAfter A.owner (A.execTrace A.initConfig (σ_base ++ τ₀ ++ List.replicate m (.step q)))
          (A.execTrace (A.execCfg A.initConfig (σ_base ++ τ₀ ++ List.replicate m (.step q))) [.step q]) q = 0 := by
        rw [hrep, execTrace_append A (A.execCfg A.initConfig (σ_base ++ τ₀)),
          rmrAfter_append, ← execTrace_append, ← execCfg_append] at hrmr
        exact hrmr
      have hsafe_m := ih (by omega)
      have htook_m :
          tookSharedStep q (A.execTrace A.initConfig (σ_base ++ τ₀ ++ List.replicate m (.step q))) = true := by
        rw [execTrace_append]
        simp only [tookSharedStep, List.any_append, Bool.or_eq_true]; exact Or.inl htook
      rw [hrep, ← List.append_assoc]
      exact claim14_zeroRMR_safe A hsafe_m htook_m (by omega)

-- Helper: a `List.replicate` schedule emits only events by `q`.
private theorem mem_execTrace_replicate_step {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (C : Config n R S V) (q : Fin n) (k : Nat) {ev : ExecEvent n R V}
    (hev : ev ∈ A.execTrace C (List.replicate k (.step q))) : ev.proc = q := by
  obtain ⟨act, hm, hp⟩ := A.mem_execTrace_proc_mem hev
  rw [(List.mem_replicate.1 hm).2, schedProc] at hp; exact hp

/-- **`Claim 28` (Poised-RMR Extension From Safe Configuration):** Starting from safe `σ₀`
where unlost `P` have already taken shared steps without aborts, at most one `q* ∈ P` can halt in
a zero-RMR solo run, and the remaining `Q ⊆ P` (`|Q| ≥ |P| - 1`) extend safely via `0`-RMR steps
to `σ_D` where every `q ∈ Q` is `PoisedRMR`, unlost, abort-free, and keeps its RMR count. -/
theorem claim28_poised_rmr {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (hcor : A.AbortableLECorrect) {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀)
    {P : Finset (Fin n)} (hdisj : Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀)))
    (htook : ∀ p ∈ P, tookSharedStep p (A.execTrace A.initConfig σ₀) = true)
    (hno_ab : ∀ p ∈ P, SchedAct.abort p ∉ σ₀) :
    ∃ (Q : Finset (Fin n)) (σ_D : Schedule n),
      Q ⊆ P ∧ P.card - 1 ≤ Q.card ∧ A.SafeSched σ_D ∧
      Disjoint Q (A.lostSet (A.execCfg A.initConfig σ_D)) ∧
      (∀ q ∈ Q, tookSharedStep q (A.execTrace A.initConfig σ_D) = true) ∧
      (∀ q ∈ Q, PoisedRMR A (A.execTrace A.initConfig σ_D) (A.execCfg A.initConfig σ_D) q) ∧
      (∀ q ∈ Q, rmrProc A.owner q (A.execTrace A.initConfig σ_D) =
        rmrProc A.owner q (A.execTrace A.initConfig σ₀)) ∧
      (∀ q ∈ Q, SchedAct.abort q ∉ σ_D) := by
  classical
  set C₀ := A.execCfg A.initConfig σ₀; set E₀ := A.execTrace A.initConfig σ₀; set L := A.lostSet C₀
  let SoloHalt0 (p : Fin n) : Prop :=
    ∃ k, A.isHalted (A.execCfg C₀ (List.replicate k (.step p))) p = true ∧
      rmrAfter A.owner E₀ (A.execTrace C₀ (List.replicate k (.step p))) p = 0
  have h_uniq_win : ∀ p₁ ∈ P, ∀ p₂ ∈ P, SoloHalt0 p₁ → SoloHalt0 p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ ⟨k₁, hh₁, hr₁⟩ ⟨k₂, hh₂, hr₂⟩; by_contra hne
    have hw₁ := claim18_zeroRMR_one_wins A hcor hsafe (Finset.disjoint_left.1 hdisj hp₁)
      (hno_ab p₁ hp₁) (htook p₁ hp₁) k₁ (by rw [execCfg_append]; exact hh₁) hr₁
    have hw₂ := claim18_zeroRMR_one_wins A hcor hsafe (Finset.disjoint_left.1 hdisj hp₂)
      (hno_ab p₂ hp₂) (htook p₂ hp₂) k₂ (by rw [execCfg_append]; exact hh₂) hr₂
    have hc17 := claim17_zeroInformation A hsafe
      (Q₀ := {p₁}) (Q₁ := {p₂}) (Finset.disjoint_singleton.2 hne)
      (fun q hq => by rw [Finset.mem_singleton.1 hq]; exact htook p₁ hp₁)
      (τ₀ := List.replicate k₁ (.step p₁)) (τ₁ := List.replicate k₂ (.step p₂))
      (fun a ha => by rw [(List.mem_replicate.1 ha).2, schedProc]; exact Finset.mem_singleton_self p₁)
      (fun a ha => by rw [(List.mem_replicate.1 ha).2, schedProc]; exact Finset.mem_singleton_self p₂)
      (fun x => by
        by_cases hx : x = p₁
        · exact hx ▸ hr₁
        · exact rmrAfter_eq_zero_of_not_mem A.owner E₀ _ fun ev hev hpeq =>
            hx (hpeq ▸ mem_execTrace_replicate_step A C₀ p₁ k₁ hev))
      (fun x => by
        by_cases hx : x = p₂
        · exact hx ▸ hr₂
        · exact rmrAfter_eq_zero_of_not_mem A.owner E₀ _ fun ev hev hpeq =>
            hx (hpeq ▸ mem_execTrace_replicate_step A C₀ p₂ k₂ hev))
    let σ_both := σ₀ ++ (List.replicate k₁ (.step p₁) ++ List.replicate k₂ (.step p₂))
    have hwin1 : A.outcome (A.execCfg A.initConfig σ_both) p₁ = some .leader := by
      dsimp only [σ_both]; rw [← List.append_assoc, execCfg_append]
      have hpr := (A.halted_preserved_exec (A.execCfg A.initConfig (σ₀ ++ List.replicate k₁ (.step p₁)))
        p₁ (by rw [execCfg_append]; exact hh₁) (List.replicate k₂ (.step p₂))).2.2.2.2
      rw [hpr]; exact hw₁
    have hwin2 : A.outcome (A.execCfg A.initConfig σ_both) p₂ = some .leader := by
      have hp2 := (hc17.2.2.1 p₂ (Finset.mem_singleton_self p₂)).1
      have hσb : A.execCfg A.initConfig σ_both =
          A.execCfg C₀ (List.replicate k₁ (.step p₁) ++ List.replicate k₂ (.step p₂)) :=
        execCfg_append _ _ _ _
      rw [execCfg_append] at hw₂; simp only [outcome] at hw₂
      rw [outcome, hσb, hp2]; exact hw₂
    exact hne (hcor.safety.won_unique σ_both p₁ p₂ hwin1 hwin2)
  let Q : Finset (Fin n) := if h : ∃ p ∈ P, SoloHalt0 p then P.erase (Classical.choose h) else P
  have hQ_sub : Q ⊆ P := by dsimp only [Q]; split_ifs; exact Finset.erase_subset _ _; exact Finset.Subset.refl _
  have hQ_card : P.card - 1 ≤ Q.card := by
    dsimp only [Q]; split_ifs with h
    · have hce := Finset.card_erase_add_one (Classical.choose_spec h).1; omega
    · exact Nat.sub_le _ _
  have hQ_noHalt : ∀ q ∈ Q, ¬ SoloHalt0 q := fun q hq hh => by
    dsimp only [Q] at hq; split_ifs at hq with h
    · exact (Finset.mem_erase.1 hq).1 (h_uniq_win q (Finset.mem_erase.1 hq).2
        (Classical.choose h) (Classical.choose_spec h).1 hh (Classical.choose_spec h).2)
    · exact h ⟨q, hq, hh⟩
  have hex_step : ∀ q : Fin n, ∃ t : Nat, q ∈ Q →
      A.isHalted (A.execCfg C₀ (List.replicate t (.step q))) q = false ∧
      rmrAfter A.owner E₀ (A.execTrace C₀ (List.replicate t (.step q))) q = 0 ∧
      0 < rmrAfter A.owner E₀ (A.execTrace C₀ (List.replicate (t + 1) (.step q))) q := fun q => by
    by_cases hq : q ∈ Q
    · have hex := claim15_terminate_or_RMR A hcor.deadlockFree hsafe
        (Finset.disjoint_left.1 hdisj (hQ_sub hq)) (htook q (hQ_sub hq))
      let m := Nat.find hex
      have hm_spec : A.isHalted (A.execCfg C₀ (List.replicate m (.step q))) q = true ∨
          0 < rmrAfter A.owner E₀ (A.execTrace C₀ (List.replicate m (.step q))) q := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra hz; have hm0 : m = 0 := by omega
        rw [hm0, List.replicate_zero, execTrace_nil] at hm_spec
        simp only [rmrAfter, runRMRState, List.foldl_nil, Nat.lt_irrefl, or_false] at hm_spec
        exact hQ_noHalt q hq ⟨0, (by simpa using hm_spec),
          by simp [rmrAfter, List.replicate_zero, execTrace_nil, runRMRState, List.foldl_nil]⟩
      refine ⟨m - 1, fun _ => ?_⟩
      have hm_min := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
      simp only [not_or, not_lt, Nat.le_zero] at hm_min
      have hrmr_pos : 0 < rmrAfter A.owner E₀ (A.execTrace C₀ (List.replicate (m - 1 + 1) (.step q))) q := by
        rw [show m - 1 + 1 = m by omega]
        cases Decidable.em (0 < rmrAfter A.owner E₀ (A.execTrace C₀ (List.replicate m (.step q))) q) with
        | inl hpos => exact hpos
        | inr hnp => exact absurd ⟨m, hm_spec.resolve_right hnp, by omega⟩ (hQ_noHalt q hq)
      exact ⟨Bool.eq_false_iff.2 hm_min.1, hm_min.2, hrmr_pos⟩
    · exact ⟨0, fun h => False.elim (hq h)⟩
  let tp : Fin n → Nat := fun q => Classical.choose (hex_step q)
  have htp : ∀ q ∈ Q, A.isHalted (A.execCfg C₀ (List.replicate (tp q) (.step q))) q = false ∧
      rmrAfter A.owner E₀ (A.execTrace C₀ (List.replicate (tp q) (.step q))) q = 0 ∧
      0 < rmrAfter A.owner E₀ (A.execTrace C₀ (List.replicate (tp q + 1) (.step q))) q :=
    fun q hq => Classical.choose_spec (hex_step q) hq
  let S_pre := Q ∪ L; let σ_pre := projSched S_pre σ₀
  let C_pre := A.execCfg A.initConfig σ_pre; let E_pre := A.execTrace A.initConfig σ_pre
  have hlost_pre : L ⊆ S_pre := Finset.subset_union_right
  have hsafe_pre : A.SafeSched σ_pre := claim21_proj_safe A hsafe hlost_pre
  obtain ⟨hTr_pre, hPr_pre, _⟩ := cor11_proj_safe A hsafe hlost_pre
  have htook_pre : ∀ q ∈ Q, tookSharedStep q E_pre = true := fun q hq => by
    change tookSharedStep q (A.execTrace A.initConfig σ_pre) = true
    rw [← hTr_pre, tookSharedStep_projTrace (Finset.mem_union_left L hq)]; exact htook q (hQ_sub hq)
  have hsolo_pre : ∀ q ∈ Q,
      rmrAfter A.owner E_pre (A.execTrace C_pre (List.replicate (tp q) (.step q))) q = 0 ∧
      PoisedRMR A (E_pre ++ A.execTrace C_pre (List.replicate (tp q) (.step q)))
        (A.execCfg C_pre (List.replicate (tp q) (.step q))) q := fun q hq => by
    obtain ⟨hh, hr0, hr1⟩ := htp q hq
    have hqS : q ∈ S_pre := Finset.mem_union_left L hq; have hqL : q ∉ L := Finset.disjoint_left.1 hdisj (hQ_sub hq)
    have hm_lt : ∀ m < tp q, A.isHalted (A.execCfg C₀ (List.replicate m (.step q))) q = false := fun m hm => by
      by_contra hnb
      exact hQ_noHalt q hq ⟨m, Bool.eq_true_of_not_eq_false hnb, by
        have hadd : List.replicate (tp q) (SchedAct.step q) =
            List.replicate m (.step q) ++ List.replicate (tp q - m) (.step q) := by
          rw [← List.replicate_add]; congr 1; omega
        rw [hadd, execTrace_append, rmrAfter_append] at hr0; omega⟩
    obtain ⟨htr_q, hproc_q, _, _, _, hr_pre0⟩ :=
      zeroRMR_solo_proj_eq A hsafe hlost_pre hqS hqL (htook q (hQ_sub hq)) (tp q) hm_lt hr0
    refine ⟨hr_pre0, ?_⟩
    set Cq := A.execCfg C₀ (List.replicate (tp q) (.step q))
    have hrep1 : List.replicate (tp q + 1) (SchedAct.step q) = List.replicate (tp q) (.step q) ++ [.step q] :=
      List.replicate_succ'
    rw [hrep1, execTrace_append, rmrAfter_append, hr0, Nat.zero_add] at hr1
    cases hact : A.action q (Cq.proc q) with
    | halted _ => simp [isHalted, hact, RegAction.isHalted] at hh
    | write rw pay nxt =>
        let ev : ExecEvent n R V := ⟨q, .write rw (q, some (Cq.writeSeq q, pay)), (A.action q nxt).isHalted⟩
        have hev : A.stepEvent Cq (.step q) = some ev := by simp [stepEvent, hact, ev]
        have hown_ne : A.owner rw ≠ q := by
          rw [show A.execTrace Cq [.step q] = [ev] by simp [execTrace, hev]] at hr1
          simp only [rmrAfter, runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState,
            evIncursRMR, ev] at hr1
          cases ho : (A.owner rw != q) <;> simp [ho, Function.update_self] at hr1; simpa using ho
        rw [PoisedRMR, hproc_q, hact]; exact hown_ne
    | read rr cont =>
        let ev : ExecEvent n R V := ⟨q, .read rr (Cq.mem rr), (A.action q (cont (Cq.mem rr))).isHalted⟩
        have hev : A.stepEvent Cq (.step q) = some ev := by simp [stepEvent, hact, ev]
        have hown_ne : A.owner rr ≠ q := by
          rw [show A.execTrace Cq [.step q] = [ev] by simp [execTrace, hev]] at hr1
          simp only [rmrAfter, runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState,
            evIncursRMR, ev] at hr1
          cases ho : (A.owner rr != q) <;> simp [ho] at hr1; simpa using ho
        have hnc : hasValidCache q rr (E₀ ++ A.execTrace C₀ (List.replicate (tp q) (.step q))) = false := by
          by_contra hnt
          have htc : hasValidCache q rr (E₀ ++ A.execTrace C₀ (List.replicate (tp q) (.step q))) = true :=
            Bool.eq_true_of_not_eq_false hnt
          dsimp only [E₀, C₀] at hr1 htc
          rw [show A.execTrace Cq [.step q] = [ev] by simp [execTrace, hev]] at hr1
          rw [rmrAfter, runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState] at hr1
          simp only [evIncursRMR, ev, bne_iff_ne.2 hown_ne, Bool.true_and] at hr1
          rw [runRMRState_cache_init, htc] at hr1
          simp at hr1
        have hnc' : hasValidCache q rr (E_pre ++ A.execTrace C_pre (List.replicate (tp q) (.step q))) = false := by
          have hh0 : A.isHalted C₀ q = false := by
            by_cases ht0 : tp q = 0; · simpa [ht0, Cq] using hh
            · simpa [C₀] using hm_lt 0 (Nat.pos_of_ne_zero ht0)
          have hhq0' : A.isHalted C_pre q = false := by
            rw [isHalted]
            rw [(hPr_pre q hqS).1]; exact hh0
          have hc12 := claim12_proj_cache A hsafe hlost_pre hqS rr
          change inCacheSet A.owner q (A.isHalted C₀ q) E₀ rr =
            inCacheSet A.owner q (A.isHalted C_pre q) E_pre rr at hc12
          simp only [inCacheSet, hh0, hhq0', Bool.not_false, Bool.true_and,
            beq_false_of_ne hown_ne, Bool.false_or] at hc12
          rw [hasValidCache_append, htr_q, ← hasValidCache_append]
          rw [hasValidCache_append, ← hc12, ← hasValidCache_append]; exact hnc
        rw [PoisedRMR, hproc_q, hact]; exact ⟨hown_ne, hnc'⟩
  let lamOf : List (Fin n) → Schedule n := fun qs => (qs.map (fun q => List.replicate (tp q) (.step q))).flatten
  have hlam_ind : ∀ qs : List (Fin n), qs.Nodup → (∀ q ∈ qs, q ∈ Q) →
      (∀ a ∈ lamOf qs, ∃ q ∈ qs, a = .step q) ∧
      (∀ x, rmrAfter A.owner E_pre (A.execTrace C_pre (lamOf qs)) x = 0) ∧
      A.SafeSched (σ_pre ++ lamOf qs) ∧
      (∀ q ∈ qs, (A.execCfg C_pre (lamOf qs)).proc q = (A.execCfg C_pre (List.replicate (tp q) (.step q))).proc q ∧
        (∀ r, hasValidCache q r (E_pre ++ A.execTrace C_pre (List.replicate (tp q) (.step q))) = false →
          hasValidCache q r (E_pre ++ A.execTrace C_pre (lamOf qs)) = false)) := by
    intro qs
    induction qs using List.reverseRecOn with
    | nil =>
        intro _ _; exact ⟨(fun _ h => by cases h),
          (fun _ => by simp [lamOf, execTrace_nil, rmrAfter, runRMRState, List.foldl_nil]),
          (by simpa [lamOf] using hsafe_pre), (fun _ h => by cases h)⟩
    | append_singleton rs q ih =>
        intro hnd hsub; rw [List.nodup_append] at hnd
        have hq_mem : q ∈ Q := hsub q (by simp)
        have hq_not_rs : q ∉ rs := fun hm => hnd.2.2 q hm q List.mem_cons_self rfl
        have hrs_sub : ∀ x ∈ rs, x ∈ Q := fun x hx => hsub x (List.mem_append_left _ hx)
        obtain ⟨ih_act, ih_rmr, ih_safe, ih_po⟩ := ih hnd.1 hrs_sub
        have hlam_split : lamOf (rs ++ [q]) = lamOf rs ++ List.replicate (tp q) (.step q) := by
          simp [lamOf, List.map_append, List.flatten_append]
        have hrmr_q_zero : ∀ x, rmrAfter A.owner E_pre
            (A.execTrace C_pre (List.replicate (tp q) (.step q))) x = 0 := fun x => by
          by_cases hxq : x = q; · exact hxq ▸ (hsolo_pre q hq_mem).1
          · exact rmrAfter_eq_zero_of_not_mem A.owner E_pre _ fun ev hev hpeq =>
              hxq (hpeq ▸ mem_execTrace_replicate_step A C_pre q (tp q) hev)
        have hc17 := claim17_zeroInformation A hsafe_pre
          (Q₀ := rs.toFinset) (Q₁ := {q})
          (Finset.disjoint_singleton_right.2 (by simpa using hq_not_rs))
          (fun x hx => htook_pre x (hrs_sub x (List.mem_toFinset.1 hx)))
          (τ₀ := lamOf rs) (τ₁ := List.replicate (tp q) (.step q))
          (fun a ha => by obtain ⟨x, hx, rfl⟩ := ih_act a ha; simpa [schedProc] using hx)
          (fun a ha => by rw [(List.mem_replicate.1 ha).2, schedProc]; exact Finset.mem_singleton_self q)
          ih_rmr hrmr_q_zero
        have htook_mid : tookSharedStep q (A.execTrace A.initConfig (σ_pre ++ lamOf rs)) = true := by
          rw [execTrace_append]; simp only [tookSharedStep, List.any_append, Bool.or_eq_true]
          exact Or.inl (htook_pre q hq_mem)
        have hsafe_fin : A.SafeSched (σ_pre ++ lamOf (rs ++ [q])) := by
          rw [hlam_split, ← List.append_assoc]
          refine safeSched_append_zeroRMR_solo A ih_safe htook_mid (tp q) ?_
          have hzero := hc17.2.2.2 q
          rw [execTrace_append, rmrAfter_append] at hzero
          have hzero_rs : rmrAfter A.owner (A.execTrace A.initConfig σ_pre)
              (A.execTrace (A.execCfg A.initConfig σ_pre) (lamOf rs)) q = 0 := ih_rmr q
          rw [hzero_rs, Nat.zero_add, ← execTrace_append, ← execCfg_append] at hzero
          exact hzero
        have hE_mid_no_x : ∀ x ∈ rs, ∀ ev ∈ A.execTrace (A.execCfg C_pre (lamOf rs))
            (List.replicate (tp q) (.step q)), ev.proc ≠ x := fun x hx ev hev heq => by
          have := mem_execTrace_replicate_step A (A.execCfg C_pre (lamOf rs)) q (tp q) hev
          rw [heq] at this; exact hq_not_rs (this ▸ hx)
        have htr_q_eq : A.execTrace (A.execCfg C_pre (lamOf rs)) (List.replicate (tp q) (.step q)) =
            A.execTrace C_pre (List.replicate (tp q) (.step q)) := by
          have hproj := hc17.2.1; rw [execTrace_append, projTrace_append] at hproj
          have hnil : projTrace ({q} : Finset (Fin n)) (A.execTrace C_pre (lamOf rs)) = [] := by
            rw [projTrace, List.filter_eq_nil_iff]
            intro ev hev
            obtain ⟨a, ha, hproc⟩ := A.mem_execTrace_proc_mem hev
            obtain ⟨x, hx, rfl⟩ := ih_act a ha
            simp only [schedProc] at hproc; simp only [decide_eq_true_eq, Finset.mem_singleton]
            exact fun h => hq_not_rs ((hproc.symm.trans h) ▸ hx)
          have hself : projTrace ({q} : Finset (Fin n))
              (A.execTrace (A.execCfg C_pre (lamOf rs)) (List.replicate (tp q) (.step q))) =
              A.execTrace (A.execCfg C_pre (lamOf rs)) (List.replicate (tp q) (.step q)) := by
            rw [projTrace, List.filter_eq_self]; intro ev hev
            simp [mem_execTrace_replicate_step A _ q (tp q) hev]
          rw [hnil, List.nil_append, hself] at hproj; exact hproj
        refine ⟨?_, ?_, hsafe_fin, fun x hx => ?_⟩
        · intro a ha; rw [hlam_split] at ha
          rcases List.mem_append.1 ha with h1 | h2
          · obtain ⟨x, hx, rfl⟩ := ih_act a h1; exact ⟨x, List.mem_append_left _ hx, rfl⟩
          · rw [(List.mem_replicate.1 h2).2]; exact ⟨q, by simp, rfl⟩
        · rw [hlam_split]; exact hc17.2.2.2
        · rcases List.mem_append.1 hx with hx_rs | hx_q
          · have hne_xq : q ≠ x := fun heq => hq_not_rs (heq ▸ hx_rs)
            have hproc_x : (A.execCfg C_pre (lamOf (rs ++ [q]))).proc x = (A.execCfg C_pre (lamOf rs)).proc x := by
              rw [hlam_split, execCfg_append]
              exact (execCfg_other_eq A (A.execCfg C_pre (lamOf rs)) (List.replicate (tp q) (.step q))
                fun act ha => by rw [(List.mem_replicate.1 ha).2, schedProc]; exact hne_xq).1
            refine ⟨hproc_x.trans (ih_po x hx_rs).1, fun r hr => ?_⟩
            rw [hlam_split, execTrace_append, ← List.append_assoc]
            exact Bool.eq_false_iff.2 fun htrue =>
              have hbad := hasValidCache_left_of_no_access x r (E_pre ++ A.execTrace C_pre (lamOf rs)) _
                (fun ev hev heqx => absurd heqx (hE_mid_no_x x hx_rs ev hev)) htrue
              by rw [(ih_po x hx_rs).2 r hr] at hbad; cases hbad
          · rw [List.mem_singleton.1 hx_q]
            refine ⟨by rw [hlam_split]; exact (hc17.2.2.1 q (Finset.mem_singleton_self q)).1, fun r hr => ?_⟩
            rw [hlam_split, execTrace_append, htr_q_eq]
            exact Bool.eq_false_iff.2 fun htrue => by
              have h1 : hasValidCache q r (E_pre ++ A.execTrace C_pre (List.replicate (tp q) (.step q))) = true := by
                simp only [hasValidCache, List.foldl_append] at htrue ⊢
                refine stepCache_foldl_mono q r (A.execTrace C_pre (List.replicate (tp q) (.step q))) _ _
                  (fun hb => ?_) htrue
                have hleft := hasValidCache_left_of_no_access q r E_pre (A.execTrace C_pre (lamOf rs))
                  (fun ev hev heqx => by
                    obtain ⟨act, hm, hp⟩ := A.mem_execTrace_proc_mem hev
                    obtain ⟨x, hx, rfl⟩ := ih_act act hm
                    simp only [schedProc] at hp; exact fun _ => hq_not_rs ((hp.symm.trans heqx) ▸ hx))
                  (by simpa [hasValidCache, List.foldl_append] using hb)
                exact hleft
              rw [hr] at h1; cases h1
  obtain ⟨hlam_act, hlam_rmr, hlam_safe, hlam_po⟩ :=
    hlam_ind Q.toList (Finset.nodup_toList Q) (fun q hq => Finset.mem_toList.1 hq)
  set σ_D := σ_pre ++ lamOf Q.toList
  set C_D := A.execCfg A.initConfig σ_D; set E_D := A.execTrace A.initConfig σ_D
  have hrmr_fin : ∀ q ∈ Q, rmrProc A.owner q E_D = rmrProc A.owner q E₀ := fun q hq => by
    have h1 := rmrProc_proj_safe A hsafe hlost_pre (Finset.mem_union_left L hq)
    have h2 := hlam_rmr q
    have hED : E_D = E_pre ++ A.execTrace C_pre (lamOf Q.toList) := by
      simpa [E_D, σ_D, E_pre, C_pre] using execTrace_append A A.initConfig σ_pre (lamOf Q.toList)
    rw [hED, rmrProc_append]
    change rmrProc A.owner q E_pre + rmrAfter A.owner E_pre (A.execTrace C_pre (lamOf Q.toList)) q =
      rmrProc A.owner q E₀
    rw [h1, h2, Nat.add_zero]
  have hpo_fin : ∀ q ∈ Q, PoisedRMR A E_D C_D q := fun q hq => by
    obtain ⟨hpr_q, hcache_q⟩ := hlam_po q (Finset.mem_toList.2 hq)
    have hpo_pre := (hsolo_pre q hq).2
    have hC_eq : C_D.proc q = (A.execCfg C_pre (List.replicate (tp q) (.step q))).proc q := by
      simpa [C_D, σ_D, execCfg_append] using hpr_q
    simp only [PoisedRMR, hC_eq]; simp only [PoisedRMR] at hpo_pre
    cases hact : A.action q ((A.execCfg C_pre (List.replicate (tp q) (.step q))).proc q) <;>
      simp [hact] at hpo_pre ⊢
    · exact ⟨hpo_pre.1, by simpa [E_D, σ_D, execTrace_append] using hcache_q _ hpo_pre.2⟩
    · exact hpo_pre
  have hdisj_D : Disjoint Q (A.lostSet C_D) := Finset.disjoint_left.2 fun q hq hql => by
    have hnh := poisedRMR_unhalted (hpo_fin q hq); have hlt := (lostSet_mem_halted A hql).2
    rw [hnh] at hlt; cases hlt
  have htook_D : ∀ q ∈ Q, tookSharedStep q E_D = true := fun q hq => by
    simp only [E_D, σ_D, execTrace_append, tookSharedStep, List.any_append, Bool.or_eq_true]
    exact Or.inl (htook_pre q hq)
  have hnoab_D : ∀ q ∈ Q, SchedAct.abort q ∉ σ_D := fun q hq hm => by
    rcases List.mem_append.1 hm with h1 | h2
    · exact hno_ab q (hQ_sub hq) (List.mem_filter.1 h1).1
    · obtain ⟨_, _, hne⟩ := hlam_act (.abort q) h2; cases hne
  exact ⟨Q, σ_D, hQ_sub, hQ_card, hlam_safe, hdisj_D, htook_D, hpo_fin, hrmr_fin, hnoab_D⟩

-- Internal subset-disjointness helper for `lemma25_init_zero`.
private theorem init_read_preferring_subset {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (P : Finset (Fin n)) (ℓ : Nat)
    (hlow : P.card / 2 ≤ (P.filter (fun p => (poisedReadReg A A.initConfig p).isSome)).card ∨
      P.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r =>
        ∃ p ∈ P, poisedReg A A.initConfig p = some r)).card) :
    ∃ V ⊆ P, P.card / (30 * max ℓ 2) ≤ V.card ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ r, poisedWriteReg A A.initConfig u = some r →
        poisedReg A A.initConfig v ≠ some r) := by
  classical
  let P_read := P.filter (fun p => (poisedReadReg A A.initConfig p).isSome)
  let RegP : Finset (Fin R) := Finset.univ.filter (fun r => ∃ p ∈ P, poisedReg A A.initConfig p = some r)
  let RegW : Finset (Fin R) := RegP.filter (fun r => ∀ p ∈ P, poisedReadReg A A.initConfig p ≠ some r)
  have hpick : ∀ r ∈ RegW, ∃ p ∈ P, poisedWriteReg A A.initConfig p = some r := fun r hr => by
    simp only [RegW, RegP, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨⟨p, hp, hreg⟩, hno⟩ := hr
    exact (poisedReg_cases A A.initConfig p r).1 hreg |>.elim (fun hrd => False.elim (hno p hp hrd)) (⟨p, hp, ·⟩)
  let pickW : {r : Fin R // r ∈ RegW} → Fin n := fun ⟨r, hr⟩ => Classical.choose (hpick r hr)
  have hpickW : ∀ r (hr : r ∈ RegW), pickW ⟨r, hr⟩ ∈ P ∧ poisedWriteReg A A.initConfig (pickW ⟨r, hr⟩) = some r :=
    fun r hr => Classical.choose_spec (hpick r hr)
  let V_write : Finset (Fin n) := RegW.attach.image pickW; let V : Finset (Fin n) := P_read ∪ V_write
  have hdisj_rw : Disjoint P_read V_write := Finset.disjoint_left.2 fun p hpR hpW => by
    obtain ⟨⟨r, hrW⟩, _, rfl⟩ := Finset.mem_image.1 hpW
    have h1 := poisedRead_not_write A A.initConfig (pickW ⟨r, hrW⟩) (Finset.mem_filter.1 hpR).2
    have h2 := (hpickW r hrW).2; simp [h2] at h1
  have hVw_card : V_write.card = RegW.card := by
    rw [Finset.card_image_of_injOn fun ⟨r₁, h₁⟩ _ ⟨r₂, h₂⟩ _ heq => Subtype.ext (Option.some.inj (by
      have hw₁ := (hpickW r₁ h₁).2; rw [heq, (hpickW r₂ h₂).2] at hw₁; exact hw₁.symm)), Finset.card_attach]
  have h_reg_le : RegP.card ≤ P_read.card + RegW.card := by
    let RegR := RegP \ RegW
    have hmap : ∀ r ∈ RegR, ∃ p ∈ P_read, poisedReadReg A A.initConfig p = some r := fun r hr => by
      simp only [RegR, RegW, RegP, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      by_contra hnone; push Not at hnone
      exact hr.2 ⟨hr.1, fun p hp hrd => hnone p (Finset.mem_filter.2 ⟨hp, by simp [hrd]⟩) hrd⟩
    let g : {r : Fin R // r ∈ RegR} → Fin n := fun ⟨r, hr⟩ => Classical.choose (hmap r hr)
    have hle : RegR.attach.card ≤ P_read.card :=
      Finset.card_le_card_of_injOn g (fun ⟨r, hr⟩ _ => (Classical.choose_spec (hmap r hr)).1)
        fun ⟨r₁, h₁⟩ _ ⟨r₂, h₂⟩ _ heq => Subtype.ext (Option.some.inj (by
          have s₁ := Classical.choose_spec (hmap r₁ h₁); have s₂ := Classical.choose_spec (hmap r₂ h₂)
          have hread := s₁.2; change g ⟨r₁, h₁⟩ = g ⟨r₂, h₂⟩ at heq; dsimp only [g] at heq
          rw [heq, s₂.2] at hread; exact hread.symm))
    have hu : RegR ∪ RegW = RegP := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
    rw [← hu, Finset.card_union_of_disjoint disjoint_sdiff_self_left]
    simpa [Finset.card_attach] using Nat.add_le_add_right hle RegW.card
  refine ⟨V, fun v hv => (Finset.mem_union.1 hv).elim (fun hr => (Finset.mem_filter.1 hr).1)
    (fun hw => by obtain ⟨⟨r, hr⟩, _, rfl⟩ := Finset.mem_image.1 hw; exact (hpickW r hr).1), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_rw, hVw_card]
    rcases hlow with hR | hReg
    · exact le_trans (Nat.div_le_div_left (by have := le_max_right ℓ 2; omega) (by omega) |>.trans hR)
        (Nat.le_add_right _ _)
    · exact le_trans hReg h_reg_le
  · intro u hu v hv huv r hwu hregv
    have huW : u ∈ V_write := (Finset.mem_union.1 hu).elim
      (fun hr => by have hb := poisedRead_not_write A A.initConfig u (Finset.mem_filter.1 hr).2; simp [hwu] at hb) id
    obtain ⟨⟨r₁, hr₁⟩, _, rfl⟩ := Finset.mem_image.1 huW
    have hr₁_eq : r₁ = r := Option.some.inj (((hpickW r₁ hr₁).2).symm.trans hwu); subst hr₁_eq
    rcases Finset.mem_union.1 hv with hvR | hvW
    · exact (poisedReg_cases A A.initConfig v r₁).1 hregv |>.elim
        ((Finset.mem_filter.1 hr₁).2 v (Finset.mem_filter.1 hvR).1)
        fun hwr => by have hb := poisedRead_not_write A A.initConfig v (Finset.mem_filter.1 hvR).2; simp [hwr] at hb
    · obtain ⟨⟨r₂, hr₂⟩, _, rfl⟩ := Finset.mem_image.1 hvW
      have hr₂_eq : r₂ = r₁ := (poisedReg_cases A A.initConfig _ r₁).1 hregv |>.elim
        (fun hrd => False.elim ((Finset.mem_filter.1 hr₁).2 _ (hpickW r₂ hr₂).1 hrd))
        (fun hwr => Option.some.inj (((hpickW r₂ hr₂).2).symm.trans hwr))
      exact huv (congrArg pickW (Subtype.ext hr₂_eq.symm :
        (⟨r₁, hr₁⟩ : {r : Fin R // r ∈ RegW}) = ⟨r₂, hr₂⟩))

/-- **`Lemma 25` (Round-1 `t_p = 0` Specialization at `Γ`):** Low-contention step from `σ₀ = []`
for unstepped processes `P` poised to perform an initial RMR. Yields `Q ⊆ P` with
`|P| / (180 * (max ℓ 2)^2) - 1 ≤ |Q|` where every `q ∈ Q` advances cleanly to `rmrProc = 1`
and `tookSharedStep = true` while keeping `σ` safe and abort-free. -/
theorem lemma25_init_zero {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    [DecidableEq V] (hsaf : A.AbortableLESafety) (ℓ : Nat) {P : Finset (Fin n)}
    (hpoised : ∀ p ∈ P, PoisedRMR A [] A.initConfig p)
    (hlow : P.card / 2 ≤ (P.filter (fun p => (poisedReadReg A A.initConfig p).isSome)).card ∨
      P.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r =>
        ∃ p ∈ P, poisedReg A A.initConfig p = some r)).card) :
    ∃ Q ⊆ P, ∃ σ : Schedule n, P.card / (180 * (max ℓ 2) ^ 2) - 1 ≤ Q.card ∧
      (∀ a ∈ σ, ∃ p, a = .step p) ∧ A.SafeSched σ ∧
      Disjoint Q (A.lostSet (A.execCfg A.initConfig σ)) ∧
      (∀ q ∈ Q, rmrProc A.owner q (A.execTrace A.initConfig σ) = 1) ∧
      (∀ q ∈ Q, tookSharedStep q (A.execTrace A.initConfig σ) = true) ∧
      (∀ p, SchedAct.abort p ∉ σ) := by
  classical
  obtain ⟨V_set, hV_sub, hV_ge, hV_disjW⟩ := init_read_preferring_subset A P ℓ hlow
  let edge : Fin n → Fin n → Bool := fun u v =>
    decide (∃ r, poisedReg A A.initConfig u = some r ∧ A.owner r = v)
  obtain ⟨I, hI_sub, hI_ind, hI_turan⟩ := turan_indep_dir_nat V_set edge
  have hI_ge : P.card / (180 * (max ℓ 2) ^ 2) ≤ I.card := by
    let Edir := (V_set ×ˢ V_set).filter (fun pq => pq.1 ≠ pq.2 && edge pq.1 pq.2)
    have hEdir_le : Edir.card ≤ V_set.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun pq hpq => (Finset.mem_filter.1 hpq).1 |>
        fun h => (Finset.mem_product.1 h).1) fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq => ?_
      dsimp only at heq; subst heq
      simp only [Edir, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Bool.and_eq_true,
        decide_eq_true_eq, ne_eq, edge] at h₁ h₂
      obtain ⟨r₁, hr₁, rfl⟩ := h₁.2.2; obtain ⟨r₂, hr₂, rfl⟩ := h₂.2.2
      rw [hr₁] at hr₂; cases hr₂; rfl
    have hV_le_I : V_set.card ≤ I.card * (7 + 2 * ℓ) := by
      by_cases hV0 : V_set.card = 0; · rw [hV0]; exact Nat.zero_le _
      · have hmul : V_set.card * V_set.card ≤ (I.card * (7 + 2 * ℓ)) * V_set.card := calc
          V_set.card * V_set.card = V_set.card ^ 2 := by ring
          _ ≤ I.card * (V_set.card + 2 * Edir.card) := hI_turan
          _ ≤ I.card * (V_set.card + 2 * V_set.card) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hEdir_le) _)
          _ ≤ I.card * ((7 + 2 * ℓ) * V_set.card) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = (I.card * (7 + 2 * ℓ)) * V_set.card := by ring
        exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hV0)
    exact turan_30_180_arith P.card ℓ V_set.card I.card hV_ge hV_le_I
  let σ : Schedule n := I.toList.map .step; let C := A.execCfg A.initConfig σ; let E := A.execTrace A.initConfig σ
  have hσ_step : ∀ a ∈ σ, ∃ p ∈ I, a = .step p := fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact ⟨p, Finset.mem_toList.1 hp, rfl⟩
  have hσ_nodup : (σ.map schedProc).Nodup := nodup_map_step I
  have hI_poised : ∀ p ∈ I, PoisedRMR A [] A.initConfig p := fun p hp => hpoised p (hV_sub (hI_sub hp))
  obtain ⟨hE_all, hE_each⟩ := execTrace_poised_unique_events A A.initConfig A.initConfig σ
    (fun a ha => by obtain ⟨p, _, rfl⟩ := hσ_step a ha; exact ⟨p, rfl⟩)
    hσ_nodup (fun _ _ => rfl) (fun a ha => poisedReg_of_poisedRMR (hI_poised _ (by
      obtain ⟨p, hp, rfl⟩ := hσ_step a ha; exact hp)))
    (fun a ha b hb hne r => by
      obtain ⟨pa, hpa, rfl⟩ := hσ_step a ha; obtain ⟨pb, hpb, rfl⟩ := hσ_step b hb
      exact hV_disjW pa (hI_sub hpa) pb (hI_sub hpb) hne r)
  have hE_events : ∀ ev ∈ E, ev.proc ∈ I ∧
      ((∃ r val, ev.op = .write r val ∧ poisedWriteReg A A.initConfig ev.proc = some r ∧
          A.owner r ∉ I ∧ (∀ ev' ∈ E, ev'.proc ≠ ev.proc → ∀ r', opAccessReg ev'.op = some r' → r' ≠ r)) ∨
       (∃ r, ev.op = .read r (A.initConfig.mem r) ∧ poisedReadReg A A.initConfig ev.proc = some r ∧
          A.owner r ∉ I ∧ (∀ ev' ∈ E, ∀ v, ev'.op ≠ .write r v))) := by
    intro ev hev; obtain ⟨hmem_a, hor⟩ := hE_all ev hev
    obtain ⟨p, hp, hpa⟩ := List.mem_map.1 hmem_a; have hep : ev.proc ∈ I := by cases hpa; exact Finset.mem_toList.1 hp
    refine ⟨hep, ?_⟩
    rcases hor with ⟨r, val, hop, hwr⟩ | ⟨r, hop, hrd⟩
    · have hown_nI : A.owner r ∉ I := fun hoI => by
        have hne : ev.proc ≠ A.owner r := by
          have hp_po := hI_poised ev.proc hep; simp only [PoisedRMR, poisedWriteReg] at hp_po hwr
          cases hact : A.action ev.proc (A.initConfig.proc ev.proc) <;> simp [hact] at hwr hp_po
          subst hwr; exact fun h => hp_po h.symm
        have hbad : edge ev.proc (A.owner r) = true := by
          simp only [edge, decide_eq_true_eq]
          exact ⟨r, (poisedReg_cases A A.initConfig ev.proc r).2 (Or.inr hwr), rfl⟩
        rw [(hI_ind ev.proc hep (A.owner r) hoI hne).1] at hbad; cases hbad
      refine Or.inl ⟨r, val, hop, hwr, hown_nI, fun ev' hev' hne r' hac heq => ?_⟩
      obtain ⟨hmem_a', hor'⟩ := hE_all ev' hev'; obtain ⟨p', hp', hpa'⟩ := List.mem_map.1 hmem_a'
      have hep' : ev'.proc ∈ I := by cases hpa'; exact Finset.mem_toList.1 hp'
      have hreg' : poisedReg A A.initConfig ev'.proc = some r := by
        rw [heq] at hac
        rcases hor' with ⟨r1, _, hop1, hwr1⟩ | ⟨r1, hop1, hrd1⟩
        · rw [hop1] at hac; simp only [opAccessReg, Option.some.injEq] at hac
          rw [hac] at hwr1; exact (poisedReg_cases A A.initConfig ev'.proc r).2 (Or.inr hwr1)
        · rw [hop1] at hac; simp only [opAccessReg, Option.some.injEq] at hac
          rw [hac] at hrd1; exact (poisedReg_cases A A.initConfig ev'.proc r).2 (Or.inl hrd1)
      exact hV_disjW ev.proc (hI_sub hep) ev'.proc (hI_sub hep') hne.symm r hwr hreg'
    · have hown_nI : A.owner r ∉ I := fun hoI => by
        have hne : ev.proc ≠ A.owner r := by
          have hp_po := hI_poised ev.proc hep; simp only [PoisedRMR, poisedReadReg] at hp_po hrd
          cases hact : A.action ev.proc (A.initConfig.proc ev.proc) <;> simp [hact] at hrd hp_po
          subst hrd; exact fun h => hp_po.1 h.symm
        have hbad : edge ev.proc (A.owner r) = true := by
          simp only [edge, decide_eq_true_eq]
          exact ⟨r, (poisedReg_cases A A.initConfig ev.proc r).2 (Or.inl hrd), rfl⟩
        rw [(hI_ind ev.proc hep (A.owner r) hoI hne).1] at hbad; cases hbad
      refine Or.inr ⟨r, hop, hrd, hown_nI, fun ev' hev' v hop' => ?_⟩
      obtain ⟨hmem_a', hor'⟩ := hE_all ev' hev'; obtain ⟨p', hp', hpa'⟩ := List.mem_map.1 hmem_a'
      have hep' : ev'.proc ∈ I := by cases hpa'; exact Finset.mem_toList.1 hp'
      have hwr' : poisedWriteReg A A.initConfig ev'.proc = some r := by
        rcases hor' with ⟨r1, _, hop1, hwr1⟩ | ⟨r1, hop1, _⟩ <;> rw [hop'] at hop1 <;> cases hop1; exact hwr1
      have hne : ev'.proc ≠ ev.proc := fun heq => by
        rw [heq] at hwr'
        have hfalse := poisedRead_not_write A A.initConfig ev.proc (by simp [hrd])
        simp [hwr'] at hfalse
      exact hV_disjW ev'.proc (hI_sub hep') ev.proc (hI_sub hep) hne r hwr'
        ((poisedReg_cases A A.initConfig ev.proc r).2 (Or.inl hrd))
  have hK_false : ∀ p q, inK A.owner p q E = false := by
    intro p q
    simp only [inK, inK1, inK2, inK3, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hpq : p = q; · left; simp [hpq]
      · right; rw [List.any_eq_false]; intro ev hev; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro _; cases hop : ev.op <;> simp; rename_i r val
        rcases (hE_events ev hev).2 with ⟨_, _, hw, _⟩ | ⟨r', hr', _⟩
        · rw [hw] at hop; cases hop
        · rw [hr'] at hop; cases hop; intro _; have hnone : (A.initConfig.mem r).2 = none := rfl; simp [hnone]
    · by_cases hpq : p = q; · left; left; simp [hpq]
      · by_cases hqI : q ∈ I
        · right; rw [List.any_eq_false]; intro ev hev; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
          intro _; cases hop : ev.op <;> simp; rename_i r val
          rcases (hE_events ev hev).2 with ⟨_, _, hw, _⟩ | ⟨r', hr', _, hown, _⟩
          · rw [hw] at hop; cases hop
          · rw [hr'] at hop; cases hop; exact fun h => hown (h ▸ hqI)
        · left; right; rw [tookSharedStep, List.any_eq_false]; intro ev hev
          simp only [Bool.and_eq_true, beq_iff_eq, not_and]
          intro hpeq _; exact hqI (hpeq ▸ (hE_events ev hev).1)
    · by_cases hpq : p = q; · left; left; simp [hpq]
      · by_cases hpI : p ∈ I
        · right
          suffices hhw : ∀ Esub : List (ExecEvent n R V),
              (∀ ev ∈ Esub, ∀ r val, ev.op = .write r val → A.owner r ≠ p) →
              hasWriteToOwnedBeforeHalt A.owner p q Esub = false from
            hhw E fun ev hev r val hop hown => by
              rcases (hE_events ev hev).2 with ⟨r', _, hw, _, hown_nI, _⟩ | ⟨r', hr', _⟩
              · rw [hop] at hw; cases hw; exact hown_nI (hown ▸ hpI)
              · rw [hop] at hr'; cases hr'
          intro Esub hEsub
          induction Esub with
          | nil => rfl
          | cons ev Esub ih =>
              simp only [hasWriteToOwnedBeforeHalt]; split_ifs
              · rfl
              · rw [ih (fun e he => hEsub e (List.mem_cons_of_mem _ he))]; cases hop : ev.op <;> simp
                rename_i r val; intro _; exact hEsub ev List.mem_cons_self r val hop
        · left; right; rw [tookSharedStep, List.any_eq_false]; intro ev hev
          simp only [Bool.and_eq_true, beq_iff_eq, not_and]
          intro hpeq _; exact hpI (hpeq ▸ (hE_events ev hev).1)
  have hsafe_σ : A.SafeSched σ := by
    refine ⟨(fun p q hk => by rw [hK_false] at hk; cases hk), fun p hnotH => ?_⟩
    by_cases hpI : p ∈ I
    · exfalso
      have hH : isHidden A.owner (A.lostSet C) p E = true := by
        simp only [isHidden, List.all_eq_true]; intro r _
        by_cases hown : A.owner r = p
        · simp only [isHiddenAt, beq_iff_eq.2 hown, ↓reduceIte, List.all_eq_true]
          intro ev hev; cases hop : ev.op with
          | abort | read _ _ => simp
          | write r' val =>
              simp only [Bool.not_and, Bool.not_eq_true', Bool.or_eq_true,
                Bool.not_eq_false', decide_eq_true_eq]
              by_cases hrr' : r' = r
              · exfalso
                rcases (hE_events ev hev).2 with ⟨r1, _, hw, _, hown_nI, _⟩ | ⟨r1, hr', _⟩
                · rw [hop] at hw; cases hw; exact hown_nI (hrr' ▸ hown ▸ hpI)
                · rw [hop] at hr'; cases hr'
              · exact Or.inl (Or.inl (beq_false_of_ne hrr'))
        · simp only [isHiddenAt, beq_false_of_ne hown, Bool.false_eq_true, ↓reduceIte,
            hiddenRemoteAux, bne_iff_ne, ne_eq]
          have hstep_clean : ∀ Esub : List (ExecEvent n R V), (∀ ev ∈ Esub, ev ∈ E) →
              Esub.foldl (stepHiddenRemote (A.lostSet C) p r) .clean ≠ .overwritten := fun Esub hsub => by
            suffices h : Esub.foldl (stepHiddenRemote (A.lostSet C) p r) .clean = .clean ∨
                (Esub.foldl (stepHiddenRemote (A.lostSet C) p r) .clean = .ownAccess ∧
                  (∃ ev ∈ E, ev.proc = p ∧ opAccessReg ev.op = some r)) by
              rcases h with hc | ⟨ho, _⟩
              · simp [hc]
              · simp [ho]
            clear hnotH
            induction Esub using List.reverseRecOn with
            | nil => left; rfl
            | append_singleton Esub ev ih =>
                rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; have hevE := hsub ev (by simp)
                rcases ih (fun e he => hsub e (List.mem_append_left _ he)) with hc | ⟨ho, evp, hevpE, hevp, hac⟩
                · rw [hc]; cases hop : ev.op with
                  | abort => left; simp [stepHiddenRemote, hop]
                  | read r' _ =>
                      by_cases hp : ev.proc = p <;> by_cases hr' : r' = r
                      · right; exact ⟨by simp [stepHiddenRemote, hop, hp, hr'],
                          ev, hevE, hp, by simp [opAccessReg, hop, hr']⟩
                      · left; simp [stepHiddenRemote, hop, hp, beq_false_of_ne hr']
                      · left; simp [stepHiddenRemote, hop, beq_false_of_ne hp, hr']
                      · left; simp [stepHiddenRemote, hop, beq_false_of_ne hp]
                  | write r' _ =>
                      by_cases hr' : r' = r
                      · by_cases hp : ev.proc = p
                        · right; exact ⟨by simp [stepHiddenRemote, hop, hr', hp],
                            ev, hevE, hp, by simp [opAccessReg, hop, hr']⟩
                        · left; simp only [stepHiddenRemote, hop, hr', beq_self_eq_true, beq_false_of_ne hp]
                          split_ifs <;> rfl
                      · left; simp [stepHiddenRemote, hop, beq_false_of_ne hr']
                · rw [ho]; cases hop : ev.op with
                  | abort => right; exact ⟨by simp [stepHiddenRemote, hop], evp, hevpE, hevp, hac⟩
                  | read r' _ =>
                      by_cases hp : ev.proc = p <;> by_cases hr' : r' = r <;> simp [stepHiddenRemote, hop, hp, hr']
                      all_goals exact ⟨evp, hevpE, hevp, hac⟩
                  | write r' _ =>
                      by_cases hr' : r' = r
                      · subst hr'
                        rcases (hE_events ev hevE).2 with ⟨_, _, hw, _, _, hdisj_w⟩ | ⟨_, hr_op, _⟩
                        · rw [hop] at hw; cases hw
                          have heqp : ev.proc = p := by
                            by_contra hne; exact hdisj_w evp hevpE (fun h => hne (hevp ▸ h.symm)) r' hac rfl
                          simp [stepHiddenRemote, hop, heqp]; exact ⟨evp, hevpE, hevp, hac⟩
                        · rw [hop] at hr_op; cases hr_op
                      · simp [stepHiddenRemote, hop, beq_false_of_ne hr']; exact ⟨evp, hevpE, hevp, hac⟩
          exact hstep_clean E (fun _ h => h)
      rw [hH] at hnotH; cases hnotH
    · right; rw [tookSharedStep, List.any_eq_false]; intro ev hev
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro hpeq _; exact hpI (hpeq ▸ (hE_events ev hev).1)
  have hI_win : ∀ q₁ ∈ I, ∀ q₂ ∈ I, A.isHalted C q₁ = true → A.isHalted C q₂ = true → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ hh₁ hh₂
    have hwin₁ := claim16_wins_starting_in_safe A hsaf (σ₀ := [])
      (hsafe := ⟨fun _ _ hk => by simp [execTrace, inK, inK1, inK2, inK3, tookSharedStep,
        hasWriteToOwnedBeforeHalt] at hk, fun _ _ => Or.inr rfl⟩)
      (hpL := fun h => by
        simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at h
        have hh0 := outcome_halted A (by rw [h]; rfl)
        change A.isHalted A.initConfig q₁ = true at hh0
        have hnf := poisedRMR_unhalted (hI_poised q₁ hq₁); rw [hh0] at hnf; cases hnf)
      (hnoAb := fun hm => by
        simp only [List.nil_append] at hm; obtain ⟨_, _, hc⟩ := hσ_step (.abort q₁) hm; cases hc)
      (hknow := fun z hz => by rw [List.nil_append, hK_false] at hz; cases hz) hh₁
    have hwin₂ := claim16_wins_starting_in_safe A hsaf (σ₀ := [])
      (hsafe := ⟨fun _ _ hk => by simp [execTrace, inK, inK1, inK2, inK3, tookSharedStep,
        hasWriteToOwnedBeforeHalt] at hk, fun _ _ => Or.inr rfl⟩)
      (hpL := fun h => by
        simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at h
        have hh0 := outcome_halted A (by rw [h]; rfl)
        change A.isHalted A.initConfig q₂ = true at hh0
        have hnf := poisedRMR_unhalted (hI_poised q₂ hq₂); rw [hh0] at hnf; cases hnf)
      (hnoAb := fun hm => by
        simp only [List.nil_append] at hm; obtain ⟨_, _, hc⟩ := hσ_step (.abort q₂) hm; cases hc)
      (hknow := fun z hz => by rw [List.nil_append, hK_false] at hz; cases hz) hh₂
    exact hsaf.won_unique σ q₁ q₂ (by simpa using hwin₁) (by simpa using hwin₂)
  let Q : Finset (Fin n) := if h : ∃ q ∈ I, A.isHalted C q = true then I.erase (Classical.choose h) else I
  have hQ_sub : Q ⊆ P := fun q hq => by
    dsimp only [Q] at hq; split_ifs at hq
    · exact hV_sub (hI_sub (Finset.mem_erase.1 hq).2)
    · exact hV_sub (hI_sub hq)
  have hQ_sub_I : Q ⊆ I := by dsimp only [Q]; split_ifs; exact Finset.erase_subset _ _; exact Finset.Subset.refl _
  have hQ_ge : P.card / (180 * (max ℓ 2) ^ 2) - 1 ≤ Q.card := by
    dsimp only [Q]; split_ifs with h
    · have := Finset.card_erase_add_one (Classical.choose_spec h).1; omega
    · exact Nat.le_trans (Nat.sub_le _ 1) hI_ge
  have hQ_unh : ∀ q ∈ Q, A.isHalted C q = false := fun q hq => by
    dsimp only [Q] at hq; split_ifs at hq with h
    · exact Bool.eq_false_iff.2 fun hh => (Finset.mem_erase.1 hq).1
        (hI_win q (Finset.mem_erase.1 hq).2 _ (Classical.choose_spec h).1 hh (Classical.choose_spec h).2)
    · exact Bool.eq_false_iff.2 fun hh => h ⟨q, hq, hh⟩
  have hQ_disj : Disjoint Q (A.lostSet C) := Finset.disjoint_left.2 fun q hq hl => by
    have h1 := hQ_unh q hq; have h2 := (lostSet_mem_halted A hl).2; rw [h1] at h2; cases h2
  have hrmr_I := (rmrSetAfter_poised_sched A hI_poised hσ_step hσ_nodup).2
  have hQ_rmr : ∀ q ∈ Q, rmrProc A.owner q E = 1 := fun q hq => by
    have hq_mem : SchedAct.step q ∈ σ := List.mem_map.2 ⟨q, Finset.mem_toList.2 (hQ_sub_I hq), rfl⟩
    have h1 := hrmr_I q (hQ_sub_I hq)
    simpa [rmrProc, rmrAfter, E, σ, hq_mem, execTrace_nil, runRMRState, initRMRState] using h1
  have hQ_took : ∀ q ∈ Q, tookSharedStep q E = true := fun q hq => by
    obtain ⟨ev, hev, hevp, _, _⟩ := hE_each (.step q) (List.mem_map.2 ⟨q, Finset.mem_toList.2 (hQ_sub_I hq), rfl⟩)
    simp only [tookSharedStep, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; refine ⟨ev, hev, hevp, ?_⟩
    rcases (hE_events ev hev).2 with ⟨_, _, hw, _⟩ | ⟨_, hr, _⟩ <;> [rw [hw]; rw [hr]] <;> rfl
  have hno_ab : ∀ p, SchedAct.abort p ∉ σ := fun p hm => by
    obtain ⟨_, _, hc⟩ := hσ_step (.abort p) hm; cases hc
  exact ⟨Q, hQ_sub, σ, hQ_ge, fun a ha => by obtain ⟨p, _, hp⟩ := hσ_step a ha; exact ⟨p, hp⟩,
    hsafe_σ, hQ_disj, hQ_rmr, hQ_took, hno_ab⟩

/-! ## Section 3: Round Induction (`(I1)–(I6)`) and `Eq.(49)–(51)` Arithmetic -/

/-- Canonical depth parameter `ℓ(n) = Nat.log 2 n / (12 * (Nat.log 2 (Nat.log 2 n) + 1))`. -/
def ellParam (n : Nat) : Nat :=
  let B := Nat.log 2 n; B / (12 * (Nat.log 2 B + 1))

private theorem twentyFour_log_succ_le (B : Nat) (hB : 192 ≤ B) : 24 * (Nat.log 2 B + 1) ≤ B := by
  by_cases hlt : B < 256
  · have hlog : Nat.log 2 B = 7 := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).2 (by omega))
      · exact (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by omega)
    rw [hlog]; omega
  · have hge : 256 ≤ B := by omega
    have hk : 8 ≤ Nat.log 2 B := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by omega)
    have hpow : 2 ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
    have hind : ∀ k, 8 ≤ k → 24 * (k + 1) ≤ 2 ^ k := fun k hk8 => by
      induction k with
      | zero => omega
      | succ k ih =>
          by_cases hk7 : k = 7
          · subst hk7; norm_num
          · have hk8' : 8 ≤ k := by omega
            have := ih hk8'; have h2k : 24 ≤ 2 ^ k := by omega
            calc 24 * (k + 1 + 1) = 24 * (k + 1) + 24 := by ring
              _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add this h2k
              _ = 2 ^ (k + 1) := by ring
    exact le_trans (hind _ hk) hpow

/-- For all `n ≥ 2^192`, `ellParam n ≥ 2`. -/
theorem two_le_ellParam {n : Nat} (hn : 2 ^ 192 ≤ n) : 2 ≤ ellParam n := by
  have hB : 192 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 hn
  have h24 := twentyFour_log_succ_le (Nat.log 2 n) hB
  exact (Nat.le_div_iff_mul_le (by positivity)).2 (by linarith)

/-- Core `Eq.(51)` power bound for `c = 12`, `n ≥ 2^192`: stopping at `ℓ - 1` leaves at least
`2^96` multiplicative slack below `n`, so `(n - 1) / (Nat.log 2 n)^(12 * (ℓ - 1)) ≥ 2`. -/
theorem log_pow_ell_sub_one_le {n : Nat} (hn : 2 ^ 192 ≤ n) :
    (Nat.log 2 n) ^ (12 * (ellParam n - 1)) * 2 ^ 96 ≤ n := by
  set B := Nat.log 2 n; set k := Nat.log 2 B; set ℓ := ellParam n
  have hB192 : 192 ≤ B := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 hn
  have hℓ2 : 2 ≤ ℓ := two_le_ellParam hn
  have hk7 : 7 ≤ k := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by omega)
  have hB_lt : B ≤ 2 ^ (k + 1) := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) B)
  have h_mul_le : ℓ * (12 * (k + 1)) ≤ B := Nat.div_mul_le_self B (12 * (k + 1))
  have h_exp_le : 12 * (ℓ - 1) * (k + 1) + 96 ≤ B := by
    have h12 : 96 ≤ 12 * (k + 1) := by omega
    calc 12 * (ℓ - 1) * (k + 1) + 96 ≤ 12 * (ℓ - 1) * (k + 1) + 12 * (k + 1) := Nat.add_le_add_left h12 _
      _ = ((ℓ - 1) + 1) * (12 * (k + 1)) := by ring
      _ = ℓ * (12 * (k + 1)) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
      _ ≤ B := h_mul_le
  have hpow_B : B ^ (12 * (ℓ - 1)) ≤ 2 ^ (12 * (ℓ - 1) * (k + 1)) := by
    calc B ^ (12 * (ℓ - 1)) ≤ (2 ^ (k + 1)) ^ (12 * (ℓ - 1)) := Nat.pow_le_pow_left hB_lt _
      _ = 2 ^ ((k + 1) * (12 * (ℓ - 1))) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (12 * (ℓ - 1) * (k + 1)) := by rw [mul_comm]
  calc B ^ (12 * (ℓ - 1)) * 2 ^ 96 ≤ 2 ^ (12 * (ℓ - 1) * (k + 1)) * 2 ^ 96 := Nat.mul_le_mul_right _ hpow_B
    _ = 2 ^ (12 * (ℓ - 1) * (k + 1) + 96) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) h_exp_le
    _ ≤ n := Nat.pow_log_le_self 2 (by omega)

-- Shared arithmetic step for `(I2)` shrinking by at most `1 / (360 * ℓ^2)`.
private theorem round_shrink_arith {n i : Nat} (hn : 2 ^ 192 ≤ n) (hi : i + 1 ≤ ellParam n - 1) :
    let B := Nat.log 2 n; let ℓ := ellParam n; let q := (n - 1) / B ^ (12 * (i + 1))
    2 ≤ q ∧ (q + 1) * (360 * ℓ ^ 2) + 2 ≤ q * B ^ 12 := by
  set B := Nat.log 2 n; set ℓ := ellParam n
  have hB192 : 192 ≤ B := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 hn
  have hℓ2 : 2 ≤ ℓ := two_le_ellParam hn
  have hpow_le : B ^ (12 * (i + 1)) ≤ B ^ (12 * (ℓ - 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 12 hi)
  have hbound : B ^ (12 * (i + 1)) * 2 ^ 96 ≤ n :=
    le_trans (Nat.mul_le_mul_right _ hpow_le) (log_pow_ell_sub_one_le hn)
  have hpos_d : 0 < B ^ (12 * (i + 1)) := Nat.pow_pos (by omega)
  have hq_ge : 2 ^ 95 ≤ (n - 1) / B ^ (12 * (i + 1)) := by
    refine (Nat.le_div_iff_mul_le hpos_d).2 ?_
    set d := B ^ (12 * (i + 1))
    set p95 := (2 : Nat) ^ 95
    have h96 : (2 : Nat) ^ 96 = 2 * p95 := by dsimp only [p95]; rw [show 96 = 1 + 95 from rfl, pow_add]; ring
    have hd_pos : 1 ≤ d := hpos_d
    have hp_pos : 1 ≤ p95 := Nat.one_le_pow _ _ (by omega)
    have hdp : d ≤ d * p95 := Nat.le_mul_of_pos_right d hp_pos
    calc p95 * d = d * p95 := by ring
      _ = d * p95 + d - d := (Nat.add_sub_cancel _ _).symm
      _ ≤ d * p95 + d * p95 - d := Nat.sub_le_sub_right (Nat.add_le_add_left hdp (d * p95)) d
      _ = d * (2 * p95) - d := by rw [Nat.two_mul p95, Nat.mul_add]
      _ = d * 2 ^ 96 - d := by rw [h96]
      _ ≤ n - d := Nat.sub_le_sub_right hbound d
      _ ≤ n - 1 := Nat.sub_le_sub_left hd_pos n
  have hq2 : 2 ≤ (n - 1) / B ^ (12 * (i + 1)) := le_trans (by decide) hq_ge
  have hℓB : 96 * ℓ ≤ B := by
    have hk7 : 7 ≤ Nat.log 2 B := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by omega)
    have hm : ℓ * (12 * (Nat.log 2 B + 1)) ≤ B := Nat.div_mul_le_self _ _
    exact le_trans (by nlinarith) hm
  have h360 : 360 * ℓ ^ 2 ≤ B ^ 2 := by nlinarith
  have hBsq : 1 ≤ B ^ 2 := by nlinarith
  have hB10 : 3 ≤ B ^ 10 := le_trans (by decide : 3 ≤ 192) (le_trans hB192 (Nat.le_self_pow (by omega) B))
  refine ⟨hq2, ?_⟩; set q := (n - 1) / B ^ (12 * (i + 1))
  calc (q + 1) * (360 * ℓ ^ 2) + 2 ≤ (2 * q) * B ^ 2 + q := by nlinarith
    _ ≤ (3 * B ^ 2) * q := by nlinarith
    _ ≤ B ^ 12 * q := by
        have : 3 * B ^ 2 ≤ B ^ 12 := calc 3 * B ^ 2 ≤ B ^ 10 * B ^ 2 := Nat.mul_le_mul_right _ hB10
          _ = B ^ 12 := by ring
        nlinarith
    _ = q * B ^ 12 := by ring

-- Any `0`-RMR solo run from `initConfig` accesses exclusively registers owned by `p`.
private theorem init_solo_zeroRMR_only_owned {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (p : Fin n) : ∀ t : Nat,
    rmrProc A.owner p (A.execTrace A.initConfig (List.replicate t (.step p))) = 0 →
    ∀ ev ∈ A.execTrace A.initConfig (List.replicate t (.step p)),
      ev.proc = p ∧ ∀ r, opAccessReg ev.op = some r → A.owner r = p := by
  intro t
  induction t with
  | zero => intro _ ev hev; simp at hev
  | succ t ih =>
      intro hrt
      have hrep : List.replicate (t + 1) (SchedAct.step p) = List.replicate t (.step p) ++ [.step p] :=
        List.replicate_succ'
      rw [hrep, execTrace_append, rmrProc_append] at hrt
      have hpre := ih (by omega)
      intro ev hev; rw [hrep, execTrace_append] at hev
      rcases List.mem_append.1 hev with h1 | h2
      · exact hpre ev h1
      · let Ct := A.execCfg A.initConfig (List.replicate t (.step p))
        let Et := A.execTrace A.initConfig (List.replicate t (.step p))
        have hstep : A.stepEvent Ct (.step p) = some ev := by
          cases hs : A.stepEvent Ct (.step p) with
          | none => rw [execTrace, hs] at h2; cases h2
          | some ev0 =>
              dsimp only [Ct] at hs
              simp only [execTrace, hs, List.mem_singleton] at h2
              rw [h2]
        have hevp : ev.proc = p := stepEvent_proc hstep
        refine ⟨hevp, fun r hr => ?_⟩
        have h1 : rmrAfter A.owner Et (A.execTrace Ct [.step p]) p = 0 :=
          Nat.eq_zero_of_add_eq_zero_left hrt
        rw [show A.execTrace Ct [.step p] = [ev] by simp [execTrace, hstep]] at h1
        have hinv_f : evIncursRMR A.owner ((runRMRState A.owner (initRMRState n R) Et).cache p) ev = false := by
          by_cases hc : evIncursRMR A.owner ((runRMRState A.owner (initRMRState n R) Et).cache p) ev = true
          · exfalso
            rw [rmrAfter, runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState] at h1
            simp only [hevp, hc, Function.update_self] at h1
            simp at h1
          · exact Bool.eq_false_iff.2 hc
        by_contra hown
        have hnocache : hasValidCache p r Et = false := Bool.eq_false_iff.2 fun hc => by
          have hb := hasValidCache_left_of_no_access p r [] Et
            (fun e he _ hap => hown ((hpre e he).2 r hap ▸ rfl)) (by simpa using hc)
          cases hb
        rw [← runRMRState_cache_init A.owner] at hnocache
        cases hop : ev.op with
        | abort => simp [hop, opAccessReg] at hr
        | read r' _ =>
            simp only [hop, opAccessReg, Option.some.injEq] at hr; rw [← hr] at hown hnocache
            have hne_b : (A.owner r' != p) = true := bne_iff_ne.2 hown
            simp [evIncursRMR, hop, hevp, hne_b, hnocache] at hinv_f
        | write r' _ =>
            simp only [hop, opAccessReg, Option.some.injEq] at hr; rw [← hr] at hown
            have hne_b : (A.owner r' != p) = true := bne_iff_ne.2 hown
            simp [evIncursRMR, hop, hevp, hne_b] at hinv_f

-- Shared safety deduction whenever every event in `execTrace init σ` touches only registers
-- owned by `ev.proc` (zero `inK` and universal `isHidden = true`).
private theorem safeSched_of_only_own_access {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (σ : Schedule n)
    (hown : ∀ ev ∈ A.execTrace A.initConfig σ,
      ∀ r, opAccessReg ev.op = some r → A.owner r = ev.proc) : A.SafeSched σ := by
  set E := A.execTrace A.initConfig σ; set C := A.execCfg A.initConfig σ
  have hread_tag : ∀ (τ : Schedule n) (ev : ExecEvent n R V),
      ev ∈ A.execTrace A.initConfig τ →
      (∀ e ∈ A.execTrace A.initConfig τ, ∀ r, opAccessReg e.op = some r → A.owner r = e.proc) →
      ∀ r q tag, ev.op = .read r (q, some tag) → q = ev.proc := fun τ => by
    induction τ using List.reverseRecOn with
    | nil => intro _ h; simp [execTrace] at h
    | append_singleton τ a ih =>
        intro ev hev htau r q tag hop; rw [execTrace_append] at hev
        have hsub_tau : ∀ e ∈ A.execTrace A.initConfig τ, ∀ r', opAccessReg e.op = some r' →
            A.owner r' = e.proc := fun e he => htau e (by rw [execTrace_append]; simp [he])
        rcases List.mem_append.1 hev with h1 | h2
        · exact ih ev h1 hsub_tau r q tag hop
        · cases hs : A.stepEvent (A.execCfg A.initConfig τ) a with
          | none => simp [execTrace, hs] at h2
          | some ev0 =>
              simp [execTrace, hs] at h2; rw [← h2] at hs
              cases a with
              | abort x =>
                  simp only [stepEvent] at hs; split_ifs at hs
                  simp only [Option.some.injEq] at hs; rw [← hs] at hop; cases hop
              | step x =>
                  simp only [stepEvent] at hs
                  cases hact : A.action x ((A.execCfg A.initConfig τ).proc x) with
                  | halted _ => simp [hact] at hs
                  | write _ _ _ => simp [hact] at hs; rw [← hs] at hop; cases hop
                  | read r' _ =>
                      simp only [hact, Option.some.injEq] at hs; rw [← hs] at hop
                      simp only [ExecOp.read.injEq] at hop; obtain ⟨rfl, hmem⟩ := hop
                      rw [← lastWriteVal_execTrace] at hmem
                      obtain ⟨_, _, b, hA, hEeq, _⟩ := lastWriteVal_some_spec A.owner r' _ hmem
                      have hbm : (⟨b, .write r' (q, some tag), hA⟩ : ExecEvent n R V) ∈
                          A.execTrace A.initConfig τ := by rw [hEeq]; simp
                      have hbq := execTrace_write_proc_eq A A.initConfig τ _ hbm r' _ rfl; dsimp only at hbq
                      have ho1 := htau ev (by
                          rw [execTrace_append]
                          exact List.mem_append_right _ (by simp [execTrace, stepEvent, hact, hs]))
                        r' (by simp [← hs, opAccessReg])
                      have ho2 := hsub_tau ⟨b, .write r' (q, some tag), hA⟩ hbm r' (by simp [opAccessReg])
                      exact hbq.symm.trans (ho2.symm.trans ho1)
  have hK_false : ∀ p q, inK A.owner p q E = false := fun p q => by
    simp only [inK, inK1, inK2, inK3, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hpq : p = q; · left; simp [hpq]
      · right; rw [List.any_eq_false]; intro ev hev; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hevp; cases hop : ev.op <;> simp; rename_i r val
        rcases val with ⟨v1, _ | tag⟩
        · simp
        · intro hv1
          exact False.elim (hpq (hevp.symm.trans ((hread_tag σ ev hev hown r v1 tag hop).symm.trans hv1)))
    · by_cases hpq : p = q; · left; left; simp [hpq]
      · right; rw [List.any_eq_false]; intro ev hev; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hevp; cases hop : ev.op <;> simp; rename_i r _; intro hq
        exact hpq (hevp.symm.trans ((hown ev hev r (by simp [hop, opAccessReg])).symm.trans hq))
    · by_cases hpq : p = q; · left; left; simp [hpq]
      · right
        suffices hhw : ∀ Esub : List (ExecEvent n R V),
            (∀ ev ∈ Esub, ev ∈ E) → hasWriteToOwnedBeforeHalt A.owner p q Esub = false from hhw E (fun _ h => h)
        intro Esub hsub
        induction Esub with
        | nil => rfl
        | cons ev Esub ih =>
            simp only [hasWriteToOwnedBeforeHalt]
            by_cases hc : (ev.proc == p && ev.haltedAfter) = true
            · simp [hc]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              rw [ih (fun e he => hsub e (List.mem_cons_of_mem _ he))]
              cases hop : ev.op <;> simp
              rename_i r _; intro hevp hownq
              exact hpq ((hevp.symm.trans ((hown ev (hsub ev List.mem_cons_self) r
                (by simp [hop, opAccessReg])).symm.trans hownq)).symm)
  refine ⟨(fun p q hk => by rw [hK_false] at hk; cases hk), fun p hnotH => ?_⟩
  exfalso
  have hH : isHidden A.owner (A.lostSet C) p E = true := by
    simp only [isHidden, List.all_eq_true]; intro r _
    by_cases hownr : A.owner r = p
    · simp only [isHiddenAt, beq_iff_eq.2 hownr, ↓reduceIte, List.all_eq_true]
      intro ev hev; cases hop : ev.op with
      | abort | read _ _ => simp
      | write r' _ =>
          simp only [Bool.not_and, Bool.not_eq_true', Bool.or_eq_true,
            Bool.not_eq_false', decide_eq_true_eq]
          by_cases hrr' : r' = r <;> by_cases hep : ev.proc = p
          · simp [hep]
          · exact False.elim (hep ((hown ev hev r' (by simp [hop, opAccessReg])).symm.trans (hrr' ▸ hownr)))
          · exact Or.inl (Or.inl (beq_false_of_ne hrr'))
          · exact Or.inl (Or.inl (beq_false_of_ne hrr'))
    · simp only [isHiddenAt, beq_false_of_ne hownr, Bool.false_eq_true, ↓reduceIte,
        hiddenRemoteAux, bne_iff_ne, ne_eq]
      suffices hc : ∀ Esub : List (ExecEvent n R V), (∀ ev ∈ Esub, ev ∈ E) →
          Esub.foldl (stepHiddenRemote (A.lostSet C) p r) .clean = .clean from
        by rw [hc E (fun _ h => h)]; decide
      intro Esub hsub
      induction Esub with
      | nil => rfl
      | cons ev Esub ih =>
          simp only [List.foldl_cons]; have hevE := hsub ev List.mem_cons_self
          have hstep : stepHiddenRemote (A.lostSet C) p r .clean ev = .clean := by
            cases hop : ev.op with
            | abort => simp [stepHiddenRemote, hop]
            | read r' _ =>
                by_cases hp : ev.proc = p <;> by_cases hr' : r' = r <;> simp [stepHiddenRemote, hop, hp, hr']
                subst hp hr'; exact absurd (hown ev hevE r' (by simp [hop, opAccessReg])) hownr
            | write r' _ =>
                by_cases hr' : r' = r
                · subst hr'; have hne : ev.proc ≠ p :=
                    fun hp => hownr (hp ▸ hown ev hevE r' (by simp [hop, opAccessReg]))
                  simp only [stepHiddenRemote, hop, beq_self_eq_true, beq_false_of_ne hne]
                  split_ifs <;> rfl
                · simp [stepHiddenRemote, hop, beq_false_of_ne hr']
          rw [hstep]; exact ih (fun e he => hsub e (List.mem_cons_of_mem _ he))
  rw [hH] at hnotH; cases hnotH

-- Execute disjoint `0`-RMR local-segment prefixes (`p ∈ P_pos`) from `initConfig`, preserving safety,
-- `lostSet = ∅`, and each `p`'s solo state.
private theorem run_init_pos_solo_prefixes {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (tp : Fin n → Nat) (hsafe_solo : ∀ p,
      A.isHalted (A.execCfg A.initConfig (List.replicate (tp p) (.step p))) p = false ∧
      rmrProc A.owner p (A.execTrace A.initConfig (List.replicate (tp p) (.step p))) = 0) :
    ∀ qs : List (Fin n), qs.Nodup →
      let σ := (qs.map (fun p => List.replicate (tp p) (.step p))).flatten
      A.SafeSched σ ∧
      A.lostSet (A.execCfg A.initConfig σ) = ∅ ∧
      (∀ ev ∈ A.execTrace A.initConfig σ, ev.proc ∈ qs ∧ ∀ r, opAccessReg ev.op = some r → A.owner r = ev.proc) ∧
      (∀ p ∈ qs, (A.execCfg A.initConfig σ).proc p =
          (A.execCfg A.initConfig (List.replicate (tp p) (.step p))).proc p ∧
        (A.execCfg A.initConfig σ).aborted p = false ∧
        rmrProc A.owner p (A.execTrace A.initConfig σ) = 0 ∧
        (0 < tp p → tookSharedStep p (A.execTrace A.initConfig σ) = true)) ∧
      (∀ p, SchedAct.abort p ∉ σ) := by
  intro qs
  induction qs using List.reverseRecOn with
  | nil =>
      intro _
      dsimp only
      refine ⟨⟨fun _ _ hk => by simp [inK, inK1, inK2, inK3, tookSharedStep,
          hasWriteToOwnedBeforeHalt] at hk, fun _ _ => Or.inr rfl⟩, ?_,
        (fun _ h => by simp at h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      ext p; simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq,
        Finset.notMem_empty, iff_false]
      intro hp_loss
      simp only [List.map_nil, List.flatten_nil, execCfg_nil] at hp_loss
      have hh_init : A.isHalted A.initConfig p = true := outcome_halted A (by rw [hp_loss]; rfl)
      have h1 := (hsafe_solo p).1
      rw [isHalted, (A.halted_preserved_exec A.initConfig p hh_init (List.replicate (tp p) (.step p))).1,
        ← isHalted, hh_init] at h1
      cases h1
  | append_singleton rs q ih =>
      intro hnd; rw [List.nodup_append] at hnd
      have hq_not_rs : q ∉ rs := fun hm => hnd.2.2 q hm q List.mem_cons_self rfl
      obtain ⟨_, ih_lost, ih_ev, ih_p, ih_nab⟩ := ih hnd.1
      let σ_rs : Schedule n := (rs.map (fun p => List.replicate (tp p) (.step p))).flatten
      let σ_q : Schedule n := List.replicate (tp q) (.step q)
      let C_rs := A.execCfg A.initConfig σ_rs; let E_rs := A.execTrace A.initConfig σ_rs
      have hq_prefix_eq : ∀ m ≤ tp q,
          A.execTrace C_rs (List.replicate m (.step q)) = A.execTrace A.initConfig (List.replicate m (.step q)) ∧
          (A.execCfg C_rs (List.replicate m (.step q))).proc q =
            (A.execCfg A.initConfig (List.replicate m (.step q))).proc q ∧
          (A.execCfg C_rs (List.replicate m (.step q))).aborted q = false ∧
          (A.execCfg C_rs (List.replicate m (.step q))).writeSeq q =
            (A.execCfg A.initConfig (List.replicate m (.step q))).writeSeq q ∧
          (∀ r, A.owner r = q → (A.execCfg C_rs (List.replicate m (.step q))).mem r =
            (A.execCfg A.initConfig (List.replicate m (.step q))).mem r) := by
        intro m hm
        induction m with
        | zero =>
            have hno_q : ∀ act ∈ σ_rs, schedProc act ≠ q := fun act ha => by
              simp only [σ_rs, List.mem_flatten, List.mem_map] at ha
              obtain ⟨_, ⟨x, hx, rfl⟩, ha'⟩ := ha
              rw [(List.mem_replicate.1 ha').2, schedProc]; exact fun heq => hq_not_rs (heq ▸ hx)
            have hco := execCfg_other_eq A A.initConfig σ_rs hno_q
            refine ⟨rfl, hco.1, hco.2.1, hco.2.2, fun r hown => ?_⟩
            change C_rs.mem r = (A.execCfg A.initConfig []).mem r
            dsimp only [C_rs]; rw [← lastWriteVal_execTrace, ← lastWriteVal_execTrace]
            change lastWriteVal A.owner r E_rs = lastWriteVal A.owner r []
            exact foldl_stepLastWrite_eq_of_no_write r (A.owner r, none) E_rs fun ev hev _ hop =>
              hq_not_rs (hown ▸ (ih_ev ev hev).2 r (by simp [opAccessReg, hop]) ▸ (ih_ev ev hev).1)
        | succ m ihm =>
            obtain ⟨htr, hpr, hab, hws, hmem⟩ := ihm (Nat.le_of_succ_le hm)
            have hrep : List.replicate (m + 1) (SchedAct.step q) = List.replicate m (.step q) ++ [.step q] :=
              List.replicate_succ'
            have hr0_m1 : rmrProc A.owner q (A.execTrace A.initConfig (List.replicate (m + 1) (.step q))) = 0 := by
              have hadd : List.replicate (tp q) (SchedAct.step q) =
                  List.replicate (m + 1) (.step q) ++ List.replicate (tp q - (m + 1)) (.step q) := by
                rw [← List.replicate_add]; congr 1; omega
              have := (hsafe_solo q).2; rw [hadd, execTrace_append, rmrProc_append] at this; omega
            let Cq := A.execCfg A.initConfig (List.replicate m (.step q))
            let Cq' := A.execCfg C_rs (List.replicate m (.step q))
            have hpr' : Cq'.proc q = Cq.proc q := hpr
            have hab' : Cq'.aborted q = false := hab
            have hws' : Cq'.writeSeq q = Cq.writeSeq q := hws
            have hmem' : ∀ r, A.owner r = q → Cq'.mem r = Cq.mem r := hmem
            have hnf_m : A.isHalted Cq q = false := by
              by_contra hnb
              have hnb_t : A.isHalted Cq q = true := Bool.eq_true_of_not_eq_false hnb
              have hhal := (A.halted_preserved_exec Cq q hnb_t (List.replicate (tp q - m) (.step q))).1
              have hadd : List.replicate (tp q) (SchedAct.step q) =
                  List.replicate m (.step q) ++ List.replicate (tp q - m) (.step q) := by
                rw [← List.replicate_add]; congr 1; omega
              have h1 := (hsafe_solo q).1
              rw [hadd, execCfg_append, isHalted, hhal, ← isHalted, hnb_t] at h1
              cases h1
            cases hact : A.action q (Cq.proc q) with
            | halted _ => simp [isHalted, hact, RegAction.isHalted] at hnf_m
            | write r pay nxt =>
                let ev : ExecEvent n R V := ⟨q, .write r (q, some (Cq.writeSeq q, pay)), (A.action q nxt).isHalted⟩
                have hs1 : A.stepEvent Cq (.step q) = some ev := by simp [stepEvent, hact, ev]
                have hs2 : A.stepEvent Cq' (.step q) = some ev := by
                  simp [stepEvent, hpr', hact, hws', ev]
                refine ⟨by
                    rw [hrep, execTrace_append, execTrace_append, htr]
                    rw [show A.execTrace Cq [.step q] = [ev] by simp [execTrace, hs1],
                        show A.execTrace Cq' [.step q] = [ev] by simp [execTrace, hs2]],
                  by rw [hrep, execCfg_append, execCfg_append]
                     change (A.stepCfg Cq' (.step q)).proc q = (A.stepCfg Cq (.step q)).proc q
                     simp [stepCfg, hpr', hact],
                  by rw [hrep, execCfg_append]
                     change (A.stepCfg Cq' (.step q)).aborted q = false
                     simp [stepCfg, hpr', hact, hab'],
                  by rw [hrep, execCfg_append, execCfg_append]
                     change (A.stepCfg Cq' (.step q)).writeSeq q = (A.stepCfg Cq (.step q)).writeSeq q
                     simp [stepCfg, hpr', hact, hws'],
                  fun r' hr' => ?_⟩
                rw [hrep, execCfg_append, execCfg_append]
                change (A.stepCfg Cq' (.step q)).mem r' = (A.stepCfg Cq (.step q)).mem r'
                simp only [stepCfg, hpr', hact]
                by_cases hrr' : r' = r
                · subst hrr'; simp [Function.update_self, hws']
                · simp only [Function.update_of_ne hrr']; exact hmem' r' hr'
            | read r cont =>
                have hs_mem : (⟨q, .read r (Cq.mem r), (A.action q (cont (Cq.mem r))).isHalted⟩ : ExecEvent n R V) ∈
                    A.execTrace A.initConfig (List.replicate (m + 1) (.step q)) := by
                  rw [hrep, execTrace_append]; apply List.mem_append_right
                  dsimp only [Cq] at hact ⊢; simp [execTrace, stepEvent, hact]
                have ho_q : A.owner r = q :=
                  (init_solo_zeroRMR_only_owned A q (m + 1) hr0_m1 _ hs_mem).2 r (by simp [opAccessReg])
                have hmr : Cq'.mem r = Cq.mem r := hmem' r ho_q
                let ev : ExecEvent n R V := ⟨q, .read r (Cq.mem r), (A.action q (cont (Cq.mem r))).isHalted⟩
                have hs1 : A.stepEvent Cq (.step q) = some ev := by simp [stepEvent, hact, ev]
                have hs2 : A.stepEvent Cq' (.step q) = some ev := by
                  simp [stepEvent, hpr', hact, hmr, ev]
                refine ⟨by
                    rw [hrep, execTrace_append, execTrace_append, htr]
                    rw [show A.execTrace Cq [.step q] = [ev] by simp [execTrace, hs1],
                        show A.execTrace Cq' [.step q] = [ev] by simp [execTrace, hs2]],
                  by rw [hrep, execCfg_append, execCfg_append]
                     change (A.stepCfg Cq' (.step q)).proc q = (A.stepCfg Cq (.step q)).proc q
                     simp [stepCfg, hpr', hact, hmr],
                  by rw [hrep, execCfg_append]
                     change (A.stepCfg Cq' (.step q)).aborted q = false
                     simp [stepCfg, hpr', hact, hab'],
                  by rw [hrep, execCfg_append, execCfg_append]
                     change (A.stepCfg Cq' (.step q)).writeSeq q = (A.stepCfg Cq (.step q)).writeSeq q
                     simp [stepCfg, hpr', hact, hws'],
                  fun r' hr' => by
                    rw [hrep, execCfg_append, execCfg_append]
                    change (A.stepCfg Cq' (.step q)).mem r' = (A.stepCfg Cq (.step q)).mem r'
                    simp [stepCfg, hpr', hact, hmem' r' hr']⟩
      obtain ⟨htr_q, hpr_q, hab_q, _, _⟩ := hq_prefix_eq (tp q) le_rfl
      have hsplit : ((rs ++ [q]).map (fun p => List.replicate (tp p) (.step p))).flatten = σ_rs ++ σ_q := by
        simp [σ_rs, σ_q, List.map_append, List.flatten_append]
      have hrmr_q0 : rmrProc A.owner q (A.execTrace A.initConfig (σ_rs ++ σ_q)) = 0 := by
        rw [execTrace_append, rmrProc_append]
        change rmrProc A.owner q E_rs + rmrAfter A.owner E_rs (A.execTrace C_rs σ_q) q = 0
        dsimp only [σ_q]; rw [htr_q]
        have h1 : rmrProc A.owner q E_rs = 0 := by
          have h0 := rmrAfter_eq_zero_of_not_mem A.owner [] E_rs (p := q) fun ev hev heq =>
            hq_not_rs (heq ▸ (ih_ev ev hev).1)
          simpa [rmrAfter, rmrProc, runRMRState, initRMRState] using h0
        have h2 : rmrAfter A.owner E_rs (A.execTrace A.initConfig (List.replicate (tp q) (.step q))) q = 0 := by
          suffices hz : ∀ (E_sub : List (ExecEvent n R V)) (st : RMRState n R),
              (∀ ev ∈ E_sub, ev.proc = q ∧ ∀ r, opAccessReg ev.op = some r → A.owner r = q) →
              (runRMRState A.owner st E_sub).rmr q = st.rmr q by
            simp only [rmrAfter]
            rw [hz _ _ (init_solo_zeroRMR_only_owned A q (tp q) (hsafe_solo q).2)]
          intro E_sub st hsub_q
          induction E_sub generalizing st with
          | nil => rfl
          | cons ev E iht =>
              have hev := hsub_q ev List.mem_cons_self
              have hinv_f : evIncursRMR A.owner (st.cache ev.proc) ev = false := by
                cases hop : ev.op with
                | abort => simp [evIncursRMR, hop]
                | read r' _ =>
                    have h1 := (hev.2 r' (by simp [opAccessReg, hop])).trans hev.1.symm
                    simp [evIncursRMR, hop, h1]
                | write r' _ =>
                    have h1 := (hev.2 r' (by simp [opAccessReg, hop])).trans hev.1.symm
                    simp [evIncursRMR, hop, h1]
              have hstep_rmr : (stepRMRState A.owner st ev).rmr q = st.rmr q := by simp [stepRMRState, hinv_f]
              rw [runRMRState, List.foldl_cons, ← runRMRState,
                iht _ (fun e he => hsub_q e (List.mem_cons_of_mem _ he)), hstep_rmr]
        rw [h1, Nat.zero_add]; exact h2
      have hev_all : ∀ ev ∈ A.execTrace A.initConfig (σ_rs ++ σ_q),
          ev.proc ∈ rs ++ [q] ∧ ∀ r, opAccessReg ev.op = some r → A.owner r = ev.proc := fun ev hev => by
        rw [execTrace_append] at hev
        change ev ∈ E_rs ++ A.execTrace C_rs σ_q at hev
        dsimp only [σ_q] at hev; rw [htr_q] at hev
        rcases List.mem_append.1 hev with h1 | h2
        · exact ⟨List.mem_append_left _ (ih_ev ev h1).1, (ih_ev ev h1).2⟩
        · have ho := init_solo_zeroRMR_only_owned A q (tp q) (hsafe_solo q).2 ev h2
          exact ⟨ho.1 ▸ by simp, fun r hr => (ho.2 r hr).trans ho.1.symm⟩
      have hlost_new : A.lostSet (A.execCfg A.initConfig (σ_rs ++ σ_q)) = ∅ := by
        ext x; simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq,
          Finset.notMem_empty, iff_false]; intro hloss
        by_cases hxq : x = q
        · subst hxq; rw [execCfg_append] at hloss
          have h1 : A.isHalted (A.execCfg C_rs σ_q) x = true := outcome_halted A (by rw [hloss]; rfl)
          dsimp only [σ_q] at h1; rw [isHalted, hpr_q, ← isHalted, (hsafe_solo x).1] at h1
          cases h1
        · have hno : ∀ act ∈ σ_q, schedProc act ≠ x := fun act ha => by
            rw [(List.mem_replicate.1 ha).2, schedProc]; exact fun h => hxq h.symm
          have hco := (execCfg_other_eq A C_rs σ_q hno).1
          rw [execCfg_append] at hloss
          have hx_rs : x ∈ A.lostSet C_rs := by
            simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, outcome] at hloss ⊢
            rw [hco] at hloss; exact hloss
          rw [ih_lost] at hx_rs; cases hx_rs
      rw [hsplit]
      refine ⟨safeSched_of_only_own_access A (σ_rs ++ σ_q) fun ev hev => (hev_all ev hev).2,
        hlost_new, hev_all, fun p hp => ?_, fun p hm => ?_⟩
      · rcases List.mem_append.1 hp with hp_rs | hp_q
        · have hpne : q ≠ p := fun h => hq_not_rs (h ▸ hp_rs)
          have hno_p : ∀ act ∈ σ_q, schedProc act ≠ p := fun act ha => by
            rw [(List.mem_replicate.1 ha).2, schedProc]; exact hpne
          have hco := execCfg_other_eq A C_rs σ_q hno_p
          have hr_no := rmrAfter_eq_zero_of_not_mem A.owner E_rs (A.execTrace C_rs σ_q) (p := p)
            fun ev hev heq => by
              dsimp only [σ_q] at hev; rw [htr_q] at hev
              exact hpne (heq ▸ (mem_execTrace_replicate_step A A.initConfig q (tp q) hev).symm)
          obtain ⟨hp1, hp2, hp3, hp4⟩ := ih_p p hp_rs
          refine ⟨by rw [execCfg_append]; change (A.execCfg C_rs σ_q).proc p = _; rw [hco.1]; exact hp1,
            by rw [execCfg_append]; change (A.execCfg C_rs σ_q).aborted p = false; rw [hco.2.1]; exact hp2,
            ?_, fun ht => ?_⟩
          · rw [execTrace_append, rmrProc_append]
            change rmrProc A.owner p E_rs + rmrAfter A.owner E_rs (A.execTrace C_rs σ_q) p = 0
            rw [hp3, hr_no]
          · rw [execTrace_append]; simp only [tookSharedStep, List.any_append, Bool.or_eq_true]
            exact Or.inl (hp4 ht)
        · rw [List.mem_singleton.1 hp_q]
          refine ⟨by rw [execCfg_append]; exact hpr_q, by rw [execCfg_append]; exact hab_q, hrmr_q0, fun ht => ?_⟩
          have hnf0 : A.isHalted (A.execCfg A.initConfig []) q = false := by
            by_contra hb
            have hbt : A.isHalted A.initConfig q = true := Bool.eq_true_of_not_eq_false hb
            have hhal := (A.halted_preserved_exec A.initConfig q hbt σ_q).1
            have h1 := (hsafe_solo q).1
            change A.isHalted (A.execCfg A.initConfig σ_q) q = false at h1
            rw [isHalted, hhal, ← isHalted, hbt] at h1; cases h1
          have htook_q : tookSharedStep q (A.execTrace A.initConfig σ_q) = true := by
            have h1 : tp q = 1 + (tp q - 1) := by omega
            have hs : σ_q = [.step q] ++ List.replicate (tp q - 1) (.step q) := by
              dsimp only [σ_q]; conv_lhs => rw [h1, List.replicate_add]
              rfl
            rw [hs, execTrace_append]; simp only [tookSharedStep, List.any_append, Bool.or_eq_true]; left
            cases hact : A.action q (A.initState q) with
            | halted _ => simp [isHalted, initConfig, hact, RegAction.isHalted] at hnf0
            | read _ _ => simp [execTrace, stepEvent, initConfig, hact, ExecOp.isSharedMem]
            | write _ _ _ => simp [execTrace, stepEvent, initConfig, hact, ExecOp.isSharedMem]
          rw [execTrace_append]; change tookSharedStep q (E_rs ++ A.execTrace C_rs σ_q) = true
          dsimp only [σ_q] at htook_q ⊢; rw [htr_q]
          simp only [tookSharedStep, List.any_append, Bool.or_eq_true]
          exact Or.inr (by simpa [tookSharedStep] using htook_q)
      · rcases List.mem_append.1 hm with h1 | h2
        · exact ih_nab p h1
        · cases (List.mem_replicate.1 h2).2

-- Base case (`i = 0 → i = 1`) of the round induction (`P_pos` vs `P_zero` split at `initConfig`).
private theorem round1_init_step {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    [DecidableEq V] (hcor : A.AbortableLECorrect)
    (hinit : ∀ p, A.isHalted A.initConfig p = false)
    (hn : 2 ^ 192 ≤ n) (h_all_le : ∀ σ q, rmrProc A.owner q (A.execTrace A.initConfig σ) ≤ ellParam n) :
    ∃ (σ₁ : Schedule n) (P₁ : Finset (Fin n)),
      A.SafeSched σ₁ ∧
      (n - 1) / (Nat.log 2 n) ^ 12 ≤ (P₁ \ A.lostSet (A.execCfg A.initConfig σ₁)).card ∧
      (∀ p ∈ P₁ \ A.lostSet (A.execCfg A.initConfig σ₁),
        rmrProc A.owner p (A.execTrace A.initConfig σ₁) = 1) ∧
      (∀ p ∈ P₁ \ A.lostSet (A.execCfg A.initConfig σ₁),
        tookSharedStep p (A.execTrace A.initConfig σ₁) = true) ∧
      (∀ p ∈ P₁ \ A.lostSet (A.execCfg A.initConfig σ₁), SchedAct.abort p ∉ σ₁) := by
  classical
  set ℓ := ellParam n; have hℓ2 : 2 ≤ ℓ := two_le_ellParam hn; have hℓ1 : 1 ≤ ℓ := by omega
  let InitSoloHalt0 (p : Fin n) : Prop :=
    ∃ k, A.isHalted (A.execCfg A.initConfig (List.replicate k (.step p))) p = true ∧
      rmrProc A.owner p (A.execTrace A.initConfig (List.replicate k (.step p))) = 0
  have h_uniq0 : ∀ p₁ p₂ : Fin n, InitSoloHalt0 p₁ → InitSoloHalt0 p₂ → p₁ = p₂ := by
    intro p₁ p₂ ⟨k₁, hh₁, hr₁⟩ ⟨k₂, hh₂, hr₂⟩; by_contra hne
    have hwin : ∀ p k, A.isHalted (A.execCfg A.initConfig (List.replicate k (.step p))) p = true →
        rmrProc A.owner p (A.execTrace A.initConfig (List.replicate k (.step p))) = 0 →
        A.outcome (A.execCfg A.initConfig (List.replicate k (.step p))) p = some .leader := fun p k hh hr => by
      have hs := safeSched_of_only_own_access A (List.replicate k (.step p)) fun ev hev =>
        (init_solo_zeroRMR_only_owned A p k hr ev hev).1 ▸
          (init_solo_zeroRMR_only_owned A p k hr ev hev).2
      exact claim16_wins_starting_in_safe A hcor.safety (σ₀ := [])
        ⟨fun _ _ hk => by simp [execTrace, inK, inK1, inK2, inK3, tookSharedStep,
          hasWriteToOwnedBeforeHalt] at hk, fun _ _ => Or.inr rfl⟩
        (fun hm => by
          have h1 := hinit p; have h2 := (lostSet_mem_halted A hm).2
          change A.isHalted A.initConfig p = true at h2; rw [h1] at h2; cases h2)
        (fun hm => by simp only [List.nil_append] at hm; cases (List.mem_replicate.1 hm).2)
        (fun q hq => by
          rw [List.nil_append] at hq; have hpq := hs.1 p q hq
          simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hpq
          by_cases hqp : q = p
          · exfalso; subst hqp; simp [inK, inK1, inK2, inK3] at hq
          · exfalso; have hno : ∀ act ∈ List.replicate k (SchedAct.step p), schedProc act ≠ q := fun a ha => by
              rw [(List.mem_replicate.1 ha).2, schedProc]; exact fun h => hqp h.symm
            have ho := (execCfg_other_eq A A.initConfig _ hno).1
            have hh_q : A.isHalted A.initConfig q = true := outcome_halted A
              (by simp only [outcome] at hpq ⊢; rw [ho] at hpq; rw [hpq]; rfl)
            change A.isHalted A.initConfig q = true at hh_q
            rw [hinit q] at hh_q; cases hh_q)
        hh
    have hw₁ := hwin p₁ k₁ hh₁ hr₁; have hw₂ := hwin p₂ k₂ hh₂ hr₂
    have hwin_both :
        A.outcome (A.execCfg A.initConfig (List.replicate k₁ (.step p₁) ++ List.replicate k₂ (.step p₂))) p₁ =
          some .leader ∧
        A.outcome (A.execCfg A.initConfig (List.replicate k₁ (.step p₁) ++ List.replicate k₂ (.step p₂))) p₂ =
          some .leader := by
      refine ⟨?_, ?_⟩
      · rw [execCfg_append]
        have hpr := (A.halted_preserved_exec
          (A.execCfg A.initConfig (List.replicate k₁ (.step p₁))) p₁ hh₁
          (List.replicate k₂ (.step p₂))).2.2.2.2
        rw [hpr]; exact hw₁
      · rw [execCfg_append]
        suffices hsuf : ∀ m ≤ k₂,
            (A.execCfg (A.execCfg A.initConfig (List.replicate k₁ (.step p₁)))
              (List.replicate m (.step p₂))).proc p₂ =
              (A.execCfg A.initConfig (List.replicate m (.step p₂))).proc p₂ ∧
            (∀ r, A.owner r = p₂ →
              (A.execCfg (A.execCfg A.initConfig (List.replicate k₁ (.step p₁)))
                (List.replicate m (.step p₂))).mem r =
                (A.execCfg A.initConfig (List.replicate m (.step p₂))).mem r) ∧
            (A.execCfg (A.execCfg A.initConfig (List.replicate k₁ (.step p₁)))
              (List.replicate m (.step p₂))).writeSeq p₂ =
              (A.execCfg A.initConfig (List.replicate m (.step p₂))).writeSeq p₂ by
          have hs := (hsuf k₂ le_rfl).1
          dsimp only [outcome] at hw₂ ⊢; rw [hs]; exact hw₂
        intro m hm
        induction m with
        | zero =>
            have hco := execCfg_other_eq A A.initConfig (List.replicate k₁ (.step p₁)) fun act ha => by
              rw [(List.mem_replicate.1 ha).2, schedProc]; exact hne
            refine ⟨hco.1, fun r hown => ?_, hco.2.2⟩
            change (A.execCfg A.initConfig (List.replicate k₁ (.step p₁))).mem r =
              (A.execCfg A.initConfig []).mem r
            rw [← lastWriteVal_execTrace, ← lastWriteVal_execTrace]
            change lastWriteVal A.owner r (A.execTrace A.initConfig (List.replicate k₁ (.step p₁))) =
              lastWriteVal A.owner r []
            exact foldl_stepLastWrite_eq_of_no_write r _ _ fun ev hev _ hop => by
              have ho := init_solo_zeroRMR_only_owned A p₁ k₁ hr₁ ev hev
              exact hne ((ho.2 r (by simp [opAccessReg, hop])).symm.trans hown)
        | succ m ihm =>
            obtain ⟨hp, hmem, hws⟩ := ihm (Nat.le_of_succ_le hm)
            have hrep : List.replicate (m + 1) (SchedAct.step p₂) = List.replicate m (.step p₂) ++ [.step p₂] :=
              List.replicate_succ'
            have hr0_m1 : rmrProc A.owner p₂ (A.execTrace A.initConfig (List.replicate (m + 1) (.step p₂))) = 0 := by
              have hadd : List.replicate k₂ (SchedAct.step p₂) =
                  List.replicate (m + 1) (.step p₂) ++ List.replicate (k₂ - (m + 1)) (.step p₂) := by
                rw [← List.replicate_add]; congr 1; omega
              rw [hadd, execTrace_append, rmrProc_append] at hr₂; omega
            set Cm := A.execCfg A.initConfig (List.replicate m (.step p₂))
            rw [hrep, execCfg_append, execCfg_append]
            cases hact : A.action p₂ (Cm.proc p₂) with
            | halted _ =>
                refine ⟨?_, ?_, ?_⟩
                · change (A.stepCfg _ (.step p₂)).proc p₂ = (A.stepCfg Cm (.step p₂)).proc p₂; simp [stepCfg, hp, hact]
                · intro r hr; change (A.stepCfg _ (.step p₂)).mem r = (A.stepCfg Cm (.step p₂)).mem r
                  simp [stepCfg, hp, hact, hmem r hr]
                · change (A.stepCfg _ (.step p₂)).writeSeq p₂ = (A.stepCfg Cm (.step p₂)).writeSeq p₂
                  simp [stepCfg, hp, hact, hws]
            | write r pay nxt =>
                refine ⟨?_, ?_, ?_⟩
                · change (A.stepCfg _ (.step p₂)).proc p₂ = (A.stepCfg Cm (.step p₂)).proc p₂; simp [stepCfg, hp, hact]
                · intro r' hr'; change (A.stepCfg _ (.step p₂)).mem r' = (A.stepCfg Cm (.step p₂)).mem r'
                  simp only [stepCfg, hp, hact, hws]
                  by_cases hrr' : r' = r
                  · subst hrr'; simp
                  · simp only [Function.update_of_ne hrr']; exact hmem r' hr'
                · change (A.stepCfg _ (.step p₂)).writeSeq p₂ = (A.stepCfg Cm (.step p₂)).writeSeq p₂
                  simp [stepCfg, hp, hact, hws]
            | read r cont =>
                have hs_mem : (⟨p₂, .read r (Cm.mem r), (A.action p₂ (cont (Cm.mem r))).isHalted⟩ : ExecEvent n R V) ∈
                    A.execTrace A.initConfig (List.replicate (m + 1) (.step p₂)) := by
                  rw [hrep, execTrace_append]
                  exact List.mem_append_right _ (by dsimp only [Cm] at hact ⊢; simp [execTrace, stepEvent, hact])
                have ho_r : A.owner r = p₂ :=
                  (init_solo_zeroRMR_only_owned A p₂ (m + 1) hr0_m1 _ hs_mem).2 r (by simp [opAccessReg])
                refine ⟨?_, ?_, ?_⟩
                · change (A.stepCfg _ (.step p₂)).proc p₂ = (A.stepCfg Cm (.step p₂)).proc p₂
                  simp [stepCfg, hp, hact, hmem r ho_r]
                · intro r' hr'; change (A.stepCfg _ (.step p₂)).mem r' = (A.stepCfg Cm (.step p₂)).mem r'
                  simp [stepCfg, hp, hact, hmem r' hr']
                · change (A.stepCfg _ (.step p₂)).writeSeq p₂ = (A.stepCfg Cm (.step p₂)).writeSeq p₂
                  simp [stepCfg, hp, hact, hws]
    exact hne (hcor.safety.won_unique _ p₁ p₂ hwin_both.1 hwin_both.2)
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  let q_win : Fin n := if h : ∃ p, InitSoloHalt0 p then Classical.choose h else ⟨0, hnpos⟩
  let P_all : Finset (Fin n) := Finset.univ.erase q_win
  have hP_all_card : P_all.card = n - 1 := by simp [P_all]
  have hP_noHalt : ∀ p ∈ P_all, ¬ InitSoloHalt0 p := fun p hp hh => by
    have hne : p ≠ q_win := (Finset.mem_erase.1 hp).1; dsimp only [q_win] at hne
    split_ifs at hne with hex
    · exact hne (h_uniq0 p (Classical.choose hex) hh (Classical.choose_spec hex))
    · exact hex ⟨p, hh⟩
  have hex_m : ∀ p : Fin n, ∃ m : Nat, p ∈ P_all →
      A.isHalted (A.execCfg A.initConfig (List.replicate m (.step p))) p = true ∨
      0 < rmrProc A.owner p (A.execTrace A.initConfig (List.replicate m (.step p))) := fun p => by
    by_cases hp : p ∈ P_all
    · have hsf : SchedFair {p} (fun _ => .step p) := ⟨fun _ => by simp [schedProc], fun q hq m =>
        ⟨m, le_rfl, by rw [Finset.mem_singleton.1 hq]⟩⟩
      obtain ⟨k, hk⟩ := hcor.deadlockFree {p} [] (fun _ h => by cases h) (fun _ => .step p) hsf p
        (Finset.mem_singleton_self p)
      have hpref : ∀ m, schedPrefix (fun _ => SchedAct.step p) m = List.replicate m (.step p) := fun m => by
        induction m with | zero => rfl | succ m ihm => rw [schedPrefix_succ, List.replicate_succ', ihm]
      rw [List.nil_append, hpref k] at hk; exact ⟨k, fun _ => Or.inl hk⟩
    · exact ⟨0, fun h => False.elim (hp h)⟩
  have hex_t : ∀ p : Fin n, ∃ t : Nat, p ∈ P_all →
      A.isHalted (A.execCfg A.initConfig (List.replicate t (.step p))) p = false ∧
      rmrProc A.owner p (A.execTrace A.initConfig (List.replicate t (.step p))) = 0 ∧
      0 < rmrProc A.owner p (A.execTrace A.initConfig (List.replicate (t + 1) (.step p))) := fun p => by
    by_cases hp : p ∈ P_all
    · have hsub : ∃ m, A.isHalted (A.execCfg A.initConfig (List.replicate m (.step p))) p = true ∨
          0 < rmrProc A.owner p (A.execTrace A.initConfig (List.replicate m (.step p))) :=
        let ⟨k, hk⟩ := hex_m p; ⟨k, hk hp⟩
      let m := Nat.find hsub
      have hm_spec :
          A.isHalted (A.execCfg A.initConfig (List.replicate m (.step p))) p = true ∨
          0 < rmrProc A.owner p (A.execTrace A.initConfig (List.replicate m (.step p))) :=
        Nat.find_spec hsub
      have hm_pos : 0 < m := by
        by_contra hz; have hm0 : m = 0 := by omega
        rw [hm0, List.replicate_zero, execTrace_nil] at hm_spec
        simp only [rmrProc, runRMRState, List.foldl_nil, initRMRState, Nat.lt_irrefl, or_false] at hm_spec
        have := hinit p; simp only [execCfg] at hm_spec; rw [this] at hm_spec; cases hm_spec
      refine ⟨m - 1, fun _ => ?_⟩
      have hm_min := Nat.find_min hsub (Nat.sub_lt hm_pos Nat.one_pos)
      simp only [not_or, not_lt, Nat.le_zero] at hm_min
      have hpos : 0 < rmrProc A.owner p (A.execTrace A.initConfig (List.replicate (m - 1 + 1) (.step p))) := by
        rw [show m - 1 + 1 = m by omega]
        cases Decidable.em (0 < rmrProc A.owner p (A.execTrace A.initConfig (List.replicate m (.step p)))) with
        | inl hpos => exact hpos
        | inr hnp => exact absurd ⟨m, hm_spec.resolve_right hnp, by omega⟩ (hP_noHalt p hp)
      exact ⟨Bool.eq_false_iff.2 hm_min.1, hm_min.2, hpos⟩
    · exact ⟨0, fun h => False.elim (hp h)⟩
  let tp : Fin n → Nat := fun p => if hp : p ∈ P_all then Classical.choose (hex_t p) else 0
  have htp_pos : ∀ p ∈ P_all,
      A.isHalted (A.execCfg A.initConfig (List.replicate (tp p) (.step p))) p = false ∧
      rmrProc A.owner p (A.execTrace A.initConfig (List.replicate (tp p) (.step p))) = 0 ∧
      0 < rmrProc A.owner p (A.execTrace A.initConfig (List.replicate (tp p + 1) (.step p))) := fun p hp => by
    dsimp only [tp]; split_ifs; exact Classical.choose_spec (hex_t p) hp
  have htp_all : ∀ p, A.isHalted (A.execCfg A.initConfig (List.replicate (tp p) (.step p))) p = false ∧
      rmrProc A.owner p (A.execTrace A.initConfig (List.replicate (tp p) (.step p))) = 0 := fun p => by
    by_cases hp : p ∈ P_all
    · exact ⟨(htp_pos p hp).1, (htp_pos p hp).2.1⟩
    · dsimp only [tp]; split_ifs; simpa [execCfg, execTrace, rmrProc, runRMRState, initRMRState] using hinit p
  let P_pos := P_all.filter (fun p => 0 < tp p)
  let P_zero := P_all \ P_pos
  have hunion_pz : P_pos ∪ P_zero = P_all := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hdisj_pz : Disjoint P_pos P_zero := disjoint_sdiff_self_right
  have h_arith0 := round_shrink_arith hn (i := 0) (by omega)
  have hq_from_half : ∀ P_h : Finset (Fin n), P_all.card / 2 ≤ P_h.card →
      (n - 1) / (Nat.log 2 n) ^ 12 ≤ P_h.card / (180 * (max ℓ 2) ^ 2) - 1 ∧
      (n - 1) / (Nat.log 2 n) ^ 12 ≤ P_h.card / 10 := fun P_h hhalf => by
    dsimp only at h_arith0
    have hmax : max ℓ 2 = ℓ := max_eq_left hℓ2
    set q := (n - 1) / (Nat.log 2 n) ^ 12
    have h2m : (q + 1) * (180 * (max ℓ 2) ^ 2) ≤ (n - 1) / 2 := by
      rw [hmax, Nat.le_div_iff_mul_le (by omega)]
      have hmul : (q + 1) * (360 * ℓ ^ 2) ≤ q * (Nat.log 2 n) ^ 12 := by linarith [h_arith0.2]
      have hdiv_le : q * (Nat.log 2 n) ^ 12 ≤ n - 1 := Nat.div_mul_le_self _ _
      calc (q + 1) * (180 * ℓ ^ 2) * 2 = (q + 1) * (360 * ℓ ^ 2) := by ring
        _ ≤ n - 1 := le_trans hmul hdiv_le
    have hq_div : q + 1 ≤ P_h.card / (180 * (max ℓ 2) ^ 2) :=
      (Nat.le_div_iff_mul_le (by positivity)).2 (le_trans h2m (by rw [← hP_all_card]; exact hhalf))
    have h10_le : 10 ≤ 180 * (max ℓ 2) ^ 2 := by rw [hmax]; nlinarith
    exact ⟨by omega, le_trans (by omega) (Nat.div_le_div_left h10_le (by omega))⟩
  by_cases hbranch : P_all.card / 2 ≤ P_pos.card
  · obtain ⟨hsafe_p, hlost_p, hev_p, hp_p, hnab_p⟩ :=
      run_init_pos_solo_prefixes A tp htp_all P_pos.toList (Finset.nodup_toList P_pos)
    let σ₀ : Schedule n := (P_pos.toList.map (fun p => List.replicate (tp p) (.step p))).flatten
    let C₀ := A.execCfg A.initConfig σ₀; let E₀ := A.execTrace A.initConfig σ₀
    have hdisj_p : Disjoint P_pos (A.lostSet C₀) := by
      dsimp only [C₀, σ₀]; rw [hlost_p]; exact Finset.disjoint_empty_right _
    have htook_p : ∀ p ∈ P_pos, tookSharedStep p E₀ = true := fun p hp =>
      (hp_p p (Finset.mem_toList.2 hp)).2.2.2 (Finset.mem_filter.1 hp).2
    have hrmr_p : ∀ p ∈ P_pos, rmrProc A.owner p E₀ ≤ ℓ := fun p hp => by
      rw [(hp_p p (Finset.mem_toList.2 hp)).2.2.1]; omega
    have hnoab_p : ∀ p ∈ P_pos, SchedAct.abort p ∉ σ₀ := fun p _ => hnab_p p
    have hpo_p : ∀ p ∈ P_pos, PoisedRMR A E₀ C₀ p := fun p hp => by
      obtain ⟨hpr_p, _, _, _⟩ := hp_p p (Finset.mem_toList.2 hp)
      obtain ⟨hh_p, hr0_p, hr1_p⟩ := htp_pos p (Finset.filter_subset _ _ hp)
      let Cp := A.execCfg A.initConfig (List.replicate (tp p) (.step p))
      have hrep1 : List.replicate (tp p + 1) (SchedAct.step p) = List.replicate (tp p) (.step p) ++ [.step p] :=
        List.replicate_succ'
      rw [hrep1, execTrace_append, rmrProc_append, hr0_p, Nat.zero_add] at hr1_p
      cases hact : A.action p (Cp.proc p) with
      | halted _ => dsimp only [Cp] at hact; simp [isHalted, hact, RegAction.isHalted] at hh_p
      | write rw pay nxt =>
          let ev : ExecEvent n R V := ⟨p, .write rw (p, some (Cp.writeSeq p, pay)), (A.action p nxt).isHalted⟩
          have hev : A.stepEvent Cp (.step p) = some ev := by simp [stepEvent, hact, ev]
          have ho_ne : A.owner rw ≠ p := by
            rw [show A.execTrace Cp [.step p] = [ev] by simp [execTrace, hev]] at hr1_p
            simp only [runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState,
              evIncursRMR, ev] at hr1_p
            cases ho : (A.owner rw != p) <;> simp [ho] at hr1_p; simpa using ho
          simp only [PoisedRMR]; dsimp only [C₀] at *; rw [hpr_p, hact]; exact ho_ne
      | read rr cont =>
          let ev : ExecEvent n R V := ⟨p, .read rr (Cp.mem rr), (A.action p (cont (Cp.mem rr))).isHalted⟩
          have hev : A.stepEvent Cp (.step p) = some ev := by simp [stepEvent, hact, ev]
          have ho_ne : A.owner rr ≠ p := by
            rw [show A.execTrace Cp [.step p] = [ev] by simp [execTrace, hev]] at hr1_p
            simp only [runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState,
              evIncursRMR, ev] at hr1_p
            cases ho : (A.owner rr != p) <;> simp [ho] at hr1_p; simpa using ho
          have hnc : hasValidCache p rr E₀ = false := Bool.eq_false_iff.2 fun hc => by
            have hb := hasValidCache_left_of_no_access p rr [] E₀
              (fun e he heq hap => ho_ne (heq ▸ (hev_p e he).2 rr hap ▸ rfl)) (by simpa using hc)
            cases hb
          simp only [PoisedRMR]; dsimp only [C₀] at *; rw [hpr_p, hact]; exact ⟨ho_ne, hnc⟩
    by_cases hlow : P_pos.card / 2 ≤ (P_pos.filter (fun p => (poisedReadReg A C₀ p).isSome)).card ∨
        P_pos.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r =>
          ∃ p ∈ P_pos, poisedReg A C₀ p = some r)).card
    · obtain ⟨Q, _, σ', hQ_ge, _, hs', hdisj', hrmr', htook', hnoab'⟩ :=
        lemma25_low_contention A hcor.safety ℓ hsafe_p hdisj_p htook_p hpo_p hrmr_p hnoab_p hlow
      refine ⟨σ', Q ∪ A.lostSet (A.execCfg A.initConfig σ'), hs', ?_, ?_, ?_, ?_⟩
      · rw [Finset.union_sdiff_cancel_right hdisj']
        exact le_trans (hq_from_half P_pos hbranch).1 hQ_ge
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp
        rw [hrmr' p hp, (hp_p p (Finset.mem_toList.2 (‹Q ⊆ P_pos› hp))).2.2.1]
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact htook' p hp
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp
        exact fun h => hnab_p p (hnoab' p h)
    · rw [not_or] at hlow
      obtain ⟨σ', Q, _, hQ_ge, hs', hdisj', hrmr', htook', hnoab'⟩ :=
        lemma27_high_contention A hcor ℓ hℓ1 h_all_le hsafe_p hdisj_p htook_p hpo_p hnoab_p hlow.1 hlow.2
      refine ⟨σ', Q ∪ A.lostSet (A.execCfg A.initConfig σ'), hs', ?_, ?_, ?_, ?_⟩
      · rw [Finset.union_sdiff_cancel_right hdisj']
        exact le_trans (hq_from_half P_pos hbranch).2 hQ_ge
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp
        rw [hrmr' p hp, (hp_p p (Finset.mem_toList.2 (‹Q ⊆ P_pos› hp))).2.2.1]
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact htook' p hp
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact hnoab' p hp
  · -- Branch B: at least half of `P_all` have `t_p = 0`.
    have hhalf_z : P_all.card / 2 ≤ P_zero.card := by
      have : P_pos.card + P_zero.card = P_all.card := by
        rw [← Finset.card_union_of_disjoint hdisj_pz, hunion_pz]
      omega
    have hpo_z : ∀ p ∈ P_zero, PoisedRMR A [] A.initConfig p := fun p hp => by
      have hp_all : p ∈ P_all := (Finset.mem_sdiff.1 hp).1
      have htp0 : tp p = 0 := by
        have hnp : p ∉ P_pos := (Finset.mem_sdiff.1 hp).2
        simp only [P_pos, Finset.mem_filter, hp_all, true_and, not_lt, Nat.le_zero] at hnp; exact hnp
      obtain ⟨hh_p, _, hr1_p⟩ := htp_pos p hp_all
      rw [htp0] at hh_p; rw [htp0, Nat.zero_add, List.replicate_one] at hr1_p
      cases hact : A.action p (A.initState p) with
      | halted _ => simp [isHalted, initConfig, hact, RegAction.isHalted] at hh_p
      | write rw pay nxt =>
          let ev : ExecEvent n R V := ⟨p, .write rw (p, some (0, pay)), (A.action p nxt).isHalted⟩
          have hev : A.stepEvent A.initConfig (.step p) = some ev := by simp [stepEvent, initConfig, hact, ev]
          have ho_ne : A.owner rw ≠ p := by
            rw [show A.execTrace A.initConfig [.step p] = [ev] by simp [execTrace, hev]] at hr1_p
            simp only [rmrProc, runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState,
              initRMRState, evIncursRMR, ev] at hr1_p
            cases ho : (A.owner rw != p) <;> simp [ho] at hr1_p; simpa using ho
          simp only [PoisedRMR, initConfig, hact]; exact ho_ne
      | read rr cont =>
          let ev : ExecEvent n R V :=
            ⟨p, .read rr (A.initConfig.mem rr), (A.action p (cont (A.initConfig.mem rr))).isHalted⟩
          have hev : A.stepEvent A.initConfig (.step p) = some ev := by simp [stepEvent, initConfig, hact, ev]
          have ho_ne : A.owner rr ≠ p := by
            rw [show A.execTrace A.initConfig [.step p] = [ev] by simp [execTrace, hev]] at hr1_p
            simp only [rmrProc, runRMRState, List.foldl_cons, List.foldl_nil, stepRMRState,
              initRMRState, evIncursRMR, ev] at hr1_p
            cases ho : (A.owner rr != p) <;> simp [ho] at hr1_p; simpa using ho
          simp only [PoisedRMR, initConfig, hact]; exact ⟨ho_ne, by simp [hasValidCache]⟩
    by_cases hlow : P_zero.card / 2 ≤ (P_zero.filter (fun p => (poisedReadReg A A.initConfig p).isSome)).card ∨
        P_zero.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r =>
          ∃ p ∈ P_zero, poisedReg A A.initConfig p = some r)).card
    · obtain ⟨Q, _, σ', hQ_ge, _, hs', hdisj', hrmr', htook', hnoab'⟩ :=
        lemma25_init_zero A hcor.safety ℓ hpo_z hlow
      refine ⟨σ', Q ∪ A.lostSet (A.execCfg A.initConfig σ'), hs', ?_, ?_, ?_, ?_⟩
      · rw [Finset.union_sdiff_cancel_right hdisj']; exact le_trans (hq_from_half P_zero hhalf_z).1 hQ_ge
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact hrmr' p hp
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact htook' p hp
      · intro p hp; exact fun h => hnoab' p h
    · rw [not_or] at hlow
      have hdisj0 : Disjoint P_zero (A.lostSet (A.execCfg A.initConfig [])) := Finset.disjoint_left.2 fun p _ hl => by
        have := (lostSet_mem_halted A hl).2
        change A.isHalted A.initConfig p = true at this; rw [hinit p] at this; cases this
      obtain ⟨σ', Q, _, hQ_ge, hs', hdisj', hrmr', htook', hnoab'⟩ :=
        lemma27_high_contention_init A hcor ℓ hℓ1 h_all_le (σ₀ := [])
          ⟨fun _ _ hk => by simp [execTrace, inK, inK1, inK2, inK3, tookSharedStep,
            hasWriteToOwnedBeforeHalt] at hk, fun _ _ => Or.inr rfl⟩
          hdisj0 ⟨(fun _ _ _ h => by cases h), (fun _ h => by simp [execTrace] at h),
            (fun _ h => by simp [execTrace] at h)⟩
          hpo_z (fun _ _ h => by cases h) hlow.1 hlow.2
      refine ⟨σ', Q ∪ A.lostSet (A.execCfg A.initConfig σ'), hs', ?_, ?_, ?_, ?_⟩
      · rw [Finset.union_sdiff_cancel_right hdisj']; exact le_trans (hq_from_half P_zero hhalf_z).2 hQ_ge
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp
        simpa [execTrace, rmrProc, runRMRState, initRMRState] using hrmr' p hp
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact htook' p hp
      · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact hnoab' p hp

/-- **Inductive Construction (`(I1)–(I6)` for `1 ≤ i ≤ ℓ - 1`, `c = 12`, `n ≥ 2^192`):**
Produces a safe execution `σ_i` and active subset `P_i` where `|P_i \ L_i| ≥ (n - 1) / (log₂ n)^(12 * i)`
and every `p ∈ P_i \ L_i` has taken a shared step without receiving `.abort p`, incurring `i` RMRs. -/
theorem round_induction_abortable_le {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    [DecidableEq V] (hcor : A.AbortableLECorrect)
    (hinit : ∀ p, A.isHalted A.initConfig p = false)
    (hn : 2 ^ 192 ≤ n) (h_all_le : ∀ σ q, rmrProc A.owner q (A.execTrace A.initConfig σ) ≤ ellParam n) :
    ∀ i, 1 ≤ i → i ≤ ellParam n - 1 →
      ∃ (σ : Schedule n) (P : Finset (Fin n)),
        A.SafeSched σ ∧
        (n - 1) / (Nat.log 2 n) ^ (12 * i) ≤ (P \ A.lostSet (A.execCfg A.initConfig σ)).card ∧
        (∀ p ∈ P \ A.lostSet (A.execCfg A.initConfig σ),
          rmrProc A.owner p (A.execTrace A.initConfig σ) = i) ∧
        (∀ p ∈ P \ A.lostSet (A.execCfg A.initConfig σ),
          tookSharedStep p (A.execTrace A.initConfig σ) = true) ∧
        (∀ p ∈ P \ A.lostSet (A.execCfg A.initConfig σ), SchedAct.abort p ∉ σ) := by
  intro i hi1 hi_le
  induction i with
  | zero => omega
  | succ i ih =>
      by_cases hi0 : i = 0
      · subst hi0; simpa using round1_init_step A hcor hinit hn h_all_le
      · obtain ⟨σ_i, P_i, hsafe_i, hcard_i, hrmr_i, htook_i, hnoab_i⟩ :=
          ih (by omega) (by omega)
        set U := P_i \ A.lostSet (A.execCfg A.initConfig σ_i)
        obtain ⟨Q_D, σ_D, hQ_sub, hQ_ge, hsafe_D, hdisj_D, htook_D, hpo_D, hrmr_D, hnoab_D⟩ :=
          claim28_poised_rmr A hcor hsafe_i Finset.sdiff_disjoint htook_i hnoab_i
        set ℓ := ellParam n; have hℓ2 : 2 ≤ ℓ := two_le_ellParam hn; have hℓ1 : 1 ≤ ℓ := by omega
        have hrmr_le_D : ∀ p ∈ Q_D, rmrProc A.owner p (A.execTrace A.initConfig σ_D) ≤ ℓ := fun p hp => by
          rw [hrmr_D p hp, hrmr_i p (hQ_sub hp)]; omega
        have h_arith := round_shrink_arith hn hi_le
        have hq_from_QD : (n - 1) / (Nat.log 2 n) ^ (12 * (i + 1)) ≤
            Q_D.card / (180 * (max ℓ 2) ^ 2) - 1 ∧
            (n - 1) / (Nat.log 2 n) ^ (12 * (i + 1)) ≤ Q_D.card / 10 := by
          set B := Nat.log 2 n; have hmax : max ℓ 2 = ℓ := max_eq_left hℓ2
          set q := (n - 1) / B ^ (12 * (i + 1))
          have hmul_div : q * B ^ 12 ≤ (n - 1) / B ^ (12 * i) := by
            have hdiv : q = ((n - 1) / B ^ (12 * i)) / B ^ 12 := by
              rw [Nat.div_div_eq_div_mul, show B ^ (12 * i) * B ^ 12 = B ^ (12 * (i + 1)) by ring]
            rw [hdiv, mul_comm]; exact Nat.mul_div_le _ _
          have h180 : (q + 1) * (180 * ℓ ^ 2) + 1 ≤ q * B ^ 12 := by
            dsimp only [q, B, ℓ] at h_arith ⊢; nlinarith [h_arith.2]
          have h1 : (q + 1) * (180 * (max ℓ 2) ^ 2) + 1 ≤ U.card := by
            rw [hmax]; exact le_trans h180 (le_trans hmul_div hcard_i)
          have hqd : (q + 1) * (180 * (max ℓ 2) ^ 2) ≤ Q_D.card :=
            le_trans (Nat.le_sub_of_add_le h1) hQ_ge
          have hq_div : q + 1 ≤ Q_D.card / (180 * (max ℓ 2) ^ 2) :=
            (Nat.le_div_iff_mul_le (by positivity)).2 hqd
          have h10_le : 10 ≤ 180 * (max ℓ 2) ^ 2 := by rw [hmax]; nlinarith
          exact ⟨by omega, le_trans (by omega) (Nat.div_le_div_left h10_le (by omega))⟩
        by_cases hlow : Q_D.card / 2 ≤ (Q_D.filter (fun p =>
            (poisedReadReg A (A.execCfg A.initConfig σ_D) p).isSome)).card ∨
            Q_D.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r =>
              ∃ p ∈ Q_D, poisedReg A (A.execCfg A.initConfig σ_D) p = some r)).card
        · obtain ⟨Q', hQ'_sub, σ', hQ'_ge, _, hs', hdisj', hrmr', htook', hnoab'⟩ :=
            lemma25_low_contention A hcor.safety ℓ hsafe_D hdisj_D htook_D hpo_D hrmr_le_D hnoab_D hlow
          refine ⟨σ', Q' ∪ A.lostSet (A.execCfg A.initConfig σ'), hs', ?_, ?_, ?_, ?_⟩
          · rw [Finset.union_sdiff_cancel_right hdisj']; exact le_trans hq_from_QD.1 hQ'_ge
          · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp
            rw [hrmr' p hp, hrmr_D p (hQ'_sub hp), hrmr_i p (hQ_sub (hQ'_sub hp))]
          · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact htook' p hp
          · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp
            exact fun h => hnoab_D p (hQ'_sub hp) (hnoab' p h)
        · rw [not_or] at hlow
          obtain ⟨σ', Q', hQ'_sub, hQ'_ge, hs', hdisj', hrmr', htook', hnoab'⟩ :=
            lemma27_high_contention A hcor ℓ hℓ1 h_all_le hsafe_D hdisj_D htook_D hpo_D hnoab_D hlow.1 hlow.2
          refine ⟨σ', Q' ∪ A.lostSet (A.execCfg A.initConfig σ'), hs', ?_, ?_, ?_, ?_⟩
          · rw [Finset.union_sdiff_cancel_right hdisj']; exact le_trans hq_from_QD.2 hQ'_ge
          · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp
            rw [hrmr' p hp, hrmr_D p (hQ'_sub hp), hrmr_i p (hQ_sub (hQ'_sub hp))]
          · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact htook' p hp
          · intro p hp; rw [Finset.union_sdiff_cancel_right hdisj'] at hp; exact hnoab' p hp

/-! ## Section 4: `Theorem 3` (`Ω(log n / log log n)` RMR Lower Bound, DSM & CC) -/

/-- Whether an execution event incurs an RMR in the pure DSM model (any non-local-segment access). -/
def dsmEvIncursRMR {n R : Nat} {V : Type} (owner : Fin R → Fin n) (ev : ExecEvent n R V) : Bool :=
  match ev.op with
  | .abort => false
  | .write r _ => owner r != ev.proc
  | .read r _ => owner r != ev.proc

/-- Cumulative DSM RMR count incurred by process `p` in trace `E`. -/
def dsmRMRProc {n R : Nat} {V : Type} (owner : Fin R → Fin n) (p : Fin n)
    (E : List (ExecEvent n R V)) : Nat :=
  (E.filter (fun ev => ev.proc == p && dsmEvIncursRMR owner ev)).length

/-- Whether an execution event incurs an RMR in the pure CC model (all writes and uncached reads). -/
def ccEvIncursRMR {n R : Nat} {V : Type} (cache : Fin R → Bool) (ev : ExecEvent n R V) : Bool :=
  match ev.op with
  | .abort => false
  | .write _ _ => true
  | .read r _ => !cache r

/-- Pure-CC RMR-state step function sharing the exact `stepCache` cache-coherence update. -/
def stepCCRMRState {n R : Nat} {V : Type} (st : RMRState n R) (ev : ExecEvent n R V) : RMRState n R :=
  let rmr' := match ccEvIncursRMR (st.cache ev.proc) ev with
    | true => Function.update st.rmr ev.proc (st.rmr ev.proc + 1)
    | false => st.rmr
  ⟨fun p r => stepCache p r (st.cache p r) ev, rmr'⟩

/-- Cumulative CC RMR count incurred by process `p` in trace `E`. -/
def ccRMRProc {n R : Nat} {V : Type} (p : Fin n) (E : List (ExecEvent n R V)) : Nat :=
  (E.foldl stepCCRMRState (initRMRState n R)).rmr p

/-- The unified Eghbali–Woelfel RMR count is pointwise bounded above by `dsmRMRProc`. -/
theorem rmrProc_le_dsmRMRProc {n R : Nat} {V : Type} (owner : Fin R → Fin n) (p : Fin n)
    (E : List (ExecEvent n R V)) : rmrProc owner p E ≤ dsmRMRProc owner p E := by
  suffices h : ∀ (st : RMRState n R),
      (E.foldl (stepRMRState owner) st).rmr p ≤ st.rmr p + dsmRMRProc owner p E by
    simpa [rmrProc, runRMRState, initRMRState] using h (initRMRState n R)
  induction E with
  | nil => intro st; simp [dsmRMRProc]
  | cons ev E ih =>
      intro st; simp only [List.foldl_cons]
      refine le_trans (ih (stepRMRState owner st ev)) ?_
      have hdom : evIncursRMR owner (st.cache ev.proc) ev = true → dsmEvIncursRMR owner ev = true := by
        rcases ev with ⟨pr, op, ha⟩; cases op <;> simp [evIncursRMR, dsmEvIncursRMR]
        exact fun h _ => h
      by_cases hp : ev.proc = p
      · subst hp
        by_cases hi : evIncursRMR owner (st.cache ev.proc) ev = true
        · have hd := hdom hi
          simp [stepRMRState, hi, dsmRMRProc, hd]; omega
        · simp [stepRMRState, Bool.eq_false_iff.2 hi, dsmRMRProc, List.filter_cons]
          split_ifs <;> simp [List.length_cons]
      · by_cases hi : evIncursRMR owner (st.cache ev.proc) ev = true
        · simp [stepRMRState, hi, Function.update_of_ne (Ne.symm hp), dsmRMRProc,
            beq_false_of_ne hp]
        · simp [stepRMRState, Bool.eq_false_iff.2 hi, dsmRMRProc,
            beq_false_of_ne hp]

/-- The unified Eghbali–Woelfel RMR count is pointwise bounded above by `ccRMRProc`. -/
theorem rmrProc_le_ccRMRProc {n R : Nat} {V : Type} (owner : Fin R → Fin n) (p : Fin n)
    (E : List (ExecEvent n R V)) : rmrProc owner p E ≤ ccRMRProc p E := by
  suffices h : ∀ (st₁ st₂ : RMRState n R), st₁.cache = st₂.cache → (∀ q, st₁.rmr q ≤ st₂.rmr q) →
      (E.foldl (stepRMRState owner) st₁).cache = (E.foldl stepCCRMRState st₂).cache ∧
      ∀ q, (E.foldl (stepRMRState owner) st₁).rmr q ≤ (E.foldl stepCCRMRState st₂).rmr q from
    (h (initRMRState n R) (initRMRState n R) rfl (fun _ => le_rfl)).2 p
  induction E with
  | nil => intro st₁ st₂ hc hr; exact ⟨hc, hr⟩
  | cons ev E ih =>
      intro st₁ st₂ hc hr; simp only [List.foldl_cons]
      refine ih (stepRMRState owner st₁ ev) (stepCCRMRState st₂ ev) ?_ ?_
      · funext q r; simp [stepRMRState, stepCCRMRState, hc]
      · intro q
        have hdom : evIncursRMR owner (st₁.cache ev.proc) ev = true →
            ccEvIncursRMR (st₂.cache ev.proc) ev = true := by
          rw [hc]; rcases ev with ⟨pr, op, ha⟩; cases op <;> simp [evIncursRMR, ccEvIncursRMR]
        by_cases hp : ev.proc = q <;> by_cases h1 : evIncursRMR owner (st₁.cache ev.proc) ev = true
        · subst hp; simp [stepRMRState, stepCCRMRState, h1, hdom h1]; exact hr ev.proc
        · subst hp
          cases h2 : ccEvIncursRMR (st₂.cache ev.proc) ev with
          | false => simp [stepRMRState, stepCCRMRState, Bool.eq_false_iff.2 h1, h2]; exact hr ev.proc
          | true =>
              simp [stepRMRState, stepCCRMRState, Bool.eq_false_iff.2 h1, h2]
              exact Nat.le_succ_of_le (hr ev.proc)
        · simp [stepRMRState, stepCCRMRState, h1, hdom h1, Function.update_of_ne (Ne.symm hp)]; exact hr q
        · cases h2 : ccEvIncursRMR (st₂.cache ev.proc) ev with
          | false =>
              simp [stepRMRState, stepCCRMRState, Bool.eq_false_iff.2 h1, h2]
              exact hr q
          | true =>
              simp [stepRMRState, stepCCRMRState, Bool.eq_false_iff.2 h1, h2, Function.update_of_ne (Ne.symm hp)]
              exact hr q

/-- **`Theorem 3` (RMR Lower Bound for Deadlock-Free Abortable LE, DSM & CC):**
For all `n ≥ 2^192`, any deadlock-free abortable leader election algorithm `A` starting unhalted
has an execution `σ` in which at least one process incurs at least
`Nat.log 2 n / (24 * (Nat.log 2 (Nat.log 2 n) + 1)) = Ω(log n / log log n)` RMRs in the
unified model, hence also in both DSM (`dsmRMRProc`) and CC (`ccRMRProc`). -/
theorem theorem3_abortable_le_rmr_lb {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    [DecidableEq V] (hcor : A.AbortableLECorrect)
    (hinit : ∀ p, A.isHalted A.initConfig p = false) (hn : 2 ^ 192 ≤ n) :
    let lb := Nat.log 2 n / (24 * (Nat.log 2 (Nat.log 2 n) + 1))
    ∃ (σ : Schedule n) (q : Fin n),
      lb ≤ rmrProc A.owner q (A.execTrace A.initConfig σ) ∧
      lb ≤ dsmRMRProc A.owner q (A.execTrace A.initConfig σ) ∧
      lb ≤ ccRMRProc q (A.execTrace A.initConfig σ) := by
  intro lb
  set ℓ := ellParam n; have hℓ2 : 2 ≤ ℓ := two_le_ellParam hn
  have hlb_le : lb ≤ ℓ - 1 := by
    have hdiv : lb = ℓ / 2 := by
      dsimp only [lb, ℓ, ellParam]
      rw [show 24 * (Nat.log 2 (Nat.log 2 n) + 1) = (12 * (Nat.log 2 (Nat.log 2 n) + 1)) * 2 by ring]
      exact (Nat.div_div_eq_div_mul _ _ _).symm
    rw [hdiv]; omega
  by_cases h_all_le : ∀ σ q, rmrProc A.owner q (A.execTrace A.initConfig σ) ≤ ℓ
  · obtain ⟨σ, P, _, hcard, hrmr, _, _⟩ :=
      round_induction_abortable_le A hcor hinit hn h_all_le (ℓ - 1) (by omega) le_rfl
    have hpow := log_pow_ell_sub_one_le hn
    have hpos_d : 0 < (Nat.log 2 n) ^ (12 * (ℓ - 1)) := by
      have hB : 192 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 hn
      exact Nat.pow_pos (by omega)
    have h2 : 2 ≤ (n - 1) / (Nat.log 2 n) ^ (12 * (ℓ - 1)) := by
      refine (Nat.le_div_iff_mul_le hpos_d).2 ?_
      have h4 : 3 ≤ 2 ^ 96 := by decide
      have h3d : 2 * (Nat.log 2 n) ^ (12 * (ℓ - 1)) + 1 ≤
          (Nat.log 2 n) ^ (12 * (ℓ - 1)) * 2 ^ 96 := by nlinarith
      exact Nat.le_sub_one_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans h3d hpow))
    have hU_pos : 0 < (P \ A.lostSet (A.execCfg A.initConfig σ)).card := lt_of_lt_of_le (by omega) (le_trans h2 hcard)
    obtain ⟨q, hq⟩ := Finset.card_pos.1 hU_pos
    refine ⟨σ, q, hlb_le.trans (hrmr q hq).symm.le, ?_, ?_⟩
    · exact le_trans (hlb_le.trans (hrmr q hq).symm.le) (rmrProc_le_dsmRMRProc A.owner q _)
    · exact le_trans (hlb_le.trans (hrmr q hq).symm.le) (rmrProc_le_ccRMRProc A.owner q _)
  · push Not at h_all_le; obtain ⟨σ, q, hgt⟩ := h_all_le
    refine ⟨σ, q, by omega, ?_, ?_⟩
    · exact le_trans (by omega) (rmrProc_le_dsmRMRProc A.owner q _)
    · exact le_trans (by omega) (rmrProc_le_ccRMRProc A.owner q _)

/-- Outcomes of a one-shot abortable Test-And-Set (`TAS()`) operation. -/
inductive TASDecision where
  | won
  | lost
  | aborted
  deriving DecidableEq, Repr

/-- Map `TASDecision` to `ElectionDecision`: `0` (`won`) elects `.leader`, while `1` (`lost`)
and `⊥` (`aborted`) yield `.notLeader` (`EghbaliW18` Section 1). -/
def tasToLEDecision : TASDecision → IRT22AnonElectionModelCore.ElectionDecision
  | .won => .leader
  | .lost => .notLeader
  | .aborted => .notLeader

/-- Local shared-memory transition of an abortable `TAS` algorithm. -/
inductive TASAction (R n : Nat) (S V : Type) where
  | halted (res : TASDecision)
  | read (r : Fin R) (cont : RegVal n V → S)
  | write (r : Fin R) (payload : V) (next : S)

/-- Translate a `TASAction` to `RegAction` (`halted d ↦ halted (tasToLEDecision d)`). -/
def TASAction.toRegAction {R n : Nat} {S V : Type} : TASAction R n S V → RegAction R n S V
  | .halted d => .halted (tasToLEDecision d)
  | .read r cont => .read r cont
  | .write r pay nxt => .write r pay nxt

/-- Shared-memory abortable `TAS` algorithm on `n` processes and `R` registers. -/
structure AbortableTASAlg (n R : Nat) (S V : Type) where
  -- Register home ownership partition `R_p`.
  owner : Fin R → Fin n
  -- Designated local register `homeReg p ∈ R_p`.
  homeReg : Fin n → Fin R
  -- Ownership proof `owner (homeReg p) = p`.
  homeReg_owner : ∀ p, owner (homeReg p) = p
  -- Initial local state of each process.
  initState : Fin n → S
  -- Next atomic step or `TASDecision`.
  action : Fin n → S → TASAction R n S V
  -- Local abort-signal handler.
  onAbort : Fin n → S → S

/-- Convert an `AbortableTASAlg` into its canonical `AbortableLEAlg` reduction. -/
def AbortableTASAlg.toAbortableLE {n R : Nat} {S V : Type} (T : AbortableTASAlg n R S V) :
    AbortableLEAlg n R S V where
  owner := T.owner
  homeReg := T.homeReg
  homeReg_owner := T.homeReg_owner
  initState := T.initState
  action p s := (T.action p s).toRegAction
  onAbort := T.onAbort

/-- Extract the raw `TASDecision` (if halted) from a configuration of `T.toAbortableLE`. -/
def AbortableTASAlg.tasOutcome {n R : Nat} {S V : Type} (T : AbortableTASAlg n R S V)
    (C : Config n R S V) (p : Fin n) : Option TASDecision :=
  match T.action p (C.proc p) with
  | .halted d => some d
  | .read _ _ => none
  | .write _ _ _ => none

/-- Linearizability + abortability correctness bundle for one-shot abortable `TAS`. -/
structure AbortableTASSafety {n R : Nat} {S V : Type} (T : AbortableTASAlg n R S V) : Prop where
  -- At most one `TAS()` operation returns `0` (`won`).
  won_unique : ∀ σ p q,
    T.tasOutcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) p = some .won →
    T.tasOutcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) q = some .won → p = q
  -- Returning `1` (`lost`) is only linearizable if some `TAS()` returned `0` (`won`).
  lost_requires_won : ∀ σ p,
    T.tasOutcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) p = some .lost →
    ∃ q, T.tasOutcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) q = some .won
  -- Returning `⊥` (`aborted`) is only permitted if `.abort p` was delivered in `σ`.
  aborted_requires_signal : ∀ σ p,
    T.tasOutcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) p = some .aborted →
    SchedAct.abort p ∈ σ
  -- Any winning `TAS()` execution (`some .won`) requires `p` to have executed a shared-memory step.
  won_requires_shared : ∀ σ p,
    T.tasOutcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) p = some .won →
    tookSharedStep p (T.toAbortableLE.execTrace T.toAbortableLE.initConfig σ) = true

/-- Reduction (under unhalted start): linearizable abortable `TAS` correctness yields
`AbortableLESafety` for `T.toAbortableLE`. -/
theorem AbortableTASAlg.toLE_safety_of_unhalted {n R : Nat} {S V : Type} (T : AbortableTASAlg n R S V)
    (_hinit : ∀ p, T.toAbortableLE.isHalted T.toAbortableLE.initConfig p = false)
    (hsaf : AbortableTASSafety T) : T.toAbortableLE.AbortableLESafety := by
  constructor
  · intro σ p q hp hq
    have hw : ∀ x, T.toAbortableLE.outcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) x =
        some .leader → T.tasOutcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) x = some .won :=
      fun x hx => by
        unfold outcome at hx; unfold tasOutcome at ⊢
        change (T.action x ((T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ).proc x)).toRegAction.decision? =
            some .leader at hx
        cases hact : T.action x ((T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ).proc x) with
        | read _ _ => simp [hact, TASAction.toRegAction, RegAction.decision?] at hx
        | write _ _ _ => simp [hact, TASAction.toRegAction, RegAction.decision?] at hx
        | halted res =>
            cases res <;> simp [hact, TASAction.toRegAction, RegAction.decision?, tasToLEDecision] at hx ⊢
    exact hsaf.won_unique σ p q (hw p hp) (hw q hq)
  · intro σ _ hall p hp
    have hp_nl := hall p hp
    have hno_won : ∀ q, T.tasOutcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) q ≠ some .won := by
      intro q hq
      have hq_took := hsaf.won_requires_shared σ q hq
      have hq_nl := hall q hq_took
      unfold outcome at hq_nl; unfold tasOutcome at hq
      change (T.action q ((T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ).proc q)).toRegAction.decision? =
          some .notLeader at hq_nl
      cases hact : T.action q ((T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ).proc q) with
      | read _ _ => simp [hact] at hq
      | write _ _ _ => simp [hact] at hq
      | halted res =>
          cases res <;> simp [hact, TASAction.toRegAction, RegAction.decision?, tasToLEDecision] at hq hq_nl
    have hp_ab : T.tasOutcome (T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ) p = some .aborted := by
      unfold outcome at hp_nl; unfold tasOutcome at ⊢
      change (T.action p ((T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ).proc p)).toRegAction.decision? =
          some .notLeader at hp_nl
      cases hact : T.action p ((T.toAbortableLE.execCfg T.toAbortableLE.initConfig σ).proc p) with
      | read _ _ => simp [hact, TASAction.toRegAction, RegAction.decision?] at hp_nl
      | write _ _ _ => simp [hact, TASAction.toRegAction, RegAction.decision?] at hp_nl
      | halted res =>
          cases res with
          | won =>
              exfalso; exact absurd rfl (by
                have := hno_won p; simp only [tasOutcome] at this; rw [hact] at this; exact this)
          | lost =>
              exfalso; obtain ⟨q, hq⟩ := hsaf.lost_requires_won σ p (by simp [tasOutcome, hact])
              exact hno_won q hq
          | aborted => simp
    exact hsaf.aborted_requires_signal σ p hp_ab

/-- **`Theorem 3` (RMR Lower Bound for Deadlock-Free Abortable TAS, DSM & CC):**
For all `n ≥ 2^192`, any deadlock-free abortable `TAS` algorithm `T` starting unhalted has an
execution `σ` in which at least one process incurs at least
`Nat.log 2 n / (24 * (Nat.log 2 (Nat.log 2 n) + 1))` RMRs in both DSM and CC models. -/
theorem theorem3_abortable_tas_rmr_lb {n R : Nat} {S V : Type} (T : AbortableTASAlg n R S V)
    [DecidableEq V] (hsaf : AbortableTASSafety T)
    (hdf : T.toAbortableLE.DeadlockFreeParticipating)
    (hbab : T.toAbortableLE.BoundedAborts)
    (hinit : ∀ p, T.toAbortableLE.isHalted T.toAbortableLE.initConfig p = false) (hn : 2 ^ 192 ≤ n) :
    let lb := Nat.log 2 n / (24 * (Nat.log 2 (Nat.log 2 n) + 1))
    ∃ (σ : Schedule n) (q : Fin n),
      lb ≤ rmrProc T.owner q (T.toAbortableLE.execTrace T.toAbortableLE.initConfig σ) ∧
      lb ≤ dsmRMRProc T.owner q (T.toAbortableLE.execTrace T.toAbortableLE.initConfig σ) ∧
      lb ≤ ccRMRProc q (T.toAbortableLE.execTrace T.toAbortableLE.initConfig σ) :=
  theorem3_abortable_le_rmr_lb T.toAbortableLE ⟨T.toLE_safety_of_unhalted hinit hsaf, hdf, hbab⟩ hinit hn

/-! ## Section 5: Abortable `CAS` in the CC Model (`Theorem 1`, Figure 1) -/

/-- Operation invoked by a process on the Figure 1 abortable `CAS` object. -/
inductive CASOp (V : Type) where
  | read
  | cas (cmp new : V)
  deriving DecidableEq, Repr

/-- Program counter of one process executing Figure 1 `NameDecide()` / `CAS()` / `Read()`. -/
inductive CASPC (V : Type) where
  | ready (op : CASOp V)
  | rReadVal (d : Nat)
  | readVal (cmp new : V) (d : Nat)
  | ncTAS (cmp new : V) (d : Nat) (old : V)
  | ncWriteLeader (cmp new : V) (d : Nat) (old : V)
  | ncSpinLeader (cmp new : V) (d : Nat) (old : V)
  | winNewPage (new : V) (d : Nat) (old : V) (d' : Nat)
  | winWriteD (new : V) (d : Nat) (old : V) (d' : Nat)
  | winWriteOldVal (new : V) (d : Nat) (old : V)
  | winWriteFlag (d : Nat) (old : V)
  | loseWaitFlag (d : Nat)
  | loseReadVal (d : Nat)
  | halted (res : Option V)
  deriving DecidableEq, Repr

/-- Global CC state of the Figure 1 abortable `CAS` implementation (`n` processes). -/
structure CASState (n : Nat) (V : Type) where
  -- Pointer register `D` holding the current page index.
  ptrD : Nat
  -- Next unused page index returned by `getNewPage()`.
  nextPage : Nat
  -- Per-page `value` register.
  pageVal : Nat → V
  -- Per-page `flag` register (`True` once the page's winning `CAS` completes).
  pageFlag : Nat → Bool
  -- Per-page internal `TAS` winner inside `d → N.NameDecide()`.
  tasWinner : Nat → Option (Fin n)
  -- Per-page `leader` register inside `d → N.NameDecide()`.
  pageLeader : Nat → Option (Fin n)
  -- Per-process program counter.
  pc : Fin n → CASPC V
  -- Per-process static abort flag (`abort` in Figure 1).
  aborted : Fin n → Bool
  -- Per-process CC RMR counter.
  ccRMR : Fin n → Nat
  -- CC cache bit for `D`.
  cacheD : Fin n → Bool
  -- Per-page CC cache bit for `d → value`.
  cacheVal : Fin n → Nat → Bool
  -- Per-page CC cache bit for `d → flag`.
  cacheFlag : Fin n → Nat → Bool
  -- Per-page CC cache bit for `d → N.leader`.
  cacheLeader : Fin n → Nat → Bool

/-- Initial Figure 1 CC configuration with initial value `v₀` on page `0` and `pageFlag = false`. -/
def initCASState {n : Nat} {V : Type} (v₀ : V) (ops : Fin n → CASOp V) : CASState n V where
  ptrD := 0
  nextPage := 1
  pageVal := fun _ => v₀
  pageFlag := fun _ => false
  tasWinner := fun _ => none
  pageLeader := fun _ => none
  pc := fun p => .ready (ops p)
  aborted := fun _ => false
  ccRMR := fun _ => 0
  cacheD := fun _ => false
  cacheVal := fun _ _ => false
  cacheFlag := fun _ _ => false
  cacheLeader := fun _ _ => false

/-- Step actions in the Figure 1 concurrent CC execution model (`abortFail` models an aborted
`T.TAS()` failing to take effect). -/
inductive CASAct (n : Nat) where
  | step (p : Fin n) (abortFail : Bool)
  | abort (p : Fin n)
  deriving DecidableEq, Repr

/-- Exact small-step CC transition for Figure 1 `NameDecide()`, `CAS(cmp, new)`, and `Read()`. -/
def casStep {n : Nat} {V : Type} [DecidableEq V] (st : CASState n V) : CASAct n → CASState n V
  | .abort p => { st with aborted := Function.update st.aborted p true }
  | .step p abortFail =>
      let inc (c : Bool) (r : Fin n → Nat) := if c then r else Function.update r p (r p + 1)
      match st.pc p with
      | .ready .read =>
          { st with
            pc := Function.update st.pc p (.rReadVal st.ptrD)
            ccRMR := inc (st.cacheD p) st.ccRMR
            cacheD := Function.update st.cacheD p true }
      | .rReadVal d =>
          { st with
            pc := Function.update st.pc p (.halted (some (st.pageVal d)))
            ccRMR := inc (st.cacheVal p d) st.ccRMR
            cacheVal := Function.update st.cacheVal p (Function.update (st.cacheVal p) d true) }
      | .ready (.cas cmp new) =>
          { st with
            pc := Function.update st.pc p (.readVal cmp new st.ptrD)
            ccRMR := inc (st.cacheD p) st.ccRMR
            cacheD := Function.update st.cacheD p true }
      | .readVal cmp new d =>
          let old := st.pageVal d
          let pc' := if old = cmp ∧ cmp ≠ new then CASPC.ncTAS cmp new d old else .halted (some old)
          { st with
            pc := Function.update st.pc p pc'
            ccRMR := inc (st.cacheVal p d) st.ccRMR
            cacheVal := Function.update st.cacheVal p (Function.update (st.cacheVal p) d true) }
      | .ncTAS cmp new d old =>
          let rmr' := Function.update st.ccRMR p (st.ccRMR p + 1)
          match st.tasWinner d with
          | none =>
              if st.aborted p && abortFail then
                { st with pc := Function.update st.pc p (.halted none), ccRMR := rmr' }
              else
                { st with
                  tasWinner := Function.update st.tasWinner d (some p)
                  pc := Function.update st.pc p (.ncWriteLeader cmp new d old)
                  ccRMR := rmr' }
          | some _ =>
              { st with pc := Function.update st.pc p (.ncSpinLeader cmp new d old), ccRMR := rmr' }
      | .ncWriteLeader _cmp new d old =>
          { st with
            pageLeader := Function.update st.pageLeader d (some p)
            pc := Function.update st.pc p (.winNewPage new d old st.nextPage)
            nextPage := st.nextPage + 1
            ccRMR := Function.update st.ccRMR p (st.ccRMR p + 1)
            cacheLeader := fun q d0 => if d0 == d then false else st.cacheLeader q d0 }
      | .ncSpinLeader cmp new d old =>
          let rmr' := inc (st.cacheLeader p d) st.ccRMR
          let cL' := Function.update st.cacheLeader p (Function.update (st.cacheLeader p) d true)
          let pc' := match st.pageLeader d with
            | some _ => CASPC.loseWaitFlag d
            | none => if st.aborted p then CASPC.halted none else CASPC.ncSpinLeader cmp new d old
          { st with pc := Function.update st.pc p pc', ccRMR := rmr', cacheLeader := cL' }
      | .winNewPage new d old d' =>
          { st with
            pageVal := Function.update st.pageVal d' new
            pc := Function.update st.pc p (.winWriteD new d old d')
            ccRMR := Function.update st.ccRMR p (st.ccRMR p + 1)
            cacheVal := fun q d0 => if d0 == d' then false else st.cacheVal q d0 }
      | .winWriteD new d old d' =>
          { st with
            ptrD := d'
            pc := Function.update st.pc p (.winWriteOldVal new d old)
            ccRMR := Function.update st.ccRMR p (st.ccRMR p + 1)
            cacheD := fun _ => false }
      | .winWriteOldVal new d old =>
          { st with
            pageVal := Function.update st.pageVal d new
            pc := Function.update st.pc p (.winWriteFlag d old)
            ccRMR := Function.update st.ccRMR p (st.ccRMR p + 1)
            cacheVal := fun q d0 => if d0 == d then false else st.cacheVal q d0 }
      | .winWriteFlag d old =>
          { st with
            pageFlag := Function.update st.pageFlag d true
            pc := Function.update st.pc p (.halted (some old))
            ccRMR := Function.update st.ccRMR p (st.ccRMR p + 1)
            cacheFlag := fun q d0 => if d0 == d then false else st.cacheFlag q d0 }
      | .loseWaitFlag d =>
          let rmr' := inc (st.cacheFlag p d) st.ccRMR
          let cF' := Function.update st.cacheFlag p (Function.update (st.cacheFlag p) d true)
          let pc' := if st.pageFlag d then CASPC.loseReadVal d else
            if st.aborted p then CASPC.halted none else CASPC.loseWaitFlag d
          { st with pc := Function.update st.pc p pc', ccRMR := rmr', cacheFlag := cF' }
      | .loseReadVal d =>
          { st with
            pc := Function.update st.pc p (.halted (some (st.pageVal d)))
            ccRMR := inc (st.cacheVal p d) st.ccRMR
            cacheVal := Function.update st.cacheVal p (Function.update (st.cacheVal p) d true) }
      | .halted _ => st

/-- Run a finite schedule of `CASAct` steps from `st`. -/
def casRun {n : Nat} {V : Type} [DecidableEq V] (st : CASState n V) : List (CASAct n) → CASState n V
  | [] => st
  | a :: σ => casRun (casStep st a) σ

-- Potential function bounding remaining CC RMRs from `st.pc p` (decreases monotonically on every step).
private def remBudget {n : Nat} {V : Type} (st : CASState n V) (p : Fin n) : Nat :=
  match st.pc p with
  | .ready _ => 8
  | .rReadVal _ => 1
  | .readVal _ _ _ => 7
  | .ncTAS _ _ _ _ => 6
  | .ncWriteLeader _ _ _ _ => 5
  | .winNewPage _ _ _ _ => 4
  | .winWriteD _ _ _ _ => 3
  | .winWriteOldVal _ _ _ => 2
  | .winWriteFlag _ _ => 1
  | .ncSpinLeader _ _ d _ =>
      3 + (if (st.pageLeader d).isSome then 0 else 1) + (if st.cacheLeader p d then 0 else 1)
  | .loseWaitFlag d => 1 + (if st.pageFlag d then 0 else 1) + (if st.cacheFlag p d then 0 else 1)
  | .loseReadVal _ => 1
  | .halted _ => 0

/-- Wait-free abort countdown variant strictly decreasing on `.step p true` when `aborted p = true`. -/
def abortFuel {V : Type} : CASPC V → Nat
  | .ready _ => 6
  | .readVal _ _ _ => 5
  | .ncWriteLeader _ _ _ _ => 5
  | .ncTAS _ _ _ _ => 4
  | .winNewPage _ _ _ _ => 4
  | .ncSpinLeader _ _ _ _ => 3
  | .winWriteD _ _ _ _ => 3
  | .loseWaitFlag _ => 2
  | .winWriteOldVal _ _ _ => 2
  | .rReadVal _ => 1
  | .loseReadVal _ => 1
  | .winWriteFlag _ _ => 1
  | .halted _ => 0

-- True iff `pc` belongs to the unique-winner write phase for page `d`.
private def inWritePhase {V : Type} (d : Nat) : CASPC V → Prop
  | .ncWriteLeader _ _ d0 _
  | .winNewPage _ d0 _ _
  | .winWriteD _ d0 _ _
  | .winWriteOldVal _ d0 _
  | .winWriteFlag d0 _ => d0 = d
  | _ => False

-- Page-ownership & CC-budget invariant maintained across arbitrary concurrent `CAS` schedules.
private structure CASInv {n : Nat} {V : Type} (st : CASState n V) : Prop where
  -- Remaining RMR potential keeps `ccRMR p ≤ 8`.
  budget : ∀ p, st.ccRMR p + remBudget st p ≤ 8
  -- Before `tasWinner d` is claimed, `pageLeader d = none` and `pageFlag d = false`.
  none_clean : ∀ d, st.tasWinner d = none → st.pageLeader d = none ∧ st.pageFlag d = false
  -- Only the unique winner of `d.N.TAS()` enters write stages for `d`, and `d.flag` remains false until step 17.
  writePhase_clean : ∀ p d, inWritePhase d (st.pc p) → st.tasWinner d = some p ∧ st.pageFlag d = false
  -- While `p` is poised to write `d.N.leader`, `d.N.leader` is still `none`.
  leader_clean : ∀ p cmp new d old, st.pc p = .ncWriteLeader cmp new d old → st.pageLeader d = none
  -- Every process that halted with `none` received an abort signal.
  abort_failed_implies_aborted : ∀ p, st.pc p = .halted none → st.aborted p = true

private theorem initCASInv {n : Nat} {V : Type} (v₀ : V) (ops : Fin n → CASOp V) :
    CASInv (initCASState v₀ ops) where
  budget p := by simp [initCASState, remBudget]
  none_clean _ _ := ⟨rfl, rfl⟩
  writePhase_clean _ _ h := False.elim (by simp [initCASState, inWritePhase] at h)
  leader_clean _ _ _ _ _ h := by simp [initCASState] at h
  abort_failed_implies_aborted _ h := by simp [initCASState] at h

private theorem casStep_step_aborted {n : Nat} {V : Type} [DecidableEq V]
    (st : CASState n V) (p : Fin n) (af : Bool) :
    (casStep st (.step p af)).aborted = st.aborted := by
  cases hpc : st.pc p with
  | ready op => cases op <;> simp [casStep, hpc]
  | ncTAS _ _ d _ =>
      cases hwin : st.tasWinner d with
      | none => by_cases hab : (st.aborted p && af) = true <;> simp [casStep, hpc, hwin, hab]
      | some _ => simp [casStep, hpc, hwin]
  | _ => simp [casStep, hpc]

private theorem casStep_step_pc_ne {n : Nat} {V : Type} [DecidableEq V]
    (st : CASState n V) {p q : Fin n} (hqp : q ≠ p) (af : Bool) :
    (casStep st (.step p af)).pc q = st.pc q := by
  cases hpc : st.pc p with
  | ready op => cases op <;> simp [casStep, hpc, Function.update_of_ne hqp]
  | ncTAS _ _ d _ =>
      cases hwin : st.tasWinner d with
      | none =>
          by_cases hab : (st.aborted p && af) = true <;>
            simp [casStep, hpc, hwin, hab, Function.update_of_ne hqp]
      | some _ => simp [casStep, hpc, hwin, Function.update_of_ne hqp]
  | halted _ => simp [casStep, hpc]
  | _ => simp [casStep, hpc, Function.update_of_ne hqp]

private theorem casStep_step_ccRMR_ne {n : Nat} {V : Type} [DecidableEq V]
    (st : CASState n V) {p q : Fin n} (hqp : q ≠ p) (af : Bool) :
    (casStep st (.step p af)).ccRMR q = st.ccRMR q := by
  cases hpc : st.pc p with
  | ready op =>
      cases op <;> simp [casStep, hpc] <;> split_ifs <;> simp [Function.update_of_ne hqp]
  | rReadVal _ | readVal _ _ _ | loseReadVal _ =>
      simp [casStep, hpc]; split_ifs <;> simp [Function.update_of_ne hqp]
  | ncTAS _ _ d _ =>
      cases hwin : st.tasWinner d with
      | none =>
          by_cases hab : (st.aborted p && af) = true <;>
            simp [casStep, hpc, hwin, hab, Function.update_of_ne hqp]
      | some _ => simp [casStep, hpc, hwin, Function.update_of_ne hqp]
  | ncSpinLeader _ _ d _ =>
      simp [casStep, hpc]; split_ifs <;> simp [Function.update_of_ne hqp]
  | loseWaitFlag d =>
      simp [casStep, hpc]; split_ifs <;> simp [Function.update_of_ne hqp]
  | halted _ => simp [casStep, hpc]
  | _ => simp [casStep, hpc, Function.update_of_ne hqp]

private theorem casStep_remBudget_ne_le {n : Nat} {V : Type} [DecidableEq V]
    {st : CASState n V} (hinv : CASInv st) {p q : Fin n} (hqp : q ≠ p) (af : Bool) :
    remBudget (casStep st (.step p af)) q ≤ remBudget st q := by
  dsimp only [remBudget]
  rw [casStep_step_pc_ne st hqp af]
  cases hqc : st.pc q with
  | ncSpinLeader _ _ d0 _ =>
      cases hpc : st.pc p with
      | ready op => cases op <;> simp [casStep, hpc]
      | ncTAS _ _ d _ =>
          cases hwin : st.tasWinner d with
          | none =>
              by_cases hab : (st.aborted p && af) = true <;> simp [casStep, hpc, hwin, hab]
          | some _ => simp [casStep, hpc, hwin]
      | ncWriteLeader cmp new d old =>
          by_cases hd : d0 = d
          · subst hd
            have hl := hinv.leader_clean p cmp new d0 old hpc
            simp only [casStep, hpc, Function.update_self, beq_self_eq_true, ↓reduceIte, hl]
            cases st.cacheLeader q d0 <;> simp
          · simp [casStep, hpc, hd]
      | ncSpinLeader _ _ d _ =>
          simp [casStep, hpc, Function.update_of_ne hqp]
      | _ => simp [casStep, hpc]
  | loseWaitFlag d0 =>
      cases hpc : st.pc p with
      | ready op => cases op <;> simp [casStep, hpc]
      | ncTAS _ _ d _ =>
          cases hwin : st.tasWinner d with
          | none =>
              by_cases hab : (st.aborted p && af) = true <;> simp [casStep, hpc, hwin, hab]
          | some _ => simp [casStep, hpc, hwin]
      | winWriteFlag d old =>
          by_cases hd : d0 = d
          · subst hd
            have hf := (hinv.writePhase_clean p d0 (by simp [hpc, inWritePhase])).2
            simp only [casStep, hpc, Function.update_self, beq_self_eq_true, ↓reduceIte, hf]
            cases st.cacheFlag q d0 <;> simp
          · simp [casStep, hpc, hd]
      | loseWaitFlag d =>
          simp [casStep, hpc, Function.update_of_ne hqp]
      | _ => simp [casStep, hpc]
  | _ => exact le_rfl

private theorem casStep_remBudget_self_le {n : Nat} {V : Type} [DecidableEq V]
    {st : CASState n V} (hinv : CASInv st) (p : Fin n) (af : Bool) :
    (casStep st (.step p af)).ccRMR p + remBudget (casStep st (.step p af)) p ≤
      st.ccRMR p + remBudget st p := by
  cases hpc : st.pc p with
  | ready op =>
      cases op <;> simp only [casStep, hpc, remBudget] <;>
        cases st.cacheD p <;> simp [Function.update_self]
  | rReadVal d =>
      simp only [casStep, hpc, remBudget]
      cases st.cacheVal p d <;> simp [Function.update_self]
  | readVal cmp new d =>
      simp only [casStep, hpc, remBudget]
      cases st.cacheVal p d <;> split_ifs <;> simp [Function.update_self]
  | ncTAS cmp new d old =>
      cases hwin : st.tasWinner d with
      | none =>
          by_cases hab : (st.aborted p && af) = true <;>
            simp [casStep, hpc, hwin, hab, remBudget, Function.update_self]
      | some _ =>
          simp only [casStep, hpc, hwin, remBudget, Function.update_self]
          cases st.pageLeader d <;> cases st.cacheLeader p d <;> simp
  | ncSpinLeader cmp new d old =>
      have hL : (casStep st (.step p af)).pageLeader d = st.pageLeader d := by
        simp [casStep, hpc]
      simp only [casStep, hpc, remBudget] at hL ⊢
      cases hpl : st.pageLeader d with
      | none =>
          by_cases hab : st.aborted p = true <;>
            cases st.cacheLeader p d <;>
            simp [hpl, hab, Function.update_self]
      | some w =>
          cases hpf : st.pageFlag d <;> cases hcf : st.cacheFlag p d <;>
            cases st.cacheLeader p d <;>
            simp [hpf, hcf, Function.update_self]
  | loseWaitFlag d =>
      simp only [casStep, hpc, remBudget]
      cases hpf : st.pageFlag d with
      | false =>
          cases hcf : st.cacheFlag p d with
          | false =>
              by_cases hab : st.aborted p = true <;>
                simp [hpf, hab, Function.update_self]
          | true =>
              by_cases hab : st.aborted p = true <;>
                simp [hpf, hab, Function.update_self]
      | true =>
          cases hcf : st.cacheFlag p d with
          | false => simp [Function.update_self]
          | true => simp
  | loseReadVal d =>
      simp only [casStep, hpc, remBudget]
      cases st.cacheVal p d <;> simp [Function.update_self]
  | halted _ => simp [casStep, hpc]
  | _ =>
      have := hinv.budget p
      simp [casStep, hpc, remBudget, Function.update_self]

private theorem casStep_preserves_inv {n : Nat} {V : Type} [DecidableEq V] {st : CASState n V}
    (hinv : CASInv st) (act : CASAct n) : CASInv (casStep st act) := by
  cases act with
  | abort p =>
      refine ⟨hinv.budget, hinv.none_clean, hinv.writePhase_clean, hinv.leader_clean, fun q hq => by
          simp only [casStep] at hq ⊢; by_cases hqp : q = p
          · subst hqp; simp
          · simp [Function.update_of_ne hqp, hinv.abort_failed_implies_aborted q hq]⟩
  | step p af =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q
        by_cases hqp : q = p
        · subst hqp; exact le_trans (casStep_remBudget_self_le hinv q af) (hinv.budget q)
        · rw [casStep_step_ccRMR_ne st hqp af]
          exact le_trans (Nat.add_le_add_left (casStep_remBudget_ne_le hinv hqp af) _)
            (hinv.budget q)
      · intro d0 hwin0
        cases hpc : st.pc p with
        | ready op =>
            cases op with
            | read => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
            | cas _ _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | ncTAS _ _ d _ =>
            cases hwin : st.tasWinner d with
            | none =>
                by_cases hab : (st.aborted p && af) = true
                · simp only [casStep, hpc, hwin, hab, ↓reduceIte] at hwin0 ⊢
                  exact hinv.none_clean d0 hwin0
                · have habf : (st.aborted p && af) = false := Bool.eq_false_iff.2 hab
                  simp only [casStep, hpc, hwin, habf, Bool.false_eq_true, ↓reduceIte] at hwin0 ⊢
                  have hd : d0 ≠ d := fun h => by subst h; simp at hwin0
                  simp only [Function.update_of_ne hd] at hwin0
                  exact hinv.none_clean d0 hwin0
            | some _ => simp only [casStep, hpc, hwin] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | ncWriteLeader _ _ d _ =>
            simp only [casStep, hpc] at hwin0 ⊢
            have hpw := (hinv.writePhase_clean p d (by simp [hpc, inWritePhase])).1
            have hd : d0 ≠ d := fun h => by subst h; rw [hpw] at hwin0; cases hwin0
            simp only [Function.update_of_ne hd]
            exact hinv.none_clean d0 hwin0
        | winWriteFlag d _ =>
            simp only [casStep, hpc] at hwin0 ⊢
            have hpw := (hinv.writePhase_clean p d (by simp [hpc, inWritePhase])).1
            have hd : d0 ≠ d := fun h => by subst h; rw [hpw] at hwin0; cases hwin0
            simp only [Function.update_of_ne hd]
            exact hinv.none_clean d0 hwin0
        | rReadVal _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | readVal _ _ _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | ncSpinLeader _ _ _ _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | winNewPage _ _ _ _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | winWriteD _ _ _ _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | winWriteOldVal _ _ _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | loseWaitFlag _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | loseReadVal _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
        | halted _ => simp only [casStep, hpc] at hwin0 ⊢; exact hinv.none_clean d0 hwin0
      · intro q d0 hq
        by_cases hqp : q = p
        · subst hqp
          cases hpc : st.pc q with
          | ready op =>
              cases op <;> simp [casStep, hpc, inWritePhase] at hq
          | ncTAS _ _ d _ =>
              cases hwin : st.tasWinner d with
              | none =>
                  by_cases hab : (st.aborted q && af) = true
                  · simp [casStep, hpc, hwin, hab, inWritePhase] at hq
                  · have habf : (st.aborted q && af) = false := Bool.eq_false_iff.2 hab
                    simp only [casStep, hpc, hwin, habf, Bool.false_eq_true, ↓reduceIte,
                      inWritePhase, Function.update_self] at hq
                    rcases hq with rfl
                    refine ⟨by simp [casStep, hpc, hwin, habf], ?_⟩
                    simpa [casStep, hpc, hwin, habf] using (hinv.none_clean d hwin).2
              | some _ => simp [casStep, hpc, hwin, inWritePhase] at hq
          | ncWriteLeader _ _ d _ =>
              simp only [casStep, hpc, inWritePhase, Function.update_self] at hq
              rcases hq with rfl
              simpa [casStep, hpc] using hinv.writePhase_clean q d (by simp [hpc, inWritePhase])
          | winNewPage _ d _ _ =>
              simp only [casStep, hpc, inWritePhase, Function.update_self] at hq
              rcases hq with rfl
              simpa [casStep, hpc] using hinv.writePhase_clean q d (by simp [hpc, inWritePhase])
          | winWriteD _ d _ _ =>
              simp only [casStep, hpc, inWritePhase, Function.update_self] at hq
              rcases hq with rfl
              simpa [casStep, hpc] using hinv.writePhase_clean q d (by simp [hpc, inWritePhase])
          | winWriteOldVal _ d _ =>
              simp only [casStep, hpc, inWritePhase, Function.update_self] at hq
              rcases hq with rfl
              simpa [casStep, hpc] using hinv.writePhase_clean q d (by simp [hpc, inWritePhase])
          | readVal _ _ _ =>
              simp only [casStep, hpc, Function.update_self] at hq
              split_ifs at hq <;> simp [inWritePhase] at hq
          | ncSpinLeader _ _ d _ =>
              simp only [casStep, hpc, Function.update_self] at hq
              cases hpl : st.pageLeader d with
              | none => simp only [hpl] at hq; split_ifs at hq <;> simp [inWritePhase] at hq
              | some _ => simp only [hpl, inWritePhase] at hq
          | loseWaitFlag _ =>
              simp only [casStep, hpc, Function.update_self] at hq
              split_ifs at hq <;> simp [inWritePhase] at hq
          | _ => simp [casStep, hpc, inWritePhase] at hq
        · rw [casStep_step_pc_ne st hqp af] at hq
          obtain ⟨hwq, hfq⟩ := hinv.writePhase_clean q d0 hq
          cases hpc : st.pc p with
          | ready op => cases op <;> simpa [casStep, hpc] using ⟨hwq, hfq⟩
          | ncTAS _ _ d _ =>
              cases hwin : st.tasWinner d with
              | none =>
                  by_cases hab : (st.aborted p && af) = true
                  · simpa [casStep, hpc, hwin, hab] using ⟨hwq, hfq⟩
                  · have hd : d0 ≠ d := fun h => by subst h; rw [hwin] at hwq; cases hwq
                    simpa [casStep, hpc, hwin, hab, Function.update_of_ne hd] using ⟨hwq, hfq⟩
              | some _ => simpa [casStep, hpc, hwin] using ⟨hwq, hfq⟩
          | winWriteFlag d _ =>
              have hwp := (hinv.writePhase_clean p d (by simp [hpc, inWritePhase])).1
              have hd : d0 ≠ d := fun h => by subst h; rw [hwq] at hwp; cases hwp; exact hqp rfl
              simpa [casStep, hpc, Function.update_of_ne hd] using ⟨hwq, hfq⟩
          | _ => simpa [casStep, hpc] using ⟨hwq, hfq⟩
      · intro q c nw d0 o hq
        by_cases hqp : q = p
        · subst hqp
          cases hpc : st.pc q with
          | ready op => cases op <;> simp [casStep, hpc] at hq
          | ncTAS _ _ d _ =>
              cases hwin : st.tasWinner d with
              | none =>
                  by_cases hab : (st.aborted q && af) = true
                  · simp [casStep, hpc, hwin, hab] at hq
                  · have habf : (st.aborted q && af) = false := Bool.eq_false_iff.2 hab
                    simp only [casStep, hpc, hwin, habf, Bool.false_eq_true, ↓reduceIte,
                      Function.update_self] at hq
                    cases hq
                    simpa [casStep, hpc, hwin, habf] using (hinv.none_clean d0 hwin).1
              | some _ => simp [casStep, hpc, hwin] at hq
          | readVal _ _ _ =>
              simp only [casStep, hpc, Function.update_self] at hq
              split_ifs at hq
          | ncSpinLeader _ _ d _ =>
              simp only [casStep, hpc, Function.update_self] at hq
              cases hpl : st.pageLeader d with
              | none => simp only [hpl] at hq; split_ifs at hq
              | some _ => simp only [hpl] at hq; cases hq
          | loseWaitFlag _ =>
              simp only [casStep, hpc, Function.update_self] at hq
              split_ifs at hq
          | _ => simp [casStep, hpc] at hq
        · rw [casStep_step_pc_ne st hqp af] at hq
          have hl := hinv.leader_clean q c nw d0 o hq
          cases hpc : st.pc p with
          | ready op => cases op <;> simpa [casStep, hpc] using hl
          | ncTAS _ _ d _ =>
              cases hwin : st.tasWinner d with
              | none =>
                  by_cases hab : (st.aborted p && af) = true <;>
                    simpa [casStep, hpc, hwin, hab] using hl
              | some _ => simpa [casStep, hpc, hwin] using hl
          | ncWriteLeader _ _ d _ =>
              have hwq := (hinv.writePhase_clean q d0 (by simp [hq, inWritePhase])).1
              have hwp := (hinv.writePhase_clean p d (by simp [hpc, inWritePhase])).1
              have hd : d0 ≠ d := fun h => by subst h; rw [hwq] at hwp; cases hwp; exact hqp rfl
              simpa [casStep, hpc, Function.update_of_ne hd] using hl
          | _ => simpa [casStep, hpc] using hl
      · intro q hq
        rw [casStep_step_aborted]
        by_cases hqp : q = p
        · subst hqp
          cases hpc : st.pc q with
          | ready op => cases op <;> simp [casStep, hpc] at hq
          | readVal _ _ _ =>
              simp only [casStep, hpc, Function.update_self] at hq
              split_ifs at hq; cases hq
          | ncTAS _ _ d _ =>
              cases hwin : st.tasWinner d with
              | none =>
                  by_cases hab : (st.aborted q && af) = true
                  · simp at hab; exact hab.1
                  · simp [casStep, hpc, hwin, hab] at hq
              | some _ => simp [casStep, hpc, hwin] at hq
          | ncSpinLeader _ _ d _ =>
              simp only [casStep, hpc, Function.update_self] at hq
              cases hpl : st.pageLeader d with
              | none =>
                  simp only [hpl] at hq
                  split_ifs at hq with hab
                  exact hab
              | some _ => simp only [hpl] at hq; cases hq
          | loseWaitFlag d =>
              simp only [casStep, hpc, Function.update_self] at hq
              split_ifs at hq with hf hab
              exact hab
          | halted r =>
              simp only [casStep, hpc] at hq
              exact hinv.abort_failed_implies_aborted q (by rw [hpc, hq])
          | _ => simp [casStep, hpc] at hq
        · rw [casStep_step_pc_ne st hqp af] at hq
          exact hinv.abort_failed_implies_aborted q hq

private theorem casRun_preserves_inv {n : Nat} {V : Type} [DecidableEq V] {st : CASState n V}
    (hinv : CASInv st) (σ : List (CASAct n)) : CASInv (casRun st σ) := by
  induction σ generalizing st with
  | nil => exact hinv
  | cons a σ ih => exact ih (casStep_preserves_inv hinv a)

private theorem casRun_aborted_mem_abort {n : Nat} {V : Type} [DecidableEq V]
    {st : CASState n V} {σ : List (CASAct n)} {p : Fin n}
    (hst : st.aborted p = false) (hab : (casRun st σ).aborted p = true) : CASAct.abort p ∈ σ := by
  induction σ generalizing st with
  | nil => simp [casRun, hst] at hab
  | cons a σ ih =>
      cases a with
      | abort q =>
          by_cases hqp : q = p
          · subst hqp; exact List.mem_cons_self
          · refine List.mem_cons_of_mem _ (ih ?_ hab)
            simp [casStep, Function.update_of_ne (Ne.symm hqp), hst]
      | step q af =>
          refine List.mem_cons_of_mem _ (ih ?_ hab)
          rw [casStep_step_aborted]; exact hst

private theorem casStep_abortFuel_lt {n : Nat} {V : Type} [DecidableEq V]
    {st : CASState n V} {p : Fin n} (hab : st.aborted p = true) (hnh : ∀ r, st.pc p ≠ .halted r) :
    abortFuel ((casStep st (.step p true)).pc p) < abortFuel (st.pc p) := by
  cases hpc : st.pc p with
  | ready op => cases op <;> simp [casStep, hpc, abortFuel, Function.update_self]
  | rReadVal _ => simp [casStep, hpc, abortFuel, Function.update_self]
  | readVal _ _ _ =>
      simp only [casStep, hpc, Function.update_self]
      split_ifs <;> simp [abortFuel]
  | ncTAS _ _ d _ =>
      cases hwin : st.tasWinner d <;> simp [casStep, hpc, hwin, hab, abortFuel, Function.update_self]
  | ncWriteLeader _ _ _ _ | winNewPage _ _ _ _ | winWriteD _ _ _ _ | winWriteOldVal _ _ _
  | winWriteFlag _ _ | loseReadVal _ =>
      simp [casStep, hpc, abortFuel, Function.update_self]
  | ncSpinLeader _ _ d _ =>
      cases hpl : st.pageLeader d <;> simp [casStep, hpc, hpl, hab, abortFuel, Function.update_self]
  | loseWaitFlag d =>
      by_cases hf : st.pageFlag d = true <;>
        simp [casStep, hpc, hf, hab, abortFuel, Function.update_self]
  | halted r => exact False.elim (hnh r hpc)

private theorem casStep_failed_abort_shared_eq {n : Nat} {V : Type} [DecidableEq V]
    (st : CASState n V) (p : Fin n) (af : Bool)
    (hnone : (casStep st (.step p af)).pc p = .halted none) :
    (casStep st (.step p af)).ptrD = st.ptrD ∧
    (casStep st (.step p af)).pageVal = st.pageVal ∧
    (casStep st (.step p af)).pageFlag = st.pageFlag ∧
    (casStep st (.step p af)).tasWinner = st.tasWinner ∧
    (casStep st (.step p af)).pageLeader = st.pageLeader := by
  cases hpc : st.pc p with
  | ready op => cases op <;> simp [casStep, hpc] at hnone
  | rReadVal _ | loseReadVal _ => simp [casStep, hpc] at hnone
  | readVal _ _ _ =>
      simp only [casStep, hpc, Function.update_self] at hnone
      split_ifs at hnone; cases hnone
  | ncTAS _ _ d _ =>
      cases hwin : st.tasWinner d with
      | none =>
          by_cases hab : (st.aborted p && af) = true
          · simp [casStep, hpc, hwin, hab]
          · simp [casStep, hpc, hwin, hab] at hnone
      | some _ => simp [casStep, hpc, hwin] at hnone
  | ncWriteLeader _ _ _ _ | winNewPage _ _ _ _ | winWriteD _ _ _ _
  | winWriteOldVal _ _ _ | winWriteFlag _ _ =>
      simp [casStep, hpc] at hnone
  | ncSpinLeader _ _ d _ =>
      cases hpl : st.pageLeader d with
      | none => simp [casStep, hpc, hpl]
      | some _ => simp [casStep, hpc, hpl] at hnone
  | loseWaitFlag d =>
      by_cases hf : st.pageFlag d = true
      · simp [casStep, hpc, hf] at hnone
      · simp [casStep, hpc, hf]
  | halted _ => simp [casStep, hpc]

/-- **`Theorem 1` (Eghbali–Woelfel '18, Section 2 / Figure 1): Abortable `CAS` in `O(1)` CC RMRs.**
For any initial value `v₀`, operation profile `ops : Fin n → CASOp V`, and schedule `σ : List (CASAct n)`
from `initCASState v₀ ops`:
1. Every process incurs at most `8` CC RMRs (`ccRMR p ≤ 8`, i.e., `O(1)` CC RMRs).
2. A process terminates aborted (`.halted none`) only if it received an `.abort p` signal (`aborted p = true`
   and `CASAct.abort p ∈ σ`).
3. Wait-free abort countdown: whenever `st.aborted p = true` and `st.pc p` is unhalted, executing
   `.step p true` strictly decreases `abortFuel (st.pc p)` (bounded by `6`).
4. Failed-abort non-interference: any `.step p abortFail` whose post-state has `pc p = .halted none`
   preserves all shared registers (`ptrD`, `pageVal`, `pageFlag`, `tasWinner`, `pageLeader`). -/
theorem theorem1_abortable_cas_cc_constant_rmr {n : Nat} {V : Type} [DecidableEq V]
    (v₀ : V) (ops : Fin n → CASOp V) (σ : List (CASAct n)) :
    let st := casRun (initCASState v₀ ops) σ
    (∀ p, st.ccRMR p ≤ 8) ∧
    (∀ p, st.pc p = .halted none → st.aborted p = true ∧ CASAct.abort p ∈ σ) ∧
    (∀ p, st.aborted p = true → (∀ r, st.pc p ≠ .halted r) →
      abortFuel ((casStep st (.step p true)).pc p) < abortFuel (st.pc p)) ∧
    (∀ p abortFail, (casStep st (.step p abortFail)).pc p = .halted none →
      (casStep st (.step p abortFail)).ptrD = st.ptrD ∧
      (casStep st (.step p abortFail)).pageVal = st.pageVal ∧
      (casStep st (.step p abortFail)).pageFlag = st.pageFlag ∧
      (casStep st (.step p abortFail)).tasWinner = st.tasWinner ∧
      (casStep st (.step p abortFail)).pageLeader = st.pageLeader) := by
  intro st
  have hinv : CASInv st := casRun_preserves_inv (initCASInv v₀ ops) σ
  refine ⟨fun p => Nat.le_trans (Nat.le_add_right _ _) (hinv.budget p), ?_, ?_, ?_⟩
  · intro p hp
    have hab := hinv.abort_failed_implies_aborted p hp
    exact ⟨hab, casRun_aborted_mem_abort rfl hab⟩
  · intro p hab hnh
    exact casStep_abortFuel_lt hab hnh
  · intro p af hnone
    exact casStep_failed_abort_shared_eq st p af hnone


/-! ## Section 6: Structural Bridge to `EGWZ19GeneralQuadLBAndTwoProcBarrierTheorem` -/

/-- **Structural Bridge (`EGWZ19` Signal Detection ↔ `EghbaliW18` Abortable LE):**
Combines the sharpened `EGWZ19` `n*(n+1)/2 + 1` blackboard lower bound, `EghbaliW18`'s
`(n + 1)`-process `Ω(log n / log log n)` DSM & CC RMR lower bound, and the abort-free
schedule embedding `schedFromEGWZ` / reader-only projection invariance. -/
theorem egwz19_signal_detection_eghbali18_bridge {n R : Nat} {V_bb S_s S_r S V : Type}
    [Fintype V_bb] [DecidableEq V]
    (sys : EGWZ19SignalDetectionCore.SignalDetectionSys n V_bb S_s S_r)
    (hsol : sys.SolvesSignalDetection)
    (A : AbortableLEAlg (n + 1) R S V) (hcor : A.AbortableLECorrect)
    (hinit : ∀ p, A.isHalted A.initConfig p = false) (hn : 2 ^ 192 ≤ n + 1) :
    n * (n + 1) / 2 + 1 ≤ Fintype.card V_bb ∧
    (let lb := Nat.log 2 (n + 1) / (24 * (Nat.log 2 (Nat.log 2 (n + 1)) + 1))
     ∃ (σ : Schedule (n + 1)) (q : Fin (n + 1)),
       lb ≤ rmrProc A.owner q (A.execTrace A.initConfig σ) ∧
       lb ≤ dsmRMRProc A.owner q (A.execTrace A.initConfig σ) ∧
       lb ≤ ccRMRProc q (A.execTrace A.initConfig σ)) ∧
    (∀ α : EGWZ19SignalDetectionCore.Schedule n,
      (∀ q, SchedAct.abort q ∉ schedFromEGWZ α) ∧
      (EGWZ19SignalDetectionCore.ReaderOnly α →
        projSched (Finset.univ.erase (egwzProcToFin .sig)) (schedFromEGWZ α) = schedFromEGWZ α)) :=
  ⟨EGWZ19GeneralQuadLBAndTwoProcBarrierTheorem.theorem1_general_sharpened_lower_bound hsol,
    theorem3_abortable_le_rmr_lb A hcor hinit hn,
    fun α => ⟨abort_not_mem_schedFromEGWZ α, fun hro => projSched_schedFromEGWZ_readerOnly hro⟩⟩

end PNP.EghbaliW18AbortableLBTheorem
