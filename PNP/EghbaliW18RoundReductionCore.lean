/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Ring
import PNP.EghbaliW18SignalModelCore

/-!
# Round Reduction, Bivalency, Pure-`ℕ` Turán, and Contention Cases (Eghbali–Woelfel 2018)

Formalization of execution-manipulation claims (`Claims 15–21`, `Lemma 16`), bivalency and
FLP-style impossibility (`Lemma 7` `oneWaitFree`, `Lemma 9` `bothLose`), pure-`ℕ` Turán
independent-set and `K₃`-free edge bounds (`0`-Real/`0`-ℚ), and the repaired low- and
high-contention round reductions (`Claim 24`, `Lemma 25`, `Claim 26`, `Lemma 27`) from Sections 3–4
of:
- Aryaz Eghbali and Philipp Woelfel,
  *An Almost Tight RMR Lower Bound for Abortable Test-And-Set*,
  32nd International Symposium on Distributed Computing (*DISC 2018*),
  LIPIcs Vol. 121, Art. 21, pp. 21:1–21:18, `doi:10.4230/LIPIcs.DISC.2018.21`
  (full technical report: `https://arxiv.org/abs/1805.04840v1`).

## Main Components

1. **Zero-RMR & Projection Execution Lemmas (`Section 1`):**
   - `claim15_terminate_or_RMR`, `proj_prefix_of_p_K`, `claim16_wins_starting_in_safe`,
     `lemma16_wins_in_solorun`, `claim17_zeroInformation`, `claim18_zeroRMR_one_wins`,
     `claim19_one_terminates`, and `claim21_proj_safe`.
2. **Bivalency, `Lemma 7`, and `Lemma 9` (`Section 2`):**
   - Restricted indistinguishability `IndistOn`, outcome sets `outcomeVectors`, FLP bivalency step
     `claim_flp_step` / `lem_infinite_exec`, `lemma_oneWaitFree_from` (`Lemma 7`), and
     `lemma_bothLose` (`Lemma 9`).
3. **Pure-`ℕ` Turán Bounds (`Section 3`):**
   - `0`-Real/`0`-ℚ minimum-degree induction proving `I.card * (V.card + ∑ deg) ≥ V.card^2` and
     the `K₃`-free Mantel/Turán edge bound `4 * E.card ≤ V.card^2`.
4. **Repaired Low- and High-Contention Round Reductions (`Section 4`):**
   - `claim24_bounds_on_K_and_M` (`Claim 24`), repaired `lemma25_low_contention` (`ℓ' = max ℓ 2`,
     `180 * ℓ'^2` divisor), repaired `claim26_both_writers_lose` (`16*ℓ^2 - 10*ℓ + 1`, `8*ℓ + 3`
     round loss, symmetric `K₃` exclusion), and repaired `lemma27_high_contention` (`|P₀| ≥ |P|/2`,
     `30 * ℓ'` threshold).
-/

set_option autoImplicit false

namespace PNP.EghbaliW18RoundReductionCore

open PNP.EghbaliW18SignalModelCore
open PNP.EghbaliW18SignalModelCore.AbortableLEAlg
open PNP.IRT22AnonElectionModelCore (ElectionDecision)

namespace AbortableLEAlg

variable {n R : Nat} {S V : Type}

/-! ## Section 1: Safe-Configuration & Zero-RMR Claims (`Claims 15–21`, `Lemma 16`) -/

/-- **`Claim 15` (Solo Termination or RMR From Safe Configuration):** Starting from a safe
schedule `σ` where `p ∉ lostSet C` has taken a shared-memory step, under
`DeadlockFreeParticipating A`, there is `k` such that in `k` solo steps `p` either halts or incurs
at least one RMR. -/
theorem claim15_terminate_or_RMR (A : AbortableLEAlg n R S V) (hdf : A.DeadlockFreeParticipating)
    {σ : Schedule n} (hsafe : A.SafeSched σ) {p : Fin n}
    (hpL : p ∉ A.lostSet (A.execCfg A.initConfig σ))
    (htook : tookSharedStep p (A.execTrace A.initConfig σ) = true) :
    ∃ k : Nat,
      A.isHalted (A.execCfg (A.execCfg A.initConfig σ) (List.replicate k (.step p))) p = true ∨
      0 < rmrAfter A.owner (A.execTrace A.initConfig σ)
        (A.execTrace (A.execCfg A.initConfig σ) (List.replicate k (.step p))) p := by
  by_contra hnone
  push Not at hnone
  have hnot_halted : ∀ k : Nat,
      A.isHalted (A.execCfg A.initConfig (σ ++ List.replicate k (.step p))) p = false := by
    intro k
    rw [execCfg_append]
    exact Bool.eq_false_iff.mpr (hnone k).1
  have hrmr_zero : ∀ k : Nat,
      rmrAfter A.owner (A.execTrace A.initConfig σ)
        (A.execTrace (A.execCfg A.initConfig σ) (List.replicate k (.step p))) p = 0 := by
    intro k; exact Nat.le_zero.1 (hnone k).2
  set C := A.execCfg A.initConfig σ
  set P := insert p (A.lostSet C)
  have hsafe_rep : ∀ k : Nat, A.SafeSched (σ ++ List.replicate k (.step p)) := by
    intro k
    induction k with
    | zero => simpa using hsafe
    | succ k ih =>
        rw [List.replicate_succ', ← List.append_assoc]
        apply claim14_zeroRMR_safe A ih
        · rw [execTrace_append]
          simpa [tookSharedStep, List.any_append] using Or.inl htook
        · have hrmr_k1 := hrmr_zero (k + 1)
          have hadd := rmrAfter_append A.owner (A.execTrace A.initConfig σ)
            (A.execTrace C (List.replicate k (.step p)))
            (A.execTrace (A.execCfg C (List.replicate k (.step p))) [.step p]) p
          rw [← execTrace_append, ← List.replicate_succ'] at hadd
          rw [hrmr_k1] at hadd
          rw [execTrace_append, execCfg_append]
          change rmrAfter A.owner (A.execTrace A.initConfig σ ++
              A.execTrace C (List.replicate k (.step p)))
            (A.execTrace (A.execCfg C (List.replicate k (.step p))) [.step p]) p = 0
          omega
  have hlost_rep : ∀ k : Nat,
      A.lostSet (A.execCfg A.initConfig (σ ++ List.replicate k (.step p))) = A.lostSet C := by
    intro k
    apply Finset.Subset.antisymm
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hq
        have hh : A.isHalted (A.execCfg A.initConfig (σ ++ List.replicate k (.step q))) q = true := by
          simp only [isHalted]
          cases hact : A.action q _ <;> simp [hact, outcome, RegAction.decision?] at hq
          rfl
        rw [hnot_halted k] at hh; cases hh
      · rw [execCfg_append] at hq
        have hproc : (A.execCfg C (List.replicate k (.step p))).proc q = C.proc q := by
          clear hq
          suffices h : ∀ (C0 : Config n R S V) (τ : Schedule n),
              (∀ a ∈ τ, schedProc a ≠ q) → (A.execCfg C0 τ).proc q = C0.proc q from
            h C _ (fun a ha heq => by
              rw [(List.mem_replicate.1 ha).2] at heq; exact hqp heq.symm)
          intro C0 τ hτ
          induction τ generalizing C0 with
          | nil => rfl
          | cons a τ ihτ =>
              rw [execCfg_cons, ihτ _ (fun b hb => hτ b (List.mem_cons_of_mem a hb))]
              exact (A.stepCfg_other_proc C0 (hτ a List.mem_cons_self) a rfl).1
        simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq,
          outcome] at hq ⊢
        change (A.action q ((A.execCfg C (List.replicate k (.step p))).proc q)).decision? =
          some .notLeader at hq
        rw [hproc] at hq; exact hq
    · rw [execCfg_append]
      exact A.lostSet_subset_exec C (List.replicate k (.step p))
  set L := (A.lostSet C).toList
  have hP_eq : P = insert p L.toFinset := by ext q; simp [P, L]
  have hsub_P : ∀ a ∈ projSched P σ, schedProc a ∈ P := by
    intro a ha
    simp only [projSched, List.mem_filter, decide_eq_true_eq] at ha
    exact ha.2
  have hfair := roundRobinFair_schedFair p L
  rw [← hP_eq] at hfair
  obtain ⟨t, ht⟩ := hdf P (projSched P σ) hsub_P (roundRobinFair p L) hfair p
    (Finset.mem_insert_self _ _)
  have hhalted_L : ∀ q ∈ L, A.isHalted (A.execCfg A.initConfig (projSched P σ)) q = true :=
    fun q hq => isHalted_projSched_of_lost A hsafe (Finset.subset_insert _ _)
      (Finset.mem_toList.1 hq)
  rw [execCfg_append] at ht
  obtain ⟨k, _, hcfg⟩ := execCfg_roundRobinFair_halted_others A _ p L hhalted_L t
  rw [hcfg, ← execCfg_append] at ht
  have hproj_k : projSched P (σ ++ List.replicate k (.step p)) =
      projSched P σ ++ List.replicate k (.step p) :=
    projSched_append_replicate_insert p (A.lostSet C) σ k
  rw [← hproj_k] at ht
  have hhl_k : A.lostSet (A.execCfg A.initConfig (σ ++ List.replicate k (.step p))) ⊆ P := by
    rw [hlost_rep k]; exact Finset.subset_insert _ _
  have hPr := (cor11_proj_safe A (hsafe_rep k) hhl_k).2.1 p (Finset.mem_insert_self _ _)
  simp only [isHalted, hPr.1] at ht
  change A.isHalted (A.execCfg A.initConfig (σ ++ List.replicate k (.step p))) p = true at ht
  rw [hnot_halted k] at ht; cases ht

/-- Helper for `Claim 16` and `Lemma 16`: projecting `σ₀ ++ σ` onto `P = insert p (lostSet C₀)`
preserves `P`'s trace and states whenever `σ₀` is safe and `p` only learns processes in `P` along
`σ₀ ++ σ`. Does not require checking `K₂` on already-halted processes in `lostSet C₀`. -/
theorem proj_prefix_of_p_K (A : AbortableLEAlg n R S V) {σ₀ σ : Schedule n}
    (hsafe : A.SafeSched σ₀) {p : Fin n}
    (hknow : ∀ q, inK A.owner p q (A.execTrace A.initConfig (σ₀ ++ σ)) = true →
      q ∈ insert p (A.lostSet (A.execCfg A.initConfig σ₀))) :
    let P := insert p (A.lostSet (A.execCfg A.initConfig σ₀))
    projTrace P (A.execTrace A.initConfig (σ₀ ++ σ)) =
        A.execTrace A.initConfig (projSched P (σ₀ ++ σ)) ∧
      ∀ q ∈ P,
        (A.execCfg A.initConfig (projSched P (σ₀ ++ σ))).proc q =
          (A.execCfg A.initConfig (σ₀ ++ σ)).proc q ∧
        (A.execCfg A.initConfig (projSched P (σ₀ ++ σ))).aborted q =
          (A.execCfg A.initConfig (σ₀ ++ σ)).aborted q ∧
        (A.execCfg A.initConfig (projSched P (σ₀ ++ σ))).writeSeq q =
          (A.execCfg A.initConfig (σ₀ ++ σ)).writeSeq q := by
  intro P
  induction σ using List.reverseRecOn with
  | nil =>
      simpa using ⟨(cor11_proj_safe A hsafe (Finset.subset_insert _ _)).1,
        (cor11_proj_safe A hsafe (Finset.subset_insert _ _)).2.1⟩
  | append_singleton σ a ih =>
      have hknow_pref : ∀ q, inK A.owner p q (A.execTrace A.initConfig (σ₀ ++ σ)) = true →
          q ∈ P := by
        intro q hkq
        apply hknow q
        rw [← List.append_assoc, execTrace_append]
        exact inK_mono_append A.owner p q _ hkq
      obtain ⟨hTrace, hProcs⟩ := ih hknow_pref
      set C := A.execCfg A.initConfig (σ₀ ++ σ)
      set C' := A.execCfg A.initConfig (projSched P (σ₀ ++ σ))
      set E := A.execTrace A.initConfig (σ₀ ++ σ)
      rw [← List.append_assoc]
      by_cases ha : schedProc a ∈ P
      · have hps : projSched P ((σ₀ ++ σ) ++ [a]) = projSched P (σ₀ ++ σ) ++ [a] := by
          simp [projSched, List.filter_append, ha]
        rw [hps, execTrace_append A A.initConfig (σ₀ ++ σ) [a],
          execTrace_append A A.initConfig (projSched P (σ₀ ++ σ)) [a], projTrace_append, hTrace,
          execCfg_append A A.initConfig (σ₀ ++ σ) [a],
          execCfg_append A A.initConfig (projSched P (σ₀ ++ σ)) [a]]
        change _ ∧ ∀ q ∈ P,
            (A.stepCfg C' a).proc q = (A.stepCfg C a).proc q ∧
            (A.stepCfg C' a).aborted q = (A.stepCfg C a).aborted q ∧
            (A.stepCfg C' a).writeSeq q = (A.stepCfg C a).writeSeq q
        cases a with
        | abort q =>
            simp only [schedProc] at ha
            obtain ⟨hpq, haq, hwq⟩ := hProcs q ha
            have hsev : A.stepEvent C' (.abort q) = A.stepEvent C (.abort q) := by
              simp [stepEvent, hpq, haq]
            have htr : A.execTrace C' [.abort q] = A.execTrace C [.abort q] := by
              simp [execTrace, hsev]
            have hpt : projTrace P (A.execTrace C [.abort q]) = A.execTrace C [.abort q] :=
              projTrace_eq_of_sched_subset C (fun b hb => by rw [List.mem_singleton.1 hb]; exact ha)
            refine ⟨by rw [hpt, htr], fun x hx => ?_⟩
            by_cases hqx : q = x
            · subst hqx
              by_cases cond : (!C.aborted q && !(A.action q (C.proc q)).isHalted) = true
              · simp [stepCfg, cond, hpq, haq, hwq, Function.update_self]
              · simp [stepCfg, cond, hpq, haq, hwq]
            · obtain ⟨hpp, hap, hwp⟩ := hProcs x hx
              have s1 := A.stepCfg_other_proc C (Ne.intro hqx) (.abort q) rfl
              have s2 := A.stepCfg_other_proc C' (Ne.intro hqx) (.abort q) rfl
              exact ⟨s2.1.trans (hpp.trans s1.1.symm), s2.2.1.trans (hap.trans s1.2.1.symm),
                s2.2.2.trans (hwp.trans s1.2.2.symm)⟩
        | step q =>
            simp only [schedProc] at ha
            obtain ⟨hpq, haq, hwq⟩ := hProcs q ha
            cases hact : A.action q (C.proc q) with
            | halted res =>
                have hact' : A.action q (C'.proc q) = .halted res := by rw [hpq, hact]
                have htr1 : A.execTrace C [.step q] = [] := by simp [execTrace, stepEvent, hact]
                have htr2 : A.execTrace C' [.step q] = [] := by simp [execTrace, stepEvent, hact']
                have hpt : projTrace P (A.execTrace C [.step q]) = A.execTrace C' [.step q] := by
                  simp [htr1, htr2, projTrace]
                refine ⟨congrArg (A.execTrace A.initConfig (projSched P (σ₀ ++ σ)) ++ ·) hpt,
                  fun x hx => ?_⟩
                obtain ⟨hpp, hap, hwp⟩ := hProcs x hx
                simp [stepCfg, hact, hact', hpp, hap, hwp]
            | write r pl next =>
                have hact' : A.action q (C'.proc q) = .write r pl next := by rw [hpq, hact]
                have hsev : A.stepEvent C' (.step q) = A.stepEvent C (.step q) := by
                  simp [stepEvent, hact, hact', hwq]
                have htr : A.execTrace C' [.step q] = A.execTrace C [.step q] := by
                  simp [execTrace, hsev]
                have hpt : projTrace P (A.execTrace C [.step q]) = A.execTrace C [.step q] :=
                  projTrace_eq_of_sched_subset C (fun b hb => by rw [List.mem_singleton.1 hb]; exact ha)
                refine ⟨by rw [hpt, htr], fun x hx => ?_⟩
                by_cases hqx : q = x
                · subst hqx
                  simp [stepCfg, hact, hpq, haq, hwq, Function.update_self]
                · obtain ⟨hpp, hap, hwp⟩ := hProcs x hx
                  have s1 := A.stepCfg_other_proc C (Ne.intro hqx) (.step q) rfl
                  have s2 := A.stepCfg_other_proc C' (Ne.intro hqx) (.step q) rfl
                  exact ⟨s2.1.trans (hpp.trans s1.1.symm), s2.2.1.trans (hap.trans s1.2.1.symm),
                    s2.2.2.trans (hwp.trans s1.2.2.symm)⟩
            | read r cont =>
                have hact' : A.action q (C'.proc q) = .read r cont := by rw [hpq, hact]
                have hqp : q = p := by
                  rcases Finset.mem_insert.1 ha with rfl | hqL
                  · rfl
                  · exfalso
                    have hqL' : q ∈ A.lostSet C := by
                      rw [show C = A.execCfg (A.execCfg A.initConfig σ₀) σ from
                        execCfg_append A A.initConfig σ₀ σ]
                      exact A.lostSet_subset_exec (A.execCfg A.initConfig σ₀) σ hqL
                    simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and,
                      beq_iff_eq, outcome, hact, RegAction.decision?] at hqL'
                    cases hqL'
                subst hqp
                have hmem : C'.mem r = C.mem r := by
                  rw [← lastWriteVal_execTrace A (projSched P (σ₀ ++ σ)) r,
                    ← lastWriteVal_execTrace A (σ₀ ++ σ) r, ← hTrace]
                  by_cases hno : ∀ ev ∈ E, ∀ w, ev.op ≠ .write r w
                  · exact lastWriteVal_projTrace_of_no_write A.owner P r E hno
                  · push Not at hno
                    have hlw_tagged : (lastWriteVal A.owner r E).2.isSome = true := by
                      suffices hs : ∀ E0 : List (ExecEvent n R V),
                          (∀ ev ∈ E0, ∀ r' w, ev.op = .write r' w → w.2.isSome = true) →
                          (∃ ev ∈ E0, ∃ w, ev.op = .write r w) →
                          (lastWriteVal A.owner r E0).2.isSome = true by
                        apply hs E (fun ev hev r' w hop =>
                          execTrace_write_isSome A A.initConfig (σ₀ ++ σ) ev hev r' w hop)
                        exact hno
                      intro E0 htag hex
                      induction E0 using List.reverseRecOn with
                      | nil => obtain ⟨ev, hev, _⟩ := hex; cases hev
                      | append_singleton E0 ev0 ih0 =>
                          rw [lastWriteVal_append_singleton]
                          cases hop0 : ev0.op with
                          | read _ _ =>
                              simp only [stepLastWrite, hop0]
                              apply ih0 (fun e he r' w h => htag e (List.mem_append_left _ he) r' w h)
                              obtain ⟨e, he, w, hew⟩ := hex
                              rcases List.mem_append.1 he with he0 | he1
                              · exact ⟨e, he0, w, hew⟩
                              · rw [List.mem_singleton.1 he1] at hew; rw [hop0] at hew; cases hew
                          | abort =>
                              simp only [stepLastWrite, hop0]
                              apply ih0 (fun e he r' w h => htag e (List.mem_append_left _ he) r' w h)
                              obtain ⟨e, he, w, hew⟩ := hex
                              rcases List.mem_append.1 he with he0 | he1
                              · exact ⟨e, he0, w, hew⟩
                              · rw [List.mem_singleton.1 he1] at hew; rw [hop0] at hew; cases hew
                          | write r0 v0 =>
                              simp only [stepLastWrite, hop0]
                              by_cases hr0 : r0 = r
                              · subst hr0; simp only [beq_self_eq_true, ↓reduceIte]
                                exact htag ev0 (by simp) r0 v0 hop0
                              · simp only [beq_iff_eq, hr0, ↓reduceIte]
                                apply ih0 (fun e he r' w h => htag e (List.mem_append_left _ he) r' w h)
                                obtain ⟨e, he, w, hew⟩ := hex
                                rcases List.mem_append.1 he with he0 | he1
                                · exact ⟨e, he0, w, hew⟩
                                · rw [List.mem_singleton.1 he1] at hew; rw [hop0] at hew
                                  cases hew; exact absurd rfl hr0
                    cases hlw : lastWriteVal A.owner r E with
                    | mk w opt =>
                        rw [hlw] at hlw_tagged
                        cases opt with
                        | none => simp at hlw_tagged
                        | some tag =>
                            obtain ⟨E₁, E₂, b, hA, hE, hno2⟩ := lastWriteVal_some_spec A.owner r E hlw
                            have hb_in : ⟨b, .write r (w, some tag), hA⟩ ∈ E := by rw [hE]; simp
                            have hbw : b = w :=
                              execTrace_write_proc_eq A A.initConfig (σ₀ ++ σ) _ hb_in r _ rfl
                            subst hbw
                            have hwP : b ∈ P := by
                              by_cases hbp : q = b
                              · subst hbp; exact ha
                              · apply hknow b
                                have hread : ⟨q, .read r (C.mem r),
                                    (A.action q (cont (C.mem r))).isHalted⟩ ∈
                                    A.execTrace A.initConfig ((σ₀ ++ σ) ++ [.step q]) := by
                                  rw [execTrace_append]
                                  apply List.mem_append_right
                                  change _ ∈ A.execTrace C [.step q]
                                  simp [execTrace, stepEvent, hact]
                                have hCmem : C.mem r = (b, some tag) := by
                                  rw [← lastWriteVal_execTrace, hlw]
                                simp only [inK, Bool.or_eq_true]
                                refine Or.inl (Or.inl ?_)
                                simp only [inK1, Bool.and_eq_true, bne_iff_ne]
                                refine ⟨hbp, ?_⟩
                                rw [List.any_eq_true]
                                refine ⟨⟨q, .read r (C.mem r),
                                    (A.action q (cont (C.mem r))).isHalted⟩, ?_, ?_⟩
                                · rw [← List.append_assoc]; exact hread
                                · simp [hCmem]
                            rw [hE]
                            exact (lastWriteVal_projTrace_of_last A.owner P r
                              (ev := ⟨b, .write r (b, some tag), hA⟩) rfl hwP hno2).trans
                              (by rw [← hE]; exact hlw)
                have hsev : A.stepEvent C' (.step q) = A.stepEvent C (.step q) := by
                  simp [stepEvent, hact, hact', hmem]
                have htr : A.execTrace C' [.step q] = A.execTrace C [.step q] := by
                  simp [execTrace, hsev]
                have hpt : projTrace P (A.execTrace C [.step q]) = A.execTrace C [.step q] :=
                  projTrace_eq_of_sched_subset C (fun b hb => by rw [List.mem_singleton.1 hb]; exact ha)
                refine ⟨by rw [hpt, htr], fun x hx => ?_⟩
                by_cases hqx : q = x
                · subst hqx
                  simp [stepCfg, hact, hact', hmem, haq, hwq, Function.update_self]
                · obtain ⟨hpp, hap, hwp⟩ := hProcs x hx
                  have s1 := A.stepCfg_other_proc C (Ne.intro hqx) (.step q) rfl
                  have s2 := A.stepCfg_other_proc C' (Ne.intro hqx) (.step q) rfl
                  exact ⟨s2.1.trans (hpp.trans s1.1.symm), s2.2.1.trans (hap.trans s1.2.1.symm),
                    s2.2.2.trans (hwp.trans s1.2.2.symm)⟩
      · have hps : projSched P ((σ₀ ++ σ) ++ [a]) = projSched P (σ₀ ++ σ) := by
          simp [projSched, List.filter_append, ha]
        rw [hps, execTrace_append A A.initConfig (σ₀ ++ σ) [a], projTrace_append, hTrace,
          execCfg_append A A.initConfig (σ₀ ++ σ) [a]]
        have hpt0 : projTrace P (A.execTrace C [a]) = [] := by
          cases hs : A.stepEvent C a with
          | none => simp [execTrace, hs, projTrace]
          | some ev =>
              have hp : ev.proc = schedProc a := stepEvent_proc hs
              simp [execTrace, hs, projTrace, hp, ha]
        refine ⟨by rw [hpt0, List.append_nil], fun x hx => ?_⟩
        obtain ⟨hpp, hap, hwp⟩ := hProcs x hx
        have hne : schedProc a ≠ x := fun heq => ha (heq ▸ hx)
        have s1 := A.stepCfg_other_proc C hne a rfl
        change C'.proc x = (A.stepCfg C a).proc x ∧ C'.aborted x = (A.stepCfg C a).aborted x ∧
          C'.writeSeq x = (A.stepCfg C a).writeSeq x
        exact ⟨hpp.trans s1.1.symm, hap.trans s1.2.1.symm, hwp.trans s1.2.2.symm⟩

/-- **`Claim 16` (Termination Without New Non-Lost Knowledge Implies Winning):** Starting from
safe `σ₀`, if `p ∉ lostSet C₀` terminates in `Exec(C₀, σ)` without `p^⊤` appearing in `σ₀ ++ σ`
and every `(p, q) ∈ K(σ₀ ++ σ)` satisfies `q ∈ lostSet C₀ ∨ (p, q) ∈ K(σ₀)`, then `p` wins. -/
theorem claim16_wins_starting_in_safe (A : AbortableLEAlg n R S V) (hsaf : A.AbortableLESafety)
    {σ₀ σ : Schedule n} (hsafe : A.SafeSched σ₀)
    {p : Fin n} (hpL : p ∉ A.lostSet (A.execCfg A.initConfig σ₀))
    (hnoAb : SchedAct.abort p ∉ σ₀ ++ σ)
    (hknow : ∀ q, inK A.owner p q (A.execTrace A.initConfig (σ₀ ++ σ)) = true →
      q ∈ A.lostSet (A.execCfg A.initConfig σ₀) ∨
        inK A.owner p q (A.execTrace A.initConfig σ₀) = true)
    (hhalted : A.isHalted (A.execCfg A.initConfig (σ₀ ++ σ)) p = true) :
    A.outcome (A.execCfg A.initConfig (σ₀ ++ σ)) p = some .leader := by
  set C₀ := A.execCfg A.initConfig σ₀
  set P := insert p (A.lostSet C₀)
  by_cases hinitH : A.isHalted A.initConfig p = true
  · have hinitOut := (A.halted_preserved_exec A.initConfig p hinitH σ₀).2.2.2.2
    have hout' := (A.halted_preserved_exec A.initConfig p hinitH (σ₀ ++ σ)).2.2.2.2
    rw [hout']
    cases hres : A.outcome A.initConfig p with
    | none =>
        simp only [isHalted] at hinitH
        cases ha : A.action p (A.initState p) with
        | halted _ => simp [outcome, initConfig, ha, RegAction.decision?] at hres
        | read _ _ => simp [initConfig, RegAction.isHalted, ha] at hinitH
        | write _ _ _ => simp [initConfig, RegAction.isHalted, ha] at hinitH
    | some d =>
        cases d with
        | leader => rfl
        | notLeader =>
            exfalso; apply hpL
            simp [lostSet, C₀, hinitOut, hres]
  · have hinitNF : A.isHalted A.initConfig p = false := Bool.eq_false_iff.mpr hinitH
    have hknowP : ∀ q, inK A.owner p q (A.execTrace A.initConfig (σ₀ ++ σ)) = true → q ∈ P := by
      intro q hk
      rcases hknow q hk with h0 | hK0
      · exact Finset.mem_insert_of_mem h0
      · exact Finset.mem_insert_of_mem (hsafe.1 p q hK0)
    obtain ⟨_, hProcs⟩ := proj_prefix_of_p_K A hsafe hknowP
    set σP := projSched P (σ₀ ++ σ)
    have hPr := hProcs p (Finset.mem_insert_self _ _)
    have hHP : A.isHalted (A.execCfg A.initConfig σP) p = true := by
      simpa [isHalted, hPr.1] using hhalted
    have hnoP : SchedAct.abort p ∉ σP := by
      intro hmem
      simp only [σP, projSched, List.mem_filter, decide_eq_true_eq] at hmem
      exact hnoAb hmem.1
    have htook_p : tookSharedStep p (A.execTrace A.initConfig σP) = true :=
      tookSharedStep_of_halted_unaborted A σP hinitNF hHP hnoP
    cases houtP : A.outcome (A.execCfg A.initConfig σP) p with
    | none =>
        simp only [isHalted] at hHP
        cases hact : A.action p ((A.execCfg A.initConfig σP).proc p) <;>
          simp [outcome, hact, RegAction.isHalted, RegAction.decision?] at houtP hHP
    | some d =>
        cases d with
        | leader => simpa [outcome, hPr.1] using houtP
        | notLeader =>
            exfalso
            have hall : ∀ q, tookSharedStep q (A.execTrace A.initConfig σP) = true →
                A.outcome (A.execCfg A.initConfig σP) q = some .notLeader := by
              intro q hq
              have hqP : q ∈ P := by
                simp only [tookSharedStep, List.any_eq_true] at hq
                obtain ⟨ev, hev, hbool⟩ := hq
                simp only [Bool.and_eq_true, beq_iff_eq] at hbool
                obtain ⟨a, ha, hp_ev⟩ := mem_execTrace_proc_mem hev
                simp only [σP, projSched, List.mem_filter, decide_eq_true_eq] at ha
                rw [← hbool.1, hp_ev]; exact ha.2
              rcases Finset.mem_insert.1 hqP with rfl | hqL0
              · exact houtP
              · have hcor := (cor11_proj_safe A hsafe (Finset.subset_insert _ _)).2.1 q hqP
                have hqH := isHalted_projSched_of_lost A hsafe
                  (Finset.subset_insert p (A.lostSet C₀)) hqL0
                simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  beq_iff_eq] at hqL0
                have hps : σP = projSched P σ₀ ++ projSched P σ := by
                  simp [σP, projSched]
                rw [hps, execCfg_append]
                rw [(A.halted_preserved_exec _ q hqH _).2.2.2.2, outcome, hcor.1]
                exact hqL0
            exact hnoP (hsaf.no_all_lost_unaborted σP ⟨p, htook_p⟩ hall p htook_p)

/-- **`Lemma 16` (Solo Run Without Learning New Processes Wins):** Starting from safe `σ₀` where
`p ∉ lostSet C₀` has already taken a shared-memory step and has not aborted, if `p` never gains any
knowledge `(p, q) ∉ K(C₀)` along any finite solo prefix `p^k`, then `p` wins in some solo run. -/
theorem lemma16_wins_in_solorun (A : AbortableLEAlg n R S V) (hc : A.AbortableLECorrect)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {p : Fin n}
    (hpL : p ∉ A.lostSet (A.execCfg A.initConfig σ₀))
    (hnoAb : SchedAct.abort p ∉ σ₀)
    (hnok : ∀ k q, inK A.owner p q (A.execTrace A.initConfig (σ₀ ++ List.replicate k (.step p))) =
      true → inK A.owner p q (A.execTrace A.initConfig σ₀) = true) :
    ∃ k : Nat, A.outcome (A.execCfg A.initConfig (σ₀ ++ List.replicate k (.step p))) p =
      some .leader := by
  set C₀ := A.execCfg A.initConfig σ₀
  set P := insert p (A.lostSet C₀)
  set L := (A.lostSet C₀).toList
  have hP_eq : P = insert p L.toFinset := by ext q; simp [P, L]
  have hsub_P : ∀ a ∈ projSched P σ₀, schedProc a ∈ P := by
    intro a ha; simp only [projSched, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
  have hfair := roundRobinFair_schedFair p L
  rw [← hP_eq] at hfair
  obtain ⟨t, ht⟩ := hc.deadlockFree P (projSched P σ₀) hsub_P (roundRobinFair p L) hfair p
    (Finset.mem_insert_self _ _)
  have hhalted_L : ∀ q ∈ L, A.isHalted (A.execCfg A.initConfig (projSched P σ₀)) q = true :=
    fun q hq => isHalted_projSched_of_lost A hsafe (Finset.subset_insert _ _)
      (Finset.mem_toList.1 hq)
  rw [execCfg_append] at ht
  obtain ⟨k, _, hcfg⟩ := execCfg_roundRobinFair_halted_others A _ p L hhalted_L t
  rw [hcfg, ← execCfg_append] at ht
  have hknowP : ∀ q, inK A.owner p q (A.execTrace A.initConfig (σ₀ ++ List.replicate k (.step p))) =
      true → q ∈ P := fun q hk => Finset.mem_insert_of_mem (hsafe.1 p q (hnok k q hk))
  have hproj_k : projSched P (σ₀ ++ List.replicate k (.step p)) =
      projSched P σ₀ ++ List.replicate k (.step p) :=
    projSched_append_replicate_insert p (A.lostSet C₀) σ₀ k
  have hPr := (proj_prefix_of_p_K A hsafe hknowP).2 p (Finset.mem_insert_self _ _)
  rw [← hproj_k] at ht
  have hhalted_k : A.isHalted (A.execCfg A.initConfig (σ₀ ++ List.replicate k (.step p))) p = true := by
    dsimp only [P, C₀] at ht hPr
    simp only [isHalted] at ht ⊢
    rw [hPr.1] at ht
    exact ht
  have hnoAb_k : SchedAct.abort p ∉ σ₀ ++ List.replicate k (.step p) := by
    intro hmem
    rcases List.mem_append.1 hmem with h0 | hrep
    · exact hnoAb h0
    · cases (List.mem_replicate.1 hrep).2
  refine ⟨k, claim16_wins_starting_in_safe A hc.safety hsafe hpL hnoAb_k
    (fun q hq => Or.inr (hnok k q hq)) hhalted_k⟩

/-! ### Helper Lemmas for `Claims 17–21` -/

private theorem foldl_stepCache_mono_no_write {n R : Nat} {V : Type} (p : Fin n) (r : Fin R)
    (E : List (ExecEvent n R V)) (hno : ∀ ev ∈ E, ∀ v, ev.op ≠ .write r v) :
    E.foldl (stepCache p r) true = true := by
  induction E with
  | nil => rfl
  | cons ev E ih =>
      simp only [List.foldl_cons]
      have hev : stepCache p r true ev = true := by
        cases hop : ev.op with
        | read r' v =>
            simp only [stepCache, hop]
            cases ev.proc == p <;> cases r' == r <;> rfl
        | write r' v =>
            have hne : r' ≠ r := fun h => hno ev (by simp) v (by rw [hop, h])
            simp [stepCache, hop, beq_false_of_ne hne]
        | abort => simp [stepCache, hop]
      rw [hev]
      exact ih (fun e he => hno e (by simp [he]))

private theorem foldl_stepCache_eq_of_write {n R : Nat} {V : Type} (p : Fin n) (r : Fin R)
    (E : List (ExecEvent n R V)) (hex : ∃ ev ∈ E, ∃ v, ev.op = .write r v)
    (b₁ b₂ : Bool) :
    E.foldl (stepCache p r) b₁ = E.foldl (stepCache p r) b₂ := by
  induction E generalizing b₁ b₂ with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons ev E ih =>
      simp only [List.foldl_cons]
      by_cases hw : ∃ v, ev.op = .write r v
      · obtain ⟨v, hv⟩ := hw
        have hstep1 : stepCache p r b₁ ev = (ev.proc == p) := by simp [stepCache, hv]
        have hstep2 : stepCache p r b₂ ev = (ev.proc == p) := by simp [stepCache, hv]
        rw [hstep1, hstep2]
      · have hex' : ∃ e ∈ E, ∃ v, e.op = .write r v := by
          obtain ⟨e, he, v, hv⟩ := hex
          rcases List.mem_cons.1 he with rfl | he'
          · exact absurd ⟨v, hv⟩ hw
          · exact ⟨e, he', v, hv⟩
        exact ih hex' _ _

private theorem hasValidCache_false_of_not_mem {n R : Nat} {V : Type} (p : Fin n) (r : Fin R)
    (E : List (ExecEvent n R V)) (hnot : ∀ ev ∈ E, ev.proc ≠ p) :
    hasValidCache p r E = false := by
  unfold hasValidCache
  suffices h : ∀ b, b = false → E.foldl (stepCache p r) b = false from h false rfl
  induction E with
  | nil => intro b hb; exact hb
  | cons ev E ih =>
      intro b hb
      simp only [List.foldl_cons]
      apply ih (fun e he => hnot e (by simp [he]))
      have hne : ev.proc ≠ p := hnot ev (by simp)
      cases hop : ev.op with
      | read r' v => simp [stepCache, hop, beq_false_of_ne hne, hb]
      | write r' v =>
          simp only [stepCache, hop, beq_false_of_ne hne]
          cases r' == r <;> simp [hb]
      | abort => simp [stepCache, hop, hb]

private theorem rmrAfter_pos_of_new_cache_no_write {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) (p : Fin n) (r : Fin R) (hrp : owner r ≠ p) :
    ∀ (E₁ E₂ : List (ExecEvent n R V)),
      hasValidCache p r E₁ = false →
      hasValidCache p r (E₁ ++ E₂) = true →
      (∀ ev ∈ E₂, ∀ v, ev.op ≠ .write r v) →
      0 < rmrAfter owner E₁ E₂ p := by
  intro E₁ E₂ h0 h1 hno
  induction E₂ generalizing E₁ with
  | nil => simp [h0] at h1
  | cons ev E₂ ih =>
      have hno' : ∀ e ∈ E₂, ∀ v, e.op ≠ .write r v := fun e he => hno e (by simp [he])
      have hsplit : E₁ ++ ev :: E₂ = (E₁ ++ [ev]) ++ E₂ := by simp [List.append_assoc]
      have hrmr : rmrAfter owner E₁ (ev :: E₂) p =
          rmrAfter owner E₁ [ev] p + rmrAfter owner (E₁ ++ [ev]) E₂ p := by
        simpa [List.singleton_append] using rmrAfter_append owner E₁ [ev] E₂ p
      by_cases hmid : hasValidCache p r (E₁ ++ [ev]) = false
      · rw [hsplit] at h1
        have hpos := ih (E₁ ++ [ev]) hmid h1 hno'
        rw [hrmr]; omega
      · have htrue : hasValidCache p r (E₁ ++ [ev]) = true := Bool.eq_true_of_not_eq_false hmid
        rw [hasValidCache_append, List.foldl_cons, List.foldl_nil] at htrue
        have hread : ev.proc = p ∧ ∃ v, ev.op = .read r v := by
          cases hop : ev.op with
          | abort => simp [stepCache, hop, h0] at htrue
          | write r' v =>
              have hne : r' ≠ r := fun h => hno ev (by simp) v (by rw [hop, h])
              simp [stepCache, hop, beq_false_of_ne hne, h0] at htrue
          | read r' v =>
              simp only [stepCache, hop] at htrue
              by_cases hp : ev.proc = p <;> by_cases hr : r' = r <;>
                simp [hp, hr, h0] at htrue
              exact ⟨hp, v, hr ▸ rfl⟩
        obtain ⟨hp_ev, v, hv_ev⟩ := hread
        have hinc : evIncursRMR owner ((runRMRState owner (initRMRState n R) E₁).cache p)
            ev = true := by
          simp [evIncursRMR, hv_ev, hp_ev, hrp, h0, runRMRState_cache_init]
        have hpos1 : 0 < rmrAfter owner E₁ [ev] p := by
          unfold rmrAfter runRMRState
          rw [List.foldl_cons, List.foldl_nil]
          simp only [stepRMRState]
          have hinc' :
              evIncursRMR owner
                ((List.foldl (stepRMRState owner) (initRMRState n R) E₁).cache ev.proc)
                ev = true := by
            rw [hp_ev]; exact hinc
          rw [hinc']
          simp [hp_ev]
        rw [hrmr]; omega

private theorem execCfg_other_procs (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (P : Finset (Fin n)) (τ : Schedule n) (hdisj : ∀ a ∈ τ, schedProc a ∉ P) :
    ∀ p ∈ P, (A.execCfg C τ).proc p = C.proc p ∧
      (A.execCfg C τ).aborted p = C.aborted p ∧
      (A.execCfg C τ).writeSeq p = C.writeSeq p := by
  induction τ generalizing C with
  | nil => intro p _; exact ⟨rfl, rfl, rfl⟩
  | cons a τ ih =>
      intro p hp
      have hne : schedProc a ≠ p := fun h => hdisj a (by simp) (h ▸ hp)
      have hstep := A.stepCfg_other_proc C hne a rfl
      have htail := ih (A.stepCfg C a) (fun b hb => hdisj b (by simp [hb])) p hp
      exact ⟨htail.1.trans hstep.1, htail.2.1.trans hstep.2.1, htail.2.2.trans hstep.2.2⟩

private theorem projTrace_eq_nil_of_disj {n R : Nat} {V : Type} (A : AbortableLEAlg n R S V)
    (C : Config n R S V) (P : Finset (Fin n)) (τ : Schedule n)
    (hdisj : ∀ a ∈ τ, schedProc a ∉ P) :
    projTrace P (A.execTrace C τ) = [] := by
  rw [projTrace, List.filter_eq_nil_iff]
  intro ev hev
  obtain ⟨a, ha, hproc⟩ := mem_execTrace_proc_mem hev
  simp only [decide_eq_true_eq]
  rw [hproc]; exact hdisj a ha

private theorem foldl_stepLastWrite_eq_of_write {n R : Nat} {V : Type} (r : Fin R)
    (E : List (ExecEvent n R V)) (hex : ∃ ev ∈ E, ∃ v, ev.op = .write r v)
    (b₁ b₂ : RegVal n V) :
    E.foldl (stepLastWrite r) b₁ = E.foldl (stepLastWrite r) b₂ := by
  induction E generalizing b₁ b₂ with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons ev E ih =>
      simp only [List.foldl_cons]
      by_cases hw : ∃ v, ev.op = .write r v
      · obtain ⟨v, hv⟩ := hw
        have h1 : stepLastWrite r b₁ ev = v := by simp [stepLastWrite, hv]
        have h2 : stepLastWrite r b₂ ev = v := by simp [stepLastWrite, hv]
        rw [h1, h2]
      · have hex' : ∃ e ∈ E, ∃ v, e.op = .write r v := by
          obtain ⟨e, he, v, hv⟩ := hex
          rcases List.mem_cons.1 he with rfl | he'
          · exact absurd ⟨v, hv⟩ hw
          · exact ⟨e, he', v, hv⟩
        exact ih hex' _ _

private theorem rmrAfter_write_zero_implies_owner {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) :
    ∀ (E₁ E₂ : List (ExecEvent n R V)) {ev : ExecEvent n R V} {r : Fin R} {v : RegVal n V},
      ev ∈ E₂ → ev.op = .write r v → rmrAfter owner E₁ E₂ ev.proc = 0 → owner r = ev.proc := by
  intro E₁ E₂
  induction E₂ generalizing E₁ with
  | nil => intro ev r v h; cases h
  | cons head E₂ ih =>
      intro ev r v hev hop h0
      have hsplit : rmrAfter owner E₁ (head :: E₂) ev.proc =
          rmrAfter owner E₁ [head] ev.proc + rmrAfter owner (E₁ ++ [head]) E₂ ev.proc := by
        simpa [List.singleton_append] using rmrAfter_append owner E₁ [head] E₂ ev.proc
      rw [hsplit, Nat.add_eq_zero_iff] at h0
      rcases List.mem_cons.1 hev with rfl | hmem
      · have hinc := rmrAfter_singleton_eq_zero owner E₁ ev h0.1
        simp only [evIncursRMR, hop, bne_eq_false_iff_eq] at hinc
        exact hinc
      · exact ih (E₁ ++ [head]) hmem hop h0.2

private theorem not_isHalted_of_mem_execTrace (A : AbortableLEAlg n R S V) :
    ∀ (C : Config n R S V) (τ : Schedule n) {ev : ExecEvent n R V},
      ev ∈ A.execTrace C τ → A.isHalted C ev.proc = false := by
  intro C τ
  induction τ generalizing C with
  | nil => intro ev h; cases h
  | cons a τ ih =>
      intro ev hev
      by_contra hnot
      have hH : A.isHalted C ev.proc = true := Bool.eq_true_of_not_eq_false hnot
      simp only [execTrace] at hev
      cases hsev : A.stepEvent C a with
      | none =>
          rw [hsev] at hev
          have hstep := (A.halted_preserved_step C ev.proc hH a).2.2.2
          have hfalse := ih (A.stepCfg C a) hev
          simp [hstep] at hfalse
      | some e0 =>
          rw [hsev] at hev
          rcases List.mem_cons.1 hev with rfl | htail
          · have hproc := stepEvent_proc hsev
            cases a with
            | abort q =>
                simp only [schedProc] at hproc
                rw [hproc] at hH
                simp only [isHalted] at hH
                simp [stepEvent, hH] at hsev
            | step q =>
                simp only [schedProc] at hproc
                rw [hproc] at hH
                simp only [isHalted] at hH
                cases hact : A.action q (C.proc q) <;> simp [hact, RegAction.isHalted] at hH
                simp [stepEvent, hact] at hsev
          · have hstep := (A.halted_preserved_step C ev.proc hH a).2.2.2
            have hfalse := ih (A.stepCfg C a) htail
            simp [hstep] at hfalse

private theorem rmrAfter_append_eq_zero {n R : Nat} {V : Type} (owner : Fin R → Fin n)
    (E₀ E₁ E₂ : List (ExecEvent n R V))
    (h0 : ∀ x, rmrAfter owner E₀ (E₁ ++ E₂) x = 0) :
    (∀ x, rmrAfter owner E₀ E₁ x = 0) ∧ (∀ x, rmrAfter owner (E₀ ++ E₁) E₂ x = 0) := by
  constructor <;> intro x
  · have hx := h0 x; rw [rmrAfter_append] at hx; exact Nat.eq_zero_of_add_eq_zero_right hx
  · have hx := h0 x; rw [rmrAfter_append] at hx; exact Nat.eq_zero_of_add_eq_zero_left hx

/-- **`Claim 17` (Zero-Information Disjoint Composition):** Starting from a safe schedule `σ`,
if two disjoint sets of processes `Q₀, Q₁` (all of `Q₀` having taken a shared step in `σ`) have
schedules `τ₀ ∈ (Q₀^Δ)^*`, `τ₁ ∈ (Q₁^Δ)^*` each incurring `0` RMRs from `C₀ := execCfg init σ`,
then `τ₀ ++ τ₁` projects back to `τ₀` on `Q₀` and `τ₁` on `Q₁`, and incurs `0` RMRs. -/
theorem claim17_zeroInformation (A : AbortableLEAlg n R S V) {σ : Schedule n}
    (hsafe : A.SafeSched σ) {Q₀ Q₁ : Finset (Fin n)} (hdisj : Disjoint Q₀ Q₁)
    (htook0 : ∀ q ∈ Q₀, tookSharedStep q (A.execTrace A.initConfig σ) = true)
    {τ₀ τ₁ : Schedule n}
    (hsub0 : ∀ a ∈ τ₀, schedProc a ∈ Q₀) (hsub1 : ∀ a ∈ τ₁, schedProc a ∈ Q₁)
    (hrmr0 : ∀ x, rmrAfter A.owner (A.execTrace A.initConfig σ)
      (A.execTrace (A.execCfg A.initConfig σ) τ₀) x = 0)
    (hrmr1 : ∀ x, rmrAfter A.owner (A.execTrace A.initConfig σ)
      (A.execTrace (A.execCfg A.initConfig σ) τ₁) x = 0) :
    let C₀ := A.execCfg A.initConfig σ
    let E₀ := A.execTrace A.initConfig σ
    projTrace Q₀ (A.execTrace C₀ (τ₀ ++ τ₁)) = A.execTrace C₀ τ₀ ∧
      projTrace Q₁ (A.execTrace C₀ (τ₀ ++ τ₁)) = A.execTrace C₀ τ₁ ∧
      (∀ p ∈ Q₁,
        (A.execCfg C₀ (τ₀ ++ τ₁)).proc p = (A.execCfg C₀ τ₁).proc p ∧
        (A.execCfg C₀ (τ₀ ++ τ₁)).aborted p = (A.execCfg C₀ τ₁).aborted p ∧
        (A.execCfg C₀ (τ₀ ++ τ₁)).writeSeq p = (A.execCfg C₀ τ₁).writeSeq p) ∧
      (∀ x, rmrAfter A.owner E₀ (A.execTrace C₀ (τ₀ ++ τ₁)) x = 0) := by
  intro C₀ E₀
  have hQ0 : projTrace Q₀ (A.execTrace C₀ (τ₀ ++ τ₁)) = A.execTrace C₀ τ₀ := by
    rw [execTrace_append, projTrace_append]
    rw [projTrace_eq_of_sched_subset C₀ hsub0]
    rw [projTrace_eq_nil_of_disj A _ Q₀ τ₁ (fun a ha hmem =>
      Finset.disjoint_right.1 hdisj (hsub1 a ha) hmem), List.append_nil]
  refine ⟨hQ0, ?_⟩
  suffices h : ∀ τ : Schedule n, (∀ a ∈ τ, schedProc a ∈ Q₁) →
      (∀ x, rmrAfter A.owner E₀ (A.execTrace C₀ τ) x = 0) →
      projTrace Q₁ (A.execTrace C₀ (τ₀ ++ τ)) = A.execTrace C₀ τ ∧
      (∀ p ∈ Q₁,
        (A.execCfg C₀ (τ₀ ++ τ)).proc p = (A.execCfg C₀ τ).proc p ∧
        (A.execCfg C₀ (τ₀ ++ τ)).aborted p = (A.execCfg C₀ τ).aborted p ∧
        (A.execCfg C₀ (τ₀ ++ τ)).writeSeq p = (A.execCfg C₀ τ).writeSeq p) ∧
      (∀ x, rmrAfter A.owner E₀ (A.execTrace C₀ (τ₀ ++ τ)) x = 0) from
    h τ₁ hsub1 hrmr1
  intro τ
  induction τ using List.reverseRecOn with
  | nil =>
      intro _ _
      refine ⟨?_, ?_, ?_⟩
      · simpa using projTrace_eq_nil_of_disj A C₀ Q₁ τ₀
          (fun a ha hmem => Finset.disjoint_left.1 hdisj (hsub0 a ha) hmem)
      · intro p hp
        simpa using execCfg_other_procs A C₀ Q₁ τ₀
          (fun a ha hmem => Finset.disjoint_left.1 hdisj (hsub0 a ha) hmem) p hp
      · intro x; simpa using hrmr0 x
  | append_singleton τ a ih =>
      intro hsub hrmr
      have hsub_τ : ∀ b ∈ τ, schedProc b ∈ Q₁ := fun b hb => hsub b (by simp [hb])
      have haQ1 : schedProc a ∈ Q₁ := hsub a (by simp)
      have htr_split : A.execTrace C₀ (τ ++ [a]) =
          A.execTrace C₀ τ ++ A.execTrace (A.execCfg C₀ τ) [a] := execTrace_append _ _ _ _
      have hrmr_τ : ∀ x, rmrAfter A.owner E₀ (A.execTrace C₀ τ) x = 0 := by
        intro x; have hx := hrmr x; rw [htr_split, rmrAfter_append] at hx
        exact Nat.eq_zero_of_add_eq_zero_right hx
      have hrmr_a : ∀ x, rmrAfter A.owner (E₀ ++ A.execTrace C₀ τ)
          (A.execTrace (A.execCfg C₀ τ) [a]) x = 0 := by
        intro x; have hx := hrmr x; rw [htr_split, rmrAfter_append] at hx
        exact Nat.eq_zero_of_add_eq_zero_left hx
      obtain ⟨ihTr, ihSt, ihRmr⟩ := ih hsub_τ hrmr_τ
      set C₁ := A.execCfg C₀ (τ₀ ++ τ)
      set C₂ := A.execCfg C₀ τ
      have htr_tail : A.execTrace (A.execCfg C₀ τ₀) τ = A.execTrace C₀ τ := by
        have h0 := ihTr
        rw [execTrace_append, projTrace_append,
          projTrace_eq_nil_of_disj A C₀ Q₁ τ₀ (fun b hb hmem =>
            Finset.disjoint_left.1 hdisj (hsub0 b hb) hmem), List.nil_append,
          projTrace_eq_of_sched_subset (A.execCfg C₀ τ₀) hsub_τ] at h0
        exact h0
      have hsev_eq_and_step : A.stepEvent C₁ a = A.stepEvent C₂ a ∧
          (∀ q ∈ Q₁, (A.stepCfg C₁ a).proc q = (A.stepCfg C₂ a).proc q ∧
            (A.stepCfg C₁ a).aborted q = (A.stepCfg C₂ a).aborted q ∧
            (A.stepCfg C₁ a).writeSeq q = (A.stepCfg C₂ a).writeSeq q) ∧
          (∀ x, rmrAfter A.owner (E₀ ++ A.execTrace C₀ (τ₀ ++ τ)) (A.execTrace C₁ [a]) x = 0) := by
        cases a with
        | abort p =>
            simp only [schedProc] at haQ1
            obtain ⟨hp_proc, hp_ab, _⟩ := ihSt p haQ1
            have hsev : A.stepEvent C₁ (.abort p) = A.stepEvent C₂ (.abort p) := by
              simp [stepEvent, hp_proc, hp_ab]
            refine ⟨hsev, fun q hq => ?_, fun x => ?_⟩
            · by_cases hqp : q = p
              · subst hqp
                obtain ⟨hq1, hq2, hq3⟩ := ihSt q hq
                simp only [stepCfg, hq1, hq2]
                split <;> simp [hq1, hq2, hq3, Function.update]
              · have h1 := A.stepCfg_other_proc C₁ (Ne.symm hqp) (.abort p) rfl
                have h2 := A.stepCfg_other_proc C₂ (Ne.symm hqp) (.abort p) rfl
                obtain ⟨hq1, hq2, hq3⟩ := ihSt q hq
                exact ⟨h1.1.trans (hq1.trans h2.1.symm),
                  h1.2.1.trans (hq2.trans h2.2.1.symm),
                  h1.2.2.trans (hq3.trans h2.2.2.symm)⟩
            · cases h1 : A.stepEvent C₁ (.abort p) with
              | none => unfold rmrAfter runRMRState; simp [execTrace, h1]
              | some ev =>
                  have hop : ev.op = .abort := by
                    simp only [stepEvent] at h1
                    by_cases hc : (!C₁.aborted p && !(A.action p (C₁.proc p)).isHalted) = true <;>
                      simp [hc] at h1
                    rw [← h1]
                  simp [execTrace, h1, rmrAfter, runRMRState, stepRMRState, evIncursRMR, hop]
        | step p =>
            simp only [schedProc] at haQ1
            obtain ⟨hp_proc, _, hp_ws⟩ := ihSt p haQ1
            cases hact : A.action p (C₂.proc p) with
            | halted res =>
                have hact1 : A.action p (C₁.proc p) = .halted res := by rw [hp_proc, hact]
                refine ⟨by simp [stepEvent, hact, hact1], fun q hq => ?_, fun x => ?_⟩
                · simp only [stepCfg, hact, hact1]; exact ihSt q hq
                · unfold rmrAfter runRMRState; simp [execTrace, stepEvent, hact1]
            | write r payload next =>
                have hact1 : A.action p (C₁.proc p) = .write r payload next := by
                  rw [hp_proc, hact]
                have hsev : A.stepEvent C₁ (.step p) = A.stepEvent C₂ (.step p) := by
                  simp [stepEvent, hact, hact1, hp_ws]
                refine ⟨hsev, fun q hq => ?_, fun x => ?_⟩
                · by_cases hqp : q = p
                  · subst hqp
                    simp [stepCfg, hact, Function.update, ihSt q hq]
                  · simp only [stepCfg, hact, hact1, Function.update_of_ne hqp]
                    exact ihSt q hq
                · have hinc2 := rmrAfter_singleton_eq_zero A.owner (E₀ ++ A.execTrace C₀ τ)
                    ⟨p, .write r (p, some (C₂.writeSeq p, payload)), (A.action p next).isHalted⟩
                    (by simpa [execTrace, stepEvent, hact] using hrmr_a p)
                  simp only [evIncursRMR] at hinc2
                  simp only [execTrace, stepEvent, hact1, rmrAfter, runRMRState, List.foldl_cons,
                    List.foldl_nil, stepRMRState, evIncursRMR]
                  rw [hinc2]
            | read r cont =>
                have hact1 : A.action p (C₁.proc p) = .read r cont := by rw [hp_proc, hact]
                have hnotH_p : A.isHalted C₀ p = false := by
                  by_contra hnot
                  have hH : A.isHalted C₀ p = true := Bool.eq_true_of_not_eq_false hnot
                  have hpst := (A.halted_preserved_exec C₀ p hH τ).1
                  simp only [isHalted, ← hpst] at hH
                  simp [C₂, hact, RegAction.isHalted] at hH
                have hpL : p ∉ A.lostSet C₀ := by
                  intro hmem
                  simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
                    at hmem
                  simp only [isHalted] at hnotH_p
                  cases h0 : A.action p (C₀.proc p) <;>
                    simp [outcome, h0, RegAction.decision?, RegAction.isHalted] at hmem hnotH_p
                have hmem1_rw : C₁.mem r =
                    lastWriteVal A.owner r (E₀ ++ A.execTrace C₀ τ₀ ++ A.execTrace C₀ τ) := by
                  have := lastWriteVal_execTrace A (σ ++ (τ₀ ++ τ)) r
                  rw [execCfg_append, execTrace_append] at this
                  dsimp only [C₀] at htr_tail
                  change lastWriteVal A.owner r
                      (E₀ ++ A.execTrace C₀ (τ₀ ++ τ)) = C₁.mem r at this
                  rw [execTrace_append, htr_tail, ← List.append_assoc] at this
                  exact this.symm
                have hmem2_rw : C₂.mem r =
                    lastWriteVal A.owner r (E₀ ++ A.execTrace C₀ τ) := by
                  have := lastWriteVal_execTrace A (σ ++ τ) r
                  rw [execCfg_append, execTrace_append] at this
                  exact this.symm
                have hno_w0 : ∀ ev ∈ A.execTrace C₀ τ₀, ∀ v, ev.op ≠ .write r v := by
                  by_contra hex
                  push Not at hex
                  obtain ⟨ev_w, hev_w, v, hw⟩ := hex
                  have hq0 : ev_w.proc ∈ Q₀ := by
                    obtain ⟨b, hb, hbp⟩ := mem_execTrace_proc_mem hev_w
                    rw [hbp]; exact hsub0 b hb
                  have hown : A.owner r = ev_w.proc :=
                    rmrAfter_write_zero_implies_owner A.owner E₀ (A.execTrace C₀ τ₀)
                      hev_w hw (hrmr0 ev_w.proc)
                  have hne_pq : p ≠ ev_w.proc := fun h =>
                    Finset.disjoint_left.1 hdisj hq0 (h ▸ haQ1)
                  have hnotH_q : A.isHalted C₀ ev_w.proc = false :=
                    not_isHalted_of_mem_execTrace A C₀ τ₀ hev_w
                  have hqL : ev_w.proc ∉ A.lostSet C₀ := by
                    intro hmem
                    simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
                      at hmem
                    simp only [isHalted] at hnotH_q
                    cases h0 : A.action ev_w.proc (C₀.proc ev_w.proc) <;>
                      simp [outcome, h0, RegAction.decision?, RegAction.isHalted]
                        at hmem hnotH_q
                  have hinc2 := rmrAfter_singleton_eq_zero A.owner (E₀ ++ A.execTrace C₀ τ)
                    ⟨p, .read r (C₂.mem r), (A.action p (cont (C₂.mem r))).isHalted⟩
                    (by simpa [execTrace, stepEvent, hact] using hrmr_a p)
                  simp only [evIncursRMR, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
                    Bool.not_eq_false'] at hinc2
                  have hown_ne : A.owner r ≠ p := by rw [hown]; exact Ne.symm hne_pq
                  have hcache_τ : hasValidCache p r (E₀ ++ A.execTrace C₀ τ) = true := by
                    rcases hinc2 with heq | hc
                    · exact absurd heq hown_ne
                    · exact hc
                  have hcache_0 : hasValidCache p r E₀ = true := by
                    by_contra hcf
                    have hc0 : hasValidCache p r E₀ = false := Bool.eq_false_iff.mpr hcf
                    by_cases hno_τ : ∃ ev ∈ A.execTrace C₀ τ, ∃ w, ev.op = .write r w
                    · obtain ⟨e', he', w, hw'⟩ := hno_τ
                      have hep : e'.proc ∈ Q₁ := by
                        obtain ⟨b, hb, hbp⟩ := mem_execTrace_proc_mem he'
                        rw [hbp]; exact hsub_τ b hb
                      have hown' := rmrAfter_write_zero_implies_owner A.owner E₀
                        (A.execTrace C₀ τ) he' hw' (hrmr_τ e'.proc)
                      rw [hown] at hown'
                      exact Finset.disjoint_left.1 hdisj hq0 (hown' ▸ hep)
                    · push Not at hno_τ
                      have hpos := rmrAfter_pos_of_new_cache_no_write A.owner p r hown_ne
                        E₀ (A.execTrace C₀ τ) hc0 hcache_τ hno_τ
                      rw [hrmr_τ p] at hpos; exact Nat.lt_irrefl 0 hpos
                  rcases hasValidCache_implies_access p r E₀ hcache_0 with
                    ⟨e1, he1, he1p, v1, hv1⟩ | ⟨e1, he1, he1p, v1, hv1⟩
                  · have hk2 : inK2 A.owner p ev_w.proc E₀ = true := by
                      simp only [inK2, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true]
                      refine ⟨⟨hne_pq, htook0 ev_w.proc hq0⟩, e1, he1, beq_iff_eq.mpr he1p, ?_⟩
                      simp [hv1, hown]
                    exact hqL (hsafe.1 p ev_w.proc (by change inK A.owner p ev_w.proc E₀ = true; simp [inK, hk2]))
                  · have hwo := hasWriteToOwnedBeforeHalt_of_not_halted A σ hnotH_q he1 hv1 he1p hown
                    change hasWriteToOwnedBeforeHalt A.owner ev_w.proc p E₀ = true at hwo
                    have hk3 : inK3 A.owner ev_w.proc p E₀ = true := by
                      simp only [inK3, Bool.and_eq_true, bne_iff_ne]
                      exact ⟨⟨Ne.symm hne_pq, htook0 ev_w.proc hq0⟩, hwo⟩
                    exact hpL (hsafe.1 ev_w.proc p (by change inK A.owner ev_w.proc p E₀ = true; simp [inK, hk3]))
                have hmem_eq : C₁.mem r = C₂.mem r := by
                  rw [hmem1_rw, hmem2_rw]
                  by_cases hw_τ : ∃ ev ∈ A.execTrace C₀ τ, ∃ w, ev.op = .write r w
                  · unfold lastWriteVal
                    rw [List.foldl_append, List.foldl_append, List.foldl_append]
                    exact foldl_stepLastWrite_eq_of_write r (A.execTrace C₀ τ) hw_τ _ _
                  · push Not at hw_τ
                    unfold lastWriteVal
                    rw [List.foldl_append, List.foldl_append, List.foldl_append]
                    rw [foldl_stepLastWrite_eq_of_no_write r _ (A.execTrace C₀ τ) hw_τ]
                    rw [foldl_stepLastWrite_eq_of_no_write r _ (A.execTrace C₀ τ) hw_τ]
                    rw [foldl_stepLastWrite_eq_of_no_write r _ (A.execTrace C₀ τ₀) hno_w0]
                have hsev : A.stepEvent C₁ (.step p) = A.stepEvent C₂ (.step p) := by
                  simp [stepEvent, hact, hact1, hmem_eq]
                refine ⟨hsev, fun q hq => ?_, fun x => ?_⟩
                · by_cases hqp : q = p
                  · subst hqp
                    simp [stepCfg, hact, hmem_eq, Function.update, ihSt q hq]
                  · simp only [stepCfg, hact, hact1, Function.update_of_ne hqp]
                    exact ihSt q hq
                · have hinc2 := rmrAfter_singleton_eq_zero A.owner (E₀ ++ A.execTrace C₀ τ)
                    ⟨p, .read r (C₂.mem r), (A.action p (cont (C₂.mem r))).isHalted⟩
                    (by simpa [execTrace, stepEvent, hact] using hrmr_a p)
                  simp only [evIncursRMR, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
                    Bool.not_eq_false'] at hinc2
                  have hinc1 : (A.owner r != p &&
                      !hasValidCache p r (E₀ ++ A.execTrace C₀ (τ₀ ++ τ))) = false := by
                    by_cases hown : A.owner r = p
                    · simp [hown]
                    · have hcache2 : hasValidCache p r (E₀ ++ A.execTrace C₀ τ) = true := by
                        rcases hinc2 with heq | hc
                        · exact absurd heq hown
                        · exact hc
                      have hcache1 : hasValidCache p r (E₀ ++ A.execTrace C₀ (τ₀ ++ τ)) = true := by
                        rw [execTrace_append, ← List.append_assoc, htr_tail]
                        by_cases hw_τ : ∃ ev ∈ A.execTrace C₀ τ, ∃ w, ev.op = .write r w
                        · rw [← hcache2]
                          unfold hasValidCache
                          rw [List.foldl_append, List.foldl_append, List.foldl_append]
                          exact foldl_stepCache_eq_of_write p r (A.execTrace C₀ τ) hw_τ _ _
                        · push Not at hw_τ
                          have hcache_0 : hasValidCache p r E₀ = true := by
                            by_contra hcf
                            have hc0 : hasValidCache p r E₀ = false := Bool.eq_false_iff.mpr hcf
                            have hpos := rmrAfter_pos_of_new_cache_no_write A.owner p r hown
                              E₀ (A.execTrace C₀ τ) hc0 hcache2 hw_τ
                            rw [hrmr_τ p] at hpos; exact Nat.lt_irrefl 0 hpos
                          have hmid : hasValidCache p r (E₀ ++ A.execTrace C₀ τ₀) = true := by
                            rw [hasValidCache_append, hcache_0]
                            exact foldl_stepCache_mono_no_write p r _ hno_w0
                          rw [hasValidCache_append, hmid]
                          exact foldl_stepCache_mono_no_write p r _ hw_τ
                      simp [hcache1]
                  unfold rmrAfter runRMRState
                  simp only [execTrace, stepEvent, hact1, hmem_eq, List.foldl_cons, List.foldl_nil,
                    stepRMRState, evIncursRMR]
                  rw [show (List.foldl (stepRMRState A.owner) (initRMRState n R)
                        (E₀ ++ A.execTrace C₀ (τ₀ ++ τ))).cache p r =
                      hasValidCache p r (E₀ ++ A.execTrace C₀ (τ₀ ++ τ)) from
                    runRMRState_cache_init A.owner _ p r]
                  rw [hinc1]
      obtain ⟨hsev, hst', hrmr_step⟩ := hsev_eq_and_step
      refine ⟨?_, ?_, ?_⟩
      · rw [← List.append_assoc, execTrace_append, projTrace_append, ihTr, htr_split]
        congr 1
        change projTrace Q₁ (A.execTrace C₁ [a]) = A.execTrace C₂ [a]
        simp only [execTrace, hsev]
        cases h2 : A.stepEvent C₂ a with
        | none => rfl
        | some ev =>
            have hproc : ev.proc ∈ Q₁ := by rw [stepEvent_proc h2]; exact haQ1
            simp [projTrace, hproc]
      · intro q hq
        rw [← List.append_assoc, execCfg_append]
        have hstep_rfl : A.execCfg C₂ [a] = A.stepCfg C₂ a := rfl
        have hstep1_rfl : A.execCfg C₁ [a] = A.stepCfg C₁ a := rfl
        change (A.stepCfg C₁ a).proc q = (A.execCfg C₀ (τ ++ [a])).proc q ∧
          (A.stepCfg C₁ a).aborted q = (A.execCfg C₀ (τ ++ [a])).aborted q ∧
          (A.stepCfg C₁ a).writeSeq q = (A.execCfg C₀ (τ ++ [a])).writeSeq q
        rw [execCfg_append]
        exact hst' q hq
      · intro x
        rw [← List.append_assoc, execTrace_append, rmrAfter_append]
        rw [ihRmr x, hrmr_step x]

/-- **`Claim 18` (Zero-RMR Solo Termination Wins):** Starting from safe `σ₀` where
`p ∉ lostSet C₀`, `p` took a shared step in `σ₀`, and `p` never aborted in `σ₀`, if `p` halts
in `k` solo steps without incurring any RMRs, then `p` wins in that solo run. -/
theorem claim18_zeroRMR_one_wins (A : AbortableLEAlg n R S V) (hc : A.AbortableLECorrect)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {p : Fin n}
    (hpL : p ∉ A.lostSet (A.execCfg A.initConfig σ₀))
    (hnoAb : SchedAct.abort p ∉ σ₀)
    (htook : tookSharedStep p (A.execTrace A.initConfig σ₀) = true)
    (k : Nat) (hhalted : A.isHalted (A.execCfg A.initConfig (σ₀ ++ List.replicate k (.step p))) p = true)
    (hrmr : rmrAfter A.owner (A.execTrace A.initConfig σ₀)
      (A.execTrace (A.execCfg A.initConfig σ₀) (List.replicate k (.step p))) p = 0) :
    A.outcome (A.execCfg A.initConfig (σ₀ ++ List.replicate k (.step p))) p = some .leader := by
  have hsafe_know : ∀ m,
      rmrAfter A.owner (A.execTrace A.initConfig σ₀)
        (A.execTrace (A.execCfg A.initConfig σ₀) (List.replicate m (.step p))) p = 0 →
      A.SafeSched (σ₀ ++ List.replicate m (.step p)) ∧
      ∀ q, inK A.owner p q (A.execTrace A.initConfig (σ₀ ++ List.replicate m (.step p))) = true →
        inK A.owner p q (A.execTrace A.initConfig σ₀) = true ∨
        q ∈ A.lostSet (A.execCfg A.initConfig σ₀) := by
    intro m
    induction m with
    | zero =>
        intro _
        simpa using And.intro hsafe (fun q hq => Or.inl hq)
    | succ m ih =>
        intro hm
        have hrep : List.replicate (m + 1) (SchedAct.step p) =
            List.replicate m (.step p) ++ [.step p] := List.replicate_succ'
        have hrmr_split :
            rmrAfter A.owner (A.execTrace A.initConfig σ₀)
              (A.execTrace (A.execCfg A.initConfig σ₀) (List.replicate m (.step p))) p +
            rmrAfter A.owner (A.execTrace A.initConfig (σ₀ ++ List.replicate m (.step p)))
              (A.execTrace (A.execCfg A.initConfig (σ₀ ++ List.replicate m (.step p))) [.step p]) p = 0 := by
          rw [hrep, execTrace_append, rmrAfter_append] at hm
          simpa [execCfg_append, execTrace_append] using hm
        have hm0 : rmrAfter A.owner (A.execTrace A.initConfig σ₀)
            (A.execTrace (A.execCfg A.initConfig σ₀) (List.replicate m (.step p))) p = 0 :=
          Nat.eq_zero_of_add_eq_zero_right hrmr_split
        have hstep0 : rmrAfter A.owner (A.execTrace A.initConfig (σ₀ ++ List.replicate m (.step p)))
            (A.execTrace (A.execCfg A.initConfig (σ₀ ++ List.replicate m (.step p))) [.step p]) p = 0 :=
          Nat.eq_zero_of_add_eq_zero_left hrmr_split
        obtain ⟨hsafe_m, hknow_m⟩ := ih hm0
        set τ := σ₀ ++ List.replicate m (.step p)
        set Cτ := A.execCfg A.initConfig τ
        set Eτ := A.execTrace A.initConfig τ
        have htook_τ : tookSharedStep p Eτ = true := by
          simp only [Eτ, τ, execTrace_append, tookSharedStep, List.any_append, Bool.or_eq_true]
          exact Or.inl htook
        have hsafe_s : A.SafeSched (σ₀ ++ List.replicate (m + 1) (.step p)) := by
          rw [hrep, ← List.append_assoc]
          exact claim14_zeroRMR_safe A hsafe_m htook_τ hstep0
        refine ⟨hsafe_s, fun q hqk => ?_⟩
        rw [hrep, ← List.append_assoc, execTrace_append] at hqk
        cases hsev : A.stepEvent Cτ (.step p) with
        | none =>
            have htr : A.execTrace Cτ [.step p] = [] := by simp [execTrace, hsev]
            rw [htr, List.append_nil] at hqk
            exact hknow_m q hqk
        | some ev =>
            have htr : A.execTrace Cτ [.step p] = [ev] := by simp [execTrace, hsev]
            rw [htr] at hqk
            by_cases hkm : inK A.owner p q Eτ = true
            · exact hknow_m q hkm
            · have hkmF : inK A.owner p q Eτ = false := Bool.eq_false_iff.mpr hkm
              have hev_p : ev.proc = p := stepEvent_proc hsev
              have hstep0' : rmrAfter A.owner Eτ [ev] ev.proc = 0 := by
                rw [hev_p]; simpa [htr] using hstep0
              have hinc := rmrAfter_singleton_eq_zero A.owner Eτ ev hstep0'
              have hnotH_p : A.isHalted Cτ p = false := by
                cases hact : A.action p (Cτ.proc p) <;>
                  simp [stepEvent, hact] at hsev
                · simp [isHalted, hact, RegAction.isHalted]
                · simp [isHalted, hact, RegAction.isHalted]
              have hp_not_Lτ : p ∉ A.lostSet Cτ := by
                intro hmem
                simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
                  at hmem
                simp only [isHalted] at hnotH_p
                cases h0 : A.action p (Cτ.proc p) <;>
                  simp [outcome, h0, RegAction.decision?, RegAction.isHalted]
                    at hmem hnotH_p
              have hdiff := claim8_K_change_shared_step A Cτ Eτ (.step p) p q
                (by rw [htr, hqk, hkmF]; decide)
              have hne_pq : p ≠ q := by
                simp only [inK, Bool.or_eq_true, inK1, inK2, inK3, Bool.and_eq_true, bne_iff_ne]
                  at hqk
                rcases hqk with (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩ <;> exact h
              have hop_sh : ev.op.isSharedMem = true := by
                obtain ⟨e0, he0, he0sh⟩ := hdiff.2; rw [hsev] at he0; cases he0; exact he0sh
              have hkm1 : inK1 p q Eτ = false := by
                by_contra h1; simp [inK, Bool.eq_true_of_not_eq_false h1] at hkmF
              have hkm2 : inK2 A.owner p q Eτ = false := by
                by_contra h2; simp [inK, Bool.eq_true_of_not_eq_false h2] at hkmF
              have hkm3 : inK3 A.owner p q Eτ = false := by
                by_contra h3; simp [inK, Bool.eq_true_of_not_eq_false h3] at hkmF
              simp only [inK, Bool.or_eq_true] at hqk
              rcases hqk with (hk1 | hk2) | hk3
              · simp only [inK1, Bool.and_eq_true, bne_iff_ne, List.any_append, List.any_cons,
                  List.any_nil, Bool.or_eq_true, Bool.or_false] at hk1
                rcases hk1.2 with h1old | ⟨_, hread⟩
                · have hk1_τ : inK1 p q Eτ = true := by
                    simp only [inK1, Bool.and_eq_true, bne_iff_ne]
                    exact ⟨hne_pq, h1old⟩
                  simp [hk1_τ] at hkm1
                · cases hop : ev.op with
                  | abort => simp [hop, ExecOp.isSharedMem] at hop_sh
                  | write _ _ => rw [hop] at hread; cases hread
                  | read r v =>
                      rw [hop] at hread
                      simp only [Bool.and_eq_true, beq_iff_eq] at hread
                      have hv1 : v.1 = q := hread.1
                      have hv2 : ∃ tag, v.2 = some tag := Option.isSome_iff_exists.1 hread.2
                      obtain ⟨tag, htag⟩ := hv2
                      have hv_eq : v = (q, some tag) := Prod.ext hv1 htag
                      have hmem_r : Cτ.mem r = (q, some tag) := by
                        simp only [stepEvent] at hsev
                        cases hact : A.action p (Cτ.proc p) <;> simp [hact] at hsev
                        · cases hsev
                          injection hop with hreq hveq
                          subst hreq
                          exact hveq.trans hv_eq
                        · cases hsev; cases hop
                      by_cases hown : A.owner r = p
                      · have hlw : lastWriteVal A.owner r Eτ = (q, some tag) := by
                          simpa [Cτ, Eτ, lastWriteVal_execTrace] using hmem_r
                        obtain ⟨E₁, E₂, b, hA, hE, _⟩ := lastWriteVal_some_spec A.owner r Eτ hlw
                        have hbin : ⟨b, .write r (q, some tag), hA⟩ ∈ Eτ := by rw [hE]; simp
                        have hbq : b = q := execTrace_write_proc_eq A A.initConfig τ _ hbin r _ rfl
                        have hwo := hasWriteToOwnedBeforeHalt_of_not_halted A τ hnotH_p hbin rfl hbq hown
                        change hasWriteToOwnedBeforeHalt A.owner p q Eτ = true at hwo
                        have hk3_τ : inK3 A.owner p q Eτ = true := by
                          simp only [inK3, Bool.and_eq_true, bne_iff_ne]
                          exact ⟨⟨hne_pq, htook_τ⟩, hwo⟩
                        rw [hk3_τ] at hkm3; cases hkm3
                      · simp only [evIncursRMR, hop, hev_p, Bool.and_eq_false_iff,
                          bne_eq_false_iff_eq, Bool.not_eq_false'] at hinc
                        have hcache_τ : hasValidCache p r Eτ = true := by
                          rcases hinc with heq | hc
                          · exact absurd heq hown
                          · exact hc
                        have hex_r := execTrace_hasValidCache_read_lastWrite A τ (Ne.symm hne_pq)
                          hcache_τ hmem_r
                        obtain ⟨e0, he0, he0p, he0op⟩ := hex_r
                        have hk1_τ : inK1 p q Eτ = true := by
                          simp only [inK1, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
                          exact ⟨hne_pq, e0, he0, beq_iff_eq.mpr he0p, by simp [he0op]⟩
                        simp [hk1_τ] at hkm1
              · simp only [inK2, Bool.and_eq_true, bne_iff_ne, List.any_append, List.any_cons,
                  List.any_nil, Bool.or_eq_true, Bool.or_false] at hk2
                have htook_q : tookSharedStep q Eτ = true := by
                  have := hk2.1.2
                  simp only [tookSharedStep, List.any_append, List.any_cons, List.any_nil,
                    Bool.or_eq_true, Bool.or_false] at this
                  rcases this with h | hqev
                  · exact h
                  · rw [Bool.and_eq_true, beq_iff_eq, hev_p] at hqev
                    exact absurd hqev.1 hne_pq
                rcases hk2.2 with h2old | ⟨_, hread⟩
                · have hk2_τ : inK2 A.owner p q Eτ = true := by
                    simp only [inK2, Bool.and_eq_true, bne_iff_ne]
                    exact ⟨⟨hne_pq, htook_q⟩, h2old⟩
                  simp [hk2_τ] at hkm2
                · cases hop : ev.op with
                  | abort => simp [hop, ExecOp.isSharedMem] at hop_sh
                  | write _ _ => rw [hop] at hread; cases hread
                  | read r v =>
                      rw [hop] at hread
                      have hown : A.owner r = q := beq_iff_eq.1 hread
                      have hown_ne : A.owner r ≠ p := by rw [hown]; exact Ne.symm hne_pq
                      simp only [evIncursRMR, hop, hev_p, Bool.and_eq_false_iff,
                        bne_eq_false_iff_eq, Bool.not_eq_false'] at hinc
                      have hcache_τ : hasValidCache p r Eτ = true := by
                        rcases hinc with heq | hc
                        · exact absurd heq hown_ne
                        · exact hc
                      rcases hasValidCache_implies_access p r Eτ hcache_τ with
                        ⟨e0, he0, he0p, v0, he0op⟩ | ⟨e0, he0, he0p, v0, he0op⟩
                      · have hk2_τ : inK2 A.owner p q Eτ = true := by
                          simp only [inK2, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
                          exact ⟨⟨hne_pq, htook_q⟩, e0, he0, beq_iff_eq.mpr he0p,
                            by simp [he0op, hown]⟩
                        simp [hk2_τ] at hkm2
                      · have hq_lost_τ : q ∈ A.lostSet Cτ := by
                          by_contra hqnL
                          have hhid := hsafe_m.2 q
                          have hh_q : isHidden A.owner (A.lostSet Cτ) q Eτ = true := by
                            rcases Decidable.em (isHidden A.owner (A.lostSet Cτ) q Eτ = true) with h | hf
                            · exact h
                            · exfalso
                              rcases hhid (Bool.eq_false_iff.mpr hf) with hL | hnt
                              · exact hqnL hL
                              · rw [htook_q] at hnt; cases hnt
                          simp only [isHidden, List.all_eq_true] at hh_q
                          have hhr := hh_q r (List.mem_finRange r)
                          simp only [isHiddenAt, beq_iff_eq.mpr hown, ↓reduceIte,
                            List.all_eq_true] at hhr
                          have he0h := hhr e0 he0
                          simp [he0op, he0p] at he0h
                          exact he0h.elim hne_pq hp_not_Lτ
                        right
                        have hoth := execCfg_other_procs A (A.execCfg A.initConfig σ₀)
                          {q} (List.replicate m (.step p))
                          (fun b hb hmem => by
                            simp only [List.mem_replicate] at hb
                            rw [hb.2] at hmem; simp only [schedProc, Finset.mem_singleton] at hmem
                            exact hne_pq hmem)
                          q (Finset.mem_singleton_self q)
                        simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and,
                          beq_iff_eq, Cτ, τ, execCfg_append, outcome] at hq_lost_τ ⊢
                        rw [← hoth.1]; exact hq_lost_τ
              · simp only [inK3, Bool.and_eq_true, bne_iff_ne] at hk3
                have hwo_append := hk3.2
                have hwo_τ : hasWriteToOwnedBeforeHalt A.owner p q Eτ = true := by
                  by_contra hwF
                  have hwF' : hasWriteToOwnedBeforeHalt A.owner p q Eτ = false :=
                    Bool.eq_false_iff.mpr hwF
                  obtain ⟨r, val, _, hevq, _⟩ :=
                    hasWriteToOwnedBeforeHalt_append_singleton A.owner p q Eτ ev hwF' hwo_append
                  rw [hev_p] at hevq; exact hne_pq hevq
                have hk3_τ : inK3 A.owner p q Eτ = true := by
                  simp [inK3, hne_pq, htook_τ, hwo_τ]
                simp [hk3_τ] at hkm3
  have hnoAb_k : SchedAct.abort p ∉ σ₀ ++ List.replicate k (.step p) := by
    intro hmem
    rcases List.mem_append.1 hmem with h0 | hrep
    · exact hnoAb h0
    · cases (List.mem_replicate.1 hrep).2
  exact claim16_wins_starting_in_safe A hc.safety hsafe hpL hnoAb_k
    (fun q hq => ((hsafe_know k hrmr).2 q hq).symm) hhalted

/-- **`Claim 19` (At Most One Process Halts Without Changing `K`):** Starting from a safe
configuration `C₀ = execCfg init σ₀` in which every aborted process is already in `lostSet C₀`,
if `σ` has no abort signals and `K` does not grow (`inK` stays unchanged), at most one process
that was unhalted in `C₀` halts in `execCfg C₀ σ`. -/
theorem claim19_one_terminates (A : AbortableLEAlg n R S V) (hc : A.AbortableLECorrect)
    {σ₀ σ : Schedule n} (hsafe : A.SafeSched σ₀)
    (hAbLost : ∀ q, SchedAct.abort q ∈ σ₀ → q ∈ A.lostSet (A.execCfg A.initConfig σ₀))
    (hnoAb : ∀ q, SchedAct.abort q ∉ σ)
    (hK : ∀ p q, inK A.owner p q (A.execTrace A.initConfig (σ₀ ++ σ)) = true →
      inK A.owner p q (A.execTrace A.initConfig σ₀) = true)
    {p q : Fin n}
    (hp0 : A.isHalted (A.execCfg A.initConfig σ₀) p = false)
    (hq0 : A.isHalted (A.execCfg A.initConfig σ₀) q = false)
    (hp1 : A.isHalted (A.execCfg A.initConfig (σ₀ ++ σ)) p = true)
    (hq1 : A.isHalted (A.execCfg A.initConfig (σ₀ ++ σ)) q = true) :
    p = q := by
  have hpL : p ∉ A.lostSet (A.execCfg A.initConfig σ₀) := by
    intro hm
    simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hm
    simp only [isHalted] at hp0
    cases hact : A.action p ((A.execCfg A.initConfig σ₀).proc p) <;>
      simp [outcome, hact, RegAction.decision?, RegAction.isHalted] at hm hp0
  have hqL : q ∉ A.lostSet (A.execCfg A.initConfig σ₀) := by
    intro hm
    simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hm
    simp only [isHalted] at hq0
    cases hact : A.action q ((A.execCfg A.initConfig σ₀).proc q) <;>
      simp [outcome, hact, RegAction.decision?, RegAction.isHalted] at hm hq0
  have hp_noAb : SchedAct.abort p ∉ σ₀ ++ σ := by
    intro hm
    rcases List.mem_append.1 hm with h0 | h1
    · exact hpL (hAbLost p h0)
    · exact hnoAb p h1
  have hq_noAb : SchedAct.abort q ∉ σ₀ ++ σ := by
    intro hm
    rcases List.mem_append.1 hm with h0 | h1
    · exact hqL (hAbLost q h0)
    · exact hnoAb q h1
  have hwp := claim16_wins_starting_in_safe A hc.safety hsafe hpL hp_noAb
    (fun r hr => Or.inr (hK p r hr)) hp1
  have hwq := claim16_wins_starting_in_safe A hc.safety hsafe hqL hq_noAb
    (fun r hr => Or.inr (hK q r hr)) hq1
  exact hc.safety.won_unique (σ₀ ++ σ) p q hwp hwq

private theorem hiddenRel_projTrace {n R : Nat} {V : Type} {P L : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ P) (hLP : L ⊆ P) (r : Fin R) (E : List (ExecEvent n R V))
    (stG stP : HiddenRemoteState) (hrel : HiddenRel stG stP) :
    HiddenRel (E.foldl (stepHiddenRemote L p r) stG)
      ((projTrace P E).foldl (stepHiddenRemote L p r) stP) := by
  induction E generalizing stG stP with
  | nil => exact hrel
  | cons ev E ih =>
      simp only [projTrace, List.filter_cons, List.foldl_cons]
      by_cases hevP : ev.proc ∈ P
      · simp only [decide_eq_true_eq, hevP, ↓reduceIte, List.foldl_cons]
        apply ih
        cases hop : ev.op with
        | abort => simp [stepHiddenRemote, hop]; exact hrel
        | read r' _ =>
            simp only [stepHiddenRemote, hop]
            by_cases h1 : ev.proc = p <;> by_cases h2 : r' = r <;> simp [h1, h2]
            · constructor
              · intro h; cases h
              · intro _; exact Or.inl rfl
            · exact hrel
            · exact hrel
            · exact hrel
        | write r' _ =>
            simp only [stepHiddenRemote, hop]
            by_cases h2 : r' = r
            · simp only [beq_iff_eq.mpr h2]
              by_cases h1 : ev.proc = p
              · simp only [beq_iff_eq.mpr h1]
                constructor
                · intro h; cases h
                · intro _; exact Or.inl rfl
              · simp only [beq_false_of_ne h1]
                by_cases hL : ev.proc ∈ L
                · simp only [hL, ↓reduceIte]
                  constructor
                  · intro h; cases h
                  · intro h; cases h
                · simp only [hL, ↓reduceIte]
                  cases stG <;> cases stP <;> simp_all [HiddenRel]
            · simp only [beq_false_of_ne h2]; exact hrel
      · simp only [decide_eq_true_eq, hevP, ↓reduceIte]
        apply ih
        have hne_p : ev.proc ≠ p := fun h => hevP (h ▸ hp)
        have hnot_L : ev.proc ∉ L := fun h => hevP (hLP h)
        cases hop : ev.op with
        | abort => simp [stepHiddenRemote, hop]; exact hrel
        | read r' _ =>
            simp [stepHiddenRemote, hop, beq_false_of_ne hne_p]
            exact hrel
        | write r' _ =>
            simp only [stepHiddenRemote, hop]
            by_cases h2 : r' = r
            · simp only [beq_iff_eq.mpr h2, beq_false_of_ne hne_p, hnot_L, ↓reduceIte]
              cases stG <;> cases stP <;> simp_all [HiddenRel]
            · simp [beq_false_of_ne h2]; exact hrel

private theorem read_tagged_implies_write_mem_sched (A : AbortableLEAlg n R S V) :
    ∀ (σ : Schedule n) {ev : ExecEvent n R V} {r : Fin R} {q : Fin n} {tag : Nat × V},
      ev ∈ A.execTrace A.initConfig σ → ev.op = .read r (q, some tag) →
      ∃ evw ∈ A.execTrace A.initConfig σ, evw.proc = q := by
  intro σ
  induction σ using List.reverseRecOn with
  | nil => intro ev r q tag h; cases h
  | append_singleton τ a ih =>
      intro ev r q tag hev hop
      rw [execTrace_append] at hev ⊢
      rcases List.mem_append.1 hev with hleft | hright
      · obtain ⟨evw, hevw, hq⟩ := ih hleft hop
        exact ⟨evw, List.mem_append_left _ hevw, hq⟩
      · set Cτ := A.execCfg A.initConfig τ
        cases hsev : A.stepEvent Cτ a with
        | none => simp [execTrace, hsev] at hright
        | some e0 =>
            simp only [execTrace, hsev, List.mem_singleton] at hright
            subst hright
            have hmem : Cτ.mem r = (q, some tag) := by
              cases a with
              | abort u =>
                  simp only [stepEvent] at hsev
                  by_cases hc : (!Cτ.aborted u && !(A.action u (Cτ.proc u)).isHalted) = true <;>
                    simp [hc] at hsev
                  rw [← hsev] at hop; cases hop
              | step u =>
                  simp only [stepEvent] at hsev
                  cases hact : A.action u (Cτ.proc u) <;> simp [hact] at hsev
                  · cases hsev
                    injection hop with hreq hveq
                    subst hreq; exact hveq
                  · cases hsev; cases hop
            have hlw : lastWriteVal A.owner r (A.execTrace A.initConfig τ) = (q, some tag) := by
              simpa [Cτ, lastWriteVal_execTrace] using hmem
            obtain ⟨E₁, E₂, b, hA, hE, _⟩ := lastWriteVal_some_spec A.owner r _ hlw
            have hbin : ⟨b, .write r (q, some tag), hA⟩ ∈ A.execTrace A.initConfig τ := by
              rw [hE]; simp
            have hbq : b = q := execTrace_write_proc_eq A A.initConfig τ _ hbin r _ rfl
            exact ⟨⟨b, .write r (q, some tag), hA⟩, List.mem_append_left _ hbin, hbq⟩

/-- **`Claim 21` (Safe Configuration Preserved by Projection):** Projecting a safe schedule `σ`
onto any set `P` containing `lostSet (execCfg init σ)` yields a safe schedule `projSched P σ`. -/
theorem claim21_proj_safe (A : AbortableLEAlg n R S V) {P : Finset (Fin n)} {σ : Schedule n}
    (hsafe : A.SafeSched σ) (hlost : A.lostSet (A.execCfg A.initConfig σ) ⊆ P) :
    A.SafeSched (projSched P σ) := by
  obtain ⟨hTr, hPr, hLost⟩ := cor11_proj_safe A hsafe hlost
  set σP := projSched P σ
  set E := A.execTrace A.initConfig σ
  set EP := A.execTrace A.initConfig σP
  set L := A.lostSet (A.execCfg A.initConfig σ)
  set LP := A.lostSet (A.execCfg A.initConfig σP)
  have hmemP : ∀ ev ∈ EP, ev.proc ∈ P := by
    intro ev hev
    obtain ⟨a, ha, hproc⟩ := mem_execTrace_proc_mem hev
    simp only [σP, projSched, List.mem_filter, decide_eq_true_eq] at ha
    rw [hproc]; exact ha.2
  constructor
  · intro p q hK
    have hpqP : p ∈ P ∧ q ∈ P := by
      simp only [inK, Bool.or_eq_true] at hK
      rcases hK with (hk1 | hk2) | hk3
      · simp only [inK1, Bool.and_eq_true, List.any_eq_true] at hk1
        obtain ⟨ev, hev, hevp, hread⟩ := hk1.2
        have hpP : p ∈ P := by rw [← beq_iff_eq.1 hevp]; exact hmemP ev hev
        cases hop : ev.op with
        | abort => rw [hop] at hread; cases hread
        | write _ _ => rw [hop] at hread; cases hread
        | read r v =>
            rw [hop] at hread
            simp only [Bool.and_eq_true, beq_iff_eq] at hread
            have hv1 : v.1 = q := hread.1
            have hv2 : ∃ tag, v.2 = some tag :=
              Option.isSome_iff_exists.1 hread.2
            obtain ⟨tag, htag⟩ := hv2
            have hv_eq : v = (q, some tag) := Prod.ext hv1 htag
            obtain ⟨evw, hevw, rfl⟩ :=
              read_tagged_implies_write_mem_sched A σP hev (by rw [hop, hv_eq])
            exact ⟨hpP, hmemP evw hevw⟩
      · simp only [inK2, Bool.and_eq_true, List.any_eq_true] at hk2
        have hqP : q ∈ P := by
          simp only [tookSharedStep, List.any_eq_true] at hk2
          obtain ⟨ev, hev, hbool⟩ := hk2.1.2
          simp only [Bool.and_eq_true, beq_iff_eq] at hbool
          rw [← hbool.1]; exact hmemP ev hev
        obtain ⟨ev, hev, hevp, _⟩ := hk2.2
        exact ⟨by rw [← beq_iff_eq.1 hevp]; exact hmemP ev hev, hqP⟩
      · simp only [inK3, Bool.and_eq_true] at hk3
        have hpP : p ∈ P := by
          simp only [tookSharedStep, List.any_eq_true] at hk3
          obtain ⟨ev, hev, hbool⟩ := hk3.1.2
          simp only [Bool.and_eq_true, beq_iff_eq] at hbool
          rw [← hbool.1]; exact hmemP ev hev
        have hqP : q ∈ P := by
          have hw := hk3.2
          have hex : ∃ ev ∈ EP, ev.proc = q := by
            suffices hs : ∀ E' : List (ExecEvent n R V),
                hasWriteToOwnedBeforeHalt A.owner p q E' = true → ∃ ev ∈ E', ev.proc = q from
              hs EP hw
            intro E'
            induction E' with
            | nil => intro h; simp [hasWriteToOwnedBeforeHalt] at h
            | cons e E' ih =>
                intro h
                simp only [hasWriteToOwnedBeforeHalt] at h
                by_cases hhalt : (e.proc == p && e.haltedAfter) = true
                · simp [hhalt] at h
                · simp only [hhalt, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
                  rcases h with hm | ht
                  · cases hop : e.op with
                    | read _ _ => simp [hop] at hm
                    | abort => simp [hop] at hm
                    | write r0 v0 =>
                        simp only [hop, Bool.and_eq_true, beq_iff_eq] at hm
                        exact ⟨e, by simp, hm.1⟩
                  · obtain ⟨e0, he0, h0⟩ := ih ht
                    exact ⟨e0, by simp [he0], h0⟩
          obtain ⟨ev, hev, rfl⟩ := hex
          exact hmemP ev hev
        exact ⟨hpP, hqP⟩
    change inK A.owner p q EP = true at hK
    rw [← hTr] at hK
    have hproj_idem : projTrace P (projTrace P E) = projTrace P E := by
      rw [projTrace_inter]; simp
    rw [claim10b_proj_same_K A.owner hproj_idem hpqP.1 hpqP.2] at hK
    change q ∈ LP
    rw [hLost]
    exact hsafe.1 p q hK
  · intro p hnotH
    by_cases hpL : p ∈ LP
    · exact Or.inl hpL
    · right
      by_contra htookP
      have htookP' : tookSharedStep p EP = true := Bool.eq_true_of_not_eq_false htookP
      have hpP : p ∈ P := by
        simp only [tookSharedStep, List.any_eq_true] at htookP'
        obtain ⟨ev, hev, hbool⟩ := htookP'
        simp only [Bool.and_eq_true, beq_iff_eq] at hbool
        rw [← hbool.1]; exact hmemP ev hev
      have htookE : tookSharedStep p E = true := by
        rwa [← tookSharedStep_projTrace hpP E, hTr]
      have hpL_E : p ∉ L := by rwa [← hLost]
      have hhid_E : isHidden A.owner L p E = true := by
        rcases Decidable.em (isHidden A.owner L p E = true) with h | hf
        · exact h
        · exfalso
          rcases hsafe.2 p (Bool.eq_false_iff.mpr hf) with h1 | h2
          · exact hpL_E h1
          · rw [htookE] at h2; cases h2
      have hhid_EP : isHidden A.owner LP p EP = true := by
        rw [hLost]
        simp only [isHidden, List.all_eq_true] at hhid_E ⊢
        intro r hr
        have hhr := hhid_E r hr
        by_cases hown : A.owner r = p
        · simp only [isHiddenAt, beq_iff_eq.mpr hown, ↓reduceIte, List.all_eq_true] at hhr ⊢
          intro ev hev
          have hev_E : ev ∈ E := by
            rw [← hTr, projTrace, List.mem_filter] at hev; exact hev.1
          exact hhr ev hev_E
        · simp only [isHiddenAt, beq_false_of_ne hown, Bool.false_eq_true, ↓reduceIte,
            hiddenRemoteAux, bne_iff_ne, ne_eq] at hhr ⊢
          rw [← hTr]
          have hrel := hiddenRel_projTrace hpP hlost r E .clean .clean
            ⟨(by intro h; cases h), (by intro h; cases h)⟩
          intro hbad
          exact hhr (hrel.1 hbad)
      rw [hhid_EP] at hnotH; cases hnotH

/-! ## Section 2: Bivalency, FLP Argument, `Lemma 7`, and `Lemma 9` -/

/-- Restricted indistinguishability on processes `Q` and registers `Rset`. -/
def IndistOn (_A : AbortableLEAlg n R S V) (Q : Finset (Fin n)) (Rset : Finset (Fin R))
    (C₁ C₂ : Config n R S V) : Prop :=
  (∀ q ∈ Q, C₁.proc q = C₂.proc q ∧ C₁.aborted q = C₂.aborted q ∧
    C₁.writeSeq q = C₂.writeSeq q) ∧
  (∀ r ∈ Rset, C₁.mem r = C₂.mem r)

/-- Single schedule step by a member of `Q` preserves `IndistOn A Q Finset.univ`. -/
theorem indistOn_step (A : AbortableLEAlg n R S V) {Q : Finset (Fin n)} {C₁ C₂ : Config n R S V}
    (hind : IndistOn A Q Finset.univ C₁ C₂) {a : SchedAct n} (ha : schedProc a ∈ Q) :
    IndistOn A Q Finset.univ (A.stepCfg C₁ a) (A.stepCfg C₂ a) := by
  constructor
  · intro q hq
    cases a with
    | abort p =>
        simp only [schedProc] at ha
        by_cases hqp : q = p
        · subst hqp
          obtain ⟨hp1, hp2, hp3⟩ := hind.1 q hq
          simp only [stepCfg, hp1, hp2]
          split <;> simp [hp1, hp2, hp3, Function.update]
        · have s1 := A.stepCfg_other_proc C₁ (Ne.symm hqp) (.abort p) rfl
          have s2 := A.stepCfg_other_proc C₂ (Ne.symm hqp) (.abort p) rfl
          obtain ⟨hq1, hq2, hq3⟩ := hind.1 q hq
          exact ⟨s1.1.trans (hq1.trans s2.1.symm),
            s1.2.1.trans (hq2.trans s2.2.1.symm),
            s1.2.2.trans (hq3.trans s2.2.2.symm)⟩
    | step p =>
        simp only [schedProc] at ha
        obtain ⟨hp1, hp2, hp3⟩ := hind.1 p ha
        cases hact : A.action p (C₁.proc p) with
        | halted res =>
            have hact2 : A.action p (C₂.proc p) = .halted res := by rw [← hp1, hact]
            simp only [stepCfg, hact, hact2]; exact hind.1 q hq
        | read r cont =>
            have hact2 : A.action p (C₂.proc p) = .read r cont := by rw [← hp1, hact]
            have hmem : C₁.mem r = C₂.mem r := hind.2 r (Finset.mem_univ r)
            by_cases hqp : q = p
            · subst hqp; simp [stepCfg, hact, hact2, hmem, Function.update, hp2, hp3]
            · simp only [stepCfg, hact, hact2, Function.update_of_ne hqp]
              exact hind.1 q hq
        | write r payload next =>
            have hact2 : A.action p (C₂.proc p) = .write r payload next := by rw [← hp1, hact]
            by_cases hqp : q = p
            · subst hqp; simp [stepCfg, hact, hact2, Function.update, hp2, hp3]
            · simp only [stepCfg, hact, hact2, Function.update_of_ne hqp]
              exact hind.1 q hq
  · intro r hr
    cases a with
    | abort p =>
        simp only [stepCfg]
        split <;> split <;> exact hind.2 r hr
    | step p =>
        simp only [schedProc] at ha
        obtain ⟨hp1, _, hp3⟩ := hind.1 p ha
        cases hact : A.action p (C₁.proc p) with
        | halted res =>
            have hact2 : A.action p (C₂.proc p) = .halted res := by rw [← hp1, hact]
            simp [stepCfg, hact, hact2, hind.2 r hr]
        | read r0 cont =>
            have hact2 : A.action p (C₂.proc p) = .read r0 cont := by rw [← hp1, hact]
            simp [stepCfg, hact, hact2, hind.2 r hr]
        | write r0 payload next =>
            have hact2 : A.action p (C₂.proc p) = .write r0 payload next := by rw [← hp1, hact]
            simp only [stepCfg, hact, hact2]
            by_cases hr0 : r = r0
            · subst hr0; simp [Function.update, hp3]
            · simp [Function.update_of_ne hr0, hind.2 r hr]

/-- Multi-step schedules supported in `Q` preserve `IndistOn A Q Finset.univ`. -/
theorem indistOn_exec (A : AbortableLEAlg n R S V) {Q : Finset (Fin n)} {C₁ C₂ : Config n R S V}
    (hind : IndistOn A Q Finset.univ C₁ C₂) {σ : Schedule n} (hsub : ∀ a ∈ σ, schedProc a ∈ Q) :
    IndistOn A Q Finset.univ (A.execCfg C₁ σ) (A.execCfg C₂ σ) := by
  induction σ generalizing C₁ C₂ with
  | nil => exact hind
  | cons a σ ih =>
      exact ih (indistOn_step A hind (hsub a (by simp))) (fun b hb => hsub b (by simp [hb]))

/-- Whether `σ` consists exclusively of non-abort `.step` actions of processes `a` and `b`. -/
def OnlyStep (a b : Fin n) (σ : Schedule n) : Prop :=
  ∀ act ∈ σ, act = .step a ∨ act = .step b

private theorem onlyStep_schedProc {a b : Fin n} {σ : Schedule n} (h : OnlyStep a b σ) :
    ∀ act ∈ σ, schedProc act ∈ ({a, b} : Finset (Fin n)) := by
  intro act hact
  rcases h act hact with rfl | rfl <;> simp [schedProc]

/-- Set of outcome pairs `(x, y)` reachable from `C` via abort-free `{a, b}`-only schedules in
which both `a` and `b` terminate. -/
def outcomeVectors (A : AbortableLEAlg n R S V) (C : Config n R S V) (a b : Fin n)
    (v : ElectionDecision × ElectionDecision) : Prop :=
  ∃ σ : Schedule n, OnlyStep a b σ ∧
    A.outcome (A.execCfg C σ) a = some v.1 ∧
    A.outcome (A.execCfg C σ) b = some v.2

/-- Configuration `C` is `{a, b}`-bivalent if abort-free `{a, b}`-extensions achieve exactly
`{(.leader, .notLeader), (.notLeader, .leader)}`. -/
def Bivalent (A : AbortableLEAlg n R S V) (C : Config n R S V) (a b : Fin n) : Prop :=
  outcomeVectors A C a b (.leader, .notLeader) ∧
  outcomeVectors A C a b (.notLeader, .leader) ∧
  ¬ outcomeVectors A C a b (.leader, .leader) ∧
  ¬ outcomeVectors A C a b (.notLeader, .notLeader)

/-- Local `{a, b}`-fair termination from configuration `C`. -/
def FairTermFrom (A : AbortableLEAlg n R S V) (C : Config n R S V) (a b : Fin n) : Prop :=
  ∀ (τ₀ : Schedule n), (∀ act ∈ τ₀, schedProc act ∈ ({a, b} : Finset (Fin n))) →
    ∀ (f : Nat → SchedAct n), SchedFair {a, b} f →
      (∃ t, A.isHalted (A.execCfg C (τ₀ ++ schedPrefix f t)) a = true) ∧
      (∃ t, A.isHalted (A.execCfg C (τ₀ ++ schedPrefix f t)) b = true)

/-- `FairTermFrom` is closed under appending `{a, b}`-only schedules `τ`. -/
theorem fairTermFrom_exec (A : AbortableLEAlg n R S V) {C : Config n R S V} {a b : Fin n}
    (hf : FairTermFrom A C a b) {τ : Schedule n}
    (hτ : ∀ act ∈ τ, schedProc act ∈ ({a, b} : Finset (Fin n))) :
    FairTermFrom A (A.execCfg C τ) a b := by
  intro τ₀ hτ₀ f hff
  have hcomb : ∀ act ∈ τ ++ τ₀, schedProc act ∈ ({a, b} : Finset (Fin n)) := by
    intro act ha
    rcases List.mem_append.1 ha with h1 | h2
    · exact hτ act h1
    · exact hτ₀ act h2
  simpa [execCfg_append, List.append_assoc] using hf (τ ++ τ₀) hcomb f hff

private theorem fairTermFrom_symm (A : AbortableLEAlg n R S V) {C : Config n R S V}
    {a b : Fin n} (hf : FairTermFrom A C a b) : FairTermFrom A C b a := by
  have heq : ({b, a} : Finset (Fin n)) = {a, b} := by ext x; simp [or_comm]
  intro τ₀ hτ₀ f hff
  rw [heq] at hτ₀ hff
  exact (hf τ₀ hτ₀ f hff).symm

/-- Interleave finite halted processes `L` with an `{a, b}`-fair stream `f` so `DeadlockFree`
for `{a, b} ∪ L` implies `FairTermFrom A C a b`. -/
def padFair {n : Nat} (f : Nat → SchedAct n) (L : List (Fin n)) (k : Nat) : SchedAct n :=
  if hk : k % (L.length + 1) = 0 then f (k / (L.length + 1))
  else
    have hlt : k % (L.length + 1) - 1 < L.length := by
      have hmod : k % (L.length + 1) < L.length + 1 := Nat.mod_lt k (by omega)
      omega
    .step (L.get ⟨k % (L.length + 1) - 1, hlt⟩)

private theorem schedPrefix_padFair_halted (A : AbortableLEAlg n R S V) (C₀ : Config n R S V)
    (f : Nat → SchedAct n) (L : List (Fin n)) (hL : ∀ q ∈ L, A.isHalted C₀ q = true)
    (t : Nat) :
    A.execCfg C₀ (schedPrefix (padFair f L) (t * (L.length + 1))) =
      A.execCfg C₀ (schedPrefix f t) := by
  set m := L.length + 1
  have hm_pos : 0 < m := Nat.succ_pos L.length
  suffices h : ∀ s : Nat,
      A.execCfg C₀ (schedPrefix (padFair f L) (s * m)) = A.execCfg C₀ (schedPrefix f s) from
    h t
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
      have hmul : (s + 1) * m = s * m + m := Nat.succ_mul s m
      rw [hmul]
      have hsplit : schedPrefix (padFair f L) (s * m + m) =
          schedPrefix (padFair f L) (s * m) ++
            ((List.range m).map (fun j => padFair f L (s * m + j))) := by
        simp [schedPrefix, List.range_add, List.map_append]
      rw [hsplit, execCfg_append, ih]
      have hm_ne : m = L.length + 1 := rfl
      have hstep0 : padFair f L (s * m + 0) = f s := by
        simp only [padFair, ← hm_ne]
        have hmod : (s * m + 0) % m = 0 := by simp [Nat.mul_mod_left]
        split_ifs; simp_all
      have hrest : ∀ D : Config n R S V, (∀ q ∈ L, A.isHalted D q = true) →
          ∀ j ≤ L.length,
            A.execCfg D ((List.range j).map (fun i => padFair f L (s * m + (i + 1)))) = D := by
        intro D hD j hj
        induction j generalizing D with
        | zero => simp
        | succ j ihj =>
            rw [List.range_succ, List.map_append, List.map_singleton, execCfg_append]
            have ihD := ihj D hD (Nat.le_of_succ_le hj)
            rw [ihD]
            simp only [execCfg_cons, execCfg_nil, padFair, ← hm_ne]
            have hlt_m : j + 1 < m := Nat.lt_succ_of_le hj
            have hmod : (s * m + (j + 1)) % m = j + 1 := by
              rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
                Nat.mod_eq_of_lt hlt_m]
            have hne0 : (s * m + (j + 1)) % m ≠ 0 := by omega
            simp only [hne0, ↓reduceDIte]
            have hltL : (s * m + (j + 1)) % m - 1 < L.length := by omega
            set q := L.get ⟨(s * m + (j + 1)) % m - 1, hltL⟩
            have hmemL : q ∈ L := List.get_mem _ _
            have hhal := hD q hmemL
            simp only [isHalted] at hhal
            cases hact : A.action q (D.proc q) <;> simp [hact, RegAction.isHalted] at hhal
            simp [stepCfg, hact]
      have hrange : List.range m = 0 :: (List.range L.length).map (· + 1) := by
        rw [hm_ne, List.range_succ_eq_map]
      rw [hrange, List.map_cons, hstep0, execCfg_cons, List.map_map]
      have hhal' : ∀ q ∈ L, A.isHalted (A.stepCfg (A.execCfg C₀ (schedPrefix f s)) (f s)) q = true :=
        fun q hq => by
          have h1 := A.halted_preserved_exec C₀ q (hL q hq) (schedPrefix f s)
          have h2 := A.halted_preserved_step (A.execCfg C₀ (schedPrefix f s)) q
            (by simpa [isHalted, h1.1] using hL q hq) (f s)
          simpa [isHalted, h2.1, h1.1] using hL q hq
      have hnoop := hrest _ hhal' L.length le_rfl
      simpa [Function.comp_def, Nat.add_assoc, schedPrefix_succ, execCfg_append] using hnoop

/-- Deadlock-freedom induces `FairTermFrom` after `{a, b} ∪ L` prefixes whose `L` processes halted. -/
theorem fairTermFrom_of_proj (A : AbortableLEAlg n R S V) (hdf : A.DeadlockFreeParticipating)
    {σ₀ : Schedule n} {a b : Fin n} {L : Finset (Fin n)}
    (hsub : ∀ act ∈ σ₀, schedProc act ∈ ({a, b} : Finset (Fin n)) ∪ L)
    (hL : ∀ q ∈ L, A.isHalted (A.execCfg A.initConfig σ₀) q = true) :
    FairTermFrom A (A.execCfg A.initConfig σ₀) a b := by
  intro τ₀ hτ₀ f hff
  set P := ({a, b} : Finset (Fin n)) ∪ L
  set Llist := L.toList
  have hsub' : ∀ act ∈ σ₀ ++ τ₀, schedProc act ∈ P := by
    intro act ha
    rcases List.mem_append.1 ha with h1 | h2
    · exact hsub act h1
    · exact Finset.mem_union_left L (hτ₀ act h2)
  have hfair_P : SchedFair P (padFair f Llist) := by
    constructor
    · intro k
      simp only [padFair]
      split
      · exact Finset.mem_union_left L (hff.1 _)
      · simp only [schedProc]
        have hlt : k % (Llist.length + 1) - 1 < Llist.length := by
          have hmod : k % (Llist.length + 1) < Llist.length + 1 := Nat.mod_lt k (by omega)
          omega
        exact Finset.mem_union_right _ (Finset.mem_toList.1 (List.get_mem Llist ⟨_, hlt⟩))
    · intro q hq m
      rcases Finset.mem_union.1 hq with hqab | hqL
      · obtain ⟨k, hk, hfk⟩ := hff.2 q hqab m
        refine ⟨k * (Llist.length + 1), ?_, ?_⟩
        · exact Nat.le_trans hk (Nat.le_mul_of_pos_right k (Nat.succ_pos _))
        · simp only [padFair]
          have hm_pos : 0 < Llist.length + 1 := Nat.succ_pos _
          have hmod : (k * (Llist.length + 1)) % (Llist.length + 1) = 0 := Nat.mul_mod_left _ _
          split_ifs; simp_all [Nat.mul_div_left k hm_pos]
      · have hqmem : q ∈ Llist := Finset.mem_toList.2 hqL
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hqmem
        have hmul_le : m ≤ m * (Llist.length + 1) :=
          Nat.le_mul_of_pos_right m (Nat.succ_pos _)
        refine ⟨m * (Llist.length + 1) + (idx.val + 1), by omega, ?_⟩
        simp only [padFair]
        have hlt : idx.val + 1 < Llist.length + 1 := Nat.succ_lt_succ idx.isLt
        have hmod : (m * (Llist.length + 1) + (idx.val + 1)) % (Llist.length + 1) = idx.val + 1 := by
          rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
        have hne0 : (m * (Llist.length + 1) + (idx.val + 1)) % (Llist.length + 1) ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte]
        congr 1
        have hfin : (⟨(m * (Llist.length + 1) + (idx.val + 1)) % (Llist.length + 1) - 1, by
            have := Nat.mod_lt (m * (Llist.length + 1) + (idx.val + 1)) (Nat.succ_pos Llist.length)
            omega⟩ : Fin Llist.length) = idx := by
          ext; simp [hmod]
        rw [hfin, hidx]
  have hL_τ : ∀ q ∈ Llist, A.isHalted (A.execCfg (A.execCfg A.initConfig σ₀) τ₀) q = true := by
    intro q hq
    have hq' := hL q (Finset.mem_toList.1 hq)
    have hp := (A.halted_preserved_exec (A.execCfg A.initConfig σ₀) q hq' τ₀).1
    simpa [isHalted, hp] using hq'
  have haP : a ∈ P := Finset.mem_union_left L (by simp)
  have hbP : b ∈ P := Finset.mem_union_left L (by simp)
  obtain ⟨ta, hta⟩ := hdf P (σ₀ ++ τ₀) hsub' (padFair f Llist) hfair_P a haP
  obtain ⟨tb, htb⟩ := hdf P (σ₀ ++ τ₀) hsub' (padFair f Llist) hfair_P b hbP
  constructor
  · refine ⟨ta, ?_⟩
    have hle : ta ≤ ta * (Llist.length + 1) := Nat.le_mul_of_pos_right ta (Nat.succ_pos _)
    have hle_split : schedPrefix (padFair f Llist) (ta * (Llist.length + 1)) =
        schedPrefix (padFair f Llist) ta ++
          ((List.range (ta * (Llist.length + 1) - ta)).map (fun i => padFair f Llist (ta + i))) := by
      have hsum : ta * (Llist.length + 1) = ta + (ta * (Llist.length + 1) - ta) := by omega
      conv_lhs => rw [hsum]
      simp [schedPrefix, List.range_add, List.map_append]
    rw [List.append_assoc, execCfg_append, execCfg_append] at hta
    have hhal_mul := (A.halted_preserved_exec _ a hta
      ((List.range (ta * (Llist.length + 1) - ta)).map (fun i => padFair f Llist (ta + i)))).1
    have heq_f := schedPrefix_padFair_halted A (A.execCfg (A.execCfg A.initConfig σ₀) τ₀)
      f Llist hL_τ ta
    rw [← execCfg_append, ← hle_split, heq_f] at hhal_mul
    rw [execCfg_append]
    simpa [isHalted, hhal_mul] using hta
  · refine ⟨tb, ?_⟩
    have hle : tb ≤ tb * (Llist.length + 1) := Nat.le_mul_of_pos_right tb (Nat.succ_pos _)
    have hle_split : schedPrefix (padFair f Llist) (tb * (Llist.length + 1)) =
        schedPrefix (padFair f Llist) tb ++
          ((List.range (tb * (Llist.length + 1) - tb)).map (fun i => padFair f Llist (tb + i))) := by
      have hsum : tb * (Llist.length + 1) = tb + (tb * (Llist.length + 1) - tb) := by omega
      conv_lhs => rw [hsum]
      simp [schedPrefix, List.range_add, List.map_append]
    rw [List.append_assoc, execCfg_append, execCfg_append] at htb
    have hhal_mul := (A.halted_preserved_exec _ b htb
      ((List.range (tb * (Llist.length + 1) - tb)).map (fun i => padFair f Llist (tb + i)))).1
    have heq_f := schedPrefix_padFair_halted A (A.execCfg (A.execCfg A.initConfig σ₀) τ₀)
      f Llist hL_τ tb
    rw [← execCfg_append, ← hle_split, heq_f] at hhal_mul
    rw [execCfg_append]
    simpa [isHalted, hhal_mul] using htb

private theorem fairTermFrom_extend (A : AbortableLEAlg n R S V) {C : Config n R S V}
    {a b : Fin n} (hf : FairTermFrom A C a b) {τ₀ : Schedule n}
    (hτ₀ : OnlyStep a b τ₀) :
    ∃ σ : Schedule n, OnlyStep a b σ ∧
      ∃ x y : ElectionDecision,
        A.outcome (A.execCfg C (τ₀ ++ σ)) a = some x ∧
        A.outcome (A.execCfg C (τ₀ ++ σ)) b = some y := by
  have hsf : SchedFair {a, b} (roundRobinFair a [b]) := by
    simpa using roundRobinFair_schedFair a [b]
  obtain ⟨⟨ta, hta⟩, ⟨tb, htb⟩⟩ := hf τ₀ (onlyStep_schedProc hτ₀) (roundRobinFair a [b]) hsf
  set t := Nat.max ta tb
  have hta_le : ta ≤ t := Nat.le_max_left ta tb
  have htb_le : tb ≤ t := Nat.le_max_right ta tb
  have honly : OnlyStep a b (schedPrefix (roundRobinFair a [b]) t) := by
    intro act ha
    obtain ⟨k, _, rfl⟩ := mem_schedPrefix ha
    simp only [roundRobinFair]
    have hmem : (a :: [b]).get ⟨k % ([b].length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ ∈ [a, b] :=
      List.get_mem _ _
    rcases List.mem_cons.1 hmem with heq | hmem2
    · left; rw [heq]
    · right; rw [List.mem_singleton.1 hmem2]
  have htail_a : ∃ rest, schedPrefix (roundRobinFair a [b]) t =
      schedPrefix (roundRobinFair a [b]) ta ++ rest := by
    refine ⟨(List.range (t - ta)).map (fun i => roundRobinFair a [b] (ta + i)), ?_⟩
    have hsum : t = ta + (t - ta) := by omega
    conv_lhs => rw [hsum]
    simp [schedPrefix, List.range_add, List.map_append]
  have htail_b : ∃ rest, schedPrefix (roundRobinFair a [b]) t =
      schedPrefix (roundRobinFair a [b]) tb ++ rest := by
    refine ⟨(List.range (t - tb)).map (fun i => roundRobinFair a [b] (tb + i)), ?_⟩
    have hsum : t = tb + (t - tb) := by omega
    conv_lhs => rw [hsum]
    simp [schedPrefix, List.range_add, List.map_append]
  obtain ⟨ra, hra⟩ := htail_a
  obtain ⟨rb, hrb⟩ := htail_b
  have ha_t : A.isHalted (A.execCfg C (τ₀ ++ schedPrefix (roundRobinFair a [b]) t)) a = true := by
    rw [hra, ← List.append_assoc, execCfg_append]
    have hp := (A.halted_preserved_exec _ a hta ra).1
    simpa [isHalted, hp] using hta
  have hb_t : A.isHalted (A.execCfg C (τ₀ ++ schedPrefix (roundRobinFair a [b]) t)) b = true := by
    rw [hrb, ← List.append_assoc, execCfg_append]
    have hp := (A.halted_preserved_exec _ b htb rb).1
    simpa [isHalted, hp] using htb
  have hda : ∃ x, A.outcome (A.execCfg C (τ₀ ++ schedPrefix (roundRobinFair a [b]) t)) a = some x := by
    simp only [isHalted] at ha_t
    cases hact : A.action a ((A.execCfg C (τ₀ ++ schedPrefix (roundRobinFair a [b]) t)).proc a)
      with
    | halted res => exact ⟨res, by simp [outcome, hact, RegAction.decision?]⟩
    | read _ _ => simp [hact, RegAction.isHalted] at ha_t
    | write _ _ _ => simp [hact, RegAction.isHalted] at ha_t
  have hdb : ∃ y, A.outcome (A.execCfg C (τ₀ ++ schedPrefix (roundRobinFair a [b]) t)) b = some y := by
    simp only [isHalted] at hb_t
    cases hact : A.action b ((A.execCfg C (τ₀ ++ schedPrefix (roundRobinFair a [b]) t)).proc b)
      with
    | halted res => exact ⟨res, by simp [outcome, hact, RegAction.decision?]⟩
    | read _ _ => simp [hact, RegAction.isHalted] at hb_t
    | write _ _ _ => simp [hact, RegAction.isHalted] at hb_t
  obtain ⟨x, hx⟩ := hda
  obtain ⟨y, hy⟩ := hdb
  exact ⟨schedPrefix (roundRobinFair a [b]) t, honly, x, y, hx, hy⟩

private theorem outcomeVectors_mono (A : AbortableLEAlg n R S V) (C : Config n R S V)
    {a b : Fin n} {τ₀ : Schedule n} (hτ₀ : OnlyStep a b τ₀) {v : ElectionDecision × ElectionDecision}
    (hv : outcomeVectors A (A.execCfg C τ₀) a b v) :
    outcomeVectors A C a b v := by
  obtain ⟨σ, hσ, ha, hb⟩ := hv
  refine ⟨τ₀ ++ σ, ?_, ?_, ?_⟩
  · intro act hact
    rcases List.mem_append.1 hact with h1 | h2
    · exact hτ₀ act h1
    · exact hσ act h2
  · simpa [execCfg_append] using ha
  · simpa [execCfg_append] using hb

private theorem bivalent_unhalted (A : AbortableLEAlg n R S V) {C : Config n R S V} {a b : Fin n}
    (hbv : Bivalent A C a b) :
    A.isHalted C a = false ∧ A.isHalted C b = false := by
  constructor <;> by_contra h <;> have ht := Bool.eq_true_of_not_eq_false h
  · obtain ⟨σ₁, _, ha1, _⟩ := hbv.1
    obtain ⟨σ₂, _, ha2, _⟩ := hbv.2.1
    have h1 := (A.halted_preserved_exec C a ht σ₁).1
    have h2 := (A.halted_preserved_exec C a ht σ₂).1
    simp only [outcome, h1] at ha1
    simp only [outcome, h2] at ha2
    rw [ha1] at ha2; cases ha2
  · obtain ⟨σ₁, _, _, hb1⟩ := hbv.1
    obtain ⟨σ₂, _, _, hb2⟩ := hbv.2.1
    have h1 := (A.halted_preserved_exec C b ht σ₁).1
    have h2 := (A.halted_preserved_exec C b ht σ₂).1
    simp only [outcome, h1] at hb1
    simp only [outcome, h2] at hb2
    rw [hb1] at hb2; cases hb2

private theorem bivalent_dichotomy (A : AbortableLEAlg n R S V) {C : Config n R S V} {a b : Fin n}
    (hbv : Bivalent A C a b) (hf : FairTermFrom A C a b)
    (hna : ¬ Bivalent A (A.stepCfg C (.step a)) a b)
    (hnb : ¬ Bivalent A (A.stepCfg C (.step b)) a b) :
    ∃ x y : ElectionDecision, x ≠ y ∧
      (∀ v, outcomeVectors A (A.stepCfg C (.step a)) a b v ↔ v = (x, y)) ∧
      (∀ v, outcomeVectors A (A.stepCfg C (.step b)) a b v ↔ v = (y, x)) := by
  set C_a := A.stepCfg C (.step a)
  set C_b := A.stepCfg C (.step b)
  have hsub_a : ∀ v, outcomeVectors A C_a a b v → outcomeVectors A C a b v :=
    fun v hv => outcomeVectors_mono A C (by intro x hx; rw [List.mem_singleton.1 hx]; exact Or.inl rfl)
      (by simpa [C_a, execCfg_cons, execCfg_nil] using hv)
  have hsub_b : ∀ v, outcomeVectors A C_b a b v → outcomeVectors A C a b v :=
    fun v hv => outcomeVectors_mono A C (by intro x hx; rw [List.mem_singleton.1 hx]; exact Or.inr rfl)
      (by simpa [C_b, execCfg_cons, execCfg_nil] using hv)
  have hunion : ∀ v, outcomeVectors A C a b v →
      outcomeVectors A C_a a b v ∨ outcomeVectors A C_b a b v := by
    intro v ⟨σ, hσ, ha, hb⟩
    cases σ with
    | nil =>
        have hnotH := (bivalent_unhalted A hbv).1
        simp only [execCfg_nil, outcome] at ha
        simp only [isHalted] at hnotH
        cases hact : A.action a (C.proc a) <;> simp [hact, RegAction.decision?, RegAction.isHalted]
          at ha hnotH
    | cons c σ' =>
        have hσ' : OnlyStep a b σ' := fun act h => hσ act (by simp [h])
        rcases hσ c (by simp) with rfl | rfl
        · exact Or.inl ⟨σ', hσ', by simpa [C_a, execCfg_cons] using ha,
            by simpa [C_a, execCfg_cons] using hb⟩
        · exact Or.inr ⟨σ', hσ', by simpa [C_b, execCfg_cons] using ha,
            by simpa [C_b, execCfg_cons] using hb⟩
  have hne_a : ∃ v, outcomeVectors A C_a a b v := by
    obtain ⟨σ, hσ, x, y, hx, hy⟩ := fairTermFrom_extend A hf
      (by intro c hc; rw [List.mem_singleton.1 hc]; exact Or.inl rfl : OnlyStep a b [.step a])
    exact ⟨(x, y), σ, hσ, by simpa [C_a, execCfg_cons, execCfg_nil] using hx,
      by simpa [C_a, execCfg_cons, execCfg_nil] using hy⟩
  have hne_b : ∃ v, outcomeVectors A C_b a b v := by
    obtain ⟨σ, hσ, x, y, hx, hy⟩ := fairTermFrom_extend A hf
      (by intro c hc; rw [List.mem_singleton.1 hc]; exact Or.inr rfl : OnlyStep a b [.step b])
    exact ⟨(x, y), σ, hσ, by simpa [C_b, execCfg_cons, execCfg_nil] using hx,
      by simpa [C_b, execCfg_cons, execCfg_nil] using hy⟩
  have hclass : ∀ D, (∀ v, outcomeVectors A D a b v → outcomeVectors A C a b v) →
      ¬ Bivalent A D a b → (∃ v, outcomeVectors A D a b v) →
      (∀ v, outcomeVectors A D a b v ↔ v = (.leader, .notLeader)) ∨
        (∀ v, outcomeVectors A D a b v ↔ v = (.notLeader, .leader)) := by
    intro D hsub hnbiv ⟨v₀, hv₀⟩
    have hnot1 : ¬ outcomeVectors A D a b (.leader, .leader) :=
      fun h => hbv.2.2.1 (hsub _ h)
    have hnot2 : ¬ outcomeVectors A D a b (.notLeader, .notLeader) :=
      fun h => hbv.2.2.2 (hsub _ h)
    by_cases hWL : outcomeVectors A D a b (.leader, .notLeader)
    · left
      have hnotLW : ¬ outcomeVectors A D a b (.notLeader, .leader) := by
        intro hLW; exact hnbiv ⟨hWL, hLW, hnot1, hnot2⟩
      intro ⟨x1, x2⟩
      constructor
      · intro hv
        cases x1 <;> cases x2
        · exact absurd hv hnot1
        · rfl
        · exact absurd hv hnotLW
        · exact absurd hv hnot2
      · intro h; rw [h]; exact hWL
    · right
      have hLW : outcomeVectors A D a b (.notLeader, .leader) := by
        rcases v₀ with ⟨x1, x2⟩
        cases x1 <;> cases x2
        · exact absurd hv₀ hnot1
        · exact absurd hv₀ hWL
        · exact hv₀
        · exact absurd hv₀ hnot2
      intro ⟨x1, x2⟩
      constructor
      · intro hv
        cases x1 <;> cases x2
        · exact absurd hv hnot1
        · exact absurd hv hWL
        · rfl
        · exact absurd hv hnot2
      · intro h; rw [h]; exact hLW
  rcases hclass C_a hsub_a hna hne_a with ha1 | ha2
  · rcases hclass C_b hsub_b hnb hne_b with hb1 | hb2
    · exfalso
      rcases hunion (.notLeader, .leader) hbv.2.1 with h | h
      · have := (ha1 _).1 h; cases this
      · have := (hb1 _).1 h; cases this
    · exact ⟨.leader, .notLeader, by decide, ha1, hb2⟩
  · rcases hclass C_b hsub_b hnb hne_b with hb1 | hb2
    · exact ⟨.notLeader, .leader, by decide, ha2, hb1⟩
    · exfalso
      rcases hunion (.leader, .notLeader) hbv.1 with h | h
      · have := (ha2 _).1 h; cases this
      · have := (hb2 _).1 h; cases this

private theorem stepCfg_halted_eq (A : AbortableLEAlg n R S V) (D : Config n R S V) (p : Fin n)
    {res : ElectionDecision} (h : A.action p (D.proc p) = .halted res) :
    A.stepCfg D (.step p) = D := by simp [stepCfg, h]

private theorem stepCfg_read_eq (A : AbortableLEAlg n R S V) (D : Config n R S V) (p : Fin n)
    {r : Fin R} {cont : RegVal n V → S} (h : A.action p (D.proc p) = .read r cont) :
    A.stepCfg D (.step p) = { D with proc := Function.update D.proc p (cont (D.mem r)) } := by
  simp [stepCfg, h]

private theorem stepCfg_write_eq (A : AbortableLEAlg n R S V) (D : Config n R S V) (p : Fin n)
    {r : Fin R} {pay : V} {nxt : S} (h : A.action p (D.proc p) = .write r pay nxt) :
    A.stepCfg D (.step p) =
      { D with
        mem := Function.update D.mem r (p, some (D.writeSeq p, pay))
        proc := Function.update D.proc p nxt
        writeSeq := Function.update D.writeSeq p (D.writeSeq p + 1) } := by
  simp [stepCfg, h]

private theorem stepCfg_comm_reads_or_disjoint (A : AbortableLEAlg n R S V) (C : Config n R S V)
    {a b : Fin n} (hne : a ≠ b)
    (hcond :
      (∀ r1 c1 r2 c2, A.action a (C.proc a) = .read r1 c1 →
        A.action b (C.proc b) = .read r2 c2 → True) ∧
      (∀ r1 p1 n1 r2 c2, A.action a (C.proc a) = .write r1 p1 n1 →
        A.action b (C.proc b) = .read r2 c2 → r1 ≠ r2) ∧
      (∀ r1 c1 r2 p2 n2, A.action a (C.proc a) = .read r1 c1 →
        A.action b (C.proc b) = .write r2 p2 n2 → r1 ≠ r2) ∧
      (∀ r1 p1 n1 r2 p2 n2, A.action a (C.proc a) = .write r1 p1 n1 →
        A.action b (C.proc b) = .write r2 p2 n2 → r1 ≠ r2)) :
    A.stepCfg (A.stepCfg C (.step a)) (.step b) =
      A.stepCfg (A.stepCfg C (.step b)) (.step a) := by
  have upd_comm : ∀ {α β : Type} [DecidableEq α] (f : α → β) {x y : α} (hxy : x ≠ y)
      (vx vy : β), Function.update (Function.update f x vx) y vy =
        Function.update (Function.update f y vy) x vx := by
    intro α β _ f x y hxy vx vy; funext z
    by_cases hzx : z = x
    · subst hzx; simp [Function.update, hxy]
    · by_cases hzy : z = y
      · subst hzy; simp [Function.update, Ne.symm hxy]
      · simp [Function.update, hzx, hzy]
  cases ha : A.action a (C.proc a) with
  | halted res =>
      have hsa : A.stepCfg C (.step a) = C := stepCfg_halted_eq A C a ha
      have hpb : (A.stepCfg C (.step b)).proc a = C.proc a :=
        (A.stepCfg_other_proc C (Ne.symm hne) (.step b) rfl).1
      rw [hsa, stepCfg_halted_eq A (A.stepCfg C (.step b)) a (by rw [hpb, ha])]
  | read ra ca =>
      cases hb : A.action b (C.proc b) with
      | halted res =>
          have hsb : A.stepCfg C (.step b) = C := stepCfg_halted_eq A C b hb
          have hpa : (A.stepCfg C (.step a)).proc b = C.proc b :=
            (A.stepCfg_other_proc C hne (.step a) rfl).1
          rw [hsb, stepCfg_halted_eq A (A.stepCfg C (.step a)) b (by rw [hpa, hb])]
      | read rb cb =>
          have ha1 := stepCfg_read_eq A C a ha
          have hb1 := stepCfg_read_eq A C b hb
          have ha2 := stepCfg_read_eq A (A.stepCfg C (.step b)) a
            (by rw [hb1]; dsimp only; rw [Function.update_of_ne hne]; exact ha)
          have hb2 := stepCfg_read_eq A (A.stepCfg C (.step a)) b
            (by rw [ha1]; dsimp only; rw [Function.update_of_ne hne.symm]; exact hb)
          rw [hb2, ha2, ha1, hb1]; dsimp only; congr 1; exact upd_comm C.proc hne _ _
      | write rb pb nb =>
          have hne_r : ra ≠ rb := hcond.2.2.1 ra ca rb pb nb ha hb
          have ha1 := stepCfg_read_eq A C a ha
          have hb1 := stepCfg_write_eq A C b hb
          have ha2 := stepCfg_read_eq A (A.stepCfg C (.step b)) a
            (by rw [hb1]; dsimp only; rw [Function.update_of_ne hne]; exact ha)
          have hb2 := stepCfg_write_eq A (A.stepCfg C (.step a)) b
            (by rw [ha1]; dsimp only; rw [Function.update_of_ne hne.symm]; exact hb)
          rw [hb2, ha2, ha1, hb1]; simp only [Function.update_of_ne hne_r]
          congr 1; exact upd_comm C.proc hne _ _
  | write ra pa na =>
      cases hb : A.action b (C.proc b) with
      | halted res =>
          have hsb : A.stepCfg C (.step b) = C := stepCfg_halted_eq A C b hb
          have hpa : (A.stepCfg C (.step a)).proc b = C.proc b :=
            (A.stepCfg_other_proc C hne (.step a) rfl).1
          rw [hsb, stepCfg_halted_eq A (A.stepCfg C (.step a)) b (by rw [hpa, hb])]
      | read rb cb =>
          have hne_r : ra ≠ rb := hcond.2.1 ra pa na rb cb ha hb
          have ha1 := stepCfg_write_eq A C a ha
          have hb1 := stepCfg_read_eq A C b hb
          have ha2 := stepCfg_write_eq A (A.stepCfg C (.step b)) a
            (by rw [hb1]; dsimp only; rw [Function.update_of_ne hne]; exact ha)
          have hb2 := stepCfg_read_eq A (A.stepCfg C (.step a)) b
            (by rw [ha1]; dsimp only; rw [Function.update_of_ne hne.symm]; exact hb)
          rw [hb2, ha2, ha1, hb1]; simp only [Function.update_of_ne hne_r.symm]
          congr 1; exact upd_comm C.proc hne _ _
      | write rb pb nb =>
          have hne_r : ra ≠ rb := hcond.2.2.2 ra pa na rb pb nb ha hb
          have ha1 := stepCfg_write_eq A C a ha
          have hb1 := stepCfg_write_eq A C b hb
          have ha2 := stepCfg_write_eq A (A.stepCfg C (.step b)) a
            (by rw [hb1]; dsimp only; rw [Function.update_of_ne hne]; exact ha)
          have hb2 := stepCfg_write_eq A (A.stepCfg C (.step a)) b
            (by rw [ha1]; dsimp only; rw [Function.update_of_ne hne.symm]; exact hb)
          rw [hb2, ha2, ha1, hb1]
          simp only [Function.update_of_ne hne, Function.update_of_ne hne.symm]
          congr 1
          · exact upd_comm C.mem hne_r _ _
          · exact upd_comm C.proc hne _ _
          · exact upd_comm C.writeSeq hne _ _

private theorem indistOn_write_order (A : AbortableLEAlg n R S V) (C : Config n R S V)
    {a b : Fin n} (hne : a ≠ b) {r : Fin R} {payload : V} {next : S}
    (ha : A.action a (C.proc a) = .write r payload next)
    (hb_same : ∀ rb pb nb, A.action b (C.proc b) = .write rb pb nb → rb = r) :
    IndistOn A {a} Finset.univ (A.stepCfg C (.step a))
      (A.stepCfg (A.stepCfg C (.step b)) (.step a)) := by
  have hb_oth := A.stepCfg_other_proc C (Ne.symm hne) (.step b) rfl
  have ha2 : A.action a ((A.stepCfg C (.step b)).proc a) = .write r payload next := by
    rw [hb_oth.1, ha]
  have ha_eq := stepCfg_write_eq A C a ha
  have ha2_eq := stepCfg_write_eq A (A.stepCfg C (.step b)) a ha2
  constructor
  · intro q hq
    rw [Finset.mem_singleton.1 hq, ha_eq, ha2_eq]
    simp [hb_oth.2.1, hb_oth.2.2, Function.update]
  · intro r' _
    rw [ha_eq, ha2_eq]; dsimp only
    by_cases hr : r' = r
    · subst hr; simp [Function.update, hb_oth.2.2]
    · simp only [Function.update_of_ne hr]
      cases hb : A.action b (C.proc b) with
      | halted res => rw [stepCfg_halted_eq A C b hb]
      | read rb cb => rw [stepCfg_read_eq A C b hb]
      | write rb pb nb =>
          have hr_eq : rb = r := hb_same rb pb nb hb
          subst hr_eq
          rw [stepCfg_write_eq A C b hb]
          simp [Function.update_of_ne hr]

/-- **`Claim FLP` Step:** In a `{a, b}`-bivalent configuration satisfying local `{a, b}`-fair
termination, either one single `.step` (`a` or `b`) remains `{a, b}`-bivalent, or there exists
an infinite `{a, b}`-only execution keeping both `a` and `b` unhalted forever (with at least
one stepping infinitely often). -/
theorem claim_flp_step (A : AbortableLEAlg n R S V) {C : Config n R S V} {a b : Fin n}
    (hne : a ≠ b) (hbv : Bivalent A C a b) (hf : FairTermFrom A C a b) :
    Bivalent A (A.stepCfg C (.step a)) a b ∨
    Bivalent A (A.stepCfg C (.step b)) a b ∨
    ∃ g : Nat → SchedAct n, (∀ k, g k = .step a ∨ g k = .step b) ∧
      ((∀ m, ∃ k ≥ m, g k = .step a) ∨ (∀ m, ∃ k ≥ m, g k = .step b)) ∧
      ∀ t, A.isHalted (A.execCfg C (schedPrefix g t)) a = false ∧
        A.isHalted (A.execCfg C (schedPrefix g t)) b = false := by
  by_cases ha_bv : Bivalent A (A.stepCfg C (.step a)) a b
  · exact Or.inl ha_bv
  · by_cases hb_bv : Bivalent A (A.stepCfg C (.step b)) a b
    · exact Or.inr (Or.inl hb_bv)
    · obtain ⟨x, y, hxy, hCa, hCb⟩ := bivalent_dichotomy A hbv hf ha_bv hb_bv
      have hcomm_check : ∀ (ha : ∀ r1 p1 n1 r2 c2, A.action a (C.proc a) = .write r1 p1 n1 →
          A.action b (C.proc b) = .read r2 c2 → r1 ≠ r2)
          (hb : ∀ r1 c1 r2 p2 n2, A.action a (C.proc a) = .read r1 c1 →
          A.action b (C.proc b) = .write r2 p2 n2 → r1 ≠ r2)
          (hab : ∀ r1 p1 n1 r2 p2 n2, A.action a (C.proc a) = .write r1 p1 n1 →
          A.action b (C.proc b) = .write r2 p2 n2 → r1 ≠ r2), False := by
        intro h1 h2 h3
        have hcm := stepCfg_comm_reads_or_disjoint A C hne ⟨fun _ _ _ _ _ _ => trivial, h1, h2, h3⟩
        have hfab : FairTermFrom A (A.stepCfg (A.stepCfg C (.step a)) (.step b)) a b := by
          simpa [execCfg_cons, execCfg_nil] using fairTermFrom_exec A hf (τ := [.step a, .step b])
            (by intro c hc
                rcases List.mem_cons.1 hc with rfl | hc'
                · simp [schedProc]
                · rw [List.mem_singleton.1 hc']; simp [schedProc])
        obtain ⟨σ, hσ, x1, y1, hx1, hy1⟩ :=
          fairTermFrom_extend A hfab (τ₀ := []) (fun c hc => False.elim (by cases hc))
        have h1v : outcomeVectors A (A.stepCfg C (.step a)) a b (x1, y1) :=
          outcomeVectors_mono A _ (by intro c hc; rw [List.mem_singleton.1 hc]; exact Or.inr rfl)
            ⟨σ, hσ, by simpa [execCfg_cons, execCfg_nil] using hx1,
              by simpa [execCfg_cons, execCfg_nil] using hy1⟩
        have h2v : outcomeVectors A (A.stepCfg C (.step b)) a b (x1, y1) := by
          refine ⟨[.step a] ++ σ, fun c hc => ?_, ?_, ?_⟩
          · rcases List.mem_append.1 hc with h | h
            · rw [List.mem_singleton.1 h]; exact Or.inl rfl
            · exact hσ c h
          · simpa [execCfg_append, execCfg_cons, execCfg_nil, ← hcm] using hx1
          · simpa [execCfg_append, execCfg_cons, execCfg_nil, ← hcm] using hy1
        have e1 := (hCa _).1 h1v
        have e2 := (hCb _).1 h2v
        rw [e1] at e2
        exact hxy (Prod.ext_iff.1 e2).1
      -- Helper for Case 2 when process `p` writes `r` and `q` reads or writes `r`.
      have hcase_write : ∀ {p q : Fin n}, p ≠ q →
          (∀ z, (z = p ∨ z = q) ↔ (z = a ∨ z = b)) →
          ∀ {r : Fin R} {pay : V} {nxt : S},
          A.action p (C.proc p) = .write r pay nxt →
          (∀ rq pq nq, A.action q (C.proc q) = .write rq pq nq → rq = r) →
          ∃ g : Nat → SchedAct n, (∀ k, g k = .step a ∨ g k = .step b) ∧
            ((∀ m, ∃ k ≥ m, g k = .step a) ∨ (∀ m, ∃ k ≥ m, g k = .step b)) ∧
            ∀ t, A.isHalted (A.execCfg C (schedPrefix g t)) a = false ∧
              A.isHalted (A.execCfg C (schedPrefix g t)) b = false := by
        intro p q hpq hset r pay nxt hp_act hq_same
        by_cases hinf : ∀ k, A.isHalted (A.execCfg (A.stepCfg C (.step p))
            (List.replicate k (.step p))) p = false
        · refine ⟨fun _ => .step p, fun _ => ((hset p).1 (Or.inl rfl)).imp
              (congrArg SchedAct.step) (congrArg SchedAct.step), ?_, fun t => ?_⟩
          · rcases (hset p).1 (Or.inl rfl) with rfl | rfl
            · left; intro m; exact ⟨m, le_rfl, rfl⟩
            · right; intro m; exact ⟨m, le_rfl, rfl⟩
          · have hpref : schedPrefix (fun _ => SchedAct.step p) t = List.replicate t (.step p) := by
              induction t with
              | zero => rfl
              | succ t iht => rw [schedPrefix_succ, List.replicate_succ', iht]
            rw [hpref]
            have hunh := bivalent_unhalted A hbv
            have hnp : A.isHalted (A.execCfg C (List.replicate t (.step p))) p = false := by
              cases t with
              | zero =>
                  rcases (hset p).1 (Or.inl rfl) with rfl | rfl <;> simp [hunh]
              | succ t =>
                  simpa [List.replicate_succ, execCfg_cons] using hinf t
            have hnq : A.isHalted (A.execCfg C (List.replicate t (.step p))) q = false := by
              have hoth := execCfg_other_procs A C {q} (List.replicate t (.step p))
                (fun c hc hm => by
                  rw [(List.mem_replicate.1 hc).2] at hm
                  exact hpq (Finset.mem_singleton.1 hm))
                q (Finset.mem_singleton_self q)
              have hq0 : A.isHalted C q = false := by
                rcases (hset q).1 (Or.inr rfl) with rfl | rfl <;> simp [hunh]
              simpa [isHalted, hoth.1] using hq0
            rcases (hset a).2 (Or.inl rfl) with hap | haq <;>
              rcases (hset b).2 (Or.inr rfl) with hbp | hbq
            · exact absurd (hap.trans hbp.symm) hne
            · rw [hap, hbq]; exact ⟨hnp, hnq⟩
            · rw [haq, hbp]; exact ⟨hnq, hnp⟩
            · exact absurd (haq.trans hbq.symm) hne
        · exfalso
          push Not at hinf
          obtain ⟨k, hk⟩ := hinf
          have hk' : A.isHalted (A.execCfg (A.stepCfg C (.step p)) (List.replicate k (.step p)))
              p = true := Bool.eq_true_of_not_eq_false hk
          have hind := indistOn_write_order A C hpq hp_act hq_same
          have hrep_p : ∀ c ∈ List.replicate k (SchedAct.step p), schedProc c ∈ ({p} : Finset (Fin n)) :=
            fun c hc => by rw [(List.mem_replicate.1 hc).2]; simp [schedProc]
          have hind_k := indistOn_exec A hind hrep_p
          have hpk := hind_k.1 p (Finset.mem_singleton_self p)
          have hhal_q : A.isHalted (A.execCfg (A.stepCfg (A.stepCfg C (.step q)) (.step p))
              (List.replicate k (.step p))) p = true := by simpa [isHalted, hpk.1] using hk'
          have hp_out1 : ∃ xp, A.outcome (A.execCfg (A.stepCfg C (.step p))
              (List.replicate k (.step p))) p = some xp := by
            simp only [isHalted] at hk'
            cases hact : A.action p ((A.execCfg (A.stepCfg C (.step p))
                (List.replicate k (.step p))).proc p) with
            | halted res => exact ⟨res, by simp [outcome, hact, RegAction.decision?]⟩
            | read _ _ => simp [hact, RegAction.isHalted] at hk'
            | write _ _ _ => simp [hact, RegAction.isHalted] at hk'
          obtain ⟨xp, hxp⟩ := hp_out1
          have hxp2 : A.outcome (A.execCfg (A.stepCfg (A.stepCfg C (.step q)) (.step p))
              (List.replicate k (.step p))) p = some xp := by simpa [outcome, hpk.1] using hxp
          have hfp : FairTermFrom A (A.stepCfg C (.step p)) a b := by
            have hp_ab := (hset p).1 (Or.inl rfl)
            simpa [execCfg_cons, execCfg_nil] using fairTermFrom_exec A hf (τ := [.step p])
              (fun c hc => by rw [List.mem_singleton.1 hc]; simp [schedProc, hp_ab])
          have hfq : FairTermFrom A (A.stepCfg C (.step q)) a b := by
            have hq_ab := (hset q).1 (Or.inr rfl)
            simpa [execCfg_cons, execCfg_nil] using fairTermFrom_exec A hf (τ := [.step q])
              (fun c hc => by rw [List.mem_singleton.1 hc]; simp [schedProc, hq_ab])
          have hrep_ab : OnlyStep a b (List.replicate k (.step p)) := fun c hc => by
            rw [(List.mem_replicate.1 hc).2]
            exact ((hset p).1 (Or.inl rfl)).imp (congrArg SchedAct.step) (congrArg SchedAct.step)
          have hrep_pab : OnlyStep a b (.step p :: List.replicate k (.step p)) := fun c hc => by
            rcases List.mem_cons.1 hc with rfl | ht
            · exact ((hset p).1 (Or.inl rfl)).imp (congrArg SchedAct.step) (congrArg SchedAct.step)
            · exact hrep_ab c ht
          obtain ⟨σ1, hσ1, x1, y1, hx1, hy1⟩ := fairTermFrom_extend A hfp hrep_ab
          obtain ⟨σ2, hσ2, x2, y2, hx2, hy2⟩ := fairTermFrom_extend A hfq hrep_pab
          have hp1 : A.outcome (A.execCfg (A.stepCfg C (.step p))
              (List.replicate k (.step p) ++ σ1)) p = some xp := by
            rw [execCfg_append]
            simpa [outcome, (A.halted_preserved_exec _ p hk' σ1).1] using hxp
          have hp2 : A.outcome (A.execCfg (A.stepCfg C (.step q))
              ((.step p :: List.replicate k (.step p)) ++ σ2)) p = some xp := by
            rw [List.cons_append, execCfg_cons, execCfg_append]
            simpa [outcome, (A.halted_preserved_exec _ p hhal_q σ2).1] using hxp2
          have hv1 : outcomeVectors A (A.stepCfg C (.step p)) a b (x1, y1) :=
            ⟨List.replicate k (.step p) ++ σ1, fun c hc => by
              rcases List.mem_append.1 hc with h | h; exact hrep_ab c h; exact hσ1 c h, hx1, hy1⟩
          have hv2 : outcomeVectors A (A.stepCfg C (.step q)) a b (x2, y2) :=
            ⟨(.step p :: List.replicate k (.step p)) ++ σ2, fun c hc => by
              rcases List.mem_append.1 hc with h | h; exact hrep_pab c h; exact hσ2 c h, hx2, hy2⟩
          rcases (hset p).1 (Or.inl rfl) with rfl | rfl
          · have hqp' : q = b := by
              rcases (hset q).1 (Or.inr rfl) with h | h
              · exact absurd h.symm hpq
              · exact h
            subst hqp'
            have e1 := (hCa _).1 hv1
            have e2 := (hCb _).1 hv2
            rw [hp1] at hx1; rw [hp2] at hx2
            have hxx : x1 = x := (Prod.ext_iff.1 e1).1
            have hxy2 : x2 = y := (Prod.ext_iff.1 e2).1
            rw [hx1] at hx2; cases hx2
            exact hxy (hxx.symm.trans hxy2)
          · have hqp' : q = a := by
              rcases (hset q).1 (Or.inr rfl) with h | h
              · exact h
              · exact absurd h.symm hpq
            subst hqp'
            have e1 := (hCb _).1 hv1
            have e2 := (hCa _).1 hv2
            rw [hp1] at hy1; rw [hp2] at hy2
            have hyx : y1 = x := (Prod.ext_iff.1 e1).2
            have hyy2 : y2 = y := (Prod.ext_iff.1 e2).2
            rw [hy1] at hy2; cases hy2
            exact hxy (hyx.symm.trans hyy2)
      right; right
      cases ha_act : A.action a (C.proc a) with
      | halted _ =>
          exfalso; have := (bivalent_unhalted A hbv).1
          simp [isHalted, ha_act, RegAction.isHalted] at this
      | read ra ca =>
          cases hb_act : A.action b (C.proc b) with
          | halted _ =>
              exfalso; have := (bivalent_unhalted A hbv).2
              simp [isHalted, hb_act, RegAction.isHalted] at this
          | read rb cb =>
              exfalso; apply hcomm_check
              · intro _ _ _ _ _ h1 _; rw [ha_act] at h1; cases h1
              · intro _ _ _ _ _ _ h2; rw [hb_act] at h2; cases h2
              · intro _ _ _ _ _ _ h1 _; rw [ha_act] at h1; cases h1
          | write rb pb nb =>
              by_cases hr : ra = rb
              · subst hr
                exact hcase_write hne.symm (fun z => or_comm) hb_act
                  (fun rq pq nq h => by rw [ha_act] at h; cases h)
              · exfalso; apply hcomm_check
                · intro _ _ _ _ _ h1 _; rw [ha_act] at h1; cases h1
                · intro r1 c1 r2 p2 n2 h1 h2
                  rw [ha_act] at h1; rw [hb_act] at h2; cases h1; cases h2; exact hr
                · intro _ _ _ _ _ _ h1 _; rw [ha_act] at h1; cases h1
      | write ra pa na =>
          cases hb_act : A.action b (C.proc b) with
          | halted _ =>
              exfalso; have := (bivalent_unhalted A hbv).2
              simp [isHalted, hb_act, RegAction.isHalted] at this
          | read rb cb =>
              by_cases hr : ra = rb
              · subst hr
                exact hcase_write hne (fun _ => Iff.rfl) ha_act
                  (fun rq pq nq h => by rw [hb_act] at h; cases h)
              · exfalso; apply hcomm_check
                · intro r1 p1 n1 r2 c2 h1 h2
                  rw [ha_act] at h1; rw [hb_act] at h2; cases h1; cases h2; exact hr
                · intro _ _ _ _ _ _ h2; rw [hb_act] at h2; cases h2
                · intro _ _ _ _ _ _ _ h2; rw [hb_act] at h2; cases h2
          | write rb pb nb =>
              by_cases hr : ra = rb
              · subst hr
                exact hcase_write hne (fun _ => Iff.rfl) ha_act
                  (fun rq pq nq h => by rw [hb_act] at h; cases h; rfl)
              · exfalso; apply hcomm_check
                · intro _ _ _ _ _ _ h2; rw [hb_act] at h2; cases h2
                · intro _ _ _ _ _ h1 _; rw [ha_act] at h1; cases h1
                · intro r1 p1 n1 r2 p2 n2 h1 h2
                  rw [ha_act] at h1; rw [hb_act] at h2; cases h1; cases h2; exact hr

private theorem io_left_or_right {P Q : Nat → Prop} (h : ∀ k, P k ∨ Q k) :
    (∀ m, ∃ k ≥ m, P k) ∨ (∀ m, ∃ k ≥ m, Q k) := by
  by_contra hboth
  rw [not_or] at hboth
  obtain ⟨h1, h2⟩ := hboth
  push Not at h1 h2
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  rcases h (Nat.max m1 m2) with hp | hq
  · exact hm1 _ (Nat.le_max_left _ _) hp
  · exact hm2 _ (Nat.le_max_right _ _) hq

/-- **`lem:infiniteExec`:** Every `{a, b}`-bivalent configuration satisfying local `{a, b}`-fair
termination admits an infinite abort-free `{a, b}`-only schedule in which neither `a` nor `b`
terminates and at least one takes infinitely many steps. -/
theorem lem_infinite_exec (A : AbortableLEAlg n R S V) {C : Config n R S V} {a b : Fin n}
    (hne : a ≠ b) (hbv : Bivalent A C a b) (hf : FairTermFrom A C a b) :
    ∃ g : Nat → SchedAct n, (∀ k, g k = .step a ∨ g k = .step b) ∧
      ((∀ m, ∃ k ≥ m, g k = .step a) ∨ (∀ m, ∃ k ≥ m, g k = .step b)) ∧
      ∀ t, A.isHalted (A.execCfg C (schedPrefix g t)) a = false ∧
        A.isHalted (A.execCfg C (schedPrefix g t)) b = false := by
  classical
  by_cases hstop : ∃ σ : Schedule n, OnlyStep a b σ ∧
      Bivalent A (A.execCfg C σ) a b ∧ FairTermFrom A (A.execCfg C σ) a b ∧
      ¬ Bivalent A (A.stepCfg (A.execCfg C σ) (.step a)) a b ∧
      ¬ Bivalent A (A.stepCfg (A.execCfg C σ) (.step b)) a b
  · obtain ⟨σ, hσ, hbvσ, hfσ, hna, hnb⟩ := hstop
    rcases claim_flp_step A hne hbvσ hfσ with h | h | ⟨gtail, hgt_only, hgt_io, hgt_unh⟩
    · exact absurd h hna
    · exact absurd h hnb
    · set g : Nat → SchedAct n := fun k =>
        if hk : k < σ.length then σ[k] else gtail (k - σ.length)
      have hg_only : ∀ k, g k = .step a ∨ g k = .step b := by
        intro k; dsimp only [g]
        split
        · exact hσ _ (List.getElem_mem _)
        · exact hgt_only _
      have hg_io : (∀ m, ∃ k ≥ m, g k = .step a) ∨ (∀ m, ∃ k ≥ m, g k = .step b) := by
        rcases hgt_io with ha | hb
        · left; intro m; obtain ⟨k, hk, hgk⟩ := ha m
          refine ⟨σ.length + k, by omega, ?_⟩
          have hnl : ¬ σ.length + k < σ.length := by omega
          simp [g, hnl, hgk]
        · right; intro m; obtain ⟨k, hk, hgk⟩ := hb m
          refine ⟨σ.length + k, by omega, ?_⟩
          have hnl : ¬ σ.length + k < σ.length := by omega
          simp [g, hnl, hgk]
      have hpref_ge : ∀ m, schedPrefix g (σ.length + m) = σ ++ schedPrefix gtail m := by
        intro m
        induction m with
        | zero =>
            simp only [Nat.add_zero, schedPrefix_zero, List.append_nil]
            refine List.ext_getElem ?_ ?_
            · simp [schedPrefix]
            · intro i hi1 _
              have hiσ : i < σ.length := by simpa [schedPrefix] using hi1
              simp [schedPrefix, g, hiσ]
        | succ m ihm =>
            rw [← Nat.add_assoc, schedPrefix_succ, ihm, schedPrefix_succ, List.append_assoc]
            congr 2
            have hnl : ¬ σ.length + m < σ.length := by omega
            simp [g, hnl]
      refine ⟨g, hg_only, hg_io, fun t => ?_⟩
      by_cases hlt : t ≤ σ.length
      · have htake : σ = schedPrefix g t ++ σ.drop t := by
          refine List.ext_getElem ?_ ?_
          · simp [schedPrefix, hlt]
          · intro i hi1 _
            simp only [List.getElem_append, schedPrefix, List.length_map, List.length_range]
            by_cases hit : i < t
            · have hiσ : i < σ.length := Nat.lt_of_lt_of_le hit hlt
              simp [hit, g, hiσ]
            · have hi_drop : ¬ i < t := hit
              simp [hi_drop, List.getElem_drop]
              have heq_idx : t + (i - t) = i := by omega
              simp [heq_idx]
        have hunhσ := bivalent_unhalted A hbvσ
        constructor <;> by_contra hbad <;> have hT := Bool.eq_true_of_not_eq_false hbad
        · have hpr := (A.halted_preserved_exec _ a hT (σ.drop t)).1
          rw [← execCfg_append, ← htake] at hpr
          have hfa := hunhσ.1
          rw [isHalted, hpr] at hfa
          simp only [isHalted] at hT
          rw [hfa] at hT; cases hT
        · have hpr := (A.halted_preserved_exec _ b hT (σ.drop t)).1
          rw [← execCfg_append, ← htake] at hpr
          have hfb := hunhσ.2
          rw [isHalted, hpr] at hfb
          simp only [isHalted] at hT
          rw [hfb] at hT; cases hT
      · have hm : ∃ m, t = σ.length + m := ⟨t - σ.length, by omega⟩
        obtain ⟨m, rfl⟩ := hm
        rw [hpref_ge m, execCfg_append]
        exact hgt_unh m
  · push Not at hstop
    let State := { D : Config n R S V // Bivalent A D a b ∧ FairTermFrom A D a b }
    have hf_stepa : ∀ D, FairTermFrom A D a b → FairTermFrom A (A.stepCfg D (.step a)) a b :=
      fun D hDf => by
        simpa [execCfg_cons, execCfg_nil] using fairTermFrom_exec A hDf (τ := [.step a])
          (fun c hc => by rw [List.mem_singleton.1 hc]; simp [schedProc])
    have hf_stepb : ∀ D, FairTermFrom A D a b → FairTermFrom A (A.stepCfg D (.step b)) a b :=
      fun D hDf => by
        simpa [execCfg_cons, execCfg_nil] using fairTermFrom_exec A hDf (τ := [.step b])
          (fun c hc => by rw [List.mem_singleton.1 hc]; simp [schedProc])
    let nextStep : State → SchedAct n × State := fun st =>
      if ha : Bivalent A (A.stepCfg st.1 (.step a)) a b then
        (.step a, ⟨A.stepCfg st.1 (.step a), ha, hf_stepa st.1 st.2.2⟩)
      else if hb : Bivalent A (A.stepCfg st.1 (.step b)) a b then
        (.step b, ⟨A.stepCfg st.1 (.step b), hb, hf_stepb st.1 st.2.2⟩)
      else (.step a, st)
    let seq : Nat → State := Nat.rec ⟨C, hbv, hf⟩ (fun _ st => (nextStep st).2)
    let g : Nat → SchedAct n := fun k => (nextStep (seq k)).1
    have hseq_eq : ∀ t, A.execCfg C (schedPrefix g t) = (seq t).1 ∧ OnlyStep a b (schedPrefix g t) := by
      intro t
      induction t with
      | zero => exact ⟨rfl, fun _ h => by cases h⟩
      | succ t iht =>
          obtain ⟨hcfg, honly⟩ := iht
          have hbv_t : Bivalent A (A.execCfg C (schedPrefix g t)) a b := by rw [hcfg]; exact (seq t).2.1
          have hf_t : FairTermFrom A (A.execCfg C (schedPrefix g t)) a b := by rw [hcfg]; exact (seq t).2.2
          have hcont : Bivalent A (A.stepCfg (seq t).1 (.step a)) a b ∨
              Bivalent A (A.stepCfg (seq t).1 (.step b)) a b := by
            by_contra hno
            rw [not_or] at hno
            have hstep_b := hstop (schedPrefix g t) honly hbv_t hf_t (by rw [hcfg]; exact hno.1)
            exact hno.2 (by rw [← hcfg]; exact hstep_b)
          have hg_t : g t = .step a ∨ g t = .step b := by
            dsimp only [g, nextStep]
            by_cases ha : Bivalent A (A.stepCfg (seq t).1 (.step a)) a b
            · simp [ha]
            · simp [ha, hcont.resolve_left ha]
          have hnext_cfg : A.stepCfg (seq t).1 (g t) = (seq (t + 1)).1 := by
            change A.stepCfg (seq t).1 (nextStep (seq t)).1 = (nextStep (seq t)).2.1
            dsimp only [nextStep]
            by_cases ha : Bivalent A (A.stepCfg (seq t).1 (.step a)) a b
            · simp [ha]
            · simp [ha, hcont.resolve_left ha]
          refine ⟨?_, ?_⟩
          · rw [schedPrefix_succ, execCfg_append, hcfg, execCfg_cons, execCfg_nil, hnext_cfg]
          · intro c hc
            rw [schedPrefix_succ, List.mem_append, List.mem_singleton] at hc
            rcases hc with h1 | rfl
            · exact honly c h1
            · exact hg_t
    have hg_only : ∀ k, g k = .step a ∨ g k = .step b := fun k => by
      have h := (hseq_eq (k + 1)).2
      exact h (g k) (by rw [schedPrefix_succ]; simp)
    refine ⟨g, hg_only, io_left_or_right hg_only, fun t => ?_⟩
    rw [(hseq_eq t).1]
    exact bivalent_unhalted A (seq t).2.1

/-! ### `Lemma 7` (`lem:oneWaitFree`) and `Lemma 9` (`lem:bothLose`) -/

private theorem writeSeq_mono_step (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (act : SchedAct n) (p : Fin n) : C.writeSeq p ≤ (A.stepCfg C act).writeSeq p := by
  cases act with
  | abort q =>
      by_cases c : (!C.aborted q && !(A.action q (C.proc q)).isHalted) = true <;> simp [stepCfg, c]
  | step q =>
      cases hact : A.action q (C.proc q) <;> simp [stepCfg, hact]
      by_cases hp : p = q
      · subst hp; simp [Function.update_self]
      · simp [Function.update_of_ne hp]

private theorem writeSeq_mono_exec (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (σ : Schedule n) (p : Fin n) : C.writeSeq p ≤ (A.execCfg C σ).writeSeq p := by
  induction σ generalizing C with
  | nil => exact le_rfl
  | cons act σ ih => exact le_trans (writeSeq_mono_step A C act p) (ih (A.stepCfg C act))

private def simNextState (A : AbortableLEAlg n R S V) (b a : Fin n) (seq0 : Nat)
    (p : Fin n) (st : S × Bool) (v : RegVal n V) (nxt : S) : S × Bool :=
  if decide (p = b) && !st.2 && !(A.action b nxt).isHalted && decide (v.1 = a) &&
      (match v.2 with | some (seq, _) => decide (seq0 ≤ seq) | none => false)
  then (A.onAbort b nxt, true) else (nxt, st.2)

private def simAlg (A : AbortableLEAlg n R S V) (a b : Fin n) (seq0 : Nat) :
    AbortableLEAlg n R (S × Bool) V where
  owner := A.owner
  homeReg := A.homeReg
  homeReg_owner := A.homeReg_owner
  initState := fun p => (A.initState p, false)
  action := fun p st =>
    match A.action p st.1 with
    | .halted res => .halted res
    | .write r pay nxt => .write r pay (nxt, st.2)
    | .read r cont => .read r (fun v => simNextState A b a seq0 p st v (cont v))
  onAbort := fun _ st => st

private def simCfg (C : Config n R S V) : Config n R (S × Bool) V where
  mem := C.mem
  proc := fun p => (C.proc p, C.aborted p)
  aborted := fun _ => false
  writeSeq := C.writeSeq

private def SimRel (C : Config n R S V) (C' : Config n R (S × Bool) V) : Prop :=
  C'.mem = C.mem ∧ C'.writeSeq = C.writeSeq ∧ ∀ p, C'.proc p = (C.proc p, C.aborted p)

private theorem simRel_halted (A : AbortableLEAlg n R S V) (a b : Fin n) (seq0 : Nat)
    {C : Config n R S V} {C' : Config n R (S × Bool) V} (hrel : SimRel C C') (p : Fin n) :
    (simAlg A a b seq0).isHalted C' p = A.isHalted C p := by
  simp only [isHalted, simAlg, hrel.2.2 p]
  cases A.action p (C.proc p) <;> rfl

private theorem simRel_outcome (A : AbortableLEAlg n R S V) (a b : Fin n) (seq0 : Nat)
    {C : Config n R S V} {C' : Config n R (S × Bool) V} (hrel : SimRel C C') (p : Fin n) :
    (simAlg A a b seq0).outcome C' p = A.outcome C p := by
  simp only [outcome, simAlg, hrel.2.2 p]
  cases A.action p (C.proc p) <;> rfl

private def simTrig (A : AbortableLEAlg n R S V) (b a : Fin n) (seq0 : Nat)
    (C : Config n R S V) (act : SchedAct n) : Bool :=
  match act with
  | .step p =>
      if p = b then
        match A.action b (C.proc b) with
        | .read r cont =>
            let v := C.mem r
            let nxt := cont v
            !C.aborted b && !(A.action b nxt).isHalted && decide (v.1 = a) &&
              (match v.2 with | some (seq, _) => decide (seq0 ≤ seq) | none => false)
        | _ => false
      else false
  | .abort _ => false

private def simMapAct (A : AbortableLEAlg n R S V) (b a : Fin n) (seq0 : Nat)
    (C : Config n R S V) (act : SchedAct n) : Schedule n :=
  match act with
  | .abort _ => []
  | .step p => if simTrig A b a seq0 C (.step p) then [.step b, .abort b] else [.step p]

private def simMapSched (A : AbortableLEAlg n R S V) (b a : Fin n) (seq0 : Nat)
    (C : Config n R S V) : Schedule n → Schedule n
  | [] => []
  | act :: τ =>
      let seg := simMapAct A b a seq0 C act
      seg ++ simMapSched A b a seq0 (A.execCfg C seg) τ

private theorem simMapSched_append (A : AbortableLEAlg n R S V) (b a : Fin n) (seq0 : Nat)
    (C : Config n R S V) (τ₁ τ₂ : Schedule n) :
    simMapSched A b a seq0 C (τ₁ ++ τ₂) =
      simMapSched A b a seq0 C τ₁ ++
        simMapSched A b a seq0 (A.execCfg C (simMapSched A b a seq0 C τ₁)) τ₂ := by
  induction τ₁ generalizing C with
  | nil => rfl
  | cons act τ₁ ih =>
      simp only [List.cons_append, simMapSched, execCfg_append]
      rw [ih (A.execCfg C (simMapAct A b a seq0 C act)), List.append_assoc]

private theorem simMapAct_rel (A : AbortableLEAlg n R S V) (a b : Fin n) (seq0 : Nat)
    {C : Config n R S V} {C' : Config n R (S × Bool) V} (hrel : SimRel C C') (act : SchedAct n) :
    SimRel (A.execCfg C (simMapAct A b a seq0 C act)) ((simAlg A a b seq0).stepCfg C' act) := by
  cases act with
  | abort q =>
      have hact : ((simAlg A a b seq0).action q (C'.proc q)).isHalted =
          (A.action q (C.proc q)).isHalted := by
        rw [hrel.2.2 q]; simp only [simAlg]; cases A.action q (C.proc q) <;> rfl
      simp only [simMapAct, execCfg_nil, SimRel, stepCfg, hact]
      split_ifs <;> refine ⟨hrel.1, hrel.2.1, fun z => ?_⟩
      · by_cases hzq : z = q <;> simp [Function.update, hzq, simAlg, hrel.2.2]
      · exact hrel.2.2 z
  | step p =>
      cases hact : A.action p (C.proc p) with
      | halted res =>
          have ht : simTrig A b a seq0 C (.step p) = false := by
            by_cases hp : p = b
            · subst p; simp [simTrig, hact]
            · simp [simTrig, hp]
          simp only [simMapAct, ht, Bool.false_eq_true, ↓reduceIte, execCfg_cons, execCfg_nil]
          have h1 : A.stepCfg C (.step p) = C := stepCfg_halted_eq A C p hact
          have h2 : (simAlg A a b seq0).stepCfg C' (.step p) = C' := by
            simp [stepCfg, simAlg, hrel.2.2 p, hact]
          rw [h1, h2]; exact hrel
      | write r pay nxt =>
          have ht : simTrig A b a seq0 C (.step p) = false := by
            by_cases hp : p = b
            · subst p; simp [simTrig, hact]
            · simp [simTrig, hp]
          simp only [simMapAct, ht, Bool.false_eq_true, ↓reduceIte, execCfg_cons, execCfg_nil]
          refine ⟨?_, ?_, fun q => ?_⟩
          · simp [stepCfg, simAlg, hact, hrel.2.2 p, hrel.1, hrel.2.1]
          · simp [stepCfg, simAlg, hact, hrel.2.2 p, hrel.2.1]
          · by_cases hqp : q = p
            · subst q; simp [stepCfg, simAlg, hact, hrel.2.2 p, Function.update]
            · simp [stepCfg, simAlg, hact, hrel.2.2 p, hrel.2.2 q, Function.update_of_ne hqp]
      | read r cont =>
          by_cases ht : simTrig A b a seq0 C (.step p) = true
          · have hp : p = b := by by_contra hne; simp [simTrig, hne] at ht
            subst p
            simp only [simMapAct, ht, ↓reduceIte, execCfg_cons, execCfg_nil]
            simp only [simTrig, hact, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at ht
            have htrig_ns : simNextState A b a seq0 b (C'.proc b) (C'.mem r) (cont (C'.mem r)) =
                (A.onAbort b (cont (C.mem r)), true) := by
              simp only [simNextState, hrel.1, hrel.2.2 b, decide_true,
                ht.1.1.1, ht.1.1.2, ht.1.2, ht.2, Bool.not_false, Bool.and_self, ↓reduceIte]
            have hact' : (simAlg A a b seq0).action b (C'.proc b) =
                .read r (fun v => simNextState A b a seq0 b (C'.proc b) v (cont v)) := by
              simp [simAlg, hrel.2.2 b, hact]
            have hst_ab : A.stepCfg (A.stepCfg C (.step b)) (.abort b) =
                { C with
                  proc := Function.update C.proc b (A.onAbort b (cont (C.mem r)))
                  aborted := Function.update C.aborted b true } := by
              rw [stepCfg_read_eq A C b hact]
              simp [stepCfg, ht.1.1.1, ht.1.1.2, Function.update_idem]
            rw [hst_ab, stepCfg_read_eq (simAlg A a b seq0) C' b hact']
            refine ⟨hrel.1, hrel.2.1, fun q => ?_⟩
            by_cases hqb : q = b
            · subst q; simp [htrig_ns, Function.update_self]
            · simp [Function.update_of_ne hqb, hrel.2.2 q]
          · have hf : simTrig A b a seq0 C (.step p) = false := Bool.eq_false_iff.mpr ht
            simp only [simMapAct, hf, Bool.false_eq_true, ↓reduceIte, execCfg_cons, execCfg_nil]
            have htrig_ns : simNextState A b a seq0 p (C'.proc p) (C'.mem r) (cont (C'.mem r)) =
                (cont (C.mem r), C.aborted p) := by
              by_cases hp : p = b
              · subst p; simp only [simTrig, hact, ↓reduceIte] at hf
                simp only [simNextState, hrel.1, hrel.2.2 b, decide_true, Bool.true_and, hf,
                  Bool.false_eq_true, ↓reduceIte]
              · simp [simNextState, hrel.1, hrel.2.2 p, decide_eq_false hp]
            have hact' : (simAlg A a b seq0).action p (C'.proc p) =
                .read r (fun v => simNextState A b a seq0 p (C'.proc p) v (cont v)) := by
              simp [simAlg, hrel.2.2 p, hact]
            rw [stepCfg_read_eq A C p hact, stepCfg_read_eq (simAlg A a b seq0) C' p hact']
            refine ⟨hrel.1, hrel.2.1, fun q => ?_⟩
            by_cases hqp : q = p
            · subst q; simp [htrig_ns, Function.update_self]
            · simp [Function.update_of_ne hqp, hrel.2.2 q]

private theorem simMapSched_rel (A : AbortableLEAlg n R S V) (a b : Fin n) (seq0 : Nat)
    {C : Config n R S V} {C' : Config n R (S × Bool) V} (hrel : SimRel C C') (τ : Schedule n) :
    SimRel (A.execCfg C (simMapSched A b a seq0 C τ)) ((simAlg A a b seq0).execCfg C' τ) := by
  induction τ generalizing C C' with
  | nil => exact hrel
  | cons act τ ih =>
      simp only [simMapSched, execCfg_append, execCfg_cons]
      exact ih (simMapAct_rel A a b seq0 hrel act)

private theorem simMapSched_onlyStep_props (A : AbortableLEAlg n R S V) {a b : Fin n} (hne : a ≠ b)
    (seq0 : Nat) (C : Config n R S V) {τ : Schedule n} (hτ : OnlyStep a b τ) :
    (∀ act ∈ simMapSched A b a seq0 C τ, act = .step a ∨ act = .step b ∨ act = .abort b) ∧
    (∀ act ∈ simMapSched A b a seq0 C τ, schedProc act ∈ ({a, b} : Finset (Fin n))) ∧
    .abort a ∉ simMapSched A b a seq0 C τ := by
  induction τ generalizing C with
  | nil => simp [simMapSched]
  | cons act τ ih =>
      have hact : act = .step a ∨ act = .step b := hτ act (by simp)
      have hseg1 : ∀ x ∈ simMapAct A b a seq0 C act, x = .step a ∨ x = .step b ∨ x = .abort b := by
        intro x hx
        rcases hact with rfl | rfl
        · have hf : simTrig A b a seq0 C (.step a) = false := by simp [simTrig, hne]
          simp only [simMapAct, hf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hx
          exact Or.inl hx
        · simp only [simMapAct] at hx
          split at hx <;> simp at hx
          · rcases hx with rfl | rfl <;> simp
          · subst hx; simp
      have htail := ih (A.execCfg C (simMapAct A b a seq0 C act)) (fun c hc => hτ c (by simp [hc]))
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun hm => ?_⟩
      · rcases List.mem_append.1 hx with h | h
        · exact hseg1 x h
        · exact htail.1 x h
      · rcases List.mem_append.1 hx with h | h
        · rcases hseg1 x h with rfl | rfl | rfl <;> simp [schedProc]
        · exact htail.2.1 x h
      · rcases List.mem_append.1 hm with h | h
        · rcases hseg1 _ h with h1 | h1 | h1
          · cases h1
          · cases h1
          · exact hne (SchedAct.abort.inj h1)
        · exact htail.2.2 h

private theorem simMapSched_procs (A : AbortableLEAlg n R S V) {a b : Fin n} (seq0 : Nat)
    (C : Config n R S V) {τ : Schedule n} (hτ : ∀ act ∈ τ, schedProc act ∈ ({a, b} : Finset (Fin n))) :
    ∀ act ∈ simMapSched A b a seq0 C τ, schedProc act ∈ ({a, b} : Finset (Fin n)) := by
  induction τ generalizing C with
  | nil => simp [simMapSched]
  | cons act τ ih =>
      intro x hx
      simp only [simMapSched, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · have ha := hτ act (by simp)
        cases act with
        | abort q => simp [simMapAct] at hx1
        | step p =>
            simp only [simMapAct] at hx1
            split at hx1
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
              rcases hx1 with rfl | rfl <;> simp [schedProc]
            · rw [List.mem_singleton.1 hx1]; exact ha
      · exact ih (A.execCfg C (simMapAct A b a seq0 C act)) (fun c hc => hτ c (by simp [hc])) x hx2

private theorem halted_outcome (A : AbortableLEAlg n R S V) {C : Config n R S V} {p : Fin n}
    (h : A.isHalted C p = true) : ∃ res, A.outcome C p = some res := by
  simp only [isHalted] at h
  cases hact : A.action p (C.proc p) with
  | halted res => exact ⟨res, by simp [outcome, hact, RegAction.decision?]⟩
  | _ => simp [hact, RegAction.isHalted] at h

private theorem outcome_halted (A : AbortableLEAlg n R S V) {C : Config n R S V} {p : Fin n}
    {res : ElectionDecision} (h : A.outcome C p = some res) : A.isHalted C p = true := by
  simp only [isHalted]; cases hact : A.action p (C.proc p) <;> simp [outcome, hact, RegAction.decision?] at h
  rfl

private theorem schedPrefix_split {n : Nat} (g : Nat → SchedAct n) {t L : Nat} (ht : t ≤ L) :
    schedPrefix g L = schedPrefix g t ++ (List.range (L - t)).map (fun i => g (t + i)) := by
  have hsum : L = t + (L - t) := by omega
  conv_lhs => rw [hsum]
  simp [schedPrefix, List.range_add, List.map_append]

private theorem simMapAct_step_head (A : AbortableLEAlg n R S V) (b a : Fin n) (seq0 : Nat)
    (C : Config n R S V) (q : Fin n) :
    ∃ suf, simMapAct A b a seq0 C (.step q) = .step q :: suf := by
  simp only [simMapAct]
  by_cases ht : simTrig A b a seq0 C (.step q) = true
  · have hqb : q = b := by by_contra hne; simp [simTrig, hne] at ht
    subst q; exact ⟨[.abort b], by simp [ht]⟩
  · exact ⟨[], by simp [ht]⟩

private theorem flatSimSched (A : AbortableLEAlg n R S V) (b a : Fin n) (seq0 : Nat)
    (C₁ : Config n R S V) (f : Nat → SchedAct n) (p : Fin n)
    (hp_io : ∀ m, ∃ k ≥ m, f k = .step p)
    (hf_ab : ∀ k, schedProc (f k) ∈ ({a, b} : Finset (Fin n))) :
    ∃ g : Nat → SchedAct n,
      (∀ t, schedPrefix g (simMapSched A b a seq0 C₁ (schedPrefix f t)).length =
        simMapSched A b a seq0 C₁ (schedPrefix f t)) ∧
      (∀ M : Nat, ∃ t, M < (simMapSched A b a seq0 C₁ (schedPrefix f t)).length) ∧
      (∀ i, schedProc (g i) ∈ ({a, b} : Finset (Fin n))) ∧
      (∀ q m, (∀ k₀, ∃ k ≥ k₀, f k = .step q) → ∃ i ≥ m, g i = .step q) := by
  let pref : Nat → Schedule n := fun t => simMapSched A b a seq0 C₁ (schedPrefix f t)
  have hpref_succ : ∀ t, pref (t + 1) = pref t ++
      simMapAct A b a seq0 (A.execCfg C₁ (pref t)) (f t) := fun t => by
    simp only [pref, schedPrefix_succ, simMapSched_append]; simp [simMapSched]
  have hpref_sub : ∀ s t, s ≤ t → ∃ suf, pref t = pref s ++ suf := by
    intro s t hst; induction hst with
    | refl => exact ⟨[], by simp⟩
    | step _ ih => obtain ⟨suf, hs⟩ := ih; exact ⟨suf ++ _, by rw [hpref_succ, hs, List.append_assoc]⟩
  have hpref_unb : ∀ M : Nat, ∃ t, M < (pref t).length := by
    intro M; induction M with
    | zero =>
        obtain ⟨k, _, hfk⟩ := hp_io 0
        obtain ⟨suf, hsuf⟩ := simMapAct_step_head A b a seq0 (A.execCfg C₁ (pref k)) p
        refine ⟨k + 1, ?_⟩; rw [hpref_succ, hfk, hsuf, List.length_append]; simp
    | succ M ih =>
        obtain ⟨t, ht⟩ := ih
        obtain ⟨k, hk, hfk⟩ := hp_io t
        obtain ⟨suf, hsuf⟩ := simMapAct_step_head A b a seq0 (A.execCfg C₁ (pref k)) p
        obtain ⟨s0, hs0⟩ := hpref_sub t k hk
        refine ⟨k + 1, ?_⟩
        rw [hpref_succ, hfk, hsuf, hs0, List.length_append, List.length_append]; simp only [List.length_cons]; omega
  let idx : Nat → Nat := fun i => Nat.find (hpref_unb i)
  let g : Nat → SchedAct n := fun i => (pref (idx i))[i]'(Nat.find_spec (hpref_unb i))
  have hpref_get : ∀ i t (hi : i < (pref t).length), g i = (pref t)[i]'hi := by
    intro i t hi
    obtain ⟨suf, hsuf⟩ := hpref_sub (idx i) t (Nat.find_min' (hpref_unb i) hi)
    have hlt1 : i < (pref (idx i)).length := Nat.find_spec (hpref_unb i)
    simp only [g]
    revert hi; rw [hsuf]; intro hi
    rw [List.getElem_append_left hlt1]
  refine ⟨g, fun t => ?_, hpref_unb, fun i => ?_, fun q m hq_io => ?_⟩
  · apply List.ext_getElem (by simp [schedPrefix])
    intro i hi1 hi2
    have hi2' : i < (pref t).length := hi2
    simpa [schedPrefix, pref] using hpref_get i t hi2'
  · have hmem : g i ∈ pref (idx i) := List.getElem_mem _
    exact simMapSched_procs A seq0 C₁ (fun c hc => by
      obtain ⟨k, _, rfl⟩ := mem_schedPrefix hc; exact hf_ab k) _ hmem
  · obtain ⟨t0, ht0⟩ := hpref_unb m
    obtain ⟨k, hk, hfk⟩ := hq_io t0
    obtain ⟨suf, hsuf⟩ := hpref_sub t0 k hk
    obtain ⟨s0, hs0⟩ := simMapAct_step_head A b a seq0 (A.execCfg C₁ (pref k)) q
    have hstep_eq : pref (k + 1) = pref k ++ (.step q :: s0) := by rw [hpref_succ, hfk, hs0]
    have hi0_lt : (pref k).length < (pref (k + 1)).length := by
      rw [hstep_eq, List.length_append]; simp
    have hle_m : m ≤ (pref k).length := by rw [hsuf, List.length_append]; omega
    refine ⟨(pref k).length, hle_m, ?_⟩
    rw [hpref_get _ (k + 1) hi0_lt]
    simp [hstep_eq]

private theorem fairTermFrom_simAlg (A : AbortableLEAlg n R S V) {C₀ : Config n R S V}
    {a b : Fin n} (hf : FairTermFrom A C₀ a b) (seq0 : Nat) :
    FairTermFrom (simAlg A a b seq0) (simCfg C₀) a b := by
  intro τ₀ hτ₀ f hff
  set C₁ := A.execCfg C₀ (simMapSched A b a seq0 C₀ τ₀)
  have hrel₁ : SimRel C₁ ((simAlg A a b seq0).execCfg (simCfg C₀) τ₀) :=
    simMapSched_rel A a b seq0 ⟨rfl, rfl, fun _ => rfl⟩ τ₀
  have hf₁ : FairTermFrom A C₁ a b := fairTermFrom_exec A hf (simMapSched_procs A seq0 C₀ hτ₀)
  obtain ⟨g, hg_pref, hpref_unb, hg_ab, hg_io⟩ :=
    flatSimSched A b a seq0 C₁ f a (hff.2 a (by simp)) hff.1
  obtain ⟨⟨ta, hta⟩, ⟨tb, htb⟩⟩ := hf₁ [] (fun _ h => by cases h) g ⟨hg_ab, fun q hq m => hg_io q m (hff.2 q hq)⟩
  have hterm : ∀ q t_q, A.isHalted (A.execCfg C₁ (schedPrefix g t_q)) q = true →
      ∃ t, (simAlg A a b seq0).isHalted
        ((simAlg A a b seq0).execCfg (simCfg C₀) (τ₀ ++ schedPrefix f t)) q = true := by
    intro q t_q hq; obtain ⟨T, hT⟩ := hpref_unb t_q
    refine ⟨T, ?_⟩
    rw [execCfg_append, simRel_halted A a b seq0 (simMapSched_rel A a b seq0 hrel₁ (schedPrefix f T)),
      ← hg_pref T, schedPrefix_split g (le_of_lt hT), execCfg_append]
    exact (A.halted_preserved_exec _ q hq _).2.2.2.1
  exact ⟨hterm a ta hta, hterm b tb htb⟩

private theorem simAlg_b_solo_no_trig (A : AbortableLEAlg n R S V) {a b : Fin n} (hne : a ≠ b)
    {C₀ : Config n R S V} (hinv : TaggedExecInv A C₀) (k : Nat) :
    (∀ r p seq val, (A.execCfg C₀ (List.replicate k (.step b))).mem r =
        (p, some (seq, val)) → p = a → seq < C₀.writeSeq a) ∧
    (A.execCfg C₀ (List.replicate k (.step b))).aborted b = C₀.aborted b ∧
    simMapSched A b a (C₀.writeSeq a) C₀ (List.replicate k (.step b)) =
      List.replicate k (.step b) := by
  induction k with
  | zero => exact ⟨fun r p seq val hm hp => by subst p; exact hinv.mem_seq_lt r a seq val hm, rfl, rfl⟩
  | succ k ih =>
      obtain ⟨ihm, iha, ihs⟩ := ih; set D := A.execCfg C₀ (List.replicate k (.step b))
      have htrig : simTrig A b a (C₀.writeSeq a) D (.step b) = false := by
        simp only [simTrig, ↓reduceIte]
        cases hact : A.action b (D.proc b) with
        | halted _ => rfl
        | write _ _ _ => rfl
        | read rr cont =>
            simp only
            by_cases ha1 : (D.mem rr).1 = a
            · cases hv2 : (D.mem rr).2 with
              | none => simp [ha1]
              | some sv =>
                  have hlt := ihm rr a sv.1 sv.2 (Prod.ext ha1 (by simp [hv2])) rfl
                  have hnot : ¬ C₀.writeSeq a ≤ sv.1 := by omega
                  simp [ha1, hnot]
            · simp [decide_eq_false ha1]
      have hstep : A.execCfg C₀ (List.replicate (k + 1) (.step b)) = A.stepCfg D (.step b) := by
        rw [List.replicate_succ', execCfg_append, execCfg_cons, execCfg_nil]
      refine ⟨fun r p seq val hm hp => ?_, ?_, ?_⟩
      · rw [hstep] at hm
        cases hact : A.action b (D.proc b) with
        | halted _ => rw [stepCfg_halted_eq A D b hact] at hm; exact ihm r p seq val hm hp
        | read _ _ => rw [stepCfg_read_eq A D b hact] at hm; exact ihm r p seq val hm hp
        | write rw pay nxt =>
            rw [stepCfg_write_eq A D b hact] at hm
            by_cases hrrw : r = rw
            · subst hrrw; simp only [Function.update_self, Prod.mk.injEq] at hm
              exact absurd (hp.symm.trans hm.1.symm) hne
            · simp only [Function.update_of_ne hrrw] at hm; exact ihm r p seq val hm hp
      · rw [hstep]; cases hact : A.action b (D.proc b) <;> simp [stepCfg, hact, iha]
      · rw [List.replicate_succ', simMapSched_append, ihs]
        dsimp only [D] at htrig; simp [simMapSched, simMapAct, htrig]

private theorem lemma_oneWaitFree_core (A : AbortableLEAlg n R S V) (hc : A.AbortableLECorrect)
    {C₀ : Config n R S V} (hreach : A.Reachable C₀) {a b : Fin n} (hne : a ≠ b)
    (hf : FairTermFrom A C₀ a b) (hb_unab : C₀.aborted b = false)
    (ha_solo : ∃ ka, A.outcome (A.execCfg C₀ (List.replicate ka (.step a))) a = some .leader)
    (hb_solo : ∃ kb, A.outcome (A.execCfg C₀ (List.replicate kb (.step b))) b = some .leader)
    (ha_bound : ∀ g : Nat → SchedAct n, (∀ m, ∃ k ≥ m, g k = .step a) →
      ∃ t, A.isHalted (A.execCfg C₀ (schedPrefix g t)) a = true) :
    outcomeVectors (simAlg A a b (C₀.writeSeq a)) (simCfg C₀) a b (.notLeader, .notLeader) := by
  by_contra hno_ll
  obtain ⟨σ₀, rfl⟩ := hreach
  have hinv0 : TaggedExecInv A (A.execCfg A.initConfig σ₀) :=
    taggedExecInv_exec A (taggedExecInv_init A) σ₀
  set seq0 := (A.execCfg A.initConfig σ₀).writeSeq a
  set C₀ := A.execCfg A.initConfig σ₀
  set A' := simAlg A a b seq0
  have hsim_f : FairTermFrom A' (simCfg C₀) a b := fairTermFrom_simAlg A hf seq0
  have ha_win : outcomeVectors A' (simCfg C₀) a b (.leader, .notLeader) := by
    obtain ⟨ka, hka⟩ := ha_solo
    have ha_only : OnlyStep a b (List.replicate ka (.step a)) := fun c hc => Or.inl (List.mem_replicate.1 hc).2
    have hmap_a : ∀ k D, simMapSched A b a seq0 D (List.replicate k (.step a)) = List.replicate k (.step a) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
          intro D; have ht : simTrig A b a seq0 D (.step a) = false := by simp [simTrig, hne]
          simp [List.replicate_succ, simMapSched, simMapAct, ht, ihk]
    have hrel_a := simMapSched_rel A a b seq0 (C := C₀) (C' := simCfg C₀) ⟨rfl, rfl, fun _ => rfl⟩
      (List.replicate ka (.step a))
    rw [hmap_a] at hrel_a
    have hka' : A'.outcome (A'.execCfg (simCfg C₀) (List.replicate ka (.step a))) a = some .leader := by
      rw [simRel_outcome A a b seq0 hrel_a]; exact hka
    obtain ⟨σ, hσ, x1, y1, hx1, hy1⟩ := fairTermFrom_extend A' hsim_f ha_only
    have hx_eq : A'.outcome (A'.execCfg (simCfg C₀) (List.replicate ka (.step a) ++ σ)) a = some .leader := by
      rw [execCfg_append, (A'.halted_preserved_exec _ a (outcome_halted A' hka') σ).2.2.2.2, hka']
    rw [hx_eq] at hx1; cases hx1
    cases y1 with
    | leader =>
        have hrel_f := simMapSched_rel A a b seq0 (C := C₀) (C' := simCfg C₀) ⟨rfl, rfl, fun _ => rfl⟩
          (List.replicate ka (.step a) ++ σ)
        exact absurd (hc.safety.won_unique
          (σ₀ ++ simMapSched A b a seq0 C₀ (List.replicate ka (.step a) ++ σ)) a b
          (by rw [execCfg_append, ← simRel_outcome A a b seq0 hrel_f]; exact hx_eq)
          (by rw [execCfg_append, ← simRel_outcome A a b seq0 hrel_f]; exact hy1)) hne
    | notLeader => exact ⟨List.replicate ka (.step a) ++ σ, fun c hc => by
        rcases List.mem_append.1 hc with h | h; exact ha_only c h; exact hσ c h, hx_eq, hy1⟩
  have hb_win : outcomeVectors A' (simCfg C₀) a b (.notLeader, .leader) := by
    obtain ⟨kb, hkb⟩ := hb_solo
    have hb_only : OnlyStep a b (List.replicate kb (.step b)) := fun c hc => Or.inr (List.mem_replicate.1 hc).2
    have hrel_b := simMapSched_rel A a b seq0 (C := C₀) (C' := simCfg C₀) ⟨rfl, rfl, fun _ => rfl⟩
      (List.replicate kb (.step b))
    rw [(simAlg_b_solo_no_trig A hne hinv0 kb).2.2] at hrel_b
    have hkb' : A'.outcome (A'.execCfg (simCfg C₀) (List.replicate kb (.step b))) b = some .leader := by
      rw [simRel_outcome A a b seq0 hrel_b]; exact hkb
    obtain ⟨σ, hσ, x1, y1, hx1, hy1⟩ := fairTermFrom_extend A' hsim_f hb_only
    have hy_eq : A'.outcome (A'.execCfg (simCfg C₀) (List.replicate kb (.step b) ++ σ)) b = some .leader := by
      rw [execCfg_append, (A'.halted_preserved_exec _ b (outcome_halted A' hkb') σ).2.2.2.2, hkb']
    rw [hy_eq] at hy1; cases hy1
    cases x1 with
    | leader =>
        have hrel_f := simMapSched_rel A a b seq0 (C := C₀) (C' := simCfg C₀) ⟨rfl, rfl, fun _ => rfl⟩
          (List.replicate kb (.step b) ++ σ)
        exact absurd (hc.safety.won_unique
          (σ₀ ++ simMapSched A b a seq0 C₀ (List.replicate kb (.step b) ++ σ)) a b
          (by rw [execCfg_append, ← simRel_outcome A a b seq0 hrel_f]; exact hx1)
          (by rw [execCfg_append, ← simRel_outcome A a b seq0 hrel_f]; exact hy_eq)) hne
    | notLeader => exact ⟨List.replicate kb (.step b) ++ σ, fun c hc => by
        rcases List.mem_append.1 hc with h | h; exact hb_only c h; exact hσ c h, hx1, hy_eq⟩
  have hno_ww : ¬ outcomeVectors A' (simCfg C₀) a b (.leader, .leader) := by
    rintro ⟨σ, _, h1, h2⟩
    have hrel_f := simMapSched_rel A a b seq0 (C := C₀) (C' := simCfg C₀) ⟨rfl, rfl, fun _ => rfl⟩ σ
    exact hne (hc.safety.won_unique (σ₀ ++ simMapSched A b a seq0 C₀ σ) a b
      (by rw [execCfg_append, ← simRel_outcome A a b seq0 hrel_f]; exact h1)
      (by rw [execCfg_append, ← simRel_outcome A a b seq0 hrel_f]; exact h2))
  have hbv' : Bivalent A' (simCfg C₀) a b := ⟨ha_win, hb_win, hno_ww, hno_ll⟩
  obtain ⟨g, hg_only, hg_io, hg_unh⟩ := lem_infinite_exec A' hne hbv' hsim_f
  let pref : Nat → Schedule n := fun t => simMapSched A b a seq0 C₀ (schedPrefix g t)
  have hpref_succ : ∀ t, pref (t + 1) = pref t ++ simMapAct A b a seq0 (A.execCfg C₀ (pref t)) (g t) := fun t => by
    simp only [pref, schedPrefix_succ, simMapSched_append]; simp [simMapSched]
  have hrel_pref : ∀ t, SimRel (A.execCfg C₀ (pref t)) (A'.execCfg (simCfg C₀) (schedPrefix g t)) :=
    fun t => simMapSched_rel A a b seq0 ⟨rfl, rfl, fun _ => rfl⟩ (schedPrefix g t)
  have hg_ab : ∀ k, schedProc (g k) ∈ ({a, b} : Finset (Fin n)) := fun k => by
    rcases hg_only k with h | h <;> simp [h, schedProc]
  rcases hg_io with ha_io | hb_io
  · obtain ⟨gA, hgA_pref, hgA_unb, _, hgA_io⟩ := flatSimSched A b a seq0 C₀ g a ha_io hg_ab
    obtain ⟨ta, hta⟩ := ha_bound gA (fun m => hgA_io a m ha_io)
    obtain ⟨T, hT⟩ := hgA_unb ta
    have hhal_T : A.isHalted (A.execCfg C₀ (pref T)) a = true := by
      dsimp only [pref]; rw [← hgA_pref T, schedPrefix_split gA (le_of_lt hT), execCfg_append]
      exact (A.halted_preserved_exec _ a hta _).2.2.2.1
    rw [← simRel_halted A a b seq0 (hrel_pref T)] at hhal_T
    exact Bool.false_ne_true ((hg_unh T).1.symm.trans hhal_T)
  · by_cases hab_ev : ∃ k₀, (A.execCfg C₀ (pref k₀)).aborted b = true
    · obtain ⟨k₀, hk₀⟩ := hab_ev
      set C_k := A.execCfg C₀ (pref k₀); let g_tail : Nat → SchedAct n := fun i => g (k₀ + i)
      have hreach_k : A.Reachable C_k := ⟨σ₀ ++ pref k₀, by rw [execCfg_append]⟩
      have htail_io : ∀ m, ∃ k ≥ m, g_tail k = .step b := fun m => by
        obtain ⟨k, hk, hgk⟩ := hb_io (k₀ + m)
        exact ⟨k - k₀, by omega, by simp [g_tail, show k₀ + (k - k₀) = k by omega, hgk]⟩
      obtain ⟨gB, hgB_pref, hgB_unb, _, hgB_io⟩ :=
        flatSimSched A b a seq0 C_k g_tail b htail_io (fun k => hg_ab (k₀ + k))
      obtain ⟨tb, htb⟩ := hc.boundedAborts C_k hreach_k b hk₀ gB (fun m => hgB_io b m htail_io)
      obtain ⟨T, hT⟩ := hgB_unb tb
      have hpref_add : pref (k₀ + T) = pref k₀ ++ simMapSched A b a seq0 C_k (schedPrefix g_tail T) := by
        have hsp : schedPrefix g (k₀ + T) = schedPrefix g k₀ ++ schedPrefix g_tail T := by
          simp [schedPrefix, List.range_add, List.map_append, g_tail]
        simp only [pref, hsp, simMapSched_append]; rfl
      have hhal_T : A.isHalted (A.execCfg C₀ (pref (k₀ + T))) b = true := by
        rw [hpref_add, execCfg_append, ← hgB_pref T, schedPrefix_split gB (le_of_lt hT), execCfg_append]
        exact (A.halted_preserved_exec _ b htb _).2.2.2.1
      rw [← simRel_halted A a b seq0 (hrel_pref (k₀ + T))] at hhal_T
      exact Bool.false_ne_true ((hg_unh (k₀ + T)).2.symm.trans hhal_T)
    · push Not at hab_ev
      have hno_ab : ∀ k, (A.execCfg C₀ (pref k)).aborted b = false := fun k => Bool.eq_false_iff.mpr (hab_ev k)
      let cntB : Nat → Nat := Nat.rec 0 (fun j c => if g j = .step b then c + 1 else c)
      have hcnt_step : ∀ j, cntB (j + 1) = if g j = .step b then cntB j + 1 else cntB j := fun _ => rfl
      have hcnt_unb : ∀ M : Nat, ∃ t, M ≤ cntB t := by
        intro M; induction M with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ M ih =>
            obtain ⟨t, ht⟩ := ih; obtain ⟨k, hk, hgk⟩ := hb_io t
            have hmono : ∀ u v, u ≤ v → cntB u ≤ cntB v := fun u v huv => by
              induction huv with
              | refl => exact le_rfl
              | step _ ihu => rw [hcnt_step]; split_ifs <;> omega
            refine ⟨k + 1, ?_⟩; rw [hcnt_step]; simp [hgk]
            exact le_trans ht (hmono t k hk)
      have htrack : ∀ t,
          (A.execCfg C₀ (pref t)).proc b = (A.execCfg C₀ (List.replicate (cntB t) (.step b))).proc b ∧
          (A.execCfg C₀ (pref t)).writeSeq b = (A.execCfg C₀ (List.replicate (cntB t) (.step b))).writeSeq b ∧
          ∀ r : Fin R, (A.execCfg C₀ (pref t)).mem r =
            (A.execCfg C₀ (List.replicate (cntB t) (.step b))).mem r ∨
            ((A.execCfg C₀ (pref t)).mem r).1 = a ∧
              ∃ seq val, seq0 ≤ seq ∧ ((A.execCfg C₀ (pref t)).mem r).2 = some (seq, val) := by
        intro t; induction t with
        | zero => exact ⟨rfl, rfl, fun r => Or.inl rfl⟩
        | succ t iht =>
            obtain ⟨ihp, ihw, ihm⟩ := iht
            set Ct := A.execCfg C₀ (pref t); set Dt := A.execCfg C₀ (List.replicate (cntB t) (.step b))
            have htrig_f : simTrig A b a seq0 Ct (g t) = false := by
              by_contra ht
              have ht' := Bool.eq_true_of_not_eq_false ht
              rcases hg_only t with hga | hgb
              · rw [hga] at ht'; simp [simTrig, hne] at ht'
              · have hnext_ab : (A.execCfg C₀ (pref (t + 1))).aborted b = true := by
                  rw [hpref_succ, hgb, execCfg_append]; rw [hgb] at ht'; dsimp only [Ct] at ht'
                  simp only [simMapAct, ht', ↓reduceIte, execCfg_cons, execCfg_nil]
                  cases hact : A.action b ((A.execCfg C₀ (pref t)).proc b) <;> simp [simTrig, hact] at ht'
                  simp [stepCfg, hact, ht'.1.1.1, ht'.1.1.2]
                exact Bool.false_ne_true ((hno_ab (t + 1)).symm.trans hnext_ab)
            have hstep_C : A.execCfg C₀ (pref (t + 1)) = A.stepCfg Ct (g t) := by
              rw [hpref_succ, execCfg_append]; dsimp only [Ct] at htrig_f
              rcases hg_only t with hga | hgb <;>
                [rw [hga] at htrig_f ⊢; rw [hgb] at htrig_f ⊢] <;>
                simp [simMapAct, htrig_f] <;> rfl
            rcases hg_only t with hga | hgb
            · have hcnt_eq : cntB (t + 1) = cntB t := by
                rw [hcnt_step]; split_ifs with h
                · rw [hga] at h; exact absurd (SchedAct.step.inj h) hne
                · rfl
              rw [hstep_C, hga, hcnt_eq]
              have hoth := A.stepCfg_other_proc Ct hne (.step a) rfl
              refine ⟨hoth.1.trans ihp, hoth.2.2.trans ihw, fun r => ?_⟩
              cases hact : A.action a (Ct.proc a) with
              | halted _ => rw [stepCfg_halted_eq A Ct a hact]; exact ihm r
              | read _ _ => rw [stepCfg_read_eq A Ct a hact]; exact ihm r
              | write rw pay nxt =>
                  rw [stepCfg_write_eq A Ct a hact]; by_cases hrrw : r = rw
                  · subst hrrw; right; exact ⟨by simp [Function.update_self], Ct.writeSeq a, pay,
                      writeSeq_mono_exec A C₀ (pref t) a, by simp [Function.update_self]⟩
                  · simp only [Function.update_of_ne hrrw]; exact ihm r
            · have hcnt_eq : cntB (t + 1) = cntB t + 1 := by rw [hcnt_step]; simp [hgb]
              have hstep_D : A.execCfg C₀ (List.replicate (cntB (t + 1)) (.step b)) = A.stepCfg Dt (.step b) := by
                rw [hcnt_eq, List.replicate_succ', execCfg_append, execCfg_cons, execCfg_nil]
              rw [hstep_C, hgb, hstep_D]
              cases hact : A.action b (Ct.proc b) with
              | halted res =>
                  rw [stepCfg_halted_eq A Ct b hact, stepCfg_halted_eq A Dt b (by rw [← ihp, hact])]
                  exact ⟨ihp, ihw, ihm⟩
              | write rw pay nxt =>
                  rw [stepCfg_write_eq A Ct b hact, stepCfg_write_eq A Dt b (by rw [← ihp, hact])]
                  refine ⟨by simp, by simp [ihw], fun r => ?_⟩
                  by_cases hrrw : r = rw
                  · subst hrrw; left; simp [Function.update_self, ihw]
                  · simp only [Function.update_of_ne hrrw]; exact ihm r
              | read rr cont =>
                  have hactD : A.action b (Dt.proc b) = .read rr cont := by rw [← ihp, hact]
                  have hmem_eq : Ct.mem rr = Dt.mem rr := by
                    rcases ihm rr with h | ⟨ha1, seq, val, hseq, hval⟩
                    · exact h
                    · exfalso
                      have hnh : (!(A.action b (cont (Ct.mem rr))).isHalted) = true := by
                        have hfa := (hg_unh (t + 1)).2; have hrel1 := hrel_pref (t + 1)
                        dsimp only [A'] at hfa hrel1; rw [hstep_C, hgb] at hrel1
                        rw [simRel_halted A a b seq0 hrel1, stepCfg_read_eq A Ct b hact] at hfa
                        simp [isHalted] at hfa; simp [hfa]
                      have ht' : simTrig A b a seq0 Ct (.step b) = true := by
                        simp [simTrig, hact, show Ct.aborted b = false from hno_ab t, hnh, ha1, hval, hseq]
                      rw [hgb] at htrig_f; exact Bool.false_ne_true (htrig_f.symm.trans ht')
                  rw [stepCfg_read_eq A Ct b hact, stepCfg_read_eq A Dt b hactD]
                  exact ⟨by simp [hmem_eq], ihw, ihm⟩
      obtain ⟨kb, hkb⟩ := hb_solo; obtain ⟨t, ht⟩ := hcnt_unb kb
      have hhal_cnt : A.isHalted (A.execCfg C₀ (List.replicate (cntB t) (.step b))) b = true := by
        have hsp : List.replicate (cntB t) (SchedAct.step b) =
            List.replicate kb (SchedAct.step b) ++ List.replicate (cntB t - kb) (SchedAct.step b) := by
          rw [← List.replicate_add, Nat.add_sub_cancel' ht]
        rw [hsp, execCfg_append]
        exact (A.halted_preserved_exec _ b (outcome_halted A hkb) _).2.2.2.1
      have hhal_t : A.isHalted (A.execCfg C₀ (pref t)) b = true := by
        simpa [isHalted, (htrack t).1] using hhal_cnt
      rw [← simRel_halted A a b seq0 (hrel_pref t)] at hhal_t
      exact Bool.false_ne_true ((hg_unh t).2.symm.trans hhal_t)

/-- **`Lemma 7` (`lem:oneWaitFree`):** Starting from `initConfig` where neither `a` nor `b`
starts pre-halted (`a ≠ b`), process `a` cannot be wait-free (guaranteed to halt in finite
`a`-steps across every schedule). -/
theorem lemma_oneWaitFree (A : AbortableLEAlg n R S V) (hc : A.AbortableLECorrect)
    {a b : Fin n} (hne : a ≠ b) (hinit_a : A.isHalted A.initConfig a = false)
    (hinit_b : A.isHalted A.initConfig b = false) :
    ¬ (∀ g : Nat → SchedAct n, (∀ m, ∃ k ≥ m, g k = .step a) →
        ∃ t, A.isHalted (A.execCfg A.initConfig (schedPrefix g t)) a = true) := by
  intro hwf
  have hsolo_win : ∀ p, A.isHalted A.initConfig p = false →
      ∃ k, A.outcome (A.execCfg A.initConfig (List.replicate k (.step p))) p = some .leader := by
    intro p hp
    have hsf : SchedFair {p} (fun _ => .step p) := ⟨fun _ => by simp [schedProc], fun q hq m =>
      ⟨m, le_rfl, by rw [Finset.mem_singleton.1 hq]⟩⟩
    obtain ⟨k, hk⟩ := hc.deadlockFree {p} [] (fun _ h => by cases h) (fun _ => .step p) hsf p
      (Finset.mem_singleton_self p)
    have hpref : ∀ m, schedPrefix (fun _ => SchedAct.step p) m = List.replicate m (.step p) := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [schedPrefix_succ, List.replicate_succ', ihm]
    rw [List.nil_append, hpref k] at hk
    have hsh : tookSharedStep p (A.execTrace A.initConfig (List.replicate k (.step p))) = true :=
      A.tookSharedStep_of_halted_unaborted (List.replicate k (.step p)) hp hk
        (fun h => by obtain ⟨_, h'⟩ := List.mem_replicate.1 h; cases h')
    cases hact : A.action p ((A.execCfg A.initConfig (List.replicate k (.step p))).proc p) with
    | read _ _ => simp [isHalted, hact, RegAction.isHalted] at hk
    | write _ _ _ => simp [isHalted, hact, RegAction.isHalted] at hk
    | halted res =>
        cases res with
        | leader => exact ⟨k, by simp [outcome, hact, RegAction.decision?]⟩
        | notLeader =>
            exfalso
            have hab_m := hc.safety.no_all_lost_unaborted (List.replicate k (.step p)) ⟨p, hsh⟩
              (fun q hq => by
                simp only [tookSharedStep, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
                obtain ⟨ev, hev, rfl, _⟩ := hq
                obtain ⟨act, hact_m, hact_p⟩ := A.mem_execTrace_proc_mem hev
                rw [(List.mem_replicate.1 hact_m).2, schedProc] at hact_p; subst hact_p
                simp [outcome, hact, RegAction.decision?]) p hsh
            obtain ⟨_, h'⟩ := List.mem_replicate.1 hab_m; cases h'
  have hf : FairTermFrom A A.initConfig a b := by
    simpa using fairTermFrom_of_proj A hc.deadlockFree (σ₀ := []) (L := ∅)
      (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨σ, hσ, hx, hy⟩ := lemma_oneWaitFree_core A hc ⟨[], rfl⟩ hne hf rfl
    (hsolo_win a hinit_a) (hsolo_win b hinit_b) hwf
  set τ := simMapSched A b a (A.initConfig.writeSeq a) A.initConfig σ
  have hrel := simMapSched_rel A a b (A.initConfig.writeSeq a)
    (C := A.initConfig) (C' := simCfg A.initConfig) ⟨rfl, rfl, fun _ => rfl⟩ σ
  have hx' : A.outcome (A.execCfg A.initConfig τ) a = some .notLeader := by
    dsimp only [τ]; rw [← simRel_outcome A a b _ hrel]; exact hx
  have hy' : A.outcome (A.execCfg A.initConfig τ) b = some .notLeader := by
    dsimp only [τ]; rw [← simRel_outcome A a b _ hrel]; exact hy
  have hprops := simMapSched_onlyStep_props A hne (A.initConfig.writeSeq a) A.initConfig hσ
  have hsh_a := A.tookSharedStep_of_halted_unaborted τ hinit_a (outcome_halted A hx') hprops.2.2
  have hab_a := hc.safety.no_all_lost_unaborted τ ⟨a, hsh_a⟩ (fun q hq => by
    simp only [tookSharedStep, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨ev, hev, rfl, _⟩ := hq
    obtain ⟨act, hact_m, hact_p⟩ := A.mem_execTrace_proc_mem hev
    rcases hprops.1 act hact_m with rfl | rfl | rfl <;>
      simp only [schedProc] at hact_p <;> rw [hact_p] <;> assumption) a hsh_a
  exact hprops.2.2 hab_a

/-- Configuration `C` is strongly `{a, b}`-bivalent if it is `{a, b}`-bivalent and both `a` and
`b` win in their respective solo runs starting from `C`. -/
def StronglyBivalent (A : AbortableLEAlg n R S V) (C : Config n R S V) (a b : Fin n) : Prop :=
  Bivalent A C a b ∧
  (∃ k, A.outcome (A.execCfg C (List.replicate k (.step a))) a = some .leader) ∧
  (∃ k, A.outcome (A.execCfg C (List.replicate k (.step b))) b = some .leader)

private theorem stepCfg_abort_comm (A : AbortableLEAlg n R S V) (C : Config n R S V)
    {a b : Fin n} (hne : a ≠ b) :
    A.stepCfg (A.stepCfg C (.abort a)) (.abort b) =
      A.stepCfg (A.stepCfg C (.abort b)) (.abort a) := by
  have upd_comm : ∀ {β : Type} (f : Fin n → β) (va vb : β),
      Function.update (Function.update f a va) b vb =
        Function.update (Function.update f b vb) a va := by
    intro β f va vb; funext x
    by_cases hxa : x = a
    · subst hxa; simp [Function.update, hne]
    · by_cases hxb : x = b
      · subst hxb; simp [Function.update, hne.symm]
      · simp [Function.update, hxa, hxb]
  by_cases ca : (!C.aborted a && !(A.action a (C.proc a)).isHalted) = true <;>
    by_cases cb : (!C.aborted b && !(A.action b (C.proc b)).isHalted) = true <;>
    simp [stepCfg, ca, cb, Function.update_of_ne hne, Function.update_of_ne hne.symm]
  exact ⟨upd_comm C.proc _ _, upd_comm C.aborted _ _⟩

private theorem stepCfg_abort_mem (A : AbortableLEAlg n R S V) (C : Config n R S V) (p : Fin n) :
    (A.stepCfg C (.abort p)).mem = C.mem := by
  by_cases c : (!C.aborted p && !(A.action p (C.proc p)).isHalted) = true <;> simp [stepCfg, c]

private theorem indistOn_abort_other (A : AbortableLEAlg n R S V) (C : Config n R S V)
    {p q : Fin n} (hne : p ≠ q) : IndistOn A {q} Finset.univ C (A.stepCfg C (.abort p)) := by
  refine ⟨fun z hz => ?_, fun r _ => (congrFun (stepCfg_abort_mem A C p) r).symm⟩
  rw [Finset.mem_singleton.1 hz]
  have ho := A.stepCfg_other_proc C hne (.abort p) rfl
  exact ⟨ho.1.symm, ho.2.1.symm, ho.2.2.symm⟩

private theorem stepCfg_abort_aborted_self (A : AbortableLEAlg n R S V) (C : Config n R S V)
    (p : Fin n) (hunh : A.isHalted C p = false) : (A.stepCfg C (.abort p)).aborted p = true := by
  by_cases cond : (!C.aborted p && !(A.action p (C.proc p)).isHalted) = true
  · simp [stepCfg, cond, Function.update_self]
  · by_cases cab : C.aborted p = true
    · exact A.aborted_preserved_step C p cab (.abort p)
    · simp only [isHalted] at hunh; exfalso; simp [cab, hunh] at cond

private theorem lemma_bothLose_case3 (A : AbortableLEAlg n R S V) (hc : A.AbortableLECorrect)
    {C : Config n R S V} (hreach : A.Reachable C) {a b : Fin n} (hne : a ≠ b)
    (hf : FairTermFrom A C a b) (ha_unh : A.isHalted C a = false) (hb_unab : C.aborted b = false)
    (hb_solo : ∃ kb, A.outcome (A.execCfg C (List.replicate kb (.step b))) b = some .leader)
    (ha_ab_win : ∃ ka, A.outcome (A.execCfg (A.stepCfg C (.abort a))
        (List.replicate ka (.step a))) a = some .leader) :
    ∃ τ : Schedule n, (∀ act ∈ τ, act = .step a ∨ act = .step b ∨ act = .abort a ∨
        act = .abort b) ∧
      A.outcome (A.execCfg C τ) a = some .notLeader ∧
      A.outcome (A.execCfg C τ) b = some .notLeader := by
  set Ca := A.stepCfg C (.abort a); obtain ⟨σ₀, rfl⟩ := hreach
  set C₀ := A.execCfg A.initConfig σ₀
  have hreach_Ca : A.Reachable Ca := ⟨σ₀ ++ [.abort a], by rw [execCfg_append, execCfg_cons, execCfg_nil]⟩
  have hf_Ca : FairTermFrom A Ca a b :=
    fairTermFrom_exec A hf (τ := [.abort a]) (fun c hc => by rw [List.mem_singleton.1 hc]; simp [schedProc])
  have hCa_ab : Ca.aborted a = true := stepCfg_abort_aborted_self A _ a ha_unh
  have hCb_unab : Ca.aborted b = false := (A.stepCfg_other_proc C₀ hne (.abort a) rfl).2.1.trans hb_unab
  have hb_solo_Ca : ∃ kb, A.outcome (A.execCfg Ca (List.replicate kb (.step b))) b = some .leader := by
    obtain ⟨kb, hkb⟩ := hb_solo
    have he := (indistOn_exec A (indistOn_abort_other A C₀ hne) (σ := List.replicate kb (SchedAct.step b))
      (fun c hc => by rw [(List.mem_replicate.1 hc).2]; simp [schedProc])).1 b (Finset.mem_singleton_self b)
    exact ⟨kb, by simpa [outcome, he.1] using hkb⟩
  obtain ⟨σ, hσ, hx, hy⟩ := lemma_oneWaitFree_core A hc hreach_Ca hne hf_Ca hCb_unab
    ha_ab_win hb_solo_Ca (hc.boundedAborts Ca hreach_Ca a hCa_ab)
  set τ := simMapSched A b a (Ca.writeSeq a) Ca σ
  have hrel := simMapSched_rel A a b (Ca.writeSeq a) (C := Ca) (C' := simCfg Ca) ⟨rfl, rfl, fun _ => rfl⟩ σ
  have hprops := simMapSched_onlyStep_props A hne (Ca.writeSeq a) Ca hσ
  refine ⟨.abort a :: τ, fun c hc => ?_, ?_, ?_⟩
  · rcases List.mem_cons.1 hc with rfl | ht; · simp
    · rcases hprops.1 c ht with h | h | h <;> simp [h]
  · dsimp only [τ]; rw [execCfg_cons, ← simRel_outcome A a b _ hrel]; exact hx
  · dsimp only [τ]; rw [execCfg_cons, ← simRel_outcome A a b _ hrel]; exact hy

/-- **`Lemma 9` (`lem:bothLose`):** No reachable configuration `C` is strongly `{a, b}`-bivalent
with both `a` and `b` unaborted. -/
theorem lemma_bothLose (A : AbortableLEAlg n R S V) (hc : A.AbortableLECorrect)
    {C : Config n R S V} (hreach : A.Reachable C) {a b : Fin n} (hne : a ≠ b)
    (hf : FairTermFrom A C a b) (ha_unab : C.aborted a = false) (hb_unab : C.aborted b = false)
    (hsbv : StronglyBivalent A C a b) :
    ∃ τ : Schedule n, (∀ act ∈ τ, act = .step a ∨ act = .step b ∨ act = .abort a ∨
        act = .abort b) ∧
      A.outcome (A.execCfg C τ) a = some .notLeader ∧
      A.outcome (A.execCfg C τ) b = some .notLeader := by
  have hunh := bivalent_unhalted A hsbv.1
  set Ca := A.stepCfg C (.abort a); set Cb := A.stepCfg C (.abort b); set Cab := A.stepCfg Ca (.abort b)
  obtain ⟨σ₀, rfl⟩ := hreach
  have hreach_C : A.Reachable (A.execCfg A.initConfig σ₀) := ⟨σ₀, rfl⟩
  have hreach_Ca : A.Reachable Ca := ⟨σ₀ ++ [.abort a], by rw [execCfg_append, execCfg_cons, execCfg_nil]⟩
  have hreach_Cb : A.Reachable Cb := ⟨σ₀ ++ [.abort b], by rw [execCfg_append, execCfg_cons, execCfg_nil]⟩
  have hreach_Cab : A.Reachable Cab :=
    ⟨σ₀ ++ [.abort a, .abort b], by rw [execCfg_append, execCfg_cons, execCfg_cons, execCfg_nil]⟩
  have hCa_ab : Ca.aborted a = true := stepCfg_abort_aborted_self A _ a hunh.1
  have hCb_ab : Cb.aborted b = true := stepCfg_abort_aborted_self A _ b hunh.2
  have hCab_a : Cab.aborted a = true := A.aborted_preserved_step Ca a hCa_ab (.abort b)
  have hCab_b : Cab.aborted b = true := by
    rw [show Cab = A.stepCfg Cb (.abort a) from stepCfg_abort_comm A _ hne]
    exact A.aborted_preserved_step Cb b hCb_ab (.abort a)
  by_cases hll : outcomeVectors A Cab a b (.notLeader, .notLeader)
  · obtain ⟨σ, hσ, hx, hy⟩ := hll
    refine ⟨.abort a :: .abort b :: σ, fun c hc => ?_, hx, hy⟩
    rcases List.mem_cons.1 hc with rfl | hc1; · simp
    · rcases List.mem_cons.1 hc1 with rfl | hc2; · simp
      · rcases hσ c hc2 with h | h <;> simp [h]
  · have hrep : ∀ (p : Fin n) k, schedPrefix (fun _ => SchedAct.step p) k = List.replicate k (.step p) :=
      fun p k => by induction k with | zero => rfl | succ k ih => rw [schedPrefix_succ, List.replicate_succ', ih]
    obtain ⟨ka, hka⟩ := hc.boundedAborts Ca hreach_Ca a hCa_ab (fun _ => .step a) (fun m => ⟨m, le_rfl, rfl⟩)
    obtain ⟨kb, hkb⟩ := hc.boundedAborts Cb hreach_Cb b hCb_ab (fun _ => .step b) (fun m => ⟨m, le_rfl, rfl⟩)
    rw [hrep a ka] at hka; rw [hrep b kb] at hkb
    obtain ⟨x, hx⟩ := halted_outcome A hka; obtain ⟨y, hy⟩ := halted_outcome A hkb
    by_cases hxy : x = y
    · exfalso; subst hxy
      have hf_Cab : FairTermFrom A Cab a b :=
        fairTermFrom_exec A hf (τ := [.abort a, .abort b]) (fun c hc => by
          rcases List.mem_cons.1 hc with rfl | hc1; simp [schedProc]
          rw [List.mem_singleton.1 hc1]; simp [schedProc])
      have hind_b : IndistOn A {b} Finset.univ Cb Cab := by
        rw [show Cab = A.stepCfg Cb (.abort a) from stepCfg_abort_comm A _ hne]; exact indistOn_abort_other A Cb hne
      have he_a := (indistOn_exec A (indistOn_abort_other A Ca hne.symm) (σ := List.replicate ka (SchedAct.step a))
        (fun c hc => by rw [(List.mem_replicate.1 hc).2]; simp [schedProc])).1 a (Finset.mem_singleton_self a)
      have he_b := (indistOn_exec A hind_b (σ := List.replicate kb (SchedAct.step b))
        (fun c hc => by rw [(List.mem_replicate.1 hc).2]; simp [schedProc])).1 b (Finset.mem_singleton_self b)
      have hxa : A.outcome (A.execCfg Cab (List.replicate ka (.step a))) a = some x := by
        simpa [outcome, he_a.1] using hx
      have hyb : A.outcome (A.execCfg Cab (List.replicate kb (.step b))) b = some x := by
        simpa [outcome, he_b.1] using hy
      have ha_only : OnlyStep a b (List.replicate ka (.step a)) := fun c hc => Or.inl (List.mem_replicate.1 hc).2
      have hb_only : OnlyStep a b (List.replicate kb (.step b)) := fun c hc => Or.inr (List.mem_replicate.1 hc).2
      obtain ⟨σa, hσa, xa, ya, hxa1, hya1⟩ := fairTermFrom_extend A hf_Cab ha_only
      obtain ⟨σb, hσb, xb, yb, hxb1, hyb1⟩ := fairTermFrom_extend A hf_Cab hb_only
      rw [execCfg_append, (A.halted_preserved_exec _ a (outcome_halted A hxa) σa).2.2.2.2, hxa] at hxa1
      rw [execCfg_append, (A.halted_preserved_exec _ b (outcome_halted A hyb) σb).2.2.2.2, hyb] at hyb1
      cases hxa1; cases hyb1
      have hva : outcomeVectors A Cab a b (x, ya) :=
        ⟨List.replicate ka (.step a) ++ σa, fun c hc => by
          rcases List.mem_append.1 hc with h | h; exact ha_only c h; exact hσa c h,
          by rw [execCfg_append, (A.halted_preserved_exec _ a (outcome_halted A hxa) σa).2.2.2.2, hxa], hya1⟩
      have hvb : outcomeVectors A Cab a b (xb, x) :=
        ⟨List.replicate kb (.step b) ++ σb, fun c hc => by
          rcases List.mem_append.1 hc with h | h; exact hb_only c h; exact hσb c h,
          hxb1, by rw [execCfg_append, (A.halted_preserved_exec _ b (outcome_halted A hyb) σb).2.2.2.2, hyb]⟩
      have hno_ww : ¬ outcomeVectors A Cab a b (.leader, .leader) := by
        rintro ⟨σ, _, h1, h2⟩
        exact hne (hc.safety.won_unique (σ₀ ++ [.abort a, .abort b] ++ σ) a b
          (by simpa [execCfg_append, execCfg_cons, execCfg_nil] using h1)
          (by simpa [execCfg_append, execCfg_cons, execCfg_nil] using h2))
      have hbv_Cab : Bivalent A Cab a b := by
        cases x with
        | leader =>
            exact ⟨(by cases ya with | leader => exact absurd hva hno_ww | notLeader => rfl : ya = .notLeader) ▸ hva,
              (by cases xb with | leader => exact absurd hvb hno_ww | notLeader => rfl : xb = .notLeader) ▸ hvb,
              hno_ww, hll⟩
        | notLeader =>
            exact ⟨(by cases xb with | notLeader => exact absurd hvb hll | leader => rfl : xb = .leader) ▸ hvb,
              (by cases ya with | notLeader => exact absurd hva hll | leader => rfl : ya = .leader) ▸ hva,
              hno_ww, hll⟩
      obtain ⟨g, _, hg_io, hg_unh⟩ := lem_infinite_exec A hne hbv_Cab hf_Cab
      rcases hg_io with ha_io | hb_io
      · obtain ⟨t, ht⟩ := hc.boundedAborts Cab hreach_Cab a hCab_a g ha_io
        exact Bool.false_ne_true ((hg_unh t).1.symm.trans ht)
      · obtain ⟨t, ht⟩ := hc.boundedAborts Cab hreach_Cab b hCab_b g hb_io
        exact Bool.false_ne_true ((hg_unh t).2.symm.trans ht)
    · cases x with
      | leader => exact lemma_bothLose_case3 A hc hreach_C hne hf hunh.1 hb_unab hsbv.2.2 ⟨ka, hx⟩
      | notLeader =>
          cases y with
          | notLeader => exact absurd rfl hxy
          | leader =>
              obtain ⟨τ, hτ, hy', hx'⟩ := lemma_bothLose_case3 A hc hreach_C hne.symm
                (fairTermFrom_symm A hf) hunh.2 ha_unab hsbv.2.1 ⟨kb, hy⟩
              exact ⟨τ, fun c hc => by rcases hτ c hc with h | h | h | h <;> simp [h], hx', hy'⟩

end AbortableLEAlg
end PNP.EghbaliW18RoundReductionCore