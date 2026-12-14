/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Moore56SequentialMachineCore
import PNP.GM07SuccinctCellProbeCore
import PNP.IRT22AnonElectionModelCore
import PNP.IRT22RingSymmetryImpossibility
import PNP.IRT22RMWAlgorithmsAndBezoutTheorem

/-!
# Tight Space-Characterization Atlas for Fully Anonymous Shared-Memory Election (IRT22)

Unified master atlas, Appendix A single-register Algorithm 3, kernel-checked witnesses and
falsifications, and cross-domain bridges to sequential-machine indistinguishable traces
(`PNP.Moore56SequentialMachineCore`) and cell-probe memory relabeling / monotone space lower
bounds (`PNP.GM07SuccinctCellProbeCore`) for:
- Damien Imbs, Michel Raynal, and Gadi Taubenfeld, *Election in Fully Anonymous Shared Memory
  Systems: Tight Space Bounds and Algorithms*, *SIROCCO 2022*, LNCS Vol. 13298,
  `https://doi.org/10.1007/978-3-031-09993-9_10` (full version:
  `https://doi.org/10.48550/arXiv.2203.02988`).

## Contents

1. **Appendix A — Single-Register Algorithm 3 (`m = 1`, Section 1):**
   - Exact `min(|P|, d)` elected leaders under arbitrary nonempty participation `P`, solving both
     non-mandatory `d`-election and mandatory exact `d`-election in a single RMW register.
2. **Kernel-Checked Witnesses and Errata Falsifications (Section 2):**
   - Concrete membership/non-membership witnesses for `M(n, d)`.
   - Explicit reachable asynchronous execution of Algorithm 1 on `(n = 5, d = 1, m = 7 ∈ M(5, 1))`
     driving four distinct processes (`0, 1, 2, 4`) to round `3`, refuting the literal cumulative
     wording of Lemma 1 while confirming the repaired instantaneous bound `algo1_repaired_lemma1`.
   - Concrete collisions/asymmetries of the naive ring spacing `δ = gcd(m, k)` vs. the repaired
     spacing `m / δ`.
   - Minimal strictly positive Bézout witnesses (`posBezoutU`, `posBezoutV`) avoiding `v = 0`.
   - Concrete round-cap witness refuting the off-by-1 wording of literal Lemma 3 at `(3, 2, 2)`.
   - Concrete finite executions of Algorithms 2 and 3.
3. **Cross-Domain Anchor Bridges (Section 3):**
   - `Moore56` sequential-machine trace bridge (`symMooreMach`, `MooreMach.run_append`,
     `MooreMach.outTrace`, and lock-step RW output constancy).
   - `GM07` cell-probe relabeling bridge (`CellProbeTree.relabel`) and non-monotone arithmetic
     space contrast (`m = 1` solvable, `m = 2` impossible, `m = 3` solvable for `(n = 2, d = 1)`)
     against monotone cell-probe capacity (`SuccinctDS.card_le_mem_card`, `two_pow_log2_le`).
4. **Master Space-Characterization Atlas (Section 4):**
   - `IRT22AnonElectionSpacePackage` and `irt22_anon_election_space_atlas` packaging all four
     rows of Table 1 (`Theorems 1–8`, `Lemmas 1–3`, `Corollaries 1–2`, `Algorithms 1–3`).
-/

set_option autoImplicit false

namespace PNP.IRT22AnonElectionSpaceAtlas

open PNP.Moore56SequentialMachineCore
open PNP.GM07SuccinctCellProbeCore
open PNP.IRT22AnonElectionModelCore
open PNP.IRT22RingSymmetryImpossibility
open PNP.IRT22RMWAlgorithmsAndBezoutTheorem

/-! ## Section 1: Appendix A — Single-Register Algorithm 3 (`m = 1`) -/

/-- Local state of an anonymous process executing Appendix A Algorithm 3 on a single RMW
register (`m = 1`). -/
inductive Algo3State
  | read
  | tryCas (seen : ℕ)
  | leader
  | notLeader
  deriving DecidableEq, Repr

/-- Single atomic action of Algorithm 3 (Appendix A, Figure 4). -/
def algo3Step (d : ℕ) : Algo3State → RMWAction 1 Algo3State ℕ
  | .leader => .done .leader
  | .notLeader => .done .notLeader
  | .read =>
      .memOp 0 .read (fun out =>
        match out with
        | .readVal v => if d ≤ v then .notLeader else .tryCas v
        | _ => .read)
  | .tryCas seen =>
      .memOp 0 (.cas seen (seen + 1)) (fun out =>
        match out with
        | .casRes true => .leader
        | _ => .read)

/-- Algorithm 3 packaged as a single-register (`m = 1`) fully anonymous RMW algorithm. -/
def algo3 (d : ℕ) : AnonRMWAlgo 1 Algo3State ℕ where
  initState := .read
  initVal := 0
  step := algo3Step d

/-- Definitional step accessor for Algorithm 3. -/
private theorem algo3_step_eq (d : ℕ) : (algo3 d).step = algo3Step d := rfl

/-- Decision characterization for Algorithm 3. -/
theorem algo3_decision_eq_leader (d : ℕ) (s : Algo3State) :
    (algo3 d).decision s = some .leader ↔ s = .leader := by
  cases s <;> simp [AnonRMWAlgo.decision, algo3, algo3Step, RMWAction.decision?]

/-- Termination characterization for Algorithm 3. -/
theorem algo3_decision_isSome (d : ℕ) (s : Algo3State) :
    ((algo3 d).decision s).isSome ↔ s = .leader ∨ s = .notLeader := by
  cases s <;> simp [AnonRMWAlgo.decision, algo3, algo3Step, RMWAction.decision?]

/-- Inductive invariant for Algorithm 3 on participating set `P`. -/
structure Algo3Inv {n : ℕ} (d : ℕ) (P : Finset (Fin n))
    (cfg : SysCfg n 1 Algo3State ℕ) : Prop where
  -- The single register value equals the exact number of elected leaders in `P`.
  mem_eq_leaders : cfg.mem 0 = electedCount P (algo3 d).decision cfg
  -- The single register never exceeds `d`.
  mem_le_d : cfg.mem 0 ≤ d
  -- Non-participating processes remain in `.read`.
  outside_read : ∀ p, p ∉ P → cfg.proc p = .read
  -- Every `.tryCas seen` state has `seen < d`.
  tryCas_lt : ∀ p seen, cfg.proc p = .tryCas seen → seen < d
  -- Any `.notLeader` implies the register has already reached `d`.
  notLeader_full : ∀ p, cfg.proc p = .notLeader → cfg.mem 0 = d

/-- `Algo3Inv` holds at every step `t` of any execution of Algorithm 3 on `P`. -/
theorem algo3Inv_exec {n d : ℕ} {P : Finset (Fin n)} (perms : MemPerms n 1)
    {sched : ℕ → Fin n} (hP : ∀ t, sched t ∈ P) (t : ℕ) :
    Algo3Inv d P (execAnon (algo3 d) perms sched t) := by
  induction t with
  | zero =>
      refine
        { mem_eq_leaders := by
            unfold electedCount electedSet
            have hempty : P.filter (fun p : Fin n =>
                (algo3 d).decision ((execAnon (algo3 d) perms sched 0).proc p) = some .leader) =
                  ∅ := by
              ext p
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
                algo3_decision_eq_leader]
              intro _; simp [execAnon, execSym, initSymCfg, AnonRMWAlgo.toSymRMWAlgo, algo3]
            rw [hempty, Finset.card_empty]; rfl
          mem_le_d := Nat.zero_le d
          outside_read := fun _ _ => rfl
          tryCas_lt := fun _ _ h => by
            simp [execAnon, execSym, initSymCfg, AnonRMWAlgo.toSymRMWAlgo, algo3] at h
          notLeader_full := fun _ h => by
            simp [execAnon, execSym, initSymCfg, AnonRMWAlgo.toSymRMWAlgo, algo3] at h }
  | succ t ih =>
      rw [execAnon_succ, stepAnonCfg_eq]
      set p := sched t
      have hpP : p ∈ P := hP t
      set cfg := execAnon (algo3 d) perms sched t
      have hperm0 : perms p 0 = 0 := Subsingleton.elim _ _
      cases hst : cfg.proc p with
      | leader => simpa [algo3_step_eq, algo3Step, hst] using ih
      | notLeader => simpa [algo3_step_eq, algo3Step, hst] using ih
      | read =>
          simp only [algo3_step_eq, algo3Step, hperm0, applyRMW, Function.update_eq_self]
          by_cases hge : d ≤ cfg.mem 0
          · simp only [hge, ite_true]
            have hL : electedCount P (algo3 d).decision
                  ⟨cfg.mem, Function.update cfg.proc p .notLeader⟩ =
                electedCount P (algo3 d).decision cfg := by
              unfold electedCount electedSet; congr 1; ext q
              by_cases hqp : q = p
              · subst hqp; simp [Function.update, algo3_decision_eq_leader, hst]
              · simp [Function.update, hqp]
            exact ⟨by rw [hL]; exact ih.mem_eq_leaders, ih.mem_le_d,
              fun q hq => by
                have hqp : q ≠ p := fun h => hq (h ▸ hpP)
                simpa [Function.update, hqp] using ih.outside_read q hq,
              fun q s hq => by
                by_cases hqp : q = p
                · subst hqp; simp [Function.update] at hq
                · exact ih.tryCas_lt q s (by simpa [Function.update, hqp] using hq),
              fun q hq => by
                by_cases hqp : q = p
                · have := ih.mem_le_d; dsimp only; omega
                · exact ih.notLeader_full q (by simpa [Function.update, hqp] using hq)⟩
          · simp only [hge, ite_false]
            have hL : electedCount P (algo3 d).decision
                  ⟨cfg.mem, Function.update cfg.proc p (.tryCas (cfg.mem 0))⟩ =
                electedCount P (algo3 d).decision cfg := by
              unfold electedCount electedSet; congr 1; ext q
              by_cases hqp : q = p
              · subst hqp; simp [Function.update, algo3_decision_eq_leader, hst]
              · simp [Function.update, hqp]
            exact ⟨by rw [hL]; exact ih.mem_eq_leaders, ih.mem_le_d,
              fun q hq => by
                have hqp : q ≠ p := fun h => hq (h ▸ hpP)
                simpa [Function.update, hqp] using ih.outside_read q hq,
              fun q s hq => by
                by_cases hqp : q = p
                · subst hqp; simp only [Function.update_self, Algo3State.tryCas.injEq] at hq; omega
                · exact ih.tryCas_lt q s (by simpa [Function.update, hqp] using hq),
              fun q hq => by
                by_cases hqp : q = p
                · subst hqp; simp [Function.update] at hq
                · exact ih.notLeader_full q (by simpa [Function.update, hqp] using hq)⟩
      | tryCas seen =>
          have hlt := ih.tryCas_lt p seen hst
          simp only [algo3_step_eq, algo3Step, hperm0, applyRMW]
          by_cases hcas : cfg.mem 0 = seen
          · simp only [hcas, ite_true]
            have hL : electedCount P (algo3 d).decision
                  ⟨Function.update cfg.mem 0 (seen + 1), Function.update cfg.proc p .leader⟩ =
                electedCount P (algo3 d).decision cfg + 1 := by
              unfold electedCount electedSet
              have hset : P.filter (fun q : Fin n =>
                    (algo3 d).decision (Function.update cfg.proc p .leader q) = some .leader) =
                  insert p (P.filter (fun q : Fin n =>
                    (algo3 d).decision (cfg.proc q) = some .leader)) := by
                ext q; simp only [Finset.mem_filter, Finset.mem_insert, algo3_decision_eq_leader]
                by_cases hqp : q = p
                · subst hqp; simp [Function.update, hpP]
                · simp [Function.update, hqp]
              have hnotm : p ∉ P.filter (fun q : Fin n =>
                  (algo3 d).decision (cfg.proc q) = some .leader) := by
                simp [algo3_decision_eq_leader, hst]
              rw [hset, Finset.card_insert_of_notMem hnotm]
            exact ⟨by simp only [Function.update_self, hL, ← ih.mem_eq_leaders, hcas],
              by simp only [Function.update_self]; omega,
              fun q hq => by
                have hqp : q ≠ p := fun h => hq (h ▸ hpP)
                simpa [Function.update, hqp] using ih.outside_read q hq,
              fun q s hq => by
                by_cases hqp : q = p
                · subst hqp; simp [Function.update] at hq
                · exact ih.tryCas_lt q s (by simpa [Function.update, hqp] using hq),
              fun q hq => by
                by_cases hqp : q = p
                · subst hqp; simp [Function.update] at hq
                · have hf := ih.notLeader_full q (by simpa [Function.update, hqp] using hq); omega⟩
          · simp only [hcas, ite_false, Function.update_eq_self]
            have hL : electedCount P (algo3 d).decision
                  ⟨cfg.mem, Function.update cfg.proc p .read⟩ =
                electedCount P (algo3 d).decision cfg := by
              unfold electedCount electedSet; congr 1; ext q
              by_cases hqp : q = p
              · subst hqp; simp [Function.update, algo3_decision_eq_leader, hst]
              · simp [Function.update, hqp]
            exact ⟨by rw [hL]; exact ih.mem_eq_leaders, ih.mem_le_d,
              fun q hq => by
                have hqp : q ≠ p := fun h => hq (h ▸ hpP)
                simpa [Function.update, hqp] using ih.outside_read q hq,
              fun q s hq => by
                by_cases hqp : q = p
                · subst hqp; simp [Function.update] at hq
                · exact ih.tryCas_lt q s (by simpa [Function.update, hqp] using hq),
              fun q hq => by
                by_cases hqp : q = p
                · subst hqp; simp [Function.update] at hq
                · exact ih.notLeader_full q (by simpa [Function.update, hqp] using hq)⟩

/-- **Appendix A Exactness & Fair Termination of Algorithm 3 (`m = 1`):**
For any participating subset `P : Finset (Fin n)`, any memory permutation, and any fair
schedule on `P`, Algorithm 3 terminates with exactly `min P.card d` elected leaders. -/
theorem irt22_appendixA_algo3_exact_min {n d : ℕ} (P : Finset (Fin n)) (perms : MemPerms n 1)
    (sched : ℕ → Fin n) (hfair : IsFairSchedule P sched) :
    ∃ T : ℕ, TerminatedOn P (algo3 d).decision (execAnon (algo3 d) perms sched T) ∧
      electedCount P (algo3 d).decision (execAnon (algo3 d) perms sched T) = min P.card d := by
  classical
  have hmono : ∀ t,
      (execAnon (algo3 d) perms sched t).mem 0 ≤ (execAnon (algo3 d) perms sched (t + 1)).mem 0 := by
    intro t
    rw [execAnon_succ, stepAnonCfg_eq]
    set p := sched t
    set cfg := execAnon (algo3 d) perms sched t
    have hperm0 : perms p 0 = 0 := Subsingleton.elim _ _
    cases hst : cfg.proc p with
    | leader => simp [algo3_step_eq, algo3Step]
    | notLeader => simp [algo3_step_eq, algo3Step]
    | read => simp [algo3_step_eq, algo3Step, hperm0, applyRMW, Function.update_eq_self]
    | tryCas s =>
        simp only [algo3_step_eq, algo3Step, hperm0, applyRMW]
        by_cases hcas : cfg.mem 0 = s
        · simp [hcas, Function.update]
        · simp [hcas]
  obtain ⟨T, hstab⟩ := exists_stabilize_of_monotone_le d
    (fun t => (execAnon (algo3 d) perms sched t).mem 0) hmono
    (fun t => (algo3Inv_exec (d := d) perms hfair.1 t).mem_le_d)
  have hterm_each : ∀ p ∈ P, ∃ t ≥ T,
      ((algo3 d).decision ((execAnon (algo3 d) perms sched t).proc p)).isSome := by
    intro p hp
    have hperm0 : perms p 0 = 0 := Subsingleton.elim _ _
    have hreach_read : ∃ t₁ ≥ T,
        ((algo3 d).decision ((execAnon (algo3 d) perms sched t₁).proc p)).isSome ∨
        (execAnon (algo3 d) perms sched t₁).proc p = .read := by
      cases hst : (execAnon (algo3 d) perms sched T).proc p with
      | leader => exact ⟨T, le_refl _, Or.inl ((algo3_decision_isSome d _).mpr (Or.inl hst))⟩
      | notLeader => exact ⟨T, le_refl _, Or.inl ((algo3_decision_isSome d _).mpr (Or.inr hst))⟩
      | read => exact ⟨T, le_refl _, Or.inr hst⟩
      | tryCas s =>
          obtain ⟨t₁, ht₁, hst₁, hun₁⟩ := exists_next_step_of_fair hfair hp T
          have hpeq := execAnon_proc_eq_of_unscheduled (algo3 d) perms sched p ht₁ hun₁
          refine ⟨t₁ + 1, by omega, ?_⟩
          rw [execAnon_succ, hst₁, stepAnonCfg_eq, hpeq]
          by_cases hcas : (execAnon (algo3 d) perms sched t₁).mem 0 = s
          · left; rw [algo3_decision_isSome]; left
            simp only [algo3_step_eq, algo3Step, hst, hperm0, applyRMW, hcas, ite_true,
              Function.update_self]
          · right
            simp only [algo3_step_eq, algo3Step, hst, hperm0, applyRMW, hcas, ite_false,
              Function.update_self]
    obtain ⟨t₁, ht₁, hdone | hread⟩ := hreach_read
    · exact ⟨t₁, ht₁, hdone⟩
    · obtain ⟨t₂, ht₂, hst₂, hun₂⟩ := exists_next_step_of_fair hfair hp t₁
      have hpeq₂ := execAnon_proc_eq_of_unscheduled (algo3 d) perms sched p ht₂ hun₂
      have hm₂ := hstab t₂ (by omega)
      by_cases hge : d ≤ (execAnon (algo3 d) perms sched T).mem 0
      · refine ⟨t₂ + 1, by omega, ?_⟩
        rw [algo3_decision_isSome, execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂]
        right
        simp only [algo3_step_eq, algo3Step, hread, hperm0, applyRMW, hm₂, hge, ite_true,
          Function.update_self]
      · exfalso
        have htc : (execAnon (algo3 d) perms sched (t₂ + 1)).proc p =
            .tryCas ((execAnon (algo3 d) perms sched T).mem 0) := by
          rw [execAnon_succ, hst₂, stepAnonCfg_eq, hpeq₂]
          simp only [algo3_step_eq, algo3Step, hread, hperm0, applyRMW, hm₂, hge, ite_false,
            Function.update_self]
        obtain ⟨t₃, ht₃, hst₃, hun₃⟩ := exists_next_step_of_fair hfair hp (t₂ + 1)
        have hpeq₃ := execAnon_proc_eq_of_unscheduled (algo3 d) perms sched p ht₃ hun₃
        have hm₃ := hstab t₃ (by omega)
        have hm₃' := hstab (t₃ + 1) (by omega)
        have hinc : (execAnon (algo3 d) perms sched (t₃ + 1)).mem 0 =
            (execAnon (algo3 d) perms sched T).mem 0 + 1 := by
          rw [execAnon_succ, hst₃, stepAnonCfg_eq, hpeq₃]
          simp only [algo3_step_eq, algo3Step, htc, hperm0, applyRMW, hm₃, ite_true,
            Function.update_self]
        rw [hm₃'] at hinc; omega
  let f : Fin n → ℕ := fun p => if hp : p ∈ P then Classical.choose (hterm_each p hp) else T
  let Tmax := P.sup f
  have hterm_max : TerminatedOn P (algo3 d).decision (execAnon (algo3 d) perms sched Tmax) := by
    intro p hp
    have hfp_le : f p ≤ Tmax := Finset.le_sup hp
    have hspec := Classical.choose_spec (hterm_each p hp)
    have hfp_eq : f p = Classical.choose (hterm_each p hp) := by simp [f, hp]
    have hstab_p := execSym_proc_stable_of_terminated ((algo3 d).toSymRMWAlgo n) perms sched {p}
      (hfp_eq ▸ hfp_le) (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hspec.2)
      p (Finset.mem_singleton_self p)
    change ((algo3 d).decision ((execSym ((algo3 d).toSymRMWAlgo n) perms sched Tmax).proc p)).isSome
    rw [hstab_p]; exact hspec.2
  have hinvM := algo3Inv_exec (d := d) perms hfair.1 Tmax
  have hle_P : electedCount P (algo3 d).decision (execAnon (algo3 d) perms sched Tmax) ≤ P.card :=
    Finset.card_filter_le _ _
  have hle_d : electedCount P (algo3 d).decision (execAnon (algo3 d) perms sched Tmax) ≤ d := by
    rw [← hinvM.mem_eq_leaders]; exact hinvM.mem_le_d
  refine ⟨Tmax, hterm_max, ?_⟩
  by_cases hnl : ∃ p ∈ P, (execAnon (algo3 d) perms sched Tmax).proc p = .notLeader
  · obtain ⟨p, _, hpnl⟩ := hnl
    have hd_eq : electedCount P (algo3 d).decision (execAnon (algo3 d) perms sched Tmax) = d := by
      rw [← hinvM.mem_eq_leaders]; exact hinvM.notLeader_full p hpnl
    omega
  · push Not at hnl
    have hall_lead : electedSet P (algo3 d).decision (execAnon (algo3 d) perms sched Tmax) = P := by
      ext p
      simp only [electedSet, Finset.mem_filter, algo3_decision_eq_leader, and_iff_left_iff_imp]
      intro hp
      rcases (algo3_decision_isSome d _).mp (hterm_max p hp) with h1 | h2
      · exact h1
      · exact False.elim (hnl p hp h2)
    have hP_eq : electedCount P (algo3 d).decision (execAnon (algo3 d) perms sched Tmax) = P.card := by
      unfold electedCount; rw [hall_lead]
    omega

/-- **Appendix A Corollary 1:** Single-register Algorithm 3 solves non-mandatory `d`-election
for all `n ≥ 1` and `d ≥ 1`. -/
theorem irt22_appendixA_algo3_solves_nonmandatory {n d : ℕ} (hd : 1 ≤ d) :
    AnonSolvesNonMandatoryDElection n d (algo3 d) := by
  intro P hPne perms sched hfair
  obtain ⟨T, hterm, heq⟩ := irt22_appendixA_algo3_exact_min P perms sched hfair
  have hPpos : 1 ≤ P.card := Finset.card_pos.mpr hPne
  exact ⟨T, hterm, le_trans (le_min hPpos hd) (le_of_eq heq.symm),
    le_trans (le_of_eq heq) (min_le_right _ _)⟩

/-- **Appendix A Corollary 2:** Single-register Algorithm 3 solves mandatory exact `d`-election
for all `1 ≤ d ≤ n`. -/
theorem irt22_appendixA_algo3_solves_mandatory_exact {n d : ℕ} (hdn : d ≤ n) :
    AnonSolvesMandatoryExactDElection n d (algo3 d) := by
  intro perms sched hfair
  obtain ⟨T, hterm, heq⟩ := irt22_appendixA_algo3_exact_min Finset.univ perms sched hfair
  rw [Finset.card_univ, Fintype.card_fin] at heq
  exact ⟨T, hterm, heq.trans (min_eq_right hdn)⟩

/-! ## Section 2: Kernel-Checked Witnesses and Errata Falsifications -/

/-- Helper schedule block: run process `p` for `k` consecutive steps. -/
private def repProc {n : ℕ} (p : Fin n) (k : ℕ) : List (Fin n) :=
  List.replicate k p

/-- Schedule-concatenation law for `runAnonList`. -/
private theorem runAnonList_append {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : AnonRMWAlgo m S V) (perms : MemPerms n m) (cfg : SysCfg n m S V)
    (u v : List (Fin n)) :
    runAnonList A perms cfg (u ++ v) = runAnonList A perms (runAnonList A perms cfg u) v := by
  induction u generalizing cfg with
  | nil => rfl
  | cons a u ih => exact ih _

/-- Reachable schedule prefix of Algorithm 1 on `(n = 5, d = 1, m = 7 ∈ M(5, 1))` driving
processes `0, 1, 2` to round `3` (`3` withdraws in round `1`). -/
def algo1Counterex517Prefix1 : List (Fin 5) :=
  repProc 0 13 ++ repProc 1 15 ++ repProc 2 17 ++ repProc 3 17 ++
  repProc 0 7 ++ repProc 1 5 ++ repProc 2 3 ++ repProc 3 10 ++
  repProc 0 9 ++ repProc 1 9 ++ repProc 2 9 ++
  repProc 0 11 ++ repProc 1 10 ++ repProc 2 10

/-- Continuation of `algo1Counterex517Prefix1`: `1, 2` withdraw in round `3` freeing
`{2, 3, 4, 5}`, and latecomer `4` acquires `{2, 3, 4, 5}` and reaches round `3`. -/
def algo1Counterex517Prefix2 : List (Fin 5) :=
  algo1Counterex517Prefix1 ++
  repProc 0 8 ++ repProc 1 8 ++ repProc 2 8 ++
  repProc 1 8 ++ repProc 2 8 ++ repProc 1 9 ++ repProc 2 9 ++ repProc 4 41

/-- Flat configuration constructor for `(n = 5, m = 7)` checkpoint verification. -/
private def mkCfg57 (m0 m1 m2 m3 m4 m5 m6 : ℕ) (p0 p1 p2 p3 p4 : Algo1State 7) :
    SysCfg 5 7 (Algo1State 7) ℕ :=
  ⟨fun i => match i.val with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | 5 => m5 | _ => m6,
   fun p => match p.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4⟩

/-- Extensionality helper for `(n = 5, m = 7)` configurations of Algorithm 1. -/
private theorem sysCfg57_ext {c₁ c₂ : SysCfg 5 7 (Algo1State 7) ℕ}
    (hm : ∀ i : Fin 7, c₁.mem i = c₂.mem i)
    (hp : ∀ p : Fin 5, (c₁.proc p).phase = (c₂.proc p).phase ∧
      (c₁.proc p).round = (c₂.proc p).round ∧
      (∀ j : Fin 7, (c₁.proc p).myview j = (c₂.proc p).myview j) ∧
      (c₁.proc p).counter = (c₂.proc p).counter) : c₁ = c₂ := by
  cases c₁ with | mk mem₁ proc₁ =>
  cases c₂ with | mk mem₂ proc₂ =>
  congr 1
  · funext i; exact hm i
  · funext p
    obtain ⟨h1, h2, h3, h4⟩ := hp p
    dsimp only at h1 h2 h3 h4
    cases hp1 : proc₁ p; cases hp2 : proc₂ p
    rw [hp1, hp2] at h1 h2 h3 h4
    congr 1; funext j; exact h3 j

/-- **Explicit Falsification of Literal Lemma 1 (`(n = 5, d = 1, m = 7 ∈ M(5, 1))`):**
Although `7 ∈ M(5, 1)`, there exists a reachable asynchronous run of Algorithm 1 in which four
distinct processes (`0, 1, 2, 4`) all execute round `3`, strictly exceeding `n - 3 + 1 = 3`
(while `algo1_repaired_lemma1` holds at every step). -/
theorem algo1_literal_lemma1_falsified_5_1_7 :
    inMSet 5 1 7 ∧
    let cfg1 := runAnonList (algo1 5 1 7) (idMemPerms 5 7)
      (initAnonCfg 5 (algo1 5 1 7)) algo1Counterex517Prefix1
    let cfg2 := runAnonList (algo1 5 1 7) (idMemPerms 5 7)
      (initAnonCfg 5 (algo1 5 1 7)) algo1Counterex517Prefix2
    (cfg1.proc 0).round = 3 ∧ (cfg1.proc 1).round = 3 ∧
    (cfg1.proc 2).round = 3 ∧ (cfg2.proc 4).round = 3 ∧
    ({(0 : Fin 5), 1, 2, 4} : Finset (Fin 5)).card > 5 - 3 + 1 := by
  let A := algo1 5 1 7
  let ps := idMemPerms 5 7
  let v0 : Fin 7 → Bool := fun _ => false
  let v01 : Fin 7 → Bool := fun j => j.val == 0 || j.val == 1
  let v23 : Fin 7 → Bool := fun j => j.val == 2 || j.val == 3
  let v45 : Fin 7 → Bool := fun j => j.val == 4 || j.val == 5
  let v6 : Fin 7 → Bool := fun j => j.val == 6
  let v016 : Fin 7 → Bool := fun j => j.val == 0 || j.val == 1 || j.val == 6
  let v2345 : Fin 7 → Bool := fun j => j.val == 2 || j.val == 3 || j.val == 4 || j.val == 5
  let c1 := mkCfg57 1 1 1 1 0 0 0 ⟨.scanRead 2, 1, v01, 2⟩ ⟨.scanRead 4, 1, v23, 2⟩
    ⟨.inc, 0, v0, 0⟩ ⟨.inc, 0, v0, 0⟩ ⟨.inc, 0, v0, 0⟩
  let c1b := mkCfg57 1 1 1 1 1 1 0 ⟨.scanRead 2, 1, v01, 2⟩ ⟨.scanRead 4, 1, v23, 2⟩
    ⟨.scanRead 6, 1, v45, 2⟩ ⟨.inc, 0, v0, 0⟩ ⟨.inc, 0, v0, 0⟩
  let c2 := mkCfg57 1 1 1 1 1 1 1 ⟨.scanRead 2, 1, v01, 2⟩ ⟨.scanRead 4, 1, v23, 2⟩
    ⟨.scanRead 6, 1, v45, 2⟩ ⟨.scanRead 7, 1, v6, 1⟩ ⟨.inc, 0, v0, 0⟩
  let c3 := mkCfg57 1 1 1 1 1 1 0 ⟨.inc, 1, v01, 2⟩ ⟨.inc, 1, v23, 2⟩
    ⟨.inc, 1, v45, 2⟩ ⟨.notLeader, 1, v0, 0⟩ ⟨.inc, 0, v0, 0⟩
  let c4 := mkCfg57 2 2 2 2 2 2 0 ⟨.scanRead 0, 2, v01, 2⟩ ⟨.scanRead 0, 2, v23, 2⟩
    ⟨.scanRead 0, 2, v45, 2⟩ ⟨.notLeader, 1, v0, 0⟩ ⟨.inc, 0, v0, 0⟩
  let c5 := mkCfg57 2 2 2 2 2 2 2 ⟨.writeOwned 0, 3, v016, 3⟩ ⟨.writeOwned 0, 3, v23, 2⟩
    ⟨.writeOwned 0, 3, v45, 2⟩ ⟨.notLeader, 1, v0, 0⟩ ⟨.inc, 0, v0, 0⟩
  let c6 := mkCfg57 3 3 3 3 3 3 3 ⟨.scanRead 0, 3, v016, 3⟩ ⟨.scanRead 0, 3, v23, 2⟩
    ⟨.scanRead 0, 3, v45, 2⟩ ⟨.notLeader, 1, v0, 0⟩ ⟨.inc, 0, v0, 0⟩
  let c6b := mkCfg57 3 3 3 3 3 3 3 ⟨.scanRead 0, 3, v016, 3⟩ ⟨.check, 3, v23, 2⟩
    ⟨.check, 3, v45, 2⟩ ⟨.notLeader, 1, v0, 0⟩ ⟨.inc, 0, v0, 0⟩
  let c7 := mkCfg57 3 3 0 0 0 0 3 ⟨.scanRead 0, 3, v016, 3⟩ ⟨.notLeader, 3, v0, 0⟩
    ⟨.notLeader, 3, v0, 0⟩ ⟨.notLeader, 1, v0, 0⟩ ⟨.inc, 0, v0, 0⟩
  let c8 := mkCfg57 3 3 1 1 1 1 3 ⟨.scanRead 0, 3, v016, 3⟩ ⟨.notLeader, 3, v0, 0⟩
    ⟨.notLeader, 3, v0, 0⟩ ⟨.notLeader, 1, v0, 0⟩ ⟨.check, 1, v2345, 4⟩
  let c9 := mkCfg57 3 3 2 2 2 2 3 ⟨.scanRead 0, 3, v016, 3⟩ ⟨.notLeader, 3, v0, 0⟩
    ⟨.notLeader, 3, v0, 0⟩ ⟨.notLeader, 1, v0, 0⟩ ⟨.writeOwned 0, 3, v2345, 4⟩
  have h1 : runAnonList A ps (initAnonCfg 5 A) (repProc 0 13 ++ repProc 1 15) = c1 := by
    apply sysCfg57_ext <;> decide
  have h1b : runAnonList A ps c1 (repProc 2 17) = c1b := by apply sysCfg57_ext <;> decide
  have h2 : runAnonList A ps c1b (repProc 3 17) = c2 := by apply sysCfg57_ext <;> decide
  have h3 : runAnonList A ps c2 (repProc 0 7 ++ repProc 1 5 ++ repProc 2 3 ++ repProc 3 10) = c3 := by
    apply sysCfg57_ext <;> decide
  have h4 : runAnonList A ps c3 (repProc 0 9 ++ repProc 1 9 ++ repProc 2 9) = c4 := by
    apply sysCfg57_ext <;> decide
  have h5 : runAnonList A ps c4 (repProc 0 11 ++ repProc 1 10 ++ repProc 2 10) = c5 := by
    apply sysCfg57_ext <;> decide
  have h6 : runAnonList A ps c5 (repProc 0 8 ++ repProc 1 8 ++ repProc 2 8) = c6 := by
    apply sysCfg57_ext <;> decide
  have h6b : runAnonList A ps c6 (repProc 1 8 ++ repProc 2 8) = c6b := by
    apply sysCfg57_ext <;> decide
  have h7 : runAnonList A ps c6b (repProc 1 9 ++ repProc 2 9) = c7 := by
    apply sysCfg57_ext <;> decide
  have h8 : runAnonList A ps c7 (repProc 4 21) = c8 := by apply sysCfg57_ext <;> decide
  have h9 : runAnonList A ps c8 (repProc 4 20) = c9 := by apply sysCfg57_ext <;> decide
  have hP1 : runAnonList (algo1 5 1 7) (idMemPerms 5 7)
      (initAnonCfg 5 (algo1 5 1 7)) algo1Counterex517Prefix1 = c5 := by
    let b1 := repProc (0 : Fin 5) 13 ++ repProc 1 15
    let b1b := repProc (2 : Fin 5) 17
    let b2 := repProc (3 : Fin 5) 17
    let b3 := repProc (0 : Fin 5) 7 ++ repProc 1 5 ++ repProc 2 3 ++ repProc 3 10
    let b4 := repProc (0 : Fin 5) 9 ++ repProc 1 9 ++ repProc 2 9
    let b5 := repProc (0 : Fin 5) 11 ++ repProc 1 10 ++ repProc 2 10
    have hsplit : algo1Counterex517Prefix1 = ((((b1 ++ b1b) ++ b2) ++ b3) ++ b4) ++ b5 := by
      simp [algo1Counterex517Prefix1, b1, b1b, b2, b3, b4, b5, List.append_assoc]
    rw [hsplit,
      runAnonList_append A ps _ _ b5,
      runAnonList_append A ps _ _ b4,
      runAnonList_append A ps _ _ b3,
      runAnonList_append A ps _ _ b2,
      runAnonList_append A ps _ _ b1b]
    rw [show runAnonList A ps (initAnonCfg 5 A) b1 = c1 from h1]
    rw [show runAnonList A ps c1 b1b = c1b from h1b]
    rw [show runAnonList A ps c1b b2 = c2 from h2]
    rw [show runAnonList A ps c2 b3 = c3 from h3]
    rw [show runAnonList A ps c3 b4 = c4 from h4]
    exact h5
  have hP2 : runAnonList (algo1 5 1 7) (idMemPerms 5 7)
      (initAnonCfg 5 (algo1 5 1 7)) algo1Counterex517Prefix2 = c9 := by
    let b6 := repProc (0 : Fin 5) 8 ++ repProc 1 8 ++ repProc 2 8
    let b6b := repProc (1 : Fin 5) 8 ++ repProc 2 8
    let b7 := repProc (1 : Fin 5) 9 ++ repProc 2 9
    let b8 := repProc (4 : Fin 5) 21
    let b9 := repProc (4 : Fin 5) 20
    have hsplit : algo1Counterex517Prefix2 =
        ((((algo1Counterex517Prefix1 ++ b6) ++ b6b) ++ b7) ++ b8) ++ b9 := by
      have h41 : repProc (4 : Fin 5) 41 = b8 ++ b9 := by simp [b8, b9, repProc]
      simp [algo1Counterex517Prefix2, b6, b6b, b7, h41, List.append_assoc]
    rw [hsplit,
      runAnonList_append A ps _ _ b9,
      runAnonList_append A ps _ _ b8,
      runAnonList_append A ps _ _ b7,
      runAnonList_append A ps _ _ b6b,
      runAnonList_append A ps _ _ b6,
      hP1]
    rw [show runAnonList A ps c5 b6 = c6 from h6]
    rw [show runAnonList A ps c6 b6b = c6b from h6b]
    rw [show runAnonList A ps c6b b7 = c7 from h7]
    rw [show runAnonList A ps c7 b8 = c8 from h8]
    exact h9
  refine ⟨by decide, ?_, ?_, ?_, ?_, by decide⟩
  · rw [hP1]; rfl
  · rw [hP1]; rfl
  · rw [hP1]; rfl
  · rw [hP2]; rfl

/-- Kernel-checked small-parameter membership and non-membership witnesses for `M(n, d)`. -/
theorem irt22_witness_mset_values :
    inMSet 5 1 7 ∧ ¬ inMSet 2 1 2 ∧ inMSet 2 1 1 ∧ inMSet 2 1 3 ∧
    inMSet 3 2 2 ∧ inMSet 4 2 2 ∧ ¬ inMSet 4 2 3 := by
  decide

/-- Kernel-checked witness contrasting the three concrete defects of the naive ring spacing
`δ = gcd(m, k)` against injectivity and exact cyclic step of the repaired spacing `m / δ`. -/
theorem irt22_witness_ring_buggy_vs_repaired :
    ringBuggyPos 4 4 0 = ringBuggyPos 4 4 1 ∧
    ringBuggyPos 6 3 0 = ringBuggyPos 6 3 2 ∧
    ringInitPos 6 4 0 ≠ ringInitPos 6 4 1 ∧
    (ringInitPos 6 4 0 + ringSpacing 6 4) % 6 = ringInitPos 6 4 1 ∧
    (ringInitPos 6 4 1 + ringSpacing 6 4) % 6 = ringInitPos 6 4 0 := by
  refine ⟨ringBuggyPos_collision_4_4, ringBuggyPos_collision_6_3, by decide, by decide, by decide⟩

/-- Kernel-checked minimal strictly positive Bézout witnesses (`posBezoutU`, `posBezoutV`),
including `(m = 2, n = 3, d = 2)` where `m ∣ d` so the naive remainder would yield `v = 0`. -/
theorem irt22_witness_positive_bezout :
    (posBezoutU 2 3 2 = 4 ∧ posBezoutV 2 3 2 = 2 ∧ 4 * 2 = 2 * 3 + 2) ∧
    (posBezoutU 4 3 2 = 2 ∧ posBezoutV 4 3 2 = 2 ∧ 2 * 4 = 2 * 3 + 2) ∧
    (posBezoutU 3 2 1 = 1 ∧ posBezoutV 3 2 1 = 1 ∧ 1 * 3 = 1 * 2 + 1) ∧
    (posBezoutU 3 6 3 = 3 ∧ posBezoutV 3 6 3 = 1 ∧ 3 * 3 = 1 * 6 + 3) := by
  have h1 := irt22_theorem4_positive_bezout (m := 2) (n := 3) (d := 2)
    (by omega) (by omega) (by omega) (by decide)
  have h2 := irt22_theorem4_positive_bezout (m := 4) (n := 3) (d := 2)
    (by omega) (by omega) (by omega) (by decide)
  have h3 := irt22_theorem4_positive_bezout (m := 3) (n := 2) (d := 1)
    (by omega) (by omega) (by omega) (by decide)
  have h4 := irt22_theorem4_positive_bezout (m := 3) (n := 6) (d := 3)
    (by omega) (by omega) (by omega) (by decide)
  have hg1 : Nat.gcd 2 3 = 1 := by decide
  have hg2 : Nat.gcd 4 3 = 1 := by decide
  have hg3 : Nat.gcd 3 2 = 1 := by decide
  have hg4 : Nat.gcd 3 6 = 3 := by decide
  rw [hg1] at h1; rw [hg2] at h2; rw [hg3] at h3; rw [hg4] at h4
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩

/-- Concrete round-cap witness for `(n = 3, d = 2, m = 2)`: every process in every reachable
configuration of Algorithm 1 satisfies `round ≤ 2`, refuting the literal off-by-1 claim that
processes enter round `n - d + 2 = 3`. -/
theorem irt22_witness_round_cap_3_2_2 (perms : MemPerms 3 2) (sched : ℕ → Fin 3)
    (t : ℕ) (p : Fin 3) :
    ((execAnon (algo1 3 2 2) perms sched t).proc p).round ≤ 2 :=
  algo1_round_le_n_sub_d_add_1 (by omega : 1 ≤ 2) (by omega : 2 < 3) perms sched t p

/-- Closed-form unfolding of `firstLtU 3 1` for kernel-checked concrete execution. -/
private theorem firstLtU_3_1 (view : Fin 3 → ℕ) :
    firstLtU 3 1 view =
      if view 0 < 1 then some 0
      else if view 1 < 1 then some 1
      else if view 2 < 1 then some 2
      else none := by
  unfold firstLtU
  rw [firstLtUAux]; simp only [show (0 : ℕ) < 3 by omega, dite_true]
  by_cases h0 : view 0 < 1
  · simp [h0]
  · simp only [h0, ite_false]
    rw [firstLtUAux]; simp only [show (1 : ℕ) < 3 by omega, dite_true]
    by_cases h1 : view 1 < 1
    · simp [h0, h1]
    · simp only [h1, ite_false]
      rw [firstLtUAux]; simp only [show (2 : ℕ) < 3 by omega, dite_true]
      by_cases h2 : view 2 < 1
      · simp [h0, h1, h2]
      · simp only [h2, ite_false]
        rw [firstLtUAux]; simp [h0, h1, h2]

/-- Kernel-checked 19-step concrete execution of Algorithm 2 on `(n = 2, m = 3, d = 1)`
(`posBezoutU 3 2 1 = 1`, `posBezoutV 3 2 1 = 1`): process `0` elects `.leader`, process `1`
elects `.notLeader`, and all three registers hold `1`. -/
theorem irt22_witness_algo2_exec_2_3_1 :
    let A := algo2 2 3 1
    let sched : List (Fin 2) := repProc 0 5 ++ repProc 1 5 ++ repProc 0 5 ++ repProc 1 4
    let cfg := runAnonList A (idMemPerms 2 3) (initAnonCfg 2 A) sched
    A.decision (cfg.proc 0) = some .leader ∧
    A.decision (cfg.proc 1) = some .notLeader ∧
    (∀ x : Fin 3, cfg.mem x = 1) := by
  let stepFast : Algo2State 3 → RMWAction 3 (Algo2State 3) ℕ := fun s =>
    match s.phase with
    | .leader => .done .leader
    | .notLeader => .done .notLeader
    | .scan j =>
        if hj : j < 3 then
          .memOp ⟨j, hj⟩ .read (fun out =>
            match out with
            | .readVal val =>
                { s with
                  phase := .scan (j + 1)
                  myview := Function.update s.myview ⟨j, hj⟩ val
                  seenSum := s.seenSum + val }
            | _ => s)
        else
          match (if s.myview 0 < 1 then some (0 : Fin 3)
                 else if s.myview 1 < 1 then some 1
                 else if s.myview 2 < 1 then some 2
                 else none) with
          | none => .localStep { s with phase := .notLeader }
          | some x =>
              if s.won < 1 then .localStep { s with phase := .casPhase1 x }
              else if 1 * 2 ≤ s.seenSum then .localStep { s with phase := .casPhase2 x }
              else .localStep { s with phase := .scan 0, seenSum := 0 }
    | .casPhase1 x =>
        .memOp x (.cas (s.myview x) (s.myview x + 1)) (fun out =>
          let newWon := match out with | .casRes true => s.won + 1 | _ => s.won
          if 1 * 2 ≤ s.seenSum then { s with won := newWon, phase := .casPhase2 x }
          else { s with won := newWon, phase := .scan 0, seenSum := 0 })
    | .casPhase2 x =>
        .memOp x (.cas (s.myview x) (s.myview x + 1)) (fun out =>
          match out with
          | .casRes true => { s with phase := .leader }
          | _ => { s with phase := .scan 0, seenSum := 0 })
  have hstep : algo2Step 2 3 1 1 = stepFast := by
    funext s; unfold algo2Step; dsimp only [stepFast]
    cases s.phase with
    | scan j =>
        by_cases hj : j < 3
        · simp only [hj, dite_true]
          rfl
        · simp only [hj, dite_false, firstLtU_3_1]
          split_ifs <;> rfl
    | _ => rfl
  have hA : algo2 2 3 1 = ⟨algo2Init 3, 0, stepFast⟩ := by
    unfold algo2
    rw [irt22_witness_positive_bezout.2.2.1.1, irt22_witness_positive_bezout.2.2.1.2.1, hstep]
  dsimp only
  rw [hA]
  decide

/-- Kernel-checked 5-step concrete execution of Appendix A Algorithm 3 on `(n = 3, d = 2, m = 1)`:
processes `0, 1` elect `.leader`, process `2` elects `.notLeader`, and register `0` holds `2`. -/
theorem irt22_witness_algo3_exec_3_2_1 :
    let A := algo3 2
    let cfg := runAnonList A (idMemPerms 3 1) (initAnonCfg 3 A) [0, 0, 1, 1, 2]
    A.decision (cfg.proc 0) = some .leader ∧
    A.decision (cfg.proc 1) = some .leader ∧
    A.decision (cfg.proc 2) = some .notLeader ∧
    cfg.mem 0 = 2 := by
  decide

/-! ## Section 3: Cross-Domain Anchor Bridges (`Moore56` & `GM07`) -/

/-- **Moore56 Sequential-Machine Bridge:**
Symmetric RMW executions coincide with `MooreMach.run` on `symMooreMach` (respecting
`MooreMach.run_append`), and lock-step RW executions over anonymous processes produce constant
leader/non-leader decision traces at every round boundary. -/
theorem irt22_moore56_transition_and_rw_bridge :
    (∀ {n m : ℕ} {S V : Type} [DecidableEq V] (A : SymRMWAlgo n m S V) (perms : MemPerms n m)
      (cfg : SysCfg n m S V) (u v : List (Fin n)),
      runSymList A perms cfg (u ++ v) =
        (symMooreMach A perms).run ((symMooreMach A perms).run cfg u) v) ∧
    (∀ {n m : ℕ} {S V : Type} [DecidableEq V] (hn : 0 < n) (A : AnonRWAlgo m S V)
      (k : ℕ) (p q : Fin n),
      (symMooreMach (A.toSymRMWAlgo n) (idMemPerms n m)).out
          (execRW A (idMemPerms n m) (fun t => ⟨t % n, Nat.mod_lt t hn⟩) (k * n)) p =
        (symMooreMach (A.toSymRMWAlgo n) (idMemPerms n m)).out
          (execRW A (idMemPerms n m) (fun t => ⟨t % n, Nat.mod_lt t hn⟩) (k * n)) q) := by
  refine ⟨?_, ?_⟩
  · intro n m S V _ A perms cfg u v
    rw [runSymList_eq_mooreMach_run, MooreMach.run_append]
  · intro n m S V _ hn A k p q
    exact rw_lockstep_mooreMach_out_const hn A k p q

/-- **GM07 Cell-Probe Relabeling & Non-Monotone Space Contrast Bridge:**
1. Every anonymous process's local register permutation `π : Equiv.Perm (Fin m)` acts on its
   sequential scan decision tree via `CellProbeTree.relabel π` preserving depth `m` and
   evaluating identically on permuted memory (`CellProbeTree.eval_relabel`).
2. Unlike monotone cell-probe data-structure capacity (`SuccinctDS.card_le_mem_card`,
   `two_pow_log2_le` in `GM07SuccinctCellProbeCore`), anonymous shared-memory election space is
   genuinely **non-monotone**: for `(n = 2, d = 1)`, non-mandatory election is solvable with
   `m = 1` register, **impossible** with `m = 2` registers, and solvable again with `m = 3`
   registers. -/
theorem irt22_gm07_relabel_and_nonmonotone_space_bridge :
    (∀ {m : ℕ} {V : Type} (v₀ : V) (π : Equiv.Perm (Fin m)) (mem : Fin m → V),
      ((anonScanTree m V v₀).relabel π).HasDepthLe m ∧
        ((anonScanTree m V v₀).relabel π).eval mem = fun j => mem (π j)) ∧
    (∀ {D Q A W : Type} [Fintype D] [Fintype W] {s t : ℕ} {target : D → Q → A},
      SuccinctDS D Q A s W t target → IsSeparating target →
      Fintype.card D ≤ (Fintype.card W) ^ s) ∧
    (∀ {q : ℕ}, 0 < q → 2 ^ Nat.log 2 q ≤ q) ∧
    (∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo 1 S V),
      AnonSolvesNonMandatoryDElection 2 1 A) ∧
    (¬ ∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo 2 S V),
      AnonSolvesNonMandatoryDElection 2 1 A) ∧
    (∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo 3 S V),
      AnonSolvesNonMandatoryDElection 2 1 A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m V v₀ π mem
    exact anonScanTree_relabel_eval m V v₀ π mem
  · intro D Q A W _ _ s t target ds hsep
    exact ds.card_le_mem_card hsep
  · intro q hq
    exact two_pow_log2_le hq
  · exact (irt22_nonmandatory_delection_iff (n := 2) (d := 1) (m := 1)
      (by omega) (by omega) (by omega)).mpr (by decide)
  · intro h
    have hM := (irt22_nonmandatory_delection_iff (n := 2) (d := 1) (m := 2)
      (by omega) (by omega) (by omega)).mp h
    exact (by decide : ¬ inMSet 2 1 2) hM
  · exact (irt22_nonmandatory_delection_iff (n := 2) (d := 1) (m := 3)
      (by omega) (by omega) (by omega)).mpr (by decide)

/-! ## Section 4: Master Space-Characterization Atlas (Table 1 Rows 1–4) -/

/-- Master summary package capturing 100% of Imbs–Raynal–Taubenfeld (SIROCCO 2022):
all four rows of Table 1 (`Theorems 1–8`, `Lemmas 1–3`, `Corollaries 1–2`, `Algorithms 1–3`),
the audited errata repairs and falsifications, and both `Moore56` and `GM07` anchor bridges. -/
structure IRT22AnonElectionSpacePackage : Prop where
  -- Table 1, Row 1 (Theorems 1 & 2, Algorithm 1): Non-mandatory RMW `d`-election iff `m ∈ M(n, d)`.
  row1_nonmandatory_rmw_iff :
    ∀ {n d m : ℕ}, 1 ≤ d → d < n → 0 < m →
      ((∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo m S V),
        AnonSolvesNonMandatoryDElection n d A) ↔ inMSet n d m)
  -- Theorem 1 strengthens impossibility to symmetric algorithms (`SymRMWAlgo`).
  thm1_sym_nonmandatory_impossibility :
    ∀ {n m d : ℕ} {S V : Type} [DecidableEq V], 0 < m → ¬ inMSet n d m →
      ∀ (A : SymRMWAlgo n m S V), ¬ SymSolvesNonMandatoryDElection d A
  -- Table 1, Row 2 (Theorems 3, 4, 5, Algorithm 2): Mandatory exact RMW `d`-election iff `gcd(m, n) ∣ d`.
  row2_mandatory_exact_rmw_iff :
    ∀ {n m d : ℕ}, 0 < m → 0 < n → 1 ≤ d → d ≤ n →
      ((∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo m S V),
        AnonSolvesMandatoryExactDElection n d A) ↔ Nat.gcd m n ∣ d)
  -- Theorem 4 constructive minimal positive Bézout identity (`u ≥ 1, v ≥ 1`).
  thm4_positive_bezout :
    ∀ {m n d : ℕ}, 0 < m → 0 < n → 0 < d → Nat.gcd m n ∣ d →
      1 ≤ posBezoutU m n d ∧ 1 ≤ posBezoutV m n d ∧
      posBezoutV m n d ≤ m / Nat.gcd m n ∧
      posBezoutU m n d * m = posBezoutV m n d * n + d
  -- Corollary 1: Exact `gcd(m, n)`-election for all `m, n ≥ 1`.
  cor1_exact_gcd_election :
    ∀ {n m : ℕ}, 0 < m → 0 < n →
      AnonSolvesMandatoryExactDElection n (Nat.gcd m n) (algo2 n m (Nat.gcd m n))
  -- Table 1, Row 3 (Theorems 6 & 7): Mandatory RMW `d`-election iff `gcd(m, n) ≤ d`.
  row3_mandatory_rmw_iff :
    ∀ {n m d : ℕ}, 0 < m → 0 < n → 1 ≤ d →
      ((∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo m S V),
        AnonSolvesMandatoryDElection n d A) ↔ Nat.gcd m n ≤ d)
  -- Table 1, Row 4 (Theorem 8 & Corollary 2): RW `d`-election impossible for `1 ≤ d < n` for every `m`.
  row4_rw_impossibility :
    ∀ {n m d : ℕ} {S V : Type}, 2 ≤ n → 1 ≤ d → d < n →
      ∀ (A : AnonRWAlgo m S V),
        (¬ RWSolvesNonAnonMemMandatoryDElection n d A ∧
          ¬ RWSolvesNonAnonMemMandatoryExactDElection n d A) ∧
        (¬ RWSolvesAnonMemMandatoryDElection n d A ∧
          ¬ RWSolvesAnonMemNonMandatoryDElection n d A ∧
          ¬ RWSolvesAnonMemMandatoryExactDElection n d A)
  -- Appendix A (Algorithm 3): Single-register exact `min(|P|, d)`-election.
  appendixA_algo3_exact_min :
    ∀ {n d : ℕ} (P : Finset (Fin n)) (perms : MemPerms n 1) (sched : ℕ → Fin n),
      IsFairSchedule P sched →
      ∃ T : ℕ, TerminatedOn P (algo3 d).decision (execAnon (algo3 d) perms sched T) ∧
        electedCount P (algo3 d).decision (execAnon (algo3 d) perms sched T) = min P.card d
  -- Errata repairs & falsifications: literal Lemma 1 refuted at `(5, 1, 7)`, ring spacing `δ` refuted,
  -- literal Lemma 3 round cap verified (`round ≤ n - d + 1`).
  errata_falsifications_and_repairs :
    (inMSet 5 1 7 ∧
      let cfg1 := runAnonList (algo1 5 1 7) (idMemPerms 5 7)
        (initAnonCfg 5 (algo1 5 1 7)) algo1Counterex517Prefix1
      let cfg2 := runAnonList (algo1 5 1 7) (idMemPerms 5 7)
        (initAnonCfg 5 (algo1 5 1 7)) algo1Counterex517Prefix2
      (cfg1.proc 0).round = 3 ∧ (cfg1.proc 1).round = 3 ∧
      (cfg1.proc 2).round = 3 ∧ (cfg2.proc 4).round = 3 ∧
      ({(0 : Fin 5), 1, 2, 4} : Finset (Fin 5)).card > 5 - 3 + 1) ∧
    (ringBuggyPos 4 4 0 = ringBuggyPos 4 4 1 ∧ ringBuggyPos 6 3 0 = ringBuggyPos 6 3 2) ∧
    (∀ {n d m : ℕ}, 1 ≤ d → d < n → ∀ (perms : MemPerms n m) (sched : ℕ → Fin n) (t : ℕ)
      (p : Fin n), ((execAnon (algo1 n d m) perms sched t).proc p).round ≤ n - d + 1)
  -- Non-monotone space contrast for `(n = 2, d = 1)`: `m = 1` solvable, `m = 2` impossible, `m = 3` solvable.
  nonmonotone_space_witness_2_1 :
    (∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo 1 S V),
      AnonSolvesNonMandatoryDElection 2 1 A) ∧
    (¬ ∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo 2 S V),
      AnonSolvesNonMandatoryDElection 2 1 A) ∧
    (∃ (S V : Type) (_ : DecidableEq V) (A : AnonRMWAlgo 3 S V),
      AnonSolvesNonMandatoryDElection 2 1 A)

/-- **Master Theorem (Imbs–Raynal–Taubenfeld 2022, Complete Space-Characterization Atlas):**
All four rows of Table 1 (`Theorems 1–8`, `Lemmas 1–3`, `Corollaries 1–2`, `Algorithms 1–3`),
the audited errata repairs and concrete falsifications, and the non-monotone space contrast hold
directly from first principles with zero external assumptions. -/
theorem irt22_anon_election_space_atlas : IRT22AnonElectionSpacePackage where
  row1_nonmandatory_rmw_iff := fun hd hdn hm => irt22_nonmandatory_delection_iff hd hdn hm
  thm1_sym_nonmandatory_impossibility := fun hm hnotM A =>
    irt22_theorem1_sym_nonmandatory_impossibility hm hnotM A
  row2_mandatory_exact_rmw_iff := fun hm hn hd hdn =>
    irt22_mandatory_exact_delection_iff hm hn hd hdn
  thm4_positive_bezout := fun hm hn hd hdvd =>
    irt22_theorem4_positive_bezout hm hn hd hdvd
  cor1_exact_gcd_election := fun hm hn => irt22_corollary1_exact_gcd_election hm hn
  row3_mandatory_rmw_iff := fun hm hn hd => irt22_theorem7_mandatory_delection_iff hm hn hd
  row4_rw_impossibility := fun hn hd hdn A =>
    ⟨irt22_theorem8_rw_nonanon_mem_impossibility hn hd hdn A,
     irt22_corollary2_rw_fully_anon_impossibility hn hd hdn A⟩
  appendixA_algo3_exact_min := fun P perms sched hfair =>
    irt22_appendixA_algo3_exact_min P perms sched hfair
  errata_falsifications_and_repairs :=
    ⟨algo1_literal_lemma1_falsified_5_1_7,
     ⟨ringBuggyPos_collision_4_4, ringBuggyPos_collision_6_3⟩,
     fun hd hdn perms sched t p => algo1_round_le_n_sub_d_add_1 hd hdn perms sched t p⟩
  nonmonotone_space_witness_2_1 :=
    ⟨irt22_gm07_relabel_and_nonmonotone_space_bridge.2.2.2.1,
     irt22_gm07_relabel_and_nonmonotone_space_bridge.2.2.2.2.1,
     irt22_gm07_relabel_and_nonmonotone_space_bridge.2.2.2.2.2⟩

end PNP.IRT22AnonElectionSpaceAtlas
