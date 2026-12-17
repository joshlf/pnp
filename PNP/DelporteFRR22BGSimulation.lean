/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DelporteFRR22BorowskyGafniIS

/-!
# Simulation Correctness of the Borowsky–Gafni Oracle Compiler (Delporte et al. 2022)

Every run of `compileIS A` projects onto a run of the host algorithm `A`, in which the
Borowsky–Gafni phases of a process appear as that process waiting on a wait-free Immediate
Snapshot (`IS`) oracle. This removes the `IS` oracles from the computability results of:
- Carole Delporte, Hugues Fauconnier, Sergio Rajsbaum, and Michel Raynal,
  *"$t$-Resilient $k$-Immediate Snapshot and its Relation with Agreement Problems"*
  (`arXiv:2010.00096v1`), *Information and Computation* **285**, Art. 104815, 2022,
  `doi:10.1016/j.ic.2021.104815`.

## Main Contents

1. **Projection** (`projConfig`, `mapEvent`): host-level view of a compiled configuration and
   event; the final step of an invocation becomes the `IS` oracle's response.
2. **Commutation** (`projConfig_step`): projecting after a compiled step equals taking the mapped
   step of the host algorithm from the projection.
-/

set_option autoImplicit false

namespace PNP.DelporteFRR22BGSimulation

open PNP.DelporteFRR22KISModelCore PNP.DelporteFRR22BorowskyGafniIS

/-- Configurations of host algorithms (oracles `OId1 ⊕ OId2`). -/
abbrev HostConfig (n : ℕ) (RId RVal OId1 OId2 : Type) (OIn1 OOut1 : OId1 → Type)
    (State Out V : Type) : Type :=
  CARWConfig n RId RVal (OId1 ⊕ OId2) (Sum.elim OIn1 (fun _ => V))
    (Sum.elim OOut1 (fun _ => Finset (Fin n × V))) State Out

/-- Extensionality for configurations. -/
theorem config_ext {n : ℕ} {RId RVal OId : Type} {OIn OOut : OId → Type} {State Out : Type}
    {C D : CARWConfig n RId RVal OId OIn OOut State Out} (h1 : C.mem = D.mem)
    (h2 : C.proc = D.proc) (h3 : C.decided = D.decided) (h4 : C.oracle = D.oracle) : C = D := by
  cases C; cases D; cases h1; cases h2; cases h3; cases h4; rfl

/-- Extensionality for oracle states. -/
theorem oracleState_ext {n : ℕ} {I O : Type} {os os' : OracleState n I O}
    (h1 : os.invoked = os'.invoked) (h2 : os.resp = os'.resp) : os = os' := by
  cases os; cases os'; cases h1; cases h2; rfl

section Sim

variable {n : ℕ} {RId RVal OId1 OId2 : Type} {OIn1 OOut1 : OId1 → Type} {State In Out V : Type}

/-- Host state recorded in a compiled local state. -/
def hostOf : CompileISState n OId2 State V → State
  | .host s => s
  | .bg c _ _ => c.cont ∅
  | .stop s => s

/-- Host-level status of a compiled process: Borowsky–Gafni phases become waiting on the `IS`
oracle, and `stop` becomes halted. -/
def projStatus : ProcStatus OId1 OIn1 OOut1 (CompileISState n OId2 State V) →
    ProcStatus (OId1 ⊕ OId2) (Sum.elim OIn1 (fun _ => V))
      (Sum.elim OOut1 (fun _ => Finset (Fin n × V))) State
  | .running (.host s) => .running s
  | .running (.bg c v _) => .waiting (.inr c.o2) v c.cont
  | .running (.stop _) => .halted
  | .waiting o1 arg k => .waiting (.inl o1) arg (fun out => hostOf (k out))
  | .halted => .halted

/-- Host-level view of a compiled configuration: the `IS` oracle `o2` has the inputs and views
induced by the Borowsky–Gafni snapshot of `o2`. -/
def projConfig [DecidableEq OId2] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) :
    HostConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V where
  mem r q := hostVal (A.initMem r q) (C.mem (.inl r) q)
  proc q := projStatus (C.proc q)
  decided := C.decided
  oracle
    | .inl o1 => C.oracle o1
    | .inr o2 => ⟨bgInvoked (snapOf C o2), (snapOf C o2).out⟩

/-- Host-level event of a compiled event: the final step of an invocation is the `IS` oracle's
response; every other process step is a host process step. -/
def mapEvent [DecidableEq OId2] [DecidableEq V]
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) :
    StepEvent n OId1 OOut1 → StepEvent n (OId1 ⊕ OId2) (Sum.elim OOut1 (fun _ => Finset (Fin n × V)))
  | .oracleStep o1 p out => .oracleStep (.inl o1) p out
  | .procStep p =>
      match C.proc p with
      | .running (.bg c v (.readVal W idx snapV)) =>
          if idx < n then .procStep p else .oracleStep (.inr c.o2) p (bgViewOf v W snapV)
      | _ => .procStep p

/-- The projected `IS` oracle `o2` is the run induced by `o2`'s snapshot. -/
theorem projConfig_oracle_inr [DecidableEq OId2]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) (o2 : OId2) :
    (projConfig A C).oracle (.inr o2) = ⟨bgInvoked (snapOf C o2), (snapOf C o2).out⟩ := rfl

/-- The projected `IS` oracle `o2` only depends on `o2`'s snapshot. -/
theorem projConfig_oracle_inr_of [DecidableEq OId2]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    {C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V} {o2 : OId2} {s : BGSnap n V}
    (h : snapOf C o2 = s) : (projConfig A C).oracle (.inr o2) = ⟨bgInvoked s, s.out⟩ := by
  rw [← h]; rfl

/-- Oracle responses commute with the projection. -/
theorem projConfig_step_oracle [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) (hW : WaitHost C)
    (o1 : OId1) (p : Fin n) (out : OOut1 o1) :
    projConfig A (stepConfig (compileIS A) C (.oracleStep o1 p out)) =
      stepConfig A (projConfig A C) (.oracleStep (.inl o1) p out) := by
  have hsnap := snapOf_step_oracle A C hW o1 p out
  by_cases hw : ∃ arg k, C.proc p = .waiting o1 arg k
  · obtain ⟨arg, k, hk⟩ := hw
    obtain ⟨s, hs⟩ := hW p o1 arg k hk out
    have hk' : (projConfig A C).proc p = .waiting (.inl o1) arg (fun out => hostOf (k out)) := by
      simp [projConfig, hk, projStatus]
    rw [stepConfig_oracleStep_waiting _ _ hk] at hsnap ⊢
    rw [stepConfig_oracleStep_waiting A (projConfig A C) hk' out]
    apply config_ext
    · rfl
    · funext q
      by_cases hq : q = p
      · subst hq; simp [projConfig, hs, projStatus, hostOf]
      · simp [projConfig, hq]
    · rfl
    · funext oid
      cases oid with
      | inl o1' =>
          by_cases h : o1' = o1
          · subst h; simp [projConfig]
          · simp [projConfig, h]
      | inr o2 => simp [projConfig, hsnap]
  · simp only [not_exists] at hw
    have hw' : ∀ arg k, (projConfig A C).proc p ≠ .waiting (.inl o1) arg k := by
      intro arg k h
      simp only [projConfig] at h
      generalize hP : C.proc p = st at h
      cases st with
      | running st' =>
          cases st' with
          | host _ => cases h
          | stop _ => cases h
          | bg c v ph => injection h with h1; cases h1
      | halted => cases h
      | waiting o1' arg' k' =>
          injection h with h1
          injection h1 with h1'
          subst h1'
          exact hw arg' k' hP
    rw [stepConfig_oracleStep_of_not_waiting (compileIS A) C out hw,
      stepConfig_oracleStep_of_not_waiting A (projConfig A C) (o := .inl o1) out hw']

/-- Steps of waiting or halted processes commute with the projection (both are no-ops). -/
theorem projConfig_step_not_running [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n}
    (hP : ∀ st, C.proc p ≠ .running st) :
    projConfig A (stepConfig (compileIS A) C (.procStep p)) =
      stepConfig A (projConfig A C) (.procStep p) := by
  have hP' : ∀ s, (projConfig A C).proc p ≠ .running s := by
    intro s h
    simp only [projConfig] at h
    generalize hC : C.proc p = st at h
    cases st with
    | running st' => exact absurd hC (hP st')
    | waiting _ _ _ => cases h
    | halted => cases h
  rw [stepConfig_procStep_of_not_running _ C hP, stepConfig_procStep_of_not_running A _ hP']

/-- A `stop` step (projected: a halted process) commutes with the projection. -/
theorem projConfig_step_stop [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n} {s : State}
    (hP : C.proc p = .running (.stop s)) :
    projConfig A (stepConfig (compileIS A) C (.procStep p)) =
      stepConfig A (projConfig A C) (.procStep p) := by
  have hP' : ∀ s', (projConfig A C).proc p ≠ .running s' := by
    intro s' h; simp [projConfig, hP, projStatus] at h
  have hsnap := snapOf_step_stop A C hP
  rw [stepConfig_procStep_of_not_running A _ hP']
  rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq] at hsnap ⊢
  simp only [compileISStep] at hsnap ⊢
  apply config_ext
  · rfl
  · funext q
    by_cases hq : q = p
    · subst hq; simp [projConfig, execAction, hP, projStatus]
    · simp [projConfig, execAction, hq]
  · rfl
  · funext oid
    cases oid with
    | inl o1 => rfl
    | inr o2 => exact projConfig_oracle_inr_of A (hsnap o2)

/-- Host steps commute with the projection. -/
theorem projConfig_step_host [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n} {s : State}
    (hP : C.proc p = .running (.host s)) :
    projConfig A (stepConfig (compileIS A) C (.procStep p)) =
      stepConfig A (projConfig A C) (.procStep p) := by
  have hP' : (projConfig A C).proc p = .running s := by simp [projConfig, hP, projStatus]
  rw [stepConfig_procStep_running A _ hP']
  by_cases hinr : ∃ o2 arg cont, A.step p s = .invokeOracle (.inr o2) arg cont
  · obtain ⟨o2, arg, cont, hA⟩ := hinr
    have hsnap := snapOf_step_host_inr A C hP hA
    have hinv : ((projConfig A C).oracle (.inr o2)).invoked p = (snapOf C o2).val p := by
      simp [projConfig, bgInvoked, snapOf, bgPhaseOf, hP]
    rw [hA]
    rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq] at hsnap ⊢
    simp only [compileISStep, hA] at hsnap ⊢
    by_cases hv : (snapOf C o2).val p = none
    · have hv' : (rvVal (C.mem (.inr (o2, .val)) p)).isSome = false := by
        simpa [snapOf] using hv
      have hcond : ((projConfig A C).oracle (.inr o2)).invoked p = none := by rw [hinv, hv]; rfl
      simp only [execAction]
      simp only [hcond, ↓reduceIte]
      apply config_ext
      · rfl
      · funext q
        by_cases hq : q = p
        · subst hq; simp [projConfig, hv', projStatus]
        · simp [projConfig, hq]
      · rfl
      · funext oid
        cases oid with
        | inl o1 => simp [projConfig]
        | inr o2' =>
            have h2 := hsnap o2'
            by_cases ho : o2 = o2'
            · subst ho
              simp only [hv, and_self, ↓reduceIte] at h2
              refine (projConfig_oracle_inr_of A h2).trans ?_
              simp only [↓reduceDIte, projConfig_oracle_inr]
              apply oracleState_ext
              · funext q
                by_cases hq : q = p
                · subst hq; simp [OracleState.withInvoked, bgInvoked, bgInvoke]
                · simp [OracleState.withInvoked, hq, bgInvoked, bgInvoke]
              · simp [OracleState.withInvoked, bgInvoke]
            · simp only [ho, false_and, ↓reduceIte] at h2
              refine (projConfig_oracle_inr_of A h2).trans ?_
              have hne : (Sum.inr o2' : OId1 ⊕ OId2) ≠ Sum.inr o2 := fun h => ho (Sum.inr.inj h).symm
              simp only [hne, ↓reduceDIte]
              rfl
    · have hv' : (rvVal (C.mem (.inr (o2, .val)) p)).isSome = true := by
        simpa [snapOf, Option.isSome_iff_ne_none] using hv
      have hcond : ¬ ((projConfig A C).oracle (.inr o2)).invoked p = none := by rw [hinv]; exact hv
      simp only [execAction]
      simp only [hcond, ↓reduceIte]
      apply config_ext
      · rfl
      · funext q
        by_cases hq : q = p
        · subst hq; simp [projConfig, hv', projStatus]
        · simp [projConfig, hq]
      · rfl
      · funext oid
        cases oid with
        | inl o1 => rfl
        | inr o2' =>
            have h2 := hsnap o2'
            simp only [hv, and_false, ↓reduceIte] at h2
            exact projConfig_oracle_inr_of A h2
  · simp only [not_exists] at hinr
    have hsnap := snapOf_step_host_other A C hP hinr
    rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq] at hsnap ⊢
    simp only [compileISStep] at hsnap ⊢
    generalize hAct : A.step p s = act at hinr hsnap ⊢
    cases act with
    | readSWMR r target cont =>
        apply config_ext
        · rfl
        · funext q
          by_cases hq : q = p
          · subst hq; simp [projConfig, execAction, projStatus]
          · simp [projConfig, execAction, hq]
        · rfl
        · funext oid
          cases oid with
          | inl o1 => rfl
          | inr o2 => exact projConfig_oracle_inr_of A (hsnap o2)
    | writeSWMR r val next =>
        apply config_ext
        · funext r' q
          by_cases hrq : r' = r ∧ q = p
          · obtain ⟨rfl, rfl⟩ := hrq; simp [projConfig, execAction, hostVal]
          · simp only [projConfig, execAction, Sum.inl.injEq, hrq, ↓reduceIte]
        · funext q
          by_cases hq : q = p
          · subst hq; simp [projConfig, execAction, projStatus]
          · simp [projConfig, execAction, hq]
        · rfl
        · funext oid
          cases oid with
          | inl o1 => rfl
          | inr o2 => exact projConfig_oracle_inr_of A (hsnap o2)
    | invokeOracle oid arg cont =>
        cases oid with
        | inr o2 => exact absurd rfl (hinr o2 arg cont)
        | inl o1 =>
            dsimp only at hsnap ⊢
            by_cases hN : (C.oracle o1).invoked p = none
            · have hN' : ((projConfig A C).oracle (.inl o1)).invoked p = none := hN
              simp only [execAction] at hsnap ⊢
              simp only [hN, hN', ↓reduceIte] at hsnap ⊢
              apply config_ext
              · rfl
              · funext q
                by_cases hq : q = p
                · subst hq; simp [projConfig, projStatus, hostOf]
                · simp [projConfig, hq]
              · rfl
              · funext oid
                cases oid with
                | inl o1' =>
                    by_cases h : o1' = o1
                    · subst h; simp [projConfig]
                    · simp [projConfig, h]
                | inr o2 =>
                    refine (projConfig_oracle_inr_of A (hsnap o2)).trans ?_
                    simp [projConfig_oracle_inr]
            · have hN' : ¬ ((projConfig A C).oracle (.inl o1)).invoked p = none := hN
              simp only [execAction] at hsnap ⊢
              simp only [hN, hN', ↓reduceIte] at hsnap ⊢
              apply config_ext
              · rfl
              · funext q
                by_cases hq : q = p
                · subst hq; simp [projConfig, projStatus]
                · simp [projConfig, hq]
              · rfl
              · funext oid
                cases oid with
                | inl o1' => rfl
                | inr o2 => exact projConfig_oracle_inr_of A (hsnap o2)
    | decide out next =>
        apply config_ext
        · rfl
        · funext q
          by_cases hq : q = p
          · subst hq; simp [projConfig, execAction, projStatus]
          · simp [projConfig, execAction, hq]
        · rfl
        · funext oid
          cases oid with
          | inl o1 => rfl
          | inr o2 => exact projConfig_oracle_inr_of A (hsnap o2)
    | localStep next =>
        apply config_ext
        · rfl
        · funext q
          by_cases hq : q = p
          · subst hq; simp [projConfig, execAction, projStatus]
          · simp [projConfig, execAction, hq]
        · rfl
        · funext oid
          cases oid with
          | inl o1 => rfl
          | inr o2 => exact projConfig_oracle_inr_of A (hsnap o2)
    | done =>
        apply config_ext
        · rfl
        · funext q
          by_cases hq : q = p
          · subst hq; simp [projConfig, execAction, projStatus]
          · simp [projConfig, execAction, hq]
        · rfl
        · funext oid
          cases oid with
          | inl o1 => rfl
          | inr o2 => exact projConfig_oracle_inr_of A (hsnap o2)

/-- Shape of a non-final Borowsky–Gafni step: only `IS` registers and `p`'s phase change. -/
theorem bg_step_nonfinal_shape [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n}
    {c : BGCall n OId2 State V} {v : V} {ph : BGPh n V}
    (hP : C.proc p = .running (.bg c v ph))
    (hnf : ∀ W idx snapV, ph = .readVal W idx snapV → idx < n) :
    ∃ (ph' : BGPh n V) (M : CompileISRId RId OId2 → Fin n → CompileISRVal n RVal V),
      stepConfig (compileIS A) C (.procStep p) =
        { C with mem := M, proc := fun q => if q = p then .running (.bg c v ph') else C.proc q } ∧
      ∀ r q, M (.inl r) q = C.mem (.inl r) q := by
  rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq]
  cases ph with
  | writeVal => exact ⟨_, _, rfl, fun r q => by simp⟩
  | writeLvl lvl => exact ⟨_, _, rfl, fun r q => by simp⟩
  | readLvl lvl idx snap =>
      by_cases hidx : idx < n
      · simp only [compileISStep, hidx, ↓reduceDIte]
        exact ⟨_, _, rfl, fun r q => rfl⟩
      · simp only [compileISStep, hidx, ↓reduceDIte]
        exact ⟨_, _, rfl, fun r q => rfl⟩
  | readVal W idx snapV =>
      have hidx := hnf W idx snapV rfl
      simp only [compileISStep, hidx, ↓reduceDIte]
      exact ⟨_, _, rfl, fun r q => rfl⟩

/-- Non-final Borowsky–Gafni steps project to no-ops (the process keeps waiting on `IS`). -/
theorem projConfig_step_bg_nonfinal [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n}
    {c : BGCall n OId2 State V} {v : V} {ph : BGPh n V}
    (hP : C.proc p = .running (.bg c v ph))
    (hnf : ∀ W idx snapV, ph = .readVal W idx snapV → idx < n) :
    projConfig A (stepConfig (compileIS A) C (.procStep p)) =
      stepConfig A (projConfig A C) (.procStep p) := by
  have hP' : ∀ s, (projConfig A C).proc p ≠ .running s := by
    intro s h; simp [projConfig, hP, projStatus] at h
  rw [stepConfig_procStep_of_not_running A _ hP']
  have hself := snapOf_step_bg_self A C hP
  have hother := fun o2 (ho : c.o2 ≠ o2) => snapOf_step_bg_other A C hP ho
  have hph : (snapOf C c.o2).phase p = some (v, ph) := by simp [snapOf, bgPhaseOf, hP]
  have hout : (bgStepP (snapOf C c.o2) p).out = (snapOf C c.o2).out := by
    rw [bgStepP_out, hph]
    cases ph with
    | readVal W idx snapV => simp [hnf W idx snapV rfl]
    | _ => rfl
  obtain ⟨ph', M, hEq, hM⟩ := bg_step_nonfinal_shape A C hP hnf
  rw [hEq] at hself hother ⊢
  apply config_ext
  · funext r q; simp only [projConfig, hM]
  · funext q
    by_cases hq : q = p
    · subst hq; simp [projConfig, projStatus, hP]
    · simp [projConfig, hq]
  · rfl
  · funext oid
    cases oid with
    | inl o1 => rfl
    | inr o2 =>
        by_cases ho : c.o2 = o2
        · subst ho
          refine (projConfig_oracle_inr_of A hself).trans ?_
          exact oracleState_ext (bgInvoked_stepP (snapOf C c.o2) p) hout
        · exact projConfig_oracle_inr_of A (hother o2 ho)

/-- The final Borowsky–Gafni step projects to the `IS` oracle's response. -/
theorem projConfig_step_bg_final [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n}
    {c : BGCall n OId2 State V} {v : V} {W : Finset (Fin n)} {idx : ℕ}
    {snapV : Fin n → Option V} (hP : C.proc p = .running (.bg c v (.readVal W idx snapV)))
    (hidx : ¬ idx < n) :
    projConfig A (stepConfig (compileIS A) C (.procStep p)) =
      stepConfig A (projConfig A C) (.oracleStep (.inr c.o2) p (bgViewOf v W snapV)) := by
  have hP' : (projConfig A C).proc p = .waiting (.inr c.o2) v c.cont := by
    simp [projConfig, hP, projStatus]
  rw [stepConfig_oracleStep_waiting A (projConfig A C) hP' (bgViewOf v W snapV)]
  have hself := snapOf_step_bg_self A C hP
  have hother := fun o2 (ho : c.o2 ≠ o2) => snapOf_step_bg_other A C hP ho
  have hph : (snapOf C c.o2).phase p = some (v, .readVal W idx snapV) := by
    simp [snapOf, bgPhaseOf, hP]
  have hout : (bgStepP (snapOf C c.o2) p).out =
      Function.update (snapOf C c.o2).out p (some (bgViewOf v W snapV)) := by
    rw [bgStepP_out, hph]; simp [hidx]
  have hinvk := bgInvoked_stepP (snapOf C c.o2) p
  rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq] at hself hother ⊢
  simp only [compileISStep, hidx, ↓reduceDIte] at hself hother ⊢
  apply config_ext
  · funext r q; simp [projConfig, execAction]
  · funext q
    by_cases hq : q = p
    · subst hq; simp [projConfig, execAction, projStatus]
    · simp [projConfig, execAction, hq]
  · rfl
  · funext oid
    cases oid with
    | inl o1 => simp [projConfig, execAction]
    | inr o2 =>
        by_cases ho : c.o2 = o2
        · subst ho
          refine (projConfig_oracle_inr_of A hself).trans ?_
          simp only [↓reduceDIte, projConfig_oracle_inr]
          apply oracleState_ext
          · exact hinvk
          · rw [hout]; funext q; simp [OracleState.withResp, Function.update_apply]
        · refine (projConfig_oracle_inr_of A (hother o2 ho)).trans ?_
          have hne : (Sum.inr o2 : OId1 ⊕ OId2) ≠ Sum.inr c.o2 := fun h => ho (Sum.inr.inj h).symm
          simp only [hne, ↓reduceDIte]
          rfl

/-- **Commutation:** projecting after any compiled step equals taking the mapped host step from
the projection. -/
theorem projConfig_step [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) (hW : WaitHost C)
    (e : StepEvent n OId1 OOut1) :
    projConfig A (stepConfig (compileIS A) C e) = stepConfig A (projConfig A C) (mapEvent C e) := by
  cases e with
  | oracleStep o1 p out => exact projConfig_step_oracle A C hW o1 p out
  | procStep p =>
      cases hP : C.proc p with
      | waiting _ _ _ =>
          simp only [mapEvent, hP]
          exact projConfig_step_not_running A C (fun st h => by rw [hP] at h; cases h)
      | halted =>
          simp only [mapEvent, hP]
          exact projConfig_step_not_running A C (fun st h => by rw [hP] at h; cases h)
      | running st =>
          cases st with
          | host s => simp only [mapEvent, hP]; exact projConfig_step_host A C hP
          | stop s => simp only [mapEvent, hP]; exact projConfig_step_stop A C hP
          | bg c v ph =>
              by_cases hfin : ∃ W idx snapV, ph = .readVal W idx snapV ∧ ¬ idx < n
              · obtain ⟨W, idx, snapV, rfl, hidx⟩ := hfin
                simp only [mapEvent, hP, hidx, ↓reduceIte]
                exact projConfig_step_bg_final A C hP hidx
              · have hnf : ∀ W idx snapV, ph = .readVal W idx snapV → idx < n :=
                  fun W idx snapV h =>
                    Classical.byContradiction fun hc => hfin ⟨W, idx, snapV, h, hc⟩
                have hmap : mapEvent C (.procStep p) = .procStep p := by
                  simp only [mapEvent, hP]
                  cases ph with
                  | readVal W idx snapV => simp [hnf W idx snapV rfl]
                  | _ => rfl
                rw [hmap]
                exact projConfig_step_bg_nonfinal A C hP hnf

/-! ### Runs -/

/-- Host schedule induced by a compiled schedule. -/
def hostSched [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) (inp : Fin n → In)
    (sched : ℕ → StepEvent n OId1 OOut1) :
    ℕ → StepEvent n (OId1 ⊕ OId2) (Sum.elim OOut1 (fun _ => Finset (Fin n × V))) :=
  fun m => mapEvent (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m) (sched m)

/-- The projection of the initial compiled configuration is the initial host configuration. -/
theorem projConfig_init [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) (inp : Fin n → In) :
    projConfig A (initCARWConfig (compileIS A) inp) = initCARWConfig A inp := by
  apply config_ext
  · rfl
  · rfl
  · rfl
  · funext oid
    cases oid with
    | inl o1 => rfl
    | inr o2 =>
        have h : snapOf (initCARWConfig (compileIS A) inp) o2 = BGSnap.init n V := by
          ext q <;> simp [snapOf, initCARWConfig, compileIS, bgPhaseOf, BGSnap.init, rvVal, rvLvl,
            rvOut]
        refine (projConfig_oracle_inr_of A h).trans ?_
        apply oracleState_ext <;> rfl

/-- **Run correspondence:** the projection of the compiled run is the host run on the induced
schedule. -/
theorem projConfig_cfgAt [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) (inp : Fin n → In)
    (sched : ℕ → StepEvent n OId1 OOut1) :
    ∀ m, projConfig A (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m) =
      cfgAt A (initCARWConfig A inp) (hostSched A inp sched) m
  | 0 => projConfig_init A inp
  | m + 1 => by
      show projConfig A (stepConfig (compileIS A)
          (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m) (sched m)) =
        stepConfig A (cfgAt A (initCARWConfig A inp) (hostSched A inp sched) m)
          (hostSched A inp sched m)
      rw [projConfig_step A _ (compInv_cfgAt A inp sched m).wait, projConfig_cfgAt A inp sched m]
      rfl

/-- A host process step only comes from the same compiled process step. -/
theorem mapEvent_eq_procStep [DecidableEq OId2] [DecidableEq V]
    {C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V} {e : StepEvent n OId1 OOut1}
    {p : Fin n} (h : mapEvent C e = .procStep p) : e = .procStep p := by
  cases e with
  | oracleStep o1 q out => simp [mapEvent] at h
  | procStep q =>
      simp only [mapEvent] at h
      split at h
      · split_ifs at h with hidx
        · cases h; rfl
      · cases h; rfl

/-- A compiled process step that is not a host process step is the final step of an
invocation. -/
theorem mapEvent_ne_procStep [DecidableEq OId2] [DecidableEq V]
    {C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V} {p : Fin n}
    (h : mapEvent C (.procStep p) ≠ .procStep p) :
    ∃ c v W idx snapV, C.proc p = .running (.bg c v (.readVal W idx snapV)) ∧ ¬ idx < n := by
  simp only [mapEvent] at h
  split at h
  · rename_i c v W idx snapV hP
    split_ifs at h with hidx
    · exact absurd rfl h
    · exact ⟨c, v, W, idx, snapV, hP, hidx⟩
  · exact absurd rfl h

/-- **Validity transfer:** every valid compiled run induces a valid host run, where the `IS`
oracle responses are justified by Borowsky–Gafni safety. -/
theorem hostSched_valid [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (O1 : OracleSpec n OId1 OIn1 OOut1) (inp : Fin n → In) (sched : ℕ → StepEvent n OId1 OOut1)
    (hV : ValidInfRun (compileIS A) O1 (initCARWConfig (compileIS A) inp) sched) :
    ValidInfRun A (sumOracleSpec O1 (isOracleSpec n OId2 V)) (initCARWConfig A inp)
      (hostSched A inp sched) := by
  intro m
  rw [← projConfig_cfgAt A inp sched m]
  have hI := compInv_cfgAt A inp sched m
  have hVm := hV m
  show StepValid _ (projConfig A (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m))
    (mapEvent (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m) (sched m))
  generalize cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m = C at hI hVm ⊢
  generalize sched m = e at hVm ⊢
  cases e with
  | oracleStep o1 p out =>
      obtain ⟨arg, k, hk, hA⟩ := hVm
      exact ⟨arg, fun out => hostOf (k out), by simp [projConfig, hk, projStatus], hA⟩
  | procStep p =>
      by_cases hm : mapEvent C (.procStep p) = .procStep p
      · rw [hm]; trivial
      · obtain ⟨c, v, W, idx, snapV, hP, hidx⟩ := mapEvent_ne_procStep hm
        have hmap : mapEvent C (.procStep p) = .oracleStep (.inr c.o2) p (bgViewOf v W snapV) := by
          simp [mapEvent, hP, hidx]
        rw [hmap]
        refine ⟨v, c.cont, by simp [projConfig, hP, projStatus], ?_⟩
        have hbg := hI.bg c.o2
        have hph : (snapOf C c.o2).phase p = some (v, .readVal W idx snapV) := by
          simp [snapOf, bgPhaseOf, hP]
        obtain ⟨hV0, hO0, -, -, -, -⟩ := hbg.readVal_spec p v W idx snapV hph
        have hinv : bgInvoked (snapOf C c.o2) p = some v := by
          simp only [bgInvoked, hph]; exact hV0
        have hout : (bgStepP (snapOf C c.o2) p).out =
            Function.update (snapOf C c.o2).out p (some (bgViewOf v W snapV)) := by
          rw [bgStepP_out, hph]; simp [hidx]
        have hvalid := bgInv_isValidIS (bgInv_stepP hbg p)
        refine ⟨by simp [projConfig_oracle_inr, hinv], hO0, ?_⟩
        have hrun : (OracleState.withResp ((projConfig A C).oracle (.inr c.o2)) p
            (bgViewOf v W snapV)).toKISRun = bgRun (bgStepP (snapOf C c.o2) p) := by
          simp only [OracleState.toKISRun, OracleState.withResp, projConfig_oracle_inr, bgRun,
            bgInvoked_stepP, hout]
          congr 1
          funext q
          simp [Function.update_apply]
        exact (congrArg IsValidIS hrun).mpr hvalid

/-- A running process keeps its local state while it takes no step. -/
theorem proc_stable {OId : Type} [DecidableEq OId] {RId' RVal' : Type} [DecidableEq RId']
    {OIn OOut : OId → Type} {State' In' Out' : Type}
    (B : CARWAlgo n RId' RVal' OId OIn OOut State' In' Out')
    (C0 : CARWConfig n RId' RVal' OId OIn OOut State' Out') (sched : ℕ → StepEvent n OId OOut)
    (p : Fin n) {st : State'} {m1 : ℕ} (hrun : (cfgAt B C0 sched m1).proc p = .running st) :
    ∀ m2, m1 ≤ m2 → (∀ j, m1 ≤ j → j < m2 → sched j ≠ .procStep p) →
      (cfgAt B C0 sched m2).proc p = .running st := by
  intro m2 h12 hno
  induction m2 with
  | zero =>
      have : m1 = 0 := by omega
      subst this; exact hrun
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le h12 with h | h
      · rw [← h]; exact hrun
      · have hm := ih (by omega) (fun j hj hjm => hno j hj (by omega))
        show (stepConfig B (cfgAt B C0 sched m) (sched m)).proc p = .running st
        by_cases hact : (sched m).actor = p
        · cases hsm : sched m with
          | procStep q =>
              rw [hsm] at hact; simp only [StepEvent.actor] at hact; subst hact
              exact absurd hsm (hno m (by omega) (by omega))
          | oracleStep o q out =>
              rw [hsm] at hact; simp only [StepEvent.actor] at hact; subst hact
              rw [stepConfig_oracleStep_of_not_waiting B _ out
                (fun arg k h => by rw [hm] at h; cases h)]
              exact hm
        · rw [stepConfig_proc_of_ne B _ _ hact]; exact hm

/-- The first `procStep p` at or after `m`. -/
theorem exists_first_procStep {OId : Type} {OOut : OId → Type} (sched : ℕ → StepEvent n OId OOut)
    (p : Fin n) (m : ℕ) (h : ∃ j ≥ m, sched j = .procStep p) :
    ∃ j ≥ m, sched j = .procStep p ∧ ∀ i, m ≤ i → i < j → sched i ≠ .procStep p := by
  classical
  have hP : ∃ j, m ≤ j ∧ sched j = .procStep p := by
    obtain ⟨j, hj, he⟩ := h; exact ⟨j, hj, he⟩
  refine ⟨Nat.find hP, (Nat.find_spec hP).1, (Nat.find_spec hP).2, ?_⟩
  intro i hi hlt he
  exact Nat.find_min hP hlt ⟨hi, he⟩

/-- The final step of an invocation returns the process to its host continuation. -/
theorem final_step_proc [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n}
    {c : BGCall n OId2 State V} {v : V} {W : Finset (Fin n)} {idx : ℕ}
    {snapV : Fin n → Option V} (hP : C.proc p = .running (.bg c v (.readVal W idx snapV)))
    (hidx : ¬ idx < n) :
    (stepConfig (compileIS A) C (.procStep p)).proc p =
      .running (.host (c.cont (bgViewOf v W snapV))) := by
  rw [stepConfig_procStep_running _ _ hP, compileIS_step_eq]
  simp [compileISStep, hidx, execAction]

/-- A Borowsky–Gafni step either finishes the invocation or stays inside it. -/
theorem bg_step_proc [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (C : CompConfig n RId RVal OId1 OId2 OIn1 OOut1 State Out V) {p : Fin n}
    {c : BGCall n OId2 State V} {v : V} {ph : BGPh n V}
    (hP : C.proc p = .running (.bg c v ph)) :
    (∃ s, (stepConfig (compileIS A) C (.procStep p)).proc p = .running (.host s)) ∨
      ∃ ph', (stepConfig (compileIS A) C (.procStep p)).proc p = .running (.bg c v ph') := by
  by_cases hfin : ∃ W idx snapV, ph = .readVal W idx snapV ∧ ¬ idx < n
  · obtain ⟨W, idx, snapV, rfl, hidx⟩ := hfin
    exact Or.inl ⟨_, final_step_proc A C hP hidx⟩
  · have hnf : ∀ W idx snapV, ph = .readVal W idx snapV → idx < n :=
      fun W idx snapV h => Classical.byContradiction fun hc => hfin ⟨W, idx, snapV, h, hc⟩
    obtain ⟨ph', M, hEq, -⟩ := bg_step_nonfinal_shape A C hP hnf
    exact Or.inr ⟨ph', by rw [hEq]; simp⟩

/-- **Wait-freedom of Borowsky–Gafni:** a process that takes infinitely many steps leaves
every invocation (by induction on `bgMeasure`). -/
theorem bg_exits [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) (inp : Fin n → In)
    (sched : ℕ → StepEvent n OId1 OOut1) (p : Fin n)
    (hinf : ∀ k, ∃ m ≥ k, sched m = .procStep p) :
    ∀ μ m (c : BGCall n OId2 State V) (v : V) (ph : BGPh n V),
      (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m).proc p =
        .running (.bg c v ph) →
      bgMeasure (snapOf (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m) c.o2) p
        = μ →
      ∃ m' ≥ m, ∃ s,
        (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m').proc p =
          .running (.host s) := by
  intro μ
  induction μ using Nat.strong_induction_on
  rename_i μ ih
  intro m c v ph hP hμ
  obtain ⟨m2, hm2, hs2, hno⟩ := exists_first_procStep sched p m (hinf m)
  have hP2 := proc_stable (compileIS A) _ sched p hP m2 hm2 hno
  have hbg := (compInv_cfgAt A inp sched m2).bg c.o2
  have hph2 : (snapOf (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m2)
      c.o2).phase p = some (v, ph) := by simp [snapOf, bgPhaseOf, hP2]
  have hph : (snapOf (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m)
      c.o2).phase p = some (v, ph) := by simp [snapOf, bgPhaseOf, hP]
  have hμ2 : bgMeasure (snapOf (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m2)
      c.o2) p = μ := by
    rw [← hμ]; simp only [bgMeasure, hph, hph2]
  have hstep : cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched (m2 + 1) =
      stepConfig (compileIS A) (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m2)
        (.procStep p) := by
    show stepConfig _ _ (sched m2) = _; rw [hs2]
  rcases bg_step_proc A _ hP2 with ⟨s, hs⟩ | ⟨ph', hph'⟩
  · exact ⟨m2 + 1, by omega, s, by rw [hstep]; exact hs⟩
  · have hlt : bgMeasure (snapOf (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched
        (m2 + 1)) c.o2) p < μ := by
      rw [hstep, snapOf_step_bg_self A _ hP2, ← hμ2]
      exact bgMeasure_stepP_lt hbg (by rw [hph2]; simp)
    obtain ⟨m', hm', s, hs⟩ := ih _ hlt (m2 + 1) c v ph' (by rw [hstep]; exact hph') rfl
    exact ⟨m', by omega, s, hs⟩

/-- **Fairness transfer:** every fair compiled run induces a fair host run. A process waiting on
an `IS` oracle in the host run is inside a Borowsky–Gafni invocation, which it leaves by
wait-freedom (`bg_exits`). -/
theorem hostSched_fair [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (O1 : OracleSpec n OId1 OIn1 OOut1) (inp : Fin n → In) (sched : ℕ → StepEvent n OId1 OOut1)
    (correct : Finset (Fin n))
    (hF : FairOn (compileIS A) O1 (initCARWConfig (compileIS A) inp) correct sched) :
    FairOn A (sumOracleSpec O1 (isOracleSpec n OId2 V)) (initCARWConfig A inp) correct
      (hostSched A inp sched) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp k
    obtain ⟨m1, hm1, hs1⟩ := hF.1 p hp k
    by_cases hmap : hostSched A inp sched m1 = .procStep p
    · exact ⟨m1, hm1, hmap⟩
    · have hmap' : mapEvent (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m1)
          (.procStep p) ≠ .procStep p := by
        intro h; apply hmap; show mapEvent _ (sched m1) = _; rw [hs1]; exact h
      obtain ⟨c, v, W, idx, snapV, hP, hidx⟩ := mapEvent_ne_procStep hmap'
      have hhost : (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched (m1 + 1)).proc p =
          .running (.host (c.cont (bgViewOf v W snapV))) := by
        show (stepConfig _ _ (sched m1)).proc p = _; rw [hs1]; exact final_step_proc A _ hP hidx
      obtain ⟨m2, hm2, hs2, hno⟩ := exists_first_procStep sched p (m1 + 1) (hF.1 p hp (m1 + 1))
      have hP2 := proc_stable (compileIS A) _ sched p hhost m2 hm2 hno
      refine ⟨m2, by omega, ?_⟩
      show mapEvent _ (sched m2) = _
      rw [hs2]; simp [mapEvent, hP2]
  · intro p hp k
    obtain ⟨m1, hm1, hcond⟩ := hF.2.1 p hp k
    have key : ∀ m s, (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m).proc p =
        .running (.host s) →
        (cfgAt A (initCARWConfig A inp) (hostSched A inp sched) m).proc p = .running s := by
      intro m s hs; rw [← projConfig_cfgAt A inp sched m]; simp [projConfig, hs, projStatus]
    generalize hP : (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m1).proc p = st
      at hcond
    cases st with
    | running st' =>
        cases st' with
        | host s => exact ⟨m1, hm1, by rw [key m1 s hP]; trivial⟩
        | stop s =>
            refine ⟨m1, hm1, ?_⟩
            rw [← projConfig_cfgAt A inp sched m1]; simp [projConfig, hP, projStatus]
        | bg c v ph =>
            obtain ⟨m', hm', s, hs⟩ := bg_exits A inp sched p (hF.1 p hp) _ m1 c v ph hP rfl
            exact ⟨m', by omega, by rw [key m' s hs]; trivial⟩
    | halted =>
        refine ⟨m1, hm1, ?_⟩
        rw [← projConfig_cfgAt A inp sched m1]; simp [projConfig, hP, projStatus]
    | waiting o1 arg k' =>
        refine ⟨m1, hm1, ?_⟩
        rw [← projConfig_cfgAt A inp sched m1]
        simp only [projConfig, hP, projStatus]
        exact hcond
  · intro q hq
    obtain ⟨K, hK⟩ := hF.2.2 q hq
    exact ⟨K, fun m hm h => hK m hm (mapEvent_eq_procStep h)⟩

/-- The induced host schedule has the same "has taken a step" predicate: a process's first
step is always a host step. -/
theorem hasTakenStepBefore_hostSched [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V)
    (inp : Fin n → In) (sched : ℕ → StepEvent n OId1 OOut1) (m : ℕ) (p : Fin n) :
    hasTakenStepBefore (hostSched A inp sched) m p = hasTakenStepBefore sched m p := by
  simp only [hasTakenStepBefore, decide_eq_decide]
  constructor
  · rintro ⟨j, hj, he⟩; exact ⟨j, hj, mapEvent_eq_procStep he⟩
  · rintro ⟨j, hj, he⟩
    obtain ⟨j0, -, hs0, hno⟩ := exists_first_procStep sched p 0 ⟨j, Nat.zero_le _, he⟩
    have hP0 : (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched 0).proc p =
        .running (.host (A.init p (inp p))) := rfl
    have hP := proc_stable (compileIS A) _ sched p hP0 j0 (Nat.zero_le _) hno
    have hj0 : j0 ≤ j := Nat.le_of_not_lt fun h => hno j (Nat.zero_le _) h he
    refine ⟨j0, by omega, ?_⟩
    show mapEvent _ (sched j0) = _
    rw [hs0]; simp [mapEvent, hP]

/-- Decisions of the compiled run equal those of the induced host run. -/
theorem decided_cfgAt [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2] [DecidableEq V]
    (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State In Out V) (inp : Fin n → In)
    (sched : ℕ → StepEvent n OId1 OOut1) (m : ℕ) :
    (cfgAt (compileIS A) (initCARWConfig (compileIS A) inp) sched m).decided =
      (cfgAt A (initCARWConfig A inp) (hostSched A inp sched) m).decided := by
  rw [← projConfig_cfgAt A inp sched m]; rfl

end Sim

/-! ## Transfer Theorems -/

section Transfer

variable {n : ℕ} {RId RVal OId1 OId2 : Type} {OIn1 OOut1 : OId1 → Type} {State V : Type}

/-- **`IS` elimination for set agreement:** if `A` solves `t`-resilient `x`-set agreement using
oracles `O1` plus wait-free `IS` objects, then `compileIS A` solves it using `O1` alone. -/
theorem compileIS_solvesXSetAgree [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State V V V)
    (O1 : OracleSpec n OId1 OIn1 OOut1) (t x : ℕ)
    (hA : SolvesXSetAgree A (sumOracleSpec O1 (isOracleSpec n OId2 V)) t x) :
    SolvesXSetAgree (compileIS A) O1 t x := by
  intro inp correct sched hcard hV hF
  obtain ⟨hT, hS⟩ := hA inp correct (hostSched A inp sched) hcard
    (hostSched_valid A O1 inp sched hV) (hostSched_fair A O1 inp sched correct hF)
  refine ⟨fun p hp => ?_, fun m => ?_⟩
  · obtain ⟨m, v, h⟩ := hT p hp
    exact ⟨m, v, by rw [decided_cfgAt]; exact h⟩
  · rw [decided_cfgAt]; exact hS m

/-- **`IS` elimination for `k`-IS implementations:** if `A` implements a `t`-resilient `k`-IS
object using oracles `O1` plus wait-free `IS` objects, then so does `compileIS A` using `O1`
alone. -/
theorem compileIS_implementsKIS [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State V (Finset (Fin n × V)) V)
    (O1 : OracleSpec n OId1 OIn1 OOut1) (t k : ℕ)
    (hA : ImplementsKIS A (sumOracleSpec O1 (isOracleSpec n OId2 V)) t k) :
    ImplementsKIS (compileIS A) O1 t k := by
  intro inp correct sched hcard hV hF
  obtain ⟨hT, hS⟩ := hA inp correct (hostSched A inp sched) hcard
    (hostSched_valid A O1 inp sched hV) (hostSched_fair A O1 inp sched correct hF)
  refine ⟨fun p hp => ?_, fun m => ?_⟩
  · obtain ⟨m, S, h⟩ := hT p hp
    exact ⟨m, S, by rw [decided_cfgAt]; exact h⟩
  · have h := hS m
    simp only [hasTakenStepBefore_hostSched] at h
    rw [decided_cfgAt]; exact h

/-- **`IS` elimination for wait-free `IS` implementations.** -/
theorem compileIS_implementsIS [DecidableEq RId] [DecidableEq OId1] [DecidableEq OId2]
    [DecidableEq V] (A : HostAlgo n RId RVal OId1 OId2 OIn1 OOut1 State V (Finset (Fin n × V)) V)
    (O1 : OracleSpec n OId1 OIn1 OOut1)
    (hA : ImplementsIS A (sumOracleSpec O1 (isOracleSpec n OId2 V))) :
    ImplementsIS (compileIS A) O1 := by
  intro inp correct sched hcard hV hF
  obtain ⟨hT, hS⟩ := hA inp correct (hostSched A inp sched) hcard
    (hostSched_valid A O1 inp sched hV) (hostSched_fair A O1 inp sched correct hF)
  refine ⟨fun p hp => ?_, fun m => ?_⟩
  · obtain ⟨m, S, h⟩ := hT p hp
    exact ⟨m, S, by rw [decided_cfgAt]; exact h⟩
  · have h := hS m
    simp only [hasTakenStepBefore_hostSched] at h
    rw [decided_cfgAt]; exact h

end Transfer

end PNP.DelporteFRR22BGSimulation
