/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AspnesHT18AbortableLockCore
import PNP.EghbaliW18SignalModelCore
import PNP.EGWZ19SignalDetectionCore
import PNP.JayantiJ18AbortableQueueCore
import PNP.JayantiJ18InvariantsAndAFCFS
import PNP.JayantiJ18StarvationAndAmortizedRMR

/-!
# JayantiJ18 Deterministic Abortable Mutual Exclusion Atlas

Unifies the formalization of Jayanti and Jayanti, *Constant Amortized RMR Complexity Deterministic
Abortable Mutual Exclusion Algorithm for CC and DSM Models* (`arXiv:1809.04561v1`, PODC 2019,
ACM TOPC 2021) with zero direct Mathlib imports over the shared-memory lock, signal-schedule, and
last-occurrence foundations.

## Main Components
- **Concrete executable witnesses (`decide`):**
  - `jj18_n2_transition_witness`: two-process execution exercising acquire, wait, exit/wake,
    abort, node reclamation, allocate-on-use space `≤ 6`, and bounded DSM/CC RMR costs.
  - `jj18_digitF_repaired_witness`: repaired `digitF` table (`digitF .line11 = 4`) and exact
    decimal distance monotonicity witnesses.
  - `jj18_cc_amortized_five_witness`: exact `α_CC(8) = 5` (`n = 2`) and `α_CC(11) = 5` (`n = 3`)
    witnesses refuting the paper's claimed `≤ 4` bound for Lines 8 and 11.
  - `jj18_dsm_refutes_seven_witness`: periodic `n = 4` DSM counterexample reaching `218` DSM RMRs
    across `31` attempts (`218 > 217 = 7 * 31`) under `defaultDsmOwner 4`.
- **Master verification bundle (`JayantiJ18CompletePackage` / `jayantiJ18_complete_atlas`):**
  combines `Theorem 5.1` (`2n + 2` space), `Theorem 4.1` (unique `(k, A, Q)` and `I_1..I_{12}`),
  `Corollary 4.1.1` (Mutual Exclusion), `Theorem 4.2` (`AFCFS`), Wait-Free Exit (`≤ 2`),
  Fast Abort (`≤ 6`), `Lemma 4.3`, repaired `Lemma 4.4`, `Theorem 4.5` (Starvation Freedom),
  `Lemma 5.2`, repaired `Lemma 5.3`, tight `Theorem 5.4` (`totalRMR_DSM ≤ 8 * attempts`,
  `totalRMR_CC ≤ 12 * attempts`, abort-free `≤ 6` DSM / `≤ 10` CC), sharpness witnesses, and
  cross-module anchor bridges.
-/

set_option autoImplicit false

namespace PNP.JayantiJ18AbortableMutexAtlas

open PNP.AspnesHT18AbortableLockCore
open PNP.EghbaliW18SignalModelCore
open PNP.EGWZ19SignalDetectionCore (exists_last_mem_split)
open PNP.JayantiJ18AbortableQueueCore
open PNP.JayantiJ18InvariantsAndAFCFS
open PNP.JayantiJ18StarvationAndAmortizedRMR

/-! ## Section 1: Concrete Executable Witnesses (`decide`) -/

/-- Two-process schedule exercising normal acquire, contention wait, CS exit/wake, and second
process entering CS. -/
def n2NormalWakeSched : Schedule 2 :=
  [ .step 0, .step 0, .step 0,
    .step 1, .step 1, .step 1, .step 1,
    .step 0, .step 0,
    .step 1, .step 1, .step 1 ]

/-- Two-process schedule exercising abort behind a CS holder followed by Line 1 node reclamation
(jumping directly `line1 → line3` without a Line 2 `FAS(Tail)`). -/
def n2AbortReclaimSched : Schedule 2 :=
  [ .step 0, .step 0, .step 0,
    .step 1, .step 1, .step 1,
    .abort 1, .step 1, .step 1, .step 1,
    .step 1 ]

/-- Concrete `n = 2` execution witness verified by kernel reduction (`decide`):
1. `n2NormalWakeSched` transitions `0` through CS and wakes `1` into CS (`pc 0 = line1`,
   `pc 1 = line7`, `2` attempts, allocate-on-use space `≤ 6`),
2. `n2AbortReclaimSched` aborts `1` cleanly to Remainder and then reclaims its queued node on its
   next Line 1 step (`pc 1 = line3`, `pc 0 = line7`, `3` attempts, allocate-on-use space `≤ 6`). -/
theorem jj18_n2_transition_witness :
    let cfgW := execCfg (initCfg 2) n2NormalWakeSched
    let cfgR := execCfg (initCfg 2) n2AbortReclaimSched
    cfgW.pc 0 = .line1 ∧ cfgW.pc 1 = .line7 ∧
      totalAttempts n2NormalWakeSched = 2 ∧
      totalRMR_DSM (defaultDsmOwner 2) n2NormalWakeSched ≤ 8 * totalAttempts n2NormalWakeSched ∧
      totalRMR_CC n2NormalWakeSched ≤ 12 * totalAttempts n2NormalWakeSched ∧
      allocateOnUseSpace (execSharedSteps (initCfg 2) n2NormalWakeSched) ≤ 6 ∧
    cfgR.pc 0 = .line7 ∧ cfgR.pc 1 = .line3 ∧
      totalAttempts n2AbortReclaimSched = 3 ∧
      allocateOnUseSpace (execSharedSteps (initCfg 2) n2AbortReclaimSched) ≤ 6 := by
  decide

/-- Concrete `decide` verification of the repaired `digitF` table (`f(11) = 4`, fixing the
paper's `f(11) = 3` omission so `11 → 1` strictly decreases `δ`) and concrete decimal distances. -/
theorem jj18_digitF_repaired_witness :
    digitF .line7 false = 1 ∧
      digitF .line3 false = 2 ∧
      digitF .line6 false = 2 ∧
      digitF .line1 false = 3 ∧
      digitF .line11 false = 4 ∧
      digitF .line11 true = 4 ∧
      digitF .line10 false = 5 ∧
      digitF .line9 false = 6 ∧
      digitF .line5 false = 7 ∧
      digitF .line4 true = 8 ∧
      digitF .line4 false = 9 ∧
      digitF .line1 false < digitF .line11 false ∧
      digitF .line11 false < digitF .line10 false ∧
      deltaFormula 3 2 7 = 3370 ∧
      deltaFormula 2 1 4 < deltaFormula 2 1 5 ∧
      deltaFormula 2 2 9 < deltaFormula 2 1 4 := by
  decide

/-- Concrete witnesses refuting the paper's `α_CC(8), α_CC(11) ≤ 4` claim (`n = 2` for Line 8 and
`n = 3` for Line 11, both incurring exact CC amortized cost `5 = 1 + 3 + 1`). -/
theorem jj18_cc_amortized_five_witness :
    (let cfg := execCfg (initCfg 2) ccLine8WitnessSched
     let out := stepProc cfg 0
     cfg.pc 0 = .line8 ∧ cfg.go 1 = false ∧ cfg.cached 1 = true ∧
       out.ccCost = 1 ∧ out.ccCost + phiCC out.cfg' = phiCC cfg + 5) ∧
    (let cfg := execCfg (initCfg 3) ccLine11WitnessSched
     let out := stepProc cfg 1
     cfg.pc 1 = .line11 ∧ cfg.go 2 = false ∧ cfg.cached 2 = true ∧
       out.ccCost = 1 ∧ out.ccCost + phiCC out.cfg' = phiCC cfg + 5) :=
  ⟨cc_line8_witness_five, cc_line11_witness_five⟩

/-- Concrete `n = 4` DSM counterexample witness refuting `totalRMR_DSM ≤ 7 * totalAttempts`:
steady-state cycle adds `2` attempts and `16` DSM RMRs (`8`/attempt), and `12` iterations achieve
`218 > 217 = 7 * 31` DSM RMRs under `defaultDsmOwner 4`. -/
theorem jj18_dsm_refutes_seven_witness :
    (let c := execCfg (initCfg 4) dsmSteadySetup4
     execCfg c dsmCycle4 = c ∧
       totalAttempts_from c dsmCycle4 = 2 ∧
       totalRMR_DSM_from (defaultDsmOwner 4) c dsmCycle4 = 16) ∧
    totalAttempts dsmRefutesSevenSched = 31 ∧
    totalRMR_DSM (defaultDsmOwner 4) dsmRefutesSevenSched = 218 ∧
    7 * totalAttempts dsmRefutesSevenSched <
      totalRMR_DSM (defaultDsmOwner 4) dsmRefutesSevenSched :=
  ⟨⟨dsmCycle4_fixed_point.1, dsmCycle4_fixed_point.2.1, dsmCycle4_fixed_point.2.2.1⟩,
    dsm_refutes_seven.1, dsm_refutes_seven.2.1, dsm_refutes_seven.2.2⟩

/-! ## Section 2: Unified `JayantiJ18CompletePackage` and Master Atlas Theorem -/

/-- Complete verification package uniting all space, safety, fairness, liveness, wait-free exit,
fast abort, amortized RMR, and sharpness theorems for `JayantiJ18` at arbitrary process count `n`. -/
structure JayantiJ18CompletePackage (n : Nat) where
  -- `Theorem 5.1`: shared object universe has cardinality `2n + 2`, and every execution uses at
  -- most `2n + 2` distinct shared objects (`allocateOnUpdateSpace ≤ allocateOnUseSpace ≤ 2n + 2`).
  space_bound :
    Fintype.card (JJ18Obj n) = 2 * n + 2 ∧
    (∀ (cfg : JJ18Cfg n) (σ : Schedule n),
      allocateOnUpdateSpace (execSharedSteps cfg σ) ≤
        allocateOnUseSpace (execSharedSteps cfg σ) ∧
      allocateOnUseSpace (execSharedSteps cfg σ) ≤ 2 * n + 2) ∧
    (∀ (cfg : JJ18Cfg n) (σ₁ σ₂ : Schedule n),
      allocateOnUseSpace (execSharedSteps cfg (σ₁ ++ σ₂)) ≤
        allocateOnUseSpace (execSharedSteps cfg σ₁) +
          allocateOnUseSpace (execSharedSteps (execCfg cfg σ₁) σ₂))
  -- `Theorem 4.1`: every reachable configuration has a unique `(a_0, Q)` satisfying `I_1..I_{12}`.
  main_invariant :
    ∀ {cfg : JJ18Cfg n}, Reachable cfg →
      MainInv cfg (extractDecomp cfg) ∧
      ∀ d : QueueDecomp n, MainInv cfg d → d = extractDecomp cfg
  -- `Corollary 4.1.1`: deterministic Mutual Exclusion (`pc p = line7 ∧ pc q = line7 → p = q`).
  mutual_exclusion :
    ∀ {cfg : JJ18Cfg n}, Reachable cfg →
      ∀ {p q : Fin n}, cfg.pc p = .line7 → cfg.pc q = .line7 → p = q
  -- `Theorem 4.2`: Abortable First-Come First-Served (`AFCFS`).
  afcfs :
    ∀ {cfg₁ : JJ18Cfg n}, Reachable cfg₁ →
      ∀ (σ₂ σ₃ : Schedule n) {p p' : Fin n},
        cfg₁.pc p = .line3 →
        p' ∉ extractQueue (execCfg cfg₁ σ₂) →
        (∀ τ₁ τ₂, σ₂ = τ₁ ++ τ₂ → τ₂ ≠ [] → ((execCfg cfg₁ τ₁).pc p).inWaitRoom = true) →
        (∀ τ₁ τ₂, σ₃ = τ₁ ++ τ₂ → τ₂ ≠ [] →
          ((execCfg (execCfg cfg₁ σ₂) τ₁).pc p).inWaitRoom = true) →
        (execCfg (execCfg cfg₁ σ₂) σ₃).pc p' ≠ .line7
  -- Wait-Free Exit: from CS (`line7`), at most `2` own steps reach Remainder (`line1`).
  exit_wait_free :
    ∀ (cfg : JJ18Cfg n) (σ : Schedule n) (p : Fin n),
      cfg.pc p = .line7 → 2 ≤ procStepCount p σ →
      ∃ σ₁ σ₂ : Schedule n, σ = σ₁ ++ σ₂ ∧
        procStepCount p σ₁ ≤ 2 ∧ (execCfg cfg σ₁).pc p = .line1
  -- Fast Abort: after `.abort p` in Try (`line2..line6`), at most `6` own steps reach Remainder.
  abort_fast :
    ∀ (cfg : JJ18Cfg n) (σ : Schedule n) (p : Fin n),
      (cfg.pc p).inTryPostLine1 = true → 6 ≤ procStepCount p σ →
      ∃ σ₁ σ₂ : Schedule n, σ = σ₁ ++ σ₂ ∧
        procStepCount p σ₁ ≤ 6 ∧ (execCfg (stepAct cfg (.abort p)).cfg' σ₁).pc p = .line1
  -- `Lemma 4.3` & repaired `Lemma 4.4` (`f(11) = 4`, nonempty active `Ψ(p, C)`).
  distance_and_promoters :
    (∀ {cfg : JJ18Cfg n}, Reachable cfg → ∀ {p : Fin n}, (cfg.pc p).inWaitOrCS = true →
      1 ≤ deltaVal cfg p ∧ (deltaVal cfg p = 1 ↔ cfg.pc p = .line7)) ∧
    (∀ {cfg : JJ18Cfg n}, Reachable cfg → ∀ {p : Fin n}, (cfg.pc p).inWaitRoom = true →
      (promoters cfg p).Nonempty ∧ ∀ r ∈ promoters cfg p, cfg.pc r ≠ .line1) ∧
    (∀ {cfg : JJ18Cfg n}, Reachable cfg → ∀ {p : Fin n}, (cfg.pc p).inWaitRoom = true →
      ∀ (π : Fin n), (π = p → cfg.abortFlag p = false) →
        let cfg' := (stepProc cfg π).cfg'
        (cfg'.pc p).inWaitOrCS = true ∧
        (π ∈ promoters cfg p → deltaVal cfg' p < deltaVal cfg p) ∧
        (π ∉ promoters cfg p →
          deltaVal cfg' p < deltaVal cfg p ∨
            (deltaVal cfg' p = deltaVal cfg p ∧ promoters cfg' p = promoters cfg p)))
  -- `Theorem 4.5`: Starvation Freedom for non-aborting Try passages under fair schedules.
  starvation_freedom :
    ∀ (S : Nat → SchedAct n), FairSchedule S → ∀ (p : Fin n) (t₀ : Nat),
      ((execPrefix S t₀).pc p).inWaitRoom = true →
      (execPrefix S t₀).abortFlag p = false →
      (∀ t, t₀ ≤ t → S t ≠ .abort p) →
      ∃ t : Nat, t₀ ≤ t ∧ (execPrefix S t).pc p = .line7
  -- `Lemma 5.2` & `Theorem 5.4` (DSM): per-line `α_DSM`, tight `≤ 8` overall, `≤ 6` abort-free,
  -- plus `n = 4` `> 7` refutation and asymptotic sharpness `< 8`.
  dsm_amortized_rmr :
    (∀ {cfg : JJ18Cfg n}, Reachable cfg →
      ∀ {owner : JJ18Obj n → Option (Fin n)}, ValidDsmOwner owner → ∀ π : Fin n,
        (stepProc cfg π).dsmCost owner + phiDSM (stepProc cfg π).cfg' ≤
          phiDSM cfg + alphaDSM (cfg.pc π)) ∧
    (∀ {owner : JJ18Obj n → Option (Fin n)}, ValidDsmOwner owner → ∀ σ : Schedule n,
      totalRMR_DSM owner σ ≤ 8 * totalAttempts σ) ∧
    (∀ {owner : JJ18Obj n → Option (Fin n)}, ValidDsmOwner owner → ∀ {σ : Schedule n},
      AbortFree σ → totalRMR_DSM owner σ ≤ 6 * totalAttempts σ) ∧
    (7 * totalAttempts dsmRefutesSevenSched <
      totalRMR_DSM (defaultDsmOwner 4) dsmRefutesSevenSched) ∧
    (∀ {a b : Nat}, 0 < b → a < 8 * b →
      ∃ σ : Schedule 4, a * totalAttempts σ < b * totalRMR_DSM (defaultDsmOwner 4) σ)
  -- Repaired `Lemma 5.3` & `Theorem 5.4` (CC): per-line `α_CC` (`α_CC(8) = α_CC(11) = 5`),
  -- `≤ 11 * attempts + joined ≤ 12 * attempts`, abort-free `≤ 10 * attempts`, and `= 5` witnesses.
  cc_amortized_rmr :
    (∀ {cfg : JJ18Cfg n}, Reachable cfg → ∀ π : Fin n,
      (stepProc cfg π).ccCost + phiCC (stepProc cfg π).cfg' ≤
        phiCC cfg + alphaCC (cfg.pc π) + (if cfg.joined π = true then 0 else 1)) ∧
    (∀ σ : Schedule n,
      totalRMR_CC σ ≤ 11 * totalAttempts σ + joinedCount (execCfg (initCfg n) σ) ∧
      totalRMR_CC σ ≤ 12 * totalAttempts σ ∧
      totalRMR_CC σ ≤ 11 * totalAttempts σ + n) ∧
    (∀ {σ : Schedule n}, AbortFree σ →
      totalRMR_CC σ ≤ 9 * totalAttempts σ + joinedCount (execCfg (initCfg n) σ) ∧
      totalRMR_CC σ ≤ 10 * totalAttempts σ) ∧
    (let cfg := execCfg (initCfg 2) ccLine8WitnessSched
     (stepProc cfg 0).ccCost + phiCC (stepProc cfg 0).cfg' = phiCC cfg + 5) ∧
    (let cfg := execCfg (initCfg 3) ccLine11WitnessSched
     (stepProc cfg 1).ccCost + phiCC (stepProc cfg 1).cfg' = phiCC cfg + 5)

/-- **Master `JayantiJ18` Atlas Theorem:** For every process count `n : Nat`, Algorithm 1 satisfies
the complete verification bundle `JayantiJ18CompletePackage n`. -/
theorem jayantiJ18_complete_atlas (n : Nat) : Nonempty (JayantiJ18CompletePackage n) :=
  ⟨{
    space_bound :=
      ⟨fintype_card_jj18Obj n,
       fun cfg σ => theorem_5_1_space_bound cfg σ,
       fun cfg σ₁ σ₂ => jj18_allocateOnUseSpace_append_le cfg σ₁ σ₂⟩
    main_invariant := fun {_} hreach =>
      let hinv := mainInv_extractDecomp hreach
      ⟨hinv, fun _ hd => queueDecomp_unique hd hinv⟩
    mutual_exclusion := fun {_} hreach {_ _} hp hq =>
      corollary_4_1_1_mutual_exclusion hreach hp hq
    afcfs := fun {_} hreach σ₂ σ₃ {_ _} hdw hfresh hs₂ hs₃ =>
      theorem_4_2_afcfs hreach σ₂ σ₃ hdw hfresh hs₂ hs₃
    exit_wait_free := fun cfg σ p h7 hst =>
      wait_free_exit cfg σ p h7 hst
    abort_fast := fun cfg σ p htry hst =>
      fast_abort cfg σ p htry hst
    distance_and_promoters :=
      ⟨fun {_} hreach {_} hp => lemma_4_3 hreach hp,
       fun {_} hreach {_} hp => promoters_nonempty_and_active (mainInv_extractDecomp hreach) hp,
       fun {_} hreach {_} hp π hnoab => lemma_4_4 hreach hp π hnoab⟩
    starvation_freedom := fun S hfair p t₀ hw haf hnoab =>
      theorem_4_5_starvation_freedom S hfair p t₀ hw haf hnoab
    dsm_amortized_rmr :=
      ⟨fun {_} hreach {_} hown π => lemma_5_2_dsm (mainInv_extractDecomp hreach) hown π,
       fun {_} hown σ => theorem_5_4_dsm_bound hown σ,
       fun {_} hown {_} haf => theorem_5_4_dsm_abort_free_bound hown haf,
       dsm_refutes_seven.2.2,
       fun {_ _} hb hlt => dsm_tight_asymptotic_eight hb hlt⟩
    cc_amortized_rmr :=
      ⟨fun {_} hreach π => lemma_5_3_cc (mainInv_extractDecomp hreach) π,
       fun σ => theorem_5_4_cc_bound σ,
       fun {_} haf => theorem_5_4_cc_abort_free_bound haf,
       cc_line8_witness_five.2.2.2.2,
       cc_line11_witness_five.2.2.2.2⟩
  }⟩

/-- Cross-module anchor bridge connecting `JayantiJ18` directly to `AspnesHT18AbortableLockCore`
(`allocateOnUseSpace`), `EghbaliW18SignalModelCore` (`Schedule`, `schedStepProcs`), and
`EGWZ19SignalDetectionCore` (`exists_last_mem_split`). -/
theorem jayantiJ18_anchor_bridge {n : Nat} (cfg : JJ18Cfg n) (σ : Schedule n) :
    allocateOnUseSpace (execSharedSteps cfg σ) ≤ 2 * n + 2 ∧
      (∀ s ∈ execSharedSteps cfg σ, s.proc ∈ schedStepProcs σ) ∧
      (∀ p : Fin n, 0 < procStepCount p σ →
        ∃ σ₁ σ₂ : Schedule n,
          σ = σ₁ ++ [.step p] ++ σ₂ ∧ p ∉ schedStepProcs σ₂) :=
  ⟨(theorem_5_1_space_bound cfg σ).2,
   fun _ hs => proc_mem_schedStepProcs_of_mem_execSharedSteps cfg σ hs,
   fun _ hpos => exists_last_step_split hpos⟩

end PNP.JayantiJ18AbortableMutexAtlas
