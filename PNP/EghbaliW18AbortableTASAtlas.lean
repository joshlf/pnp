/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EghbaliW18AbortableLBTheorem

/-!
# EghbaliW18 Abortable TAS Lower Bound Atlas (`0` Direct Mathlib Imports)

Unifies the five-module formalization of Aryaz Eghbali and Philipp Woelfel (*DISC 2018*,
`doi:10.4230/LIPIcs.DISC.2018.21`, `arXiv:1805.04840v1`) across:
1. Repaired constants `(30, 180, c = 12, max ℓ 2, 16ℓ² - 10ℓ + 1, 8ℓ + 3, n ≥ 2^192)` and
   concrete Figure 1 abortable `CAS` execution witnesses.
2. `Claim 24`, `Lemma 25` (`(30, 180)` low-contention), `Claim 26`, `Lemma 27` (`(8ℓ + 3)`
   high-contention), `Claim 28` (poised-RMR advancement), Round Induction (`(I1)–(I6)`), and
   `Theorem 3` (`Ω(log n / log log n)` RMR lower bound for deadlock-free abortable LE and TAS in
   both DSM and CC models).
3. `Theorem 1` (`O(1)` CC RMR abortable `CAS` implementation with wait-free abort countdown and
   failed-abort non-interference) and the structural bridge to `EGWZ19` signal detection.
-/

set_option autoImplicit false

namespace PNP.EghbaliW18AbortableTASAtlas

open PNP.EghbaliW18SignalModelCore
open PNP.EghbaliW18SignalModelCore.AbortableLEAlg
open PNP.EghbaliW18RoundReductionCore
open PNP.EghbaliW18RoundReductionCore.AbortableLEAlg
open PNP.EghbaliW18RoundStepCore
open PNP.EghbaliW18AbortableLBTheorem

/-! ## Section 1: Concrete Constant Sanity Checks and Figure 1 `CAS` Witnesses -/

/-- Exact arithmetic sanity checks (`decide`) for the repaired constants `(30, 180, c = 12,
`max ℓ 2`, `16ℓ² - 10ℓ + 1`, `8ℓ + 3`, `n ≥ 2^192`) at boundary values `ℓ ∈ {2, 3, 4}` and
`log₂ n = 192`. -/
theorem eghbali18_repaired_constants_check :
    (2 ^ 7 ≤ 192 ∧ 192 < 2 ^ 8) ∧
      24 * (7 + 1) ≤ 192 ∧
      192 / (12 * (7 + 1)) = 2 ∧
      30 * max 2 2 = 60 ∧
      180 * (max 2 2) ^ 2 = 720 ∧
      16 * 2 ^ 2 - 10 * 2 + 1 = 45 ∧
      8 * 2 + 3 = 19 ∧
      (16 * 2 ^ 2 - 10 * 2 + 1) * 4 ≤ 180 * 2 ^ 2 ∧
      16 * 3 ^ 2 - 10 * 3 + 1 = 115 ∧
      8 * 3 + 3 = 27 ∧
      (16 * 3 ^ 2 - 10 * 3 + 1) * 4 ≤ 180 * 3 ^ 2 ∧
      16 * 4 ^ 2 - 10 * 4 + 1 = 217 ∧
      8 * 4 + 3 = 35 ∧
      (16 * 4 ^ 2 - 10 * 4 + 1) * 4 ≤ 180 * 4 ^ 2 := by
  decide

/-- Executable Figure 1 `CAS` witness (`n = 2`, `V = Nat`): process `0` wins `CAS(10, 42)` in
`8` CC RMRs while process `1` (`CAS(10, 99)`) loses internal `TAS`, receives `.abort 1`, and
terminates with `.halted none` inside the `≤ 8` RMR budget and `abortFuel ≤ 6`. -/
theorem cas_fig1_concrete_witness :
    let ops : Fin 2 → CASOp Nat := fun p => if p = 0 then .cas 10 42 else .cas 10 99
    let σ : List (CASAct 2) :=
      [ .step 0 false, .step 0 false, .step 0 false,
        .step 1 false, .step 1 false, .step 1 false,
        .abort 1, .step 1 true,
        .step 0 false, .step 0 false, .step 0 false, .step 0 false, .step 0 false ]
    let st := casRun (initCASState 10 ops) σ
    st.pc 0 = .halted (some 10) ∧
      st.pc 1 = .halted none ∧
      st.aborted 1 = true ∧
      st.ptrD = 1 ∧
      st.pageVal 1 = 42 ∧
      st.ccRMR 0 ≤ 8 ∧
      st.ccRMR 1 ≤ 8 ∧
      CASAct.abort 1 ∈ σ := by
  let ops : Fin 2 → CASOp Nat := fun p => if p = 0 then .cas 10 42 else .cas 10 99
  let σ : List (CASAct 2) :=
    [ .step 0 false, .step 0 false, .step 0 false,
      .step 1 false, .step 1 false, .step 1 false,
      .abort 1, .step 1 true,
      .step 0 false, .step 0 false, .step 0 false, .step 0 false, .step 0 false ]
  have hthm := theorem1_abortable_cas_cc_constant_rmr 10 ops σ
  have hpc0 : (casRun (initCASState 10 ops) σ).pc 0 = .halted (some 10) := by
    simp [casRun, casStep, initCASState, σ, ops]
  have hpc1 : (casRun (initCASState 10 ops) σ).pc 1 = .halted none := by
    simp [casRun, casStep, initCASState, σ, ops]
  have hpd : (casRun (initCASState 10 ops) σ).ptrD = 1 := by
    simp [casRun, casStep, initCASState, σ, ops]
  have hpv : (casRun (initCASState 10 ops) σ).pageVal 1 = 42 := by
    simp [casRun, casStep, initCASState, σ, ops]
  have hsub := hthm.2.1 1 hpc1
  exact ⟨hpc0, hpc1, hsub.1, hpd, hpv, hthm.1 0, hthm.1 1, hsub.2⟩

/-! ## Section 2: Master EghbaliW18 Verification Package and Atlas Theorem -/

/-- Complete formal verification package combining repaired `Claim 24`/`Lemma 25` and
`Claim 26`/`Lemma 27` round steps, `Claim 28`, Round Induction (`(I1)–(I6)`, `c = 12`),
`Theorem 3` (DSM and CC RMR lower bounds for abortable LE and TAS), `Theorem 1` (`O(1)` CC RMR
abortable `CAS`), and the `EGWZ19` structural bridge. -/
structure EghbaliW18AbortableTASPackage (n : Nat) where
  -- Size threshold `n ≥ 2^192` ensuring `ℓ(n) ≥ 2` and `2^96` multiplicative slack.
  hn : 2 ^ 192 ≤ n
  -- Repaired constants sanity witness for `(30, 180, c = 12, max ℓ 2, 16ℓ² - 10ℓ + 1, 8ℓ + 3)`.
  constants_ok :
    (2 ^ 7 ≤ 192 ∧ 192 < 2 ^ 8) ∧ 24 * (7 + 1) ≤ 192 ∧ 192 / (12 * (7 + 1)) = 2 ∧
      30 * max 2 2 = 60 ∧ 180 * (max 2 2) ^ 2 = 720 ∧ 16 * 2 ^ 2 - 10 * 2 + 1 = 45 ∧
      8 * 2 + 3 = 19
  -- Depth well-formedness `ellParam n ≥ 2`.
  hℓ2 : 2 ≤ ellParam n
  -- `Eq.(51)` power bound leaving `2^96` multiplicative slack below `n`.
  pow_slack : (Nat.log 2 n) ^ (12 * (ellParam n - 1)) * 2 ^ 96 ≤ n
  -- Unified RMR count is pointwise bounded above by both `dsmRMRProc` and `ccRMRProc`.
  rmr_le_dsm_cc : ∀ {R : Nat} {V : Type} (owner : Fin R → Fin n) (p : Fin n)
      (E : List (ExecEvent n R V)),
    rmrProc owner p E ≤ dsmRMRProc owner p E ∧ rmrProc owner p E ≤ ccRMRProc p E
  -- `Lemma 25`: `(30, 180)` low-contention round step (`|Q'| ≥ |P| / (180 * (max ℓ 2)^2) - 1`).
  lemma25_low : ∀ {R : Nat} {S V : Type} (A : AbortableLEAlg n R S V) [DecidableEq V],
    A.AbortableLESafety → ∀ (ℓ : Nat) {σ₀ : Schedule n}, A.SafeSched σ₀ →
    ∀ {P : Finset (Fin n)}, Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀)) →
    (∀ p ∈ P, tookSharedStep p (A.execTrace A.initConfig σ₀) = true) →
    (∀ p ∈ P, PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p) →
    (∀ p ∈ P, rmrProc A.owner p (A.execTrace A.initConfig σ₀) ≤ ℓ) →
    (∀ p ∈ P, SchedAct.abort p ∉ σ₀) →
    (P.card / 2 ≤ (P.filter (fun p =>
        (poisedReadReg A (A.execCfg A.initConfig σ₀) p).isSome)).card ∨
      P.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r =>
        ∃ p ∈ P, poisedReg A (A.execCfg A.initConfig σ₀) p = some r)).card) →
    ∃ Q ⊆ P, ∃ σ : Schedule n, P.card / (180 * (max ℓ 2) ^ 2) - 1 ≤ Q.card ∧
      (∀ a ∈ σ, schedProc a ∈ Q ∪ A.lostSet (A.execCfg A.initConfig σ₀)) ∧
      A.SafeSched σ ∧ Disjoint Q (A.lostSet (A.execCfg A.initConfig σ)) ∧
      (∀ q ∈ Q, rmrProc A.owner q (A.execTrace A.initConfig σ) =
        rmrProc A.owner q (A.execTrace A.initConfig σ₀) + 1) ∧
      (∀ q ∈ Q, tookSharedStep q (A.execTrace A.initConfig σ) = true) ∧
      (∀ p, SchedAct.abort p ∈ σ → SchedAct.abort p ∈ σ₀)
  -- `Lemma 27`: high-contention round step (`|P'| ≥ |P|/10`) via `Claim 26` (`8ℓ + 3`).
  lemma27_high : ∀ {R : Nat} {S V : Type} (A : AbortableLEAlg n R S V) [DecidableEq V],
    A.AbortableLECorrect → ∀ (ℓ : Nat), 1 ≤ ℓ →
    (∀ σ q, rmrProc A.owner q (A.execTrace A.initConfig σ) ≤ ℓ) →
    ∀ {σ₀ : Schedule n}, A.SafeSched σ₀ → ∀ {P : Finset (Fin n)},
    Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀)) →
    (∀ p ∈ P, tookSharedStep p (A.execTrace A.initConfig σ₀) = true) →
    (∀ p ∈ P, PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p) →
    (∀ p ∈ P, SchedAct.abort p ∉ σ₀) →
    ¬ (P.card / 2 ≤ (P.filter (fun p =>
        (poisedReadReg A (A.execCfg A.initConfig σ₀) p).isSome)).card) →
    ¬ (P.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r : Fin R =>
        ∃ p ∈ P, poisedReg A (A.execCfg A.initConfig σ₀) p = some r)).card) →
    ∃ (σ' : Schedule n) (P' : Finset (Fin n)),
      P' ⊆ P ∧ P.card / 10 ≤ P'.card ∧ A.SafeSched σ' ∧
      Disjoint P' (A.lostSet (A.execCfg A.initConfig σ')) ∧
      (∀ p ∈ P', rmrProc A.owner p (A.execTrace A.initConfig σ') =
        rmrProc A.owner p (A.execTrace A.initConfig σ₀) + 1) ∧
      (∀ p ∈ P', tookSharedStep p (A.execTrace A.initConfig σ') = true) ∧
      (∀ p ∈ P', SchedAct.abort p ∉ σ')
  -- `Claim 28`: zero-RMR advancement of unlost processes to poised-RMR states.
  claim28_poised : ∀ {R : Nat} {S V : Type} (A : AbortableLEAlg n R S V),
    A.AbortableLECorrect → ∀ {σ₀ : Schedule n}, A.SafeSched σ₀ → ∀ {P : Finset (Fin n)},
    Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀)) →
    (∀ p ∈ P, tookSharedStep p (A.execTrace A.initConfig σ₀) = true) →
    (∀ p ∈ P, SchedAct.abort p ∉ σ₀) →
    ∃ (Q : Finset (Fin n)) (σ_D : Schedule n),
      Q ⊆ P ∧ P.card - 1 ≤ Q.card ∧ A.SafeSched σ_D ∧
      Disjoint Q (A.lostSet (A.execCfg A.initConfig σ_D)) ∧
      (∀ q ∈ Q, tookSharedStep q (A.execTrace A.initConfig σ_D) = true) ∧
      (∀ q ∈ Q, PoisedRMR A (A.execTrace A.initConfig σ_D) (A.execCfg A.initConfig σ_D) q) ∧
      (∀ q ∈ Q, rmrProc A.owner q (A.execTrace A.initConfig σ_D) =
        rmrProc A.owner q (A.execTrace A.initConfig σ₀)) ∧
      (∀ q ∈ Q, SchedAct.abort q ∉ σ_D)
  -- `Theorem 3` for deadlock-free abortable LE (`Ω(log n / log log n)` DSM and CC RMRs).
  theorem3_le : ∀ {R : Nat} {S V : Type} (A : AbortableLEAlg n R S V) [DecidableEq V],
    A.AbortableLECorrect → (∀ p, A.isHalted A.initConfig p = false) →
    let lb := Nat.log 2 n / (24 * (Nat.log 2 (Nat.log 2 n) + 1))
    ∃ (σ : Schedule n) (q : Fin n),
      lb ≤ rmrProc A.owner q (A.execTrace A.initConfig σ) ∧
      lb ≤ dsmRMRProc A.owner q (A.execTrace A.initConfig σ) ∧
      lb ≤ ccRMRProc q (A.execTrace A.initConfig σ)
  -- `Theorem 3` for deadlock-free linearizable abortable TAS (`Ω(log n / log log n)` RMRs).
  theorem3_tas : ∀ {R : Nat} {S V : Type} (T : AbortableTASAlg n R S V) [DecidableEq V],
    AbortableTASSafety T → T.toAbortableLE.DeadlockFreeParticipating →
    T.toAbortableLE.BoundedAborts →
    (∀ p, T.toAbortableLE.isHalted T.toAbortableLE.initConfig p = false) →
    let lb := Nat.log 2 n / (24 * (Nat.log 2 (Nat.log 2 n) + 1))
    ∃ (σ : Schedule n) (q : Fin n),
      lb ≤ rmrProc T.owner q (T.toAbortableLE.execTrace T.toAbortableLE.initConfig σ) ∧
      lb ≤ dsmRMRProc T.owner q (T.toAbortableLE.execTrace T.toAbortableLE.initConfig σ) ∧
      lb ≤ ccRMRProc q (T.toAbortableLE.execTrace T.toAbortableLE.initConfig σ)
  -- `Theorem 1`: Figure 1 abortable `CAS` incurs `≤ 8` CC RMRs with wait-free abort countdown.
  theorem1_cas_cc : ∀ {V : Type} [DecidableEq V] (v₀ : V) (ops : Fin n → CASOp V)
      (σ : List (CASAct n)),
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
      (casStep st (.step p abortFail)).pageLeader = st.pageLeader)
  -- Structural bridge linking `(n + 1)`-process abortable LE with `EGWZ19` signal detection.
  egwz19_bridge : ∀ {m R : Nat} {V_bb S_s S_r S V : Type} [Fintype V_bb] [DecidableEq V],
    m + 1 = n →
    ∀ (sys : PNP.EGWZ19SignalDetectionCore.SignalDetectionSys m V_bb S_s S_r),
    sys.SolvesSignalDetection →
    ∀ (A : AbortableLEAlg (m + 1) R S V), A.AbortableLECorrect →
    (∀ p, A.isHalted A.initConfig p = false) →
    m * (m + 1) / 2 + 1 ≤ Fintype.card V_bb ∧
    (let lb := Nat.log 2 (m + 1) / (24 * (Nat.log 2 (Nat.log 2 (m + 1)) + 1))
     ∃ (σ : Schedule (m + 1)) (q : Fin (m + 1)),
       lb ≤ rmrProc A.owner q (A.execTrace A.initConfig σ) ∧
       lb ≤ dsmRMRProc A.owner q (A.execTrace A.initConfig σ) ∧
       lb ≤ ccRMRProc q (A.execTrace A.initConfig σ)) ∧
    (∀ α : PNP.EGWZ19SignalDetectionCore.Schedule m,
      (∀ q, SchedAct.abort q ∉ schedFromEGWZ α) ∧
      (PNP.EGWZ19SignalDetectionCore.ReaderOnly α →
        projSched (Finset.univ.erase (egwzProcToFin .sig)) (schedFromEGWZ α) =
          schedFromEGWZ α))

/-- **Master `EghbaliW18` Atlas Theorem:** Every `n ≥ 2^192` constructs a complete
`EghbaliW18AbortableTASPackage n` unifying `Claim 24`–`28`, `Theorem 3` (DSM and CC abortable
LE / TAS lower bounds), `Theorem 1` (`O(1)` CC RMR abortable `CAS`), and the `EGWZ19` bridge. -/
theorem eghbali18_abortable_tas_atlas {n : Nat} (hn : 2 ^ 192 ≤ n) :
    Nonempty (EghbaliW18AbortableTASPackage n) := by
  refine ⟨{
    hn := hn
    constants_ok := by decide
    hℓ2 := two_le_ellParam hn
    pow_slack := log_pow_ell_sub_one_le hn
    rmr_le_dsm_cc := fun {_ _} owner p E =>
      ⟨rmrProc_le_dsmRMRProc owner p E, rmrProc_le_ccRMRProc owner p E⟩
    lemma25_low := fun {_ _ _} A _ hs_alg ℓ {_} hs {_} hdisj htook hpo hrmr hnab hlow =>
      lemma25_low_contention A hs_alg ℓ hs hdisj htook hpo hrmr hnab hlow
    lemma27_high := fun {_ _ _} A _ hcor ℓ hℓ hall {_} hs {_} hdisj htook hpo hnab h1 h2 =>
      lemma27_high_contention A hcor ℓ hℓ hall hs hdisj htook hpo hnab h1 h2
    claim28_poised := fun {_ _ _} A hcor {_} hs {_} hdisj htook hnab =>
      claim28_poised_rmr A hcor hs hdisj htook hnab
    theorem3_le := fun {_ _ _} A _ hcor hinit => theorem3_abortable_le_rmr_lb A hcor hinit hn
    theorem3_tas := fun {_ _ _} T _ hsaf hdf hbab hinit =>
      theorem3_abortable_tas_rmr_lb T hsaf hdf hbab hinit hn
    theorem1_cas_cc := fun {_} _ v₀ ops σ => theorem1_abortable_cas_cc_constant_rmr v₀ ops σ
    egwz19_bridge := fun {_ _ _ _ _ _ _} _ _ hm sys hsol A hcor hinit =>
      egwz19_signal_detection_eghbali18_bridge sys hsol A hcor hinit (hm ▸ hn)
  }⟩

end PNP.EghbaliW18AbortableTASAtlas
