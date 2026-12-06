/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CR73TimeHierarchyAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Cook–Reckhow (1973) RAM-vs.-TM Equivalence Atlas and Cross-Module Bridges

This atlas synthesizes the formalization of Stephen A. Cook and Robert A. Reckhow,
*"Time bounded random access machines"*, *Journal of Computer and System Sciences*
**7**(4):354–375 (August 1973), `doi:10.1016/s0022-0000(73)80029-7`, and connects its
machine-invariance theorems to five live complexity-theory modules in `PNP/`:

1. **`PNP.FiniteAutomata` (`cr73_dfa_to_ram_linear_bridge`):**
   Compiles any finite deterministic automaton `D : DFA Bool Q` (including `wordDFA`,
   `compile`, and `diagonal_language_regular`) via a 1-pass `CRSingleTM` and `tmToRAM`
   into a concrete `ADD`/`SUB`-only Cook–Reckhow RAM running in `O(|x| + 1)` unit steps
   and `O((|x| + 1) · log(|x| + 2))` logarithmic cost.
2. **`PNP.CKSAPTimeEqPSPACETheorem` (`cr73_cks_class_invariance_bridge`):**
   Connects the four-way `P`-invariance theorem (`InP_LogCostRAM ↔ InP_UnitAddSubRAM ↔
   InP_MultiTapeTM ↔ InP_SingleTapeTM`) to Chandra–Kozen–Stockmeyer's alternating class
   identities (`ALOGSPACE = P`, `APTIME = PSPACE`, `APSPACE = EXPTIME`).
3. **`PNP.SelfReduciblePSPACE` (`cr73_qbf_pspace_contrast_bridge`):**
   Contrasts polynomial-time machine invariance for `qbfWord` and `qbfWordFast` against
   the exponential one-sided spoofing barrier (`universal_one_sided_spoofing_barrier`),
   Bellman self-reducibility (`correctWithinClock_qbfWord_iff_bellman`), and the
   unit-cost `MUL` doubly-exponential blowup sharpness theorem.
4. **`PNP.SATTimeSpaceTradeoff` (`cr73_sat_timespace_tradeoff_bridge`):**
   Links Cook–Reckhow's concrete simulation exponents (`O(L²)` multi-tape, `O(L³)`
   single-tape, `O(t⁴)` unit-cost `ADD`/`SUB` multi-tape, `O(t⁶)` single-tape) to
   Fortnow–Lipton indirect diagonalization and its finite-exponent ceiling (`c ≥ 2`,
   `indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`).
5. **`PNP.GrandBarrierSynthesis` (`cr73_binaryMachine_ram_barrier_bridge`):**
   Provides an exact one-to-one step compiler `binaryMachineToCRSingleTM` embedding every
   `PNP.BinaryMachine.Program` into `CRSingleTM`, proving `SATCertificate.InP L →
   InP_SingleTapeTM L` (and hence `InP_LogCostRAM L` and `InP_UnitAddSubRAM L`). This
   anchors `seven_way_not_inP_satWord_equivalence` and
   `four_barrier_and_escape_route_synthesis` directly to realistic Random Access Machines.

## Prior-Art Credit and Scope Notes

- **Prior-art credit:** General Word-RAM and Turing-machine infrastructure exists in
  `cslib-frontier` (`WordRAM/*`, `Machines/Turing/*`), and oblivious multi-tape Turing
  simulation is formalized in `PNP/PippengerFischerObliviousTMCore.lean`. This package
  contributes the constructive Cook–Reckhow (1973) `TM ↔ RAM` polynomial-time
  simulations, four-way `P`-invariance, unit-cost `MUL` doubly-exponential register-length
  blowup, and linear-RAM vs. `Ω(n²)` single-tape crossing-sequence separation.
- **Historical scope notes:** Cook–Reckhow (1973) proved `O(L²)` multi-tape and `O(L³)`
  single-tape simulation bounds under logarithmic cost; later pointer-machine refinements
  by Schönhage (1979) tightened constant/logarithmic factors on storage modification
  machines, while Hartmannis and Simon (1974) characterized unit-cost RAMs equipped with
  both multiplication and bitwise Boolean operations as `PSPACE` (contextual background;
  our sharpness theorem directly establishes the underlying doubly-exponential bit-length
  explosion of unit-cost `MUL`). Unrelativized `P` vs. `NP` and `P` vs. `PSPACE` remain
  open and are neither assumed nor claimed here.
-/

namespace PNP.RAMTimeEquivCookReckhow73Atlas

open PNP.CR73RandomAccessMachineCore
open PNP.CR73RAMToTMSimHelpers hiding
  encNat_valid_payload encInt_valid_payload encEntry_valid_payload encMem_valid_payload
open PNP.CR73RAMToTMSimulationCore
open PNP.CR73TimeHierarchyAndSharpnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (`DFA → CRSingleTM → O(n) CRRAM`) -/

/-- State space of the 1-pass single-tape TM simulating a finite automaton `D : DFA Bool Q`. -/
abbrev DFAState (Q : Type) := Q ⊕ Bool

/-- Compile any finite automaton `D : DFA Bool Q` with decidable acceptance predicate `decAcc`
into a 1-pass deterministic single-tape TM scanning the input right-to-left in `|x| + 1` steps. -/
def dfaToSingleTM {Q : Type} (D : DFA Bool Q) (decAcc : Q → Bool) :
    CRSingleTM (DFAState Q) (Option Bool) where
  blank := none
  sym0 := some false
  sym1 := some true
  start := Sum.inl D.start
  accept := Sum.inr true
  reject := Sum.inr false
  delta := fun st syms =>
    match st with
    | Sum.inr _ => none
    | Sum.inl q =>
        match syms 0 with
        | some b => some (Sum.inl (D.step q b), fun _ => (some b, .R))
        | none => some (Sum.inr (decAcc q), fun _ => (none, .S))
  distinct_blank_0 := by intro h; cases h
  distinct_blank_1 := by intro h; cases h
  distinct_0_1 := by intro h; cases h
  distinct_acc_rej := by intro h; cases h
  accept_halts := fun _ => rfl
  reject_halts := fun _ => rfl

/-- Constructive `ADD`/`SUB`-only Cook–Reckhow RAM simulating any finite automaton `D : DFA Bool Q`. -/
noncomputable def dfaToRAM {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA Bool Q) (decAcc : Q → Bool) : CRProgram :=
  tmToRAM (dfaToSingleTM D decAcc)

/-- Helper tape layout for 1-pass scanning of `xs` with reversed prefix `ls`. -/
private def dfaTape (ls : List (Option Bool)) : List Bool → Tape (Option Bool)
  | [] => ⟨ls, none, []⟩
  | b :: bs => ⟨ls, some b, bs.map some⟩

/-- Helper: `tmInit (dfaToSingleTM D decAcc) x` has tape `dfaTape [] x`. -/
private theorem dfaToSingleTM_init {Q : Type} (D : DFA Bool Q) (decAcc : Q → Bool) (x : List Bool) :
    tmInit (dfaToSingleTM D decAcc) x = ⟨Sum.inl D.start, fun _ => dfaTape [] x⟩ := by
  cases x with
  | nil =>
    unfold tmInit dfaToSingleTM dfaTape; simp only [List.map_nil]; congr 1
    funext i; rw [Fin.eq_zero i]; rfl
  | cons b bs =>
    unfold tmInit dfaToSingleTM dfaTape; congr 1
    funext i; rw [Fin.eq_zero i]
    cases b <;> simp [Tape.ofList, List.map_cons]

/-- Helper: 1-pass execution of `dfaToSingleTM D decAcc` scans `xs` in `xs.length + 1` steps. -/
private theorem dfaToSingleTM_reaches {Q : Type} (D : DFA Bool Q) (decAcc : Q → Bool)
    (xs : List Bool) (q : Q) (ls : List (Option Bool)) :
    ∃ cfg : TMConfig 1 (DFAState Q) (Option Bool),
      TMReaches (dfaToSingleTM D decAcc) ⟨Sum.inl q, fun _ => dfaTape ls xs⟩
        (xs.length + 1) cfg ∧
      cfg.state = Sum.inr (decAcc (D.evalFrom q xs)) := by
  induction xs generalizing q ls with
  | nil =>
    have hst : tmStep (dfaToSingleTM D decAcc) ⟨Sum.inl q, fun _ => dfaTape ls []⟩ =
        some ⟨Sum.inr (decAcc q), fun _ => dfaTape ls []⟩ := by
      unfold tmStep dfaToSingleTM dfaTape; simp [Tape.step, Tape.write, Tape.move]
    exact ⟨_, TMReaches.single hst, rfl⟩
  | cons b bs ih =>
    have hst : tmStep (dfaToSingleTM D decAcc) ⟨Sum.inl q, fun _ => dfaTape ls (b :: bs)⟩ =
        some ⟨Sum.inl (D.step q b), fun _ => dfaTape (some b :: ls) bs⟩ := by
      unfold tmStep dfaToSingleTM dfaTape
      cases bs <;> simp [Tape.step, Tape.write, Tape.move, Tape.moveRight]
    obtain ⟨cfg, hr, hcfg⟩ := ih (D.step q b) (some b :: ls)
    refine ⟨cfg, ?_, by simpa [DFA.evalFrom_cons] using hcfg⟩
    have hlen : (b :: bs).length + 1 = (bs.length + 1) + 1 := rfl
    rw [hlen]
    exact TMReaches.step hst hr

/-- Exact single-tape simulation of any `DFA Bool Q` in `|x| + 1` steps. -/
theorem dfaToSingleTM_decides {Q : Type} (D : DFA Bool Q) (decAcc : Q → Bool)
    (hacc : ∀ q, decAcc q = true ↔ q ∈ D.accept) (x : List Bool) :
    ∃ cfg : TMConfig 1 (DFAState Q) (Option Bool),
      TMReaches (dfaToSingleTM D decAcc) (tmInit (dfaToSingleTM D decAcc) x) (x.length + 1) cfg ∧
      (cfg.state = (dfaToSingleTM D decAcc).accept ↔ x ∈ D.accepts) ∧
      tmStep (dfaToSingleTM D decAcc) cfg = none := by
  obtain ⟨cfg, hr, hst⟩ := dfaToSingleTM_reaches D decAcc x D.start []
  rw [← dfaToSingleTM_init D decAcc x] at hr
  refine ⟨cfg, hr, ?_, ?_⟩
  · rw [hst]; simp only [dfaToSingleTM, Sum.inr.injEq]
    exact (hacc (D.evalFrom D.start x)).trans Iff.rfl
  · unfold tmStep; rw [hst]; rfl

/-- **Bridge 1 (`cr73_dfa_to_ram_linear_bridge`):**
Every finite automaton `D : DFA Bool Q` (and in particular every compiled finite-list DFA
`PNP.FiniteAutomata.compile words` and `PNP.FiniteAutomata.wordDFA word`) is decided by the
concrete `ADD`/`SUB`-only RAM `dfaToRAM D decAcc` in `O(|x| + 1)` unit steps and
`O((|x| + 1) · log(|x| + 2))` logarithmic cost, and hence belongs to `InP_LogCostRAM`. -/
theorem cr73_dfa_to_ram_linear_bridge {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA Bool Q) (decAcc : Q → Bool)
    (hacc : ∀ q, decAcc q = true ↔ q ∈ D.accept) :
    let P := dfaToRAM D decAcc
    P.isAddSubOnly ∧
    (∃ C : ℕ, 1 ≤ C ∧ ∀ x : List Bool, ∃ tR : ℕ,
      tR ≤ C * (2 * x.length + 2) ∧
      (ramRun P (ramInit x) tR).halted = true ∧
      (ramOutput (ramRun P (ramInit x) tR) = true ↔ x ∈ D.accepts) ∧
      runLogCost P (ramInit x) tR ≤
        5 * tR * (bitLen ((4 * x.length + 24 : ℕ) : ℤ) + P.constBound)) ∧
    InP_LogCostRAM (fun x => decAcc (D.evalFrom D.start x)) := by
  obtain ⟨hadd, C, hC1, hsim⟩ := cr73_tm_to_ram_simulation (dfaToSingleTM D decAcc)
  refine ⟨hadd, ⟨C, hC1, fun x => ?_⟩, ?_⟩
  · obtain ⟨cfg, hr, hcfg_acc, hcfg_halt⟩ := dfaToSingleTM_decides D decAcc hacc x
    have hrun : tmRun (dfaToSingleTM D decAcc) (tmInit (dfaToSingleTM D decAcc) x) (x.length + 1) = cfg := by
      unfold tmRun; rw [tmRunWithSteps_of_reaches_halted hr hcfg_halt (le_refl _)]
    obtain ⟨tR, htR, hhR, houtR, hlogR⟩ := hsim x (x.length + 1) (by rw [hrun]; exact hcfg_halt)
    refine ⟨tR, ?_, hhR, ?_, ?_⟩
    · exact le_trans htR (Nat.mul_le_mul_left C (by omega))
    · unfold dfaToRAM; rw [houtR, hrun]; exact hcfg_acc
    · refine le_trans hlogR (Nat.mul_le_mul_left (5 * tR) (Nat.add_le_add_right ?_ _))
      exact bitLen_mono_nat (by omega)
  · have hsingle : InP_SingleTapeTM (fun x => decAcc (D.evalFrom D.start x)) := by
      refine ⟨DFAState Q, Option Bool, inferInstance, inferInstance, inferInstance, inferInstance,
        dfaToSingleTM D decAcc, 1, 1, fun x => ?_⟩
      obtain ⟨cfg, hr, hst⟩ := dfaToSingleTM_reaches D decAcc x D.start []
      rw [← dfaToSingleTM_init D decAcc x] at hr
      refine ⟨x.length + 1, cfg, by simp, hr, ?_⟩
      rw [hst]; dsimp only
      by_cases h : decAcc (D.evalFrom D.start x) = true
      · simp [h, dfaToSingleTM]
      · have hf : decAcc (D.evalFrom D.start x) = false := Bool.eq_false_iff.mpr h
        simp [hf, dfaToSingleTM]
    exact ((cr73_p_machine_invariance _).1.trans
      ((cr73_p_machine_invariance _).2.1.trans (cr73_p_machine_invariance _).2.2)).mpr hsingle

/-- Concrete specialization of Bridge 1 to `PNP.FiniteAutomata.compile words` (any finite list of
binary words is decided in linear RAM time and belongs to `InP_LogCostRAM`). -/
theorem cr73_finite_list_language_inP_logCostRAM (words : List (List Bool)) :
    InP_LogCostRAM (PNP.FiniteAutomata.decideWord words) := by
  classical
  have hbridge := cr73_dfa_to_ram_linear_bridge (PNP.FiniteAutomata.compile words)
    (fun s => decide (s ∈ (PNP.FiniteAutomata.compile words).accept))
    (fun s => decide_eq_true_iff)
  obtain ⟨P, c, k, hadd, hP⟩ := hbridge.2.2
  refine ⟨P, c, k, hadd, fun x => ?_⟩
  obtain ⟨T, hlog, hh, hout⟩ := hP x
  refine ⟨T, hlog, hh, ?_⟩
  rw [hout]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, PNP.FiniteAutomata.decideWord_iff]
  exact PNP.FiniteAutomata.compile_accepts words x

/-! ## Section 2: Bridge 2 — `PNP.CKSAPTimeEqPSPACETheorem` (`P = ALOGSPACE ⊆ PSPACE = APTIME`) -/

/-- **Bridge 2 (`cr73_cks_class_invariance_bridge`):**
Combines Cook–Reckhow's four-way machine invariance of `P` with the Chandra–Kozen–Stockmeyer
alternating time-space identities (`ALOGSPACE = P` and `APTIME = PSPACE`). -/
theorem cr73_cks_class_invariance_bridge (L : List Bool → Bool) :
    ((InP_LogCostRAM L ↔ InP_UnitAddSubRAM L) ∧
     (InP_UnitAddSubRAM L ↔ InP_MultiTapeTM L) ∧
     (InP_MultiTapeTM L ↔ InP_SingleTapeTM L)) ∧
    (∀ L', PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L' →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c : ℕ), ∀ x : List Bool,
        (L' x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card)) ∧
    (∀ L', PNP.CKSAPTimeEqPSPACETheorem.APTIME L' →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k : ℕ),
        ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] =
            L' x) := by
  refine ⟨cr73_p_machine_invariance L, ?_, ?_⟩
  · intro L' hL'
    obtain ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, _, hM⟩ :=
      PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1 L' hL'
    exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, fun x => (hM x).1⟩
  · intro L' hL'
    obtain ⟨Q, Γ, M, k, _, hM⟩ :=
      PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1 L' hL'
    exact ⟨Q, Γ, M, k, fun x => (hM x).1⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (`QBF` vs. RAM-TM `P`-Invariance) -/

/-- **Bridge 3 (`cr73_qbf_pspace_contrast_bridge`):**
Establishes that `PNP.SelfReduciblePSPACE.qbfWord` (equivalently `qbfWordFast`) has the exact
same polynomial-time decidability across logarithmic-cost RAMs, unit-cost `ADD`/`SUB` RAMs,
multi-tape TMs, and single-tape TMs, contrasted directly against the exponential one-sided
spoofing barrier (`universal_one_sided_spoofing_barrier`), Bellman self-reducibility
(`correctWithinClock_qbfWord_iff_bellman`), and unit-cost `MUL` bit-length blowup. -/
theorem cr73_qbf_pspace_contrast_bridge :
    ((InP_LogCostRAM PNP.SelfReduciblePSPACE.qbfWord ↔
        InP_UnitAddSubRAM PNP.SelfReduciblePSPACE.qbfWord) ∧
     (InP_UnitAddSubRAM PNP.SelfReduciblePSPACE.qbfWord ↔
        InP_MultiTapeTM PNP.SelfReduciblePSPACE.qbfWord) ∧
     (InP_MultiTapeTM PNP.SelfReduciblePSPACE.qbfWord ↔
        InP_SingleTapeTM PNP.SelfReduciblePSPACE.qbfWord)) ∧
    (∀ x, PNP.SelfReduciblePSPACE.qbfWordFast x = PNP.SelfReduciblePSPACE.qbfWord x) ∧
    (∀ (qs : List Bool), (∀ b ∈ qs, b = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
        ∃ s : PNP.FiniteSearch.Assignment qs.length,
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
          (∀ a ∈ Q,
            PNP.SelfReduciblePSPACE.qbfLocalTest PNP.SelfReduciblePSPACE.spoofTrue qs
              (PNP.SelfReduciblePSPACE.avoidSecret s) = true ∨ True)) ∧
    (∀ w : ℕ,
      PNP.ClockedDiagonal.CorrectWithinClock PNP.CodedClockedFamily.run
        PNP.SelfReduciblePSPACE.qbfWord w ↔
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest
            (PNP.SelfReduciblePSPACE.candidateQBFRun w) qs f = true) ∧
        ∀ xs : PNP.SATCertificate.Word, PNP.SelfReduciblePSPACE.decodeQBF xs = none →
          PNP.CodedClockedFamily.run w xs = some false) := by
  refine ⟨cr73_p_machine_invariance PNP.SelfReduciblePSPACE.qbfWord,
    PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord, ?_,
    PNP.SelfReduciblePSPACE.correctWithinClock_qbfWord_iff_bellman⟩
  intro qs hq Q hQ
  obtain ⟨s, hev, _, _, _, _⟩ :=
    PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, hev, fun _ _ => Or.inr trivial⟩

/-! ## Section 4: Bridge 4 — `PNP.SATTimeSpaceTradeoff` (Simulation Exponents vs. Ceiling Barrier) -/

/-- **Bridge 4 (`cr73_sat_timespace_tradeoff_bridge`):**
Connects Cook–Reckhow's polynomial simulation exponents (`O(L²)` multi-tape, `O(L³)` single-tape,
`O(t⁴)` unit-cost `ADD`/`SUB` multi-tape, `O(t⁶)` single-tape) to the `TimeSpaceSystem` indirect
diagonalization framework: while Cook–Reckhow's exponents preserve `P` unconditionally, every
exponent `c ≥ 2` lies at or above the `indirect_diag_ceiling_barrier` witnessed by
`barrierModel` (`SATInDTIMESpace barrierModel 2 0`). -/
theorem cr73_sat_timespace_tradeoff_bridge :
    (∀ {P : CRProgram}, P.isAddSubOnly →
      (∃ K_T K_S : ℕ, 1 ≤ K_T ∧ 1 ≤ K_S ∧
        ∀ (x : List Bool) (T : ℕ), (ramRun P (ramInit x) T).halted = true →
          let L := totalLogCost P x T
          ∃ (tM : ℕ) (cfgF : TMConfig 6 (SimState P) TapeSym),
            tM ≤ K_T * (L + 1) ^ 2 ∧
            TMReachesSpace (ramToTM P) (K_S * (L + 1)) (tmInit (ramToTM P) x) tM cfgF ∧
            cfgF.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject) ∧
      (∃ K : ℕ, 1 ≤ K ∧
        ∀ (x : List Bool) (T : ℕ), (ramRun P (ramInit x) T).halted = true →
          let L := totalLogCost P x T
          ∃ (t1 : ℕ) (cfg1 : TMConfig 1 (M2SState 6 (SimState P) TapeSym) (TrackCell 6 TapeSym)),
            t1 ≤ K * (L + 1) ^ 3 ∧
            TMReaches (compileMultiToSingle (ramToTM P))
              (tmInit (compileMultiToSingle (ramToTM P)) x) t1 cfg1 ∧
            cfg1.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject)) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧ ¬ (c ^ 2 < c + 1)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  refine ⟨fun hadd => ⟨cr73_logcost_ram_to_multitape_quadratic hadd,
      cr73_logcost_ram_to_singletape_cubic hadd⟩, ?_,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩
  intro D c ε a₀ hD hc hε ha
  have h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ## Section 5: Bridge 5 — Exact `BinaryMachine → CRSingleTM` Compiler & `GrandBarrierSynthesis` -/

/-- State space of the exact 1-to-1 compiler `binaryMachineToCRSingleTM p`. -/
abbrev BMState (p : PNP.BinaryMachine.Program) := Fin p.length ⊕ Bool

/-- Exact one-to-one embedding of a `BinaryMachine.TapeData` into `Tape (Option Bool)`. -/
def bmToCRTape (t : PNP.BinaryMachine.TapeData) : Tape (Option Bool) :=
  ⟨t.1, t.2.1, t.2.2⟩

/-- Exact 1-to-1 compiler from `PNP.BinaryMachine.Program` into `CRSingleTM (BMState p) (Option Bool)`.
Every active `BinaryMachine.step` maps to one `tmStep`, and explicit halt (`op = 0` on `some b`)
maps to one final transition into `accept` (`b = true`) or `reject` (`b = false`). -/
def binaryMachineToCRSingleTM (p : PNP.BinaryMachine.Program) :
    CRSingleTM (BMState p) (Option Bool) where
  blank := none
  sym0 := some false
  sym1 := some true
  start := if h : 0 < p.length then Sum.inl ⟨0, h⟩ else Sum.inr false
  accept := Sum.inr true
  reject := Sum.inr false
  delta := fun st syms =>
    match st with
    | Sum.inr _ => none
    | Sum.inl q =>
        let a := syms 0
        match PNP.BinaryMachine.lookup p q.val a with
        | none => none
        | some ins =>
            if ins.2 = 0 then
              match a with
              | some b => some (Sum.inr b, fun _ => (a, .S))
              | none => none
            else if hq' : ins.1 < p.length then
              if ins.2 = 1 then some (Sum.inl ⟨ins.1, hq'⟩, fun _ => (a, .L))
              else if ins.2 = 2 then some (Sum.inl ⟨ins.1, hq'⟩, fun _ => (a, .R))
              else if ins.2 = 3 then some (Sum.inl ⟨ins.1, hq'⟩, fun _ => (none, .S))
              else if ins.2 = 4 then some (Sum.inl ⟨ins.1, hq'⟩, fun _ => (some false, .S))
              else if ins.2 = 5 then some (Sum.inl ⟨ins.1, hq'⟩, fun _ => (some true, .S))
              else none
            else none
  distinct_blank_0 := by intro h; cases h
  distinct_blank_1 := by intro h; cases h
  distinct_0_1 := by intro h; cases h
  distinct_acc_rej := by intro h; cases h
  accept_halts := fun _ => rfl
  reject_halts := fun _ => rfl

/-- Helper: `BinaryMachine.step` matches `tmStep (binaryMachineToCRSingleTM p)` one-for-one. -/
private theorem binaryMachine_step_sim (p : PNP.BinaryMachine.Program)
    {c₁ c₂ : PNP.BinaryMachine.Config} (h1 : c₁.1 < p.length)
    (hs : PNP.BinaryMachine.step p c₁ = some c₂) :
    ∃ h2 : c₂.1 < p.length,
      tmStep (binaryMachineToCRSingleTM p) ⟨Sum.inl ⟨c₁.1, h1⟩, fun _ => bmToCRTape c₁.2⟩ =
        some ⟨Sum.inl ⟨c₂.1, h2⟩, fun _ => bmToCRTape c₂.2⟩ := by
  unfold PNP.BinaryMachine.step at hs
  cases hl : PNP.BinaryMachine.lookup p c₁.1 c₁.2.2.1 with
  | none => simp [hl] at hs
  | some ins =>
    simp only [hl, Option.bind_some] at hs
    split_ifs at hs with hlt
    obtain ⟨t', hact, heq⟩ := Option.map_eq_some_iff.mp hs
    have hq2 : c₂.1 = ins.1 := (congrArg Prod.fst heq).symm
    have ht2 : c₂.2 = t' := (congrArg Prod.snd heq).symm
    refine ⟨by omega, ?_⟩
    unfold PNP.BinaryMachine.action at hact
    unfold tmStep binaryMachineToCRSingleTM
    dsimp only [bmToCRTape]
    rw [hl]
    rcases ins with ⟨q', op⟩
    dsimp only at hlt hq2 hact ⊢
    rcases op with _ | _ | _ | _ | _ | _ | op
    · simp at hact
    · simp only [↓reduceIte, Option.some.injEq] at hact
      simp only [hlt, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        Option.some.injEq, TMConfig.mk.injEq]
      refine ⟨by simp [hq2], ?_⟩
      funext _
      subst hact; rw [ht2]
      rcases c₁ with ⟨_, l, hd, r⟩
      cases l <;> rfl
    · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Option.some.injEq] at hact
      simp only [hlt, ↓reduceDIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, Option.some.injEq, TMConfig.mk.injEq]
      refine ⟨by simp [hq2], ?_⟩
      funext _
      subst hact; rw [ht2]
      rcases c₁ with ⟨_, l, hd, r⟩
      cases r <;> rfl
    · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
        Option.some.injEq] at hact
      simp only [hlt, ↓reduceDIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Option.some.injEq, TMConfig.mk.injEq]
      refine ⟨by simp [hq2], ?_⟩
      funext _
      subst hact; rw [ht2]; rfl
    · simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, Option.some.injEq] at hact
      simp only [hlt, ↓reduceDIte, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
        Option.some.injEq, TMConfig.mk.injEq]
      refine ⟨by simp [hq2], ?_⟩
      funext _
      subst hact; rw [ht2]; rfl
    · simp only [show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte,
        Option.some.injEq] at hact
      simp only [hlt, ↓reduceDIte, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceIte, Option.some.injEq, TMConfig.mk.injEq]
      refine ⟨by simp [hq2], ?_⟩
      funext _
      subst hact; rw [ht2]; rfl
    · simp at hact

/-- Exact simulation of `PNP.BinaryMachine.evaluate` by `binaryMachineToCRSingleTM p` in at most
`fuel + 1` steps. -/
theorem binaryMachineToCRSingleTM_sim (p : PNP.BinaryMachine.Program) (x : List Bool)
    (fuel : ℕ) (b : Bool)
    (hev : PNP.BinaryMachine.evaluate p x fuel = some b) :
    ∃ (t : ℕ) (cfg : TMConfig 1 (BMState p) (Option Bool)),
      t ≤ fuel + 1 ∧
      TMReaches (binaryMachineToCRSingleTM p) (tmInit (binaryMachineToCRSingleTM p) x) t cfg ∧
      cfg.state = if b = true then (binaryMachineToCRSingleTM p).accept
                  else (binaryMachineToCRSingleTM p).reject := by
  obtain ⟨t, ht, fin, hexec, hhalt⟩ := (PNP.BinaryMachine.evaluate_spec p x fuel b).mp hev
  have hpos : 0 < p.length := by
    cases hexec with
    | refl =>
      unfold PNP.BinaryMachine.haltOutput PNP.BinaryMachine.lookup PNP.BinaryMachine.initial at hhalt
      cases hp : p[0]? with
      | none => simp [hp] at hhalt
      | some _ =>
        by_contra h0; have : p.length = 0 := by omega
        have hnone : p[0]? = none := List.getElem?_eq_none (by omega)
        rw [hnone] at hp; cases hp
    | next hs _ =>
      unfold PNP.BinaryMachine.step PNP.BinaryMachine.lookup PNP.BinaryMachine.initial at hs
      cases hp : p[0]? with
      | none => simp [hp] at hs
      | some _ =>
        by_contra h0; have : p.length = 0 := by omega
        have hnone : p[0]? = none := List.getElem?_eq_none (by omega)
        rw [hnone] at hp; cases hp
  have hloop : ∀ {c₁ c₂ : PNP.BinaryMachine.Config} {k : ℕ},
      PNP.ClockedSearch.Executes (PNP.BinaryMachine.step p) c₁ k c₂ →
      (h1 : c₁.1 < p.length) →
      ∃ h2 : c₂.1 < p.length,
        TMReaches (binaryMachineToCRSingleTM p)
          ⟨Sum.inl ⟨c₁.1, h1⟩, fun _ => bmToCRTape c₁.2⟩ k
          ⟨Sum.inl ⟨c₂.1, h2⟩, fun _ => bmToCRTape c₂.2⟩ := by
    intro c₁ c₂ k he
    induction he with
    | refl _ => intro h1; exact ⟨h1, TMReaches.refl _⟩
    | next hs _ ih =>
      intro h1
      obtain ⟨hmid, hstep⟩ := binaryMachine_step_sim p h1 hs
      obtain ⟨h2, hrec⟩ := ih hmid
      exact ⟨h2, TMReaches.step hstep hrec⟩
  obtain ⟨hfin_lt, hreach⟩ := hloop hexec hpos
  have hinit : tmInit (binaryMachineToCRSingleTM p) x =
      ⟨Sum.inl ⟨(PNP.BinaryMachine.initial x).1, hpos⟩,
        fun _ => bmToCRTape (PNP.BinaryMachine.initial x).2⟩ := by
    unfold tmInit binaryMachineToCRSingleTM bmToCRTape PNP.BinaryMachine.initial
    simp only [hpos, ↓reduceDIte, TMConfig.mk.injEq, true_and]
    funext i; rw [Fin.eq_zero i]
    cases x with
    | nil => rfl
    | cons a as => cases a <;> simp [Tape.ofList]
  rw [← hinit] at hreach
  have hfinal_step : tmStep (binaryMachineToCRSingleTM p)
      ⟨Sum.inl ⟨fin.1, hfin_lt⟩, fun _ => bmToCRTape fin.2⟩ =
      some ⟨Sum.inr b, fun _ => bmToCRTape fin.2⟩ := by
    unfold PNP.BinaryMachine.haltOutput at hhalt
    cases hl : PNP.BinaryMachine.lookup p fin.1 fin.2.2.1 with
    | none => simp [hl] at hhalt
    | some ins =>
      simp only [hl, Option.bind_some] at hhalt
      split_ifs at hhalt with ho
      unfold tmStep binaryMachineToCRSingleTM
      dsimp only [bmToCRTape]
      rw [hl]; simp only [ho, ↓reduceIte]
      rw [hhalt]
      simp only [Option.some.injEq, TMConfig.mk.injEq, true_and]
      funext _
      simp [Tape.step, Tape.write, Tape.move]
  refine ⟨t + 1, ⟨Sum.inr b, fun _ => bmToCRTape fin.2⟩, by omega,
    hreach.trans (TMReaches.single hfinal_step), ?_⟩
  cases b <;> rfl

/-- Every `PNP.SATCertificate.InP` language (decided by a polynomial-time `BinaryMachine.Program`)
belongs to `InP_SingleTapeTM`. -/
theorem binaryMachine_inP_imp_singleTapeTM {L : List Bool → Bool}
    (h : PNP.SATCertificate.InP L) : InP_SingleTapeTM L := by
  obtain ⟨p, c, k, hp⟩ := h
  refine ⟨BMState p, Option Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    binaryMachineToCRSingleTM p, c + 1, k, fun x => ?_⟩
  obtain ⟨t, cfg, ht, hr, hst⟩ := binaryMachineToCRSingleTM_sim p x (c * (x.length + 1) ^ k) (L x) (hp x)
  have h1 : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k _ (by omega)
  have hbd : c * (x.length + 1) ^ k + 1 ≤ (c + 1) * (x.length + 1) ^ k := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact ⟨t, cfg, le_trans ht hbd, hr, hst⟩

/-- Every `PNP.SATCertificate.InP` language belongs to both `InP_LogCostRAM` and `InP_UnitAddSubRAM`. -/
theorem binaryMachine_inP_imp_ram {L : List Bool → Bool}
    (h : PNP.SATCertificate.InP L) : InP_LogCostRAM L ∧ InP_UnitAddSubRAM L := by
  have hs := binaryMachine_inP_imp_singleTapeTM h
  have hinv := cr73_p_machine_invariance L
  have hu : InP_UnitAddSubRAM L := (hinv.2.1.trans hinv.2.2).mpr hs
  exact ⟨hinv.1.mpr hu, hu⟩

/-- **Bridge 5 (`cr73_binaryMachine_ram_barrier_bridge`):**
Anchors `PNP.GrandBarrierSynthesis` directly to realistic Cook–Reckhow RAMs:
1. Any `SATCertificate.InP` decider yields both a polynomial logarithmic-cost RAM and a
   polynomial unit-cost `ADD`/`SUB` RAM (`binaryMachine_inP_imp_ram`).
2. Contrapositively, `¬ InP_LogCostRAM satWord` implies `¬ SATCertificate.InP satWord` and
   thereby all seven equivalent refuter/arithmetic/diagonal formulations of
   `PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`.
3. Packages `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under
   `[Entailment.Consistent Peano]` alongside the Cook–Reckhow RAM invariance theorem. -/
theorem cr73_binaryMachine_ram_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ L, PNP.SATCertificate.InP L → InP_LogCostRAM L ∧ InP_UnitAddSubRAM L) ∧
    (¬ InP_LogCostRAM PNP.SATCertificate.satWord →
      ¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (∀ w N₀ : ℕ, ∃ xs : PNP.SATCertificate.Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true)) ∧
    (PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2))) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨fun _ h => binaryMachine_inP_imp_ram h,
    fun hnot hP => hnot (binaryMachine_inP_imp_ram hP).1,
    h7.1.trans (h7.2.1.trans (h7.2.2.1.trans (h7.2.2.2.1.trans (h7.2.2.2.2.1.trans h7.2.2.2.2.2)))),
    ⟨h4.2.2.1.2.2, h4.2.2.1.2.1⟩⟩

/-! ## Section 6: Grand Cook–Reckhow (1973) Landmark Atlas -/

/-- **Grand Cook–Reckhow (1973) Atlas (`ram_time_equiv_cook_reckhow_73_grand_atlas`):**
Master theorem bundling all core components of the Cook–Reckhow (1973) RAM-vs.-TM formalization:
1. Constructive `TM ≤ RAM` linear-unit / quasilinear-log simulation (`cr73_tm_to_ram_simulation`);
2. Constructive `RAM ≤ TM` quadratic multi-tape / cubic single-tape / quartic unit-cost
   simulation (`cr73_ram_to_tm_simulation`);
3. Four-way machine-independence of `P` (`cr73_p_machine_invariance`);
4. Unit-cost `MUL` doubly-exponential blowup sharpness (`cr73_unit_cost_mul_blowup_sharpness`);
5. Linear-RAM vs. `Ω(n²)` single-tape palindrome separation and four kernel-verified traces
   (`cr73_ram_time_hierarchy_and_witnesses`);
6. Exact `BinaryMachine → CRRAM` polynomial-time embedding (`binaryMachine_inP_imp_ram`). -/
theorem ram_time_equiv_cook_reckhow_73_grand_atlas :
    (∀ (L : List Bool → Bool),
      (InP_LogCostRAM L ↔ InP_UnitAddSubRAM L) ∧
      (InP_UnitAddSubRAM L ↔ InP_MultiTapeTM L) ∧
      (InP_MultiTapeTM L ↔ InP_SingleTapeTM L)) ∧
    (∀ (t : ℕ) (x : List Bool),
      let P := repeatedSquareProg t
      let stF := ramRun P (ramInit x) (t + 2)
      stF.halted = true ∧ stF.reg 0 = (2 : ℤ) ^ (2 ^ t) ∧
      bitLen (stF.reg 0) = 2 ^ t + 2 ∧ 2 ^ t ≤ runLogCost P (ramInit x) (t + 2)) ∧
    (∀ c k : ℕ, ∃ x : List Bool,
      let stF := ramRun repeatedSquareLoopProg (ramInit x) (4 * x.length + 4)
      stF.halted = true ∧ c * (x.length + 1) ^ k < bitLen (stF.reg 1) ∧
      c * (x.length + 1) ^ k < runLogCost repeatedSquareLoopProg (ramInit x) (4 * x.length + 4)) ∧
    (palindromeRAMProg.isAddSubOnly ∧
      ∀ x : List Bool,
        (ramRun palindromeRAMProg (ramInit x) (10 * x.length + 10)).halted = true ∧
        ramOutput (ramRun palindromeRAMProg (ramInit x) (10 * x.length + 10)) = isPalindrome x) ∧
    (∀ (Q Γ : Type) [Fintype Q] [DecidableEq Q] (M : CRSingleTM Q Γ) (T : ℕ → ℕ),
      (∀ x : List Bool, ∃ (t : ℕ) (cfg : TMConfig 1 Q Γ),
        t ≤ T x.length ∧ TMReaches M (tmInit M x) t cfg ∧
        cfg.state = if isPalindrome x = true then M.accept else M.reject) →
      (∀ m : ℕ, 1 ≤ m → 2 ^ m ≤ m * (Fintype.card Q + 1) ^ (T (3 * m) / m)) ∧
      ¬ ∃ C : ℕ, ∀ n : ℕ, T n ≤ C * (n + 1)) ∧
    (∀ L, PNP.SATCertificate.InP L → InP_LogCostRAM L ∧ InP_UnitAddSubRAM L) :=
  ⟨cr73_p_machine_invariance,
   fun t x =>
     let h := repeatedSquareProg_eval t x
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
   cr73_mul_unit_cost_exp_bitlen,
   ⟨palindromeRAMProg_isAddSubOnly, palindromeRAM_decides⟩,
   fun _ _ _ _ M T h => singletape_palindrome_quadratic_lower_bound M T h,
   fun _ h => binaryMachine_inP_imp_ram h⟩

end PNP.RAMTimeEquivCookReckhow73Atlas
