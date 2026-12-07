/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FLP85AsyncConsensusCore
import PNP.FLP85InitialBivalentCore
import PNP.FLP85ImpossibilityTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Asynchronous Consensus Impossibility (FLP 1985 Atlas)

This capstone atlas synthesizes the complete four-module formalization of
Michael J. Fischer, Nancy A. Lynch, and Michael S. Paterson (*Impossibility of distributed
consensus with one faulty process*, *Journal of the ACM* **32**(2):374–382, April 1985,
`doi:10.1145/3149.214121`) together with exact sharpness contrasts (`f = 0` faults, `N = 1`
single process, `f = 1` synchronous 2-round FloodSet, and concrete `N = 2` witnesses) and five
live cross-module bridges across the repository:

1. **Asynchronous Consensus Model & Commutativity (`PNP.FLP85AsyncConsensusCore`):**
   - Deterministic `N`-process message-passing protocol `ConsensusProtocol N State Msg`, global
     configurations with write-once decision registers `decided : Fin N → Option Bool` and
     unbounded asynchronous multiset message buffers `buf : Multiset (Fin N × Msg)`.
   - Exact operational semantics (`Applicable`, `stepConfig`, `applySched`, `Reachable`),
     safety/liveness properties (`Agreement`, `Nontrivial`, `Valid`, `PartiallyCorrect`,
     `AdmissibleRun`, `ZeroFaultyAdmissibleRun`, `TotalCorrect`), process indistinguishability
     (`AgreeExcept`), and **FLP Lemma 1** (`flp85_lemma1_commutativity`).
2. **Valency Theory & Bivalent Initial Configuration (`PNP.FLP85InitialBivalentCore`):**
   - Configuration valency (`ReachableVal`, `IsValValent`, `IsZeroValent`, `IsOneValent`,
     `IsUnivalent`, `IsBivalent`), constructive `p`-free fair admissible extensions
     (`exists_procFree_deciding_sched`), discrete intermediate value (`exists_adjacent_switch`),
     and **FLP Lemma 2** (`flp85_exists_bivalent_initial`,
     `flp85_exists_bivalent_initial_of_valid`).
3. **Bivalent Step Preservation, FLP Impossibility, and Sharpness
   (`PNP.FLP85ImpossibilityTheorem`):**
   - **FLP Lemma 3** (`flp85_bivalent_step_preservation`): from any reachable bivalent
     configuration and applicable event `e`, some finite `e`-free schedule preserves bivalence
     across `e`.
   - **Flagship Theorem 1** (`flp85_impossibility_theorem`, `flp85_impossibility_theorem_valid`):
     fair-queue round-robin scheduling builds an infinite zero-faulty, multiplicity-fair
     admissible non-deciding run (`exists_zeroFaulty_nondeciding_run`), refuting deterministic
     `1`-crash-resilient asynchronous consensus for all `N ≥ 2`.
   - **Flagship Theorem 2** (`flp85_zero_fault_solvable`, `flp85_single_process_trivial`,
     `flp85_sync_floodset_solvable`, `flp85_concrete_n2_witnesses`): exact tightness in fault
     count (`f = 0`), process count (`N = 1`), and synchrony (2-round FloodSet for `f = 1`),
     plus concrete `N = 2` kernel-checked bivalence and commutativity witnesses.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Models the write-once binary decision register as a
     3-state `DFA (Option Bool) (Option Bool)` (`writeOnceRegDFA`) proving exact latch invariance
     (`writeOnceRegDFA_latch`), compiles finite collections of `N = 2` consensus actor traces
     into exact finite automata via `FiniteAutomata.compile`, and contrasts finite regular trace
     families with the infinite non-deciding FLP run (`bridge_finite_automata_flp85`).
   - **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts FLP's adversarial asynchronous
     scheduler lower bound (`flp85_impossibility_theorem`) and `0`-fault upper bound
     (`flp85_zero_fault_solvable`) against Chandra–Kozen–Stockmeyer alternating Turing machine
     simulations (`aptime_pspace_simulations`, `qbfATM_eval`) (`bridge_cks_alternation_vs_flp85`).
   - **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Pairs FLP's adjacent-input valency continuity and
     local step-preservation obstruction (`flp85_exists_bivalent_initial`,
     `flp85_bivalent_step_preservation`) with `TQBF` local self-reducibility
     (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`) and uniform collapsing-oracle
     refutation (`no_uniform_qbf_collapsing_solver`) (`bridge_self_reducible_pspace_flp85`).
   - **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Pairs FLP's sharp `f = 0` vs. `f = 1` and
     synchronous vs. asynchronous feasibility thresholds with the quartic unary-tableau lower bound
     (`compileTableauWord_quartic_lower_bound`) and indirect-diagonalization exponent ceiling
     (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`)
     (`bridge_sat_time_space_tradeoff_flp85`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis uniting all FLP 1985
     flagship theorems, sharpness contrasts, and concrete witnesses with the repository's
     constructive complexity separations (`flp_1985_grand_atlas_synthesis`) and
     consistency-conditional four-barrier synthesis (`flp_1985_four_barrier_bridge`).

## Prior Art & Honest Scope Disclosure

- **Mechanized Prior Art:** Distributed consensus and the FLP impossibility theorem have
  significant prior formalizations in interactive theorem provers and specification frameworks.
  In particular, **Isabelle/HOL's Archive of Formal Proofs (`FLP`)** by Peter Bisping, Paul
  Brodmann, Tobias Jungnickel, Christina Rickmann, Henning Seidler, Anke Stüber, Arno
  Wilhelm-Weidner, Kirstin Peters, and Uwe Nestmann (2016) mechanizes the constructive proof of
  FLP due to **Hagen Völzer (2004)** (*A constructive proof for FLP*, *Information Processing
  Letters* **92**(2):83–87). Distributed consensus protocols and fault-tolerance invariants have
  also been extensively mechanized in Coq (such as Verdi and Disel) and specified in TLA+. The
  present four-module Lean 4 development follows the classical Fischer–Lynch–Paterson (1985)
  valency and fair-queue round-robin argument directly, paired with explicit `f = 0`, `N = 1`,
  and 2-round synchronous `f = 1` FloodSet sharpness theorems and live bridges to the
  repository's automata and complexity-theoretic infrastructure.
- **Scope Notes:** The asynchronous model formalizes deterministic processes with unbounded local
  state, write-once binary decision registers, and unbounded asynchronous multiset message buffers
  under up to `1` crash fault (`AtMostOneFaulty` + `MsgFair`). Randomized consensus (such as
  Ben-Or 1983), partial synchrony (Dwork–Lynch–Stockmeyer 1988), and Byzantine faults are outside
  the scope of this four-module development. The infinite non-deciding run in
  `exists_zeroFaulty_nondeciding_run` uses classical choice (`Classical.choose`) to select a
  bivalence-preserving prefix schedule at each stage from FLP Lemma 3.

## References

- M. J. Fischer, N. A. Lynch, and M. S. Paterson, *Impossibility of distributed consensus with
  one faulty process*, *Journal of the ACM* **32**(2):374–382, April 1985,
  `doi:10.1145/3149.214121`.
- H. Völzer, *A constructive proof for FLP*, *Information Processing Letters* **92**(2):83–87,
  2004.
- P. Bisping, P. Brodmann, T. Jungnickel, C. Rickmann, H. Seidler, A. Stüber,
  A. Wilhelm-Weidner, K. Peters, and U. Nestmann, *A constructive proof for FLP*, Archive of
  Formal Proofs (Isabelle/HOL `FLP`), 2016.
- N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996 (Chapter 6: Synchronous FloodSet;
  Chapter 17: FLP Impossibility).
-/

namespace PNP.AsyncConsensusFLP85Atlas

open PNP.FLP85AsyncConsensusCore
open PNP.FLP85InitialBivalentCore
open PNP.FLP85ImpossibilityTheorem
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff list_language_regular)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations qbfATM
  qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF no_uniform_qbf_collapsing_solver)
open PNP.SATTimeSpaceTradeoff (SATInDTIMESpace indirect_diag_ceiling_barrier barrierModel
  indirect_diag_barrier_model compileTableauWord_quartic_lower_bound)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Write-Once Register DFA & Trace Regularity) -/

/-- Three-state deterministic finite automaton modeling a write-once binary decision register
accepting proposal streams that latch onto `some target`. -/
def writeOnceRegDFA (target : Bool) : DFA (Option Bool) (Option Bool) where
  step := writeOnce
  start := none
  accept := {some target}

/-- Evaluating `writeOnceRegDFA` from an already-decided state `some b` remains latched at `some b`
along every subsequent proposal sequence. -/
theorem writeOnceRegDFA_latch (target b : Bool) (w : List (Option Bool)) :
    (writeOnceRegDFA target).evalFrom (some b) w = some b := by
  induction w with
  | nil => rfl
  | cons a tl ih =>
    simpa [DFA.evalFrom, writeOnceRegDFA] using ih

/-- A proposal sequence `w` is accepted by `writeOnceRegDFA target` iff the write-once fold over
`w` settles on `some target`. -/
theorem writeOnceRegDFA_accepts_iff (target : Bool) (w : List (Option Bool)) :
    w ∈ (writeOnceRegDFA target).accepts ↔ w.foldl writeOnce none = some target := Iff.rfl

/-- Encode a finite `N = 2` consensus schedule as a binary actor-trace word (`false` for process
`0`, `true` for process `1`). -/
def encodeProcTrace {Msg : Type} (σ : Schedule 2 Msg) : List Bool :=
  σ.map (fun e => decide (e.proc.val = 1))

/-- **Bridge 1 (`bridge_finite_automata_flp85`):**
Unites the 3-state write-once register DFA (`writeOnceRegDFA_latch`), exact DFA regularity of any
finite family of `N = 2` consensus actor traces (`FiniteAutomata.compile`, `decideWord_iff`,
`compile_accepts`), and the impossibility of deterministic `1`-crash-resilient asynchronous
consensus (`flp85_impossibility_theorem`). -/
theorem bridge_finite_automata_flp85 {Msg : Type} (scheds : List (Schedule 2 Msg)) :
    let ws := scheds.map encodeProcTrace
    (∀ (target b : Bool) (w : List (Option Bool)),
      (writeOnceRegDFA target).evalFrom (some b) w = some b) ∧
    (∀ input : List Bool, decideWord ws input = true ↔ input ∈ ws) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = {w | w ∈ ws}) ∧
    (∀ {State M : Type} [DecidableEq M] {N : ℕ} (_ : 2 ≤ N)
      (P : ConsensusProtocol N State M), ¬ (PartiallyCorrect P ∧ TotalCorrect P)) := by
  let ws := scheds.map encodeProcTrace
  refine ⟨writeOnceRegDFA_latch, fun input => decideWord_iff ws input, ?_,
    fun hN P => flp85_impossibility_theorem hN P⟩
  refine ⟨PNP.FiniteAutomata.ListState ws, inferInstance, compile ws, ?_⟩
  ext input
  exact compile_accepts ws input

/-! ## Section 2: Bridge 2 — `PNP.CKSAPTimeEqPSPACETheorem` (Alternation vs. Asynchronous Adversary) -/

/-- **Bridge 2 (`bridge_cks_alternation_vs_flp85`):**
Pairs FLP's `1`-crash asynchronous impossibility (`flp85_impossibility_theorem`) and `0`-fault
coordinator solvability (`flp85_zero_fault_solvable`) with the Chandra–Kozen–Stockmeyer
`APTIME = PSPACE` simulation framework (`aptime_pspace_simulations`, `qbfATM_eval`), contrasting
adversarial asynchronous scheduling against alternating-Turing-machine game evaluation. -/
theorem bridge_cks_alternation_vs_flp85 :
    (∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg],
      2 ≤ N → ∀ P : ConsensusProtocol N State Msg, ¬ (PartiallyCorrect P ∧ TotalCorrect P)) ∧
    (∀ {N : ℕ}, 1 ≤ N →
      Agreement (zeroFaultCoordProtocol N) ∧ Valid (zeroFaultCoordProtocol N) ∧
      Nontrivial (zeroFaultCoordProtocol N) ∧ ZeroFaultTotalCorrect (zeroFaultCoordProtocol N)) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun hN P => flp85_impossibility_theorem hN P,
   fun hN => let h := flp85_zero_fault_solvable hN; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (Valency Continuity vs. `TQBF` Self-Reducibility) -/

/-- **Bridge 3 (`bridge_self_reducible_pspace_flp85`):**
Pairs FLP Lemma 2 (`flp85_exists_bivalent_initial`) and FLP Lemma 3
(`flp85_bivalent_step_preservation`) with `TQBF` local self-reducibility
(`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`) and the uniform collapsing-oracle
impossibility (`no_uniform_qbf_collapsing_solver`): both domains construct adversarial
local-extension obstructions that defeat uniform deterministic solvers. -/
theorem bridge_self_reducible_pspace_flp85 :
    (∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg] {P : ConsensusProtocol N State Msg},
      2 ≤ N → PartiallyCorrect P → TotalCorrect P →
      ∃ inp : Fin N → Bool, IsBivalent P (initConfig P inp)) ∧
    (∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg] {P : ConsensusProtocol N State Msg},
      2 ≤ N → Agreement P → TotalCorrect P →
      ∀ {C : Config N State Msg}, Reachable P C → IsBivalent P C →
      ∀ {e : Event N Msg}, Applicable C e →
      ∃ σ : Schedule N Msg, ApplicableSched P C σ ∧ e ∉ σ ∧
        Applicable (applySched P C σ) e ∧
        IsBivalent P (stepConfig P (applySched P C σ) e)) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun hN hpc htot => flp85_exists_bivalent_initial hN hpc htot,
   @flp85_bivalent_step_preservation,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 4: Bridge 4 — `PNP.SATTimeSpaceTradeoff` (Sharp Fault/Synchrony Thresholds vs. Ceilings) -/

/-- **Bridge 4 (`bridge_sat_time_space_tradeoff_flp85`):**
Contrasts FLP's sharp `f = 0` vs. `f = 1` and asynchronous vs. 2-round synchronous FloodSet
feasibility thresholds (`flp85_impossibility_theorem_valid`, `flp85_sync_floodset_solvable`)
against the quartic unary-tableau lower bound (`compileTableauWord_quartic_lower_bound`) and
indirect-diagonalization time-space exponent ceiling (`indirect_diag_ceiling_barrier`,
`indirect_diag_barrier_model`) on `SAT`. -/
theorem bridge_sat_time_space_tradeoff_flp85 :
    (∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg],
      2 ≤ N → ∀ P : ConsensusProtocol N State Msg, ¬ (Agreement P ∧ Valid P ∧ TotalCorrect P)) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ pat : SyncOneFaultPattern N,
      (∀ (inp : Fin N → Bool) (q₁ q₂ : Fin N),
        q₁ ≠ pat.faulty → q₂ ≠ pat.faulty →
        floodSetDecide pat inp q₁ = floodSetDecide pat inp q₂) ∧
      (∀ (b : Bool) (q : Fin N),
        q ≠ pat.faulty → floodSetDecide pat (fun _ => b) q = b)) ∧
    (∀ (p : BinaryMachine.Program) (x : List Bool) (m T : ℕ),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    SATInDTIMESpace barrierModel 2 0 :=
  ⟨fun hN P => flp85_impossibility_theorem_valid hN P,
   fun hN pat => flp85_sync_floodset_solvable hN pat,
   compileTableauWord_quartic_lower_bound,
   fun D c ε a₀ hD hc hε ha =>
     let h := indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
     ⟨h.2.2.1, h.2.2.2.1⟩,
   indirect_diag_barrier_model⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`flp_1985_grand_atlas_synthesis`):**
Unites all flagship theorems of the Fischer–Lynch–Paterson (1985) asynchronous consensus
formalization — Lemma 1 commutativity, Lemma 2 bivalent initial configuration, Lemma 3 bivalent
step preservation, FLP impossibility (both Nontriviality and Validity forms), `f = 0` and
synchronous `f = 1` sharpness, `N = 1` triviality, and concrete `N = 2` kernel witnesses — with
the repository's unconditional constructive complexity separation core
(`unconditional_constructive_separations_choice_free`). -/
theorem flp_1985_grand_atlas_synthesis :
    -- (1) FLP Lemma 1 (Disjoint-Process Schedule Commutativity):
    (∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg]
      (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
      (σ₁ σ₂ : Schedule N Msg),
      DisjointProcs σ₁ σ₂ → ApplicableSched P C σ₁ → ApplicableSched P C σ₂ →
      ApplicableSched P C (σ₁ ++ σ₂) ∧ ApplicableSched P C (σ₂ ++ σ₁) ∧
      applySched P C (σ₁ ++ σ₂) = applySched P C (σ₂ ++ σ₁)) ∧
    -- (2) FLP Lemma 2 (Bivalent Initial Configuration) & Lemma 3 (Bivalent Step Preservation):
    ((∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg] {P : ConsensusProtocol N State Msg},
        2 ≤ N → PartiallyCorrect P → TotalCorrect P →
        ∃ inp : Fin N → Bool, IsBivalent P (initConfig P inp)) ∧
      (∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg] {P : ConsensusProtocol N State Msg},
        2 ≤ N → Agreement P → TotalCorrect P →
        ∀ {C : Config N State Msg}, Reachable P C → IsBivalent P C →
        ∀ {e : Event N Msg}, Applicable C e →
        ∃ σ : Schedule N Msg, ApplicableSched P C σ ∧ e ∉ σ ∧
          Applicable (applySched P C σ) e ∧
          IsBivalent P (stepConfig P (applySched P C σ) e))) ∧
    -- (3) Flagship Theorem 1 (FLP 1985 Impossibility — Nontriviality & Validity Forms):
    ((∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg],
        2 ≤ N → ∀ P : ConsensusProtocol N State Msg, ¬ (PartiallyCorrect P ∧ TotalCorrect P)) ∧
      (∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg],
        2 ≤ N → ∀ P : ConsensusProtocol N State Msg,
          ¬ (Agreement P ∧ Valid P ∧ TotalCorrect P))) ∧
    -- (4) Flagship Theorem 2 (f=0, N=1, Synchronous f=1 FloodSet Sharpness & N=2 Witnesses):
    ((∀ {N : ℕ}, 1 ≤ N →
        Agreement (zeroFaultCoordProtocol N) ∧ Valid (zeroFaultCoordProtocol N) ∧
        Nontrivial (zeroFaultCoordProtocol N) ∧ ZeroFaultTotalCorrect (zeroFaultCoordProtocol N)) ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ pat : SyncOneFaultPattern N,
        (∀ (inp : Fin N → Bool) (q₁ q₂ : Fin N),
          q₁ ≠ pat.faulty → q₂ ≠ pat.faulty →
          floodSetDecide pat inp q₁ = floodSetDecide pat inp q₂) ∧
        (∀ (b : Bool) (q : Fin N),
          q ≠ pat.faulty → floodSetDecide pat (fun _ => b) q = b)) ∧
      IsBivalent twoProcEchoProtocol (initConfig twoProcEchoProtocol mixedInput2)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun P C σ₁ σ₂ hd h₁ h₂ => flp85_lemma1_commutativity P C σ₁ σ₂ hd h₁ h₂,
   ⟨fun hN hpc htot => flp85_exists_bivalent_initial hN hpc htot,
    @flp85_bivalent_step_preservation⟩,
   ⟨fun hN P => flp85_impossibility_theorem hN P,
    fun hN P => flp85_impossibility_theorem_valid hN P⟩,
   ⟨fun hN => let h := flp85_zero_fault_solvable hN; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun hN pat => flp85_sync_floodset_solvable hN pat,
    flp85_concrete_n2_witnesses.1⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`flp_1985_four_barrier_bridge`):**
Pairs the FLP (1985) asynchronous consensus impossibility and sharpness atlas with the full
four-barrier complexity synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem flp_1985_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg],
      2 ≤ N → ∀ P : ConsensusProtocol N State Msg, ¬ (PartiallyCorrect P ∧ TotalCorrect P)) ∧
    (∀ {N : ℕ}, 1 ≤ N → ZeroFaultTotalCorrect (zeroFaultCoordProtocol N)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    SATInDTIMESpace barrierModel 2 0 :=
  ⟨fun hN P => flp85_impossibility_theorem hN P,
   fun hN => (flp85_zero_fault_solvable hN).2.2.2.1,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.AsyncConsensusFLP85Atlas
