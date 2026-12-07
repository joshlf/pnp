/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.McMillan03BoundedUnrollCore
import PNP.McMillan03InterpolantOverApproxCore
import PNP.McMillan03IMCSoundnessCompleteTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Interpolation and SAT-Based Model Checking (McMillan 2003 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Kenneth L.
McMillan's landmark CAV 2003 paper, *"Interpolation and SAT-Based Model Checking"* (*Computer
Aided Verification (CAV 2003)*, LNCS 2725, pp. 1–13, 2003,
`doi:10.1007/978-3-540-45069-6_1`; expanded in *Theoretical Computer Science*
**345**(1):101–121, 2005), together with five genuine structural bridges to live public
automata, proof-theory, alternation, self-reducibility, and barrier-synthesis modules:

1. **Bounded Unrolling, BMC Diameter Completeness, and `(A(R), B_k)` Partitions
   (`PNP.McMillan03BoundedUnrollCore`):**
   - Symbolic transition systems `TransitionSystem S`, forward/backward images (`Post`, `Pre`,
     `PostN`, `PreN`), reachability (`Reachable`, `CanReachBad`), safety (`Safe`), and inductive
     invariants (`IsInductiveInvariant`, `safe_iff_exists_inductiveInvariant`).
   - Exact `k`-step bounded model checking (`BMC TS k`), Pigeonhole simple-path cycle removal
     (`exists_simple_trace_of_trace`), exact **BMC Soundness & Diameter Completeness**
     (`bmc_sound_and_complete_card`: `Safe TS ↔ ∀ k ≤ Fintype.card S, ¬ BMC TS k`), forward and
     reverse diameters (`forwardDiameter`, `reverseDiameter`), and the **Reverse-Diameter Capture
     Lemma** (`cumSuffix_iff_canReachBad_of_ge_reverseDiameter`).
2. **State-Space Craig Interpolants, Resolution Interpolation, and the IMC Inner Loop
   (`PNP.McMillan03InterpolantOverApproxCore`):**
   - State-space Craig interpolants `IsStateInterpolant TS k R P`, constructive existence
     (`exists_stateInterpolant_iff_not_unrollSat`), minimal (`Post T R`) and maximal
     (`¬ CumSuffix TS k`) interpolants, sandwich characterization (`stateInterpolant_sandwich_iff`),
     and lattice closure under union and intersection.
   - Propositional CNF, resolution proofs `ResProof V A B C`, McMillan's asymmetric resolution
     interpolant extractor (`mcmillanInterp`), complete proof of **McMillan's Resolution Craig
     Interpolation Theorem** (`mcmillan_resolution_interpolation_theorem`), Boolean bitvector
     state-space extraction (`bitvec_resolution_gives_stateInterpolant`), and computable 2-bit
     resolution witness (`sampleBitRefutation_interp_eval`).
   - Computable finite transition systems `FinTS n`, executable counterexample path reconstructor
     (`findCounterexampleFromInit`), valid interpolator oracles (`InterpolatorOracle`,
     `minOracle`, `maxOracle`), and McMillan's inner fixed-point loop (`imcInner`) with soundness
     and reverse-diameter convergence guarantees.
3. **IMC Soundness, Reverse-Diameter Completeness, and Spurious-SAT Sharpness
   (`PNP.McMillan03IMCSoundnessCompleteTheorem`):**
   - **Flagship Theorem 1 (`mcmillan03_imc_soundness`):** Unconditional soundness of `imcInner`
     and `imcDecide` for every valid interpolator oracle `O`: `.safe inv` certifies a genuine
     inductive invariant and `Safe M.toTS`; `.unsafePath π` certifies a concrete counterexample
     path and `¬ Safe M.toTS`.
   - **Flagship Theorem 2 (`mcmillan03_imc_termination_and_completeness`):** Guaranteed
     termination and exact bidirectional completeness via the reverse-diameter bound
     (`reverseDiameter M.toTS ≤ n - 1`), proving `Safe M.toTS ↔ ∃ inv, imcDecide M O.interp =
     .safe inv` and `imcDecideBool M O.interp = true ↔ Safe M.toTS`.
   - **Flagship Theorem 3 (`mcmillan03_spurious_sat_sharpness_and_traces`):** Explicit 5-state
     safe system `spurious5TS` where coarse `maxOracle` hits a spurious SAT at `k = 1`, forcing
     depth increase to `k = 2` where `imcDecide` immediately converges to `{0, 1, 2}`, plus all
     three kernel-checked `decide` traces (`trace_a_k1_immediate_convergence`,
     `trace_b_k1_to_k2_spurious_restart`, `trace_c_real_bug_counterexample`).
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles the IMC-extracted counterexample word
     `[0, 1, 2, 3]` of `buggy4TS` into a regular language and executable DFA decider via
     `PNP.FiniteAutomata.decideWord`, proving exact DFA acceptance of `[0, 1, 2, 3]` and rejection
     of the non-buggy prefix `[0, 1, 2]` alongside `imcDecide` soundness on `buggy4TS` and
     `spurious5TS`.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with McMillan's computable resolution
     Craig interpolant extractor (`mcmillan_resolution_interpolation_theorem`,
     `sampleBitRefutation_interp_eval`) and computable IMC soundness (`mcmillan03_imc_soundness`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Chandra–Kozen–Stockmeyer alternating
     time/space closure and DFS evaluation (`pspace_subset_npspace`, `aptime_compl`,
     `sigma_in_dspace`) with finite-state BMC diameter completeness, reverse-diameter IMC
     termination/completeness, and the 5-state spurious-SAT sharpness witness.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs `TQBF` local downward self-testing
     (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with 1-step inductive invariant
     certification (`safe_iff_exists_inductiveInvariant`), the state-interpolant sandwich theorem
     (`stateInterpolant_sandwich_iff`), and bitvector resolution interpolant extraction.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three McMillan (2003) flagship
     theorems and resolution Craig interpolation with the repository's unconditional constructive
     complexity separations (`unconditional_constructive_separations_choice_free`) and
     consistency-conditional four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior-Art Credit & Honest Scope Notes

- **Foundations & Prior Mechanizations:** Kenneth L. McMillan, *"Interpolation and SAT-Based
  Model Checking"* (CAV 2003, LNCS 2725, pp. 1–13, `doi:10.1007/978-3-540-45069-6_1`; TCS 2005);
  Armin Biere, Alessandro Cimatti, Edmund M. Clarke, and Yunshan Zhu, *"Symbolic Model Checking
  without BDDs"* (TACAS 1999, BMC); William Craig, *"Linear reasoning: A new form of the
  Herbrand–Gentzen theorem"* (JSL 1957); Pavel Pudlák, *"Lower bounds for resolution and cutting
  plane proofs and monotone computations"* (JSL 1997). Prior formalizations in Coq, Isabelle/HOL,
  and Lean have mechanized resolution proof systems, Craig interpolation, and symbolic model
  checking.
- **Scope Notes:** All executable IMC runs (`imcInner`, `imcDecide`), counterexample path
  reconstructions, the 2-bit resolution interpolation witness (`sampleBitRefutation_interp_eval`),
  and the DFA counterexample bridge (`mcmillan03_bridge_finite_automata_counterexample_dfa`) are
  kernel-computable and checked by `decide`. General finite-type diameter definitions
  (`forwardDiameter`, `reverseDiameter`) and arbitrary-state safety equivalences use standard
  Lean classical logic (`Classical.choice`, `propext`, `Quot.sound`).
-/

namespace PNP.InterpolantModelCheckMcMillan03Atlas

open PNP.McMillan03BoundedUnrollCore
open PNP.McMillan03InterpolantOverApproxCore
open PNP.McMillan03IMCSoundnessCompleteTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

universe u

/-- Concrete 4-state counterexample word `[0, 1, 2, 3]` extracted by `imcDecide` on `buggy4TS`. -/
def buggy4WitnessWord : List (Fin 4) := [0, 1, 2, 3]

/-- Non-buggy proper prefix `[0, 1, 2]` of `buggy4WitnessWord`. -/
def buggy4SafePrefix : List (Fin 4) := [0, 1, 2]

/-- **Bridge 1 (`PNP.FiniteAutomata` — Regular DFA Recognition of IMC-Extracted Counterexample
Words):**
Compiles the exact counterexample path `buggy4WitnessWord = [0, 1, 2, 3]` returned by
`imcDecide buggy4TS (maxOracle buggy4TS).interp` into a concrete regular language and executable
DFA decider via `PNP.FiniteAutomata.decideWord [buggy4WitnessWord]`, proving the DFA accepts
`buggy4WitnessWord` and rejects its non-buggy prefix `[0, 1, 2]`, paired with genuine IMC
counterexample certification on `buggy4TS` and inductive invariant certification on
`spurious5TS`. -/
theorem mcmillan03_bridge_finite_automata_counterexample_dfa :
    Language.IsRegular
      ({ w : List (Fin 4) | w ∈ [buggy4WitnessWord] } : Language (Fin 4)) ∧
    (∀ w : List (Fin 4),
      PNP.FiniteAutomata.decideWord [buggy4WitnessWord] w = true ↔ w = buggy4WitnessWord) ∧
    PNP.FiniteAutomata.decideWord [buggy4WitnessWord] buggy4WitnessWord = true ∧
    PNP.FiniteAutomata.decideWord [buggy4WitnessWord] buggy4SafePrefix = false ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) ∧
    imcDecide buggy4TS (maxOracle buggy4TS).interp = .unsafePath buggy4WitnessWord ∧
    IsPathCounterexample buggy4TS.toTS buggy4WitnessWord ∧
    IsInductiveInvariant spurious5TS.toTS (maskMem spurious5Inv) := by
  have hreg := PNP.FiniteAutomata.list_language_regular [buggy4WitnessWord]
  have hdec := PNP.FiniteAutomata.decideWord_iff [buggy4WitnessWord]
  refine ⟨hreg, ?_, by decide, by decide,
          PNP.FiniteAutomata.diagonal_language_regular,
          buggy4TS_decide_eq_unsafe,
          mcmillan03_spurious_sat_sharpness_and_traces.2.1.2.1,
          mcmillan03_spurious_sat_sharpness_and_traces.1.2.1⟩
  intro w
  simpa using hdec w

/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Primitive-Recursive Proof Checking vs. Computable
Resolution Craig Interpolation & IMC Soundness):**
Pairs primitive-recursive Peano proof verification (`primrecRel_proof_peano`,
`primrecPred_badCode`) with McMillan's computable resolution Craig interpolant extractor
(`mcmillan_resolution_interpolation_theorem`, `sampleBitRefutation_interp_eval`) and universal
computable IMC soundness (`mcmillan03_imc_soundness`). -/
theorem mcmillan03_bridge_peano_resolution_interpolation_soundness :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {V : Type u} [DecidableEq V] {A B : CNF V} {isAVar isBVar : V → Bool},
      CNFUsesVars isAVar A → CNFUsesVars isBVar B →
      ∀ p : ResProof V A B [],
        let I := mcmillanInterp isBVar p
        UsesOnlyVars (fun v => isAVar v && isBVar v) I ∧
        (∀ σ, evalCNF σ A = true → evalFormula σ I = true) ∧
        (∀ σ, evalCNF σ B = true → evalFormula σ I = false)) ∧
    (evalFormula (liftFrontier (fun i : Fin 2 => i == 0))
       (mcmillanInterp isUnrollBVar sampleBitRefutation) = true ∧
     evalFormula (liftFrontier (fun _ : Fin 2 => false))
       (mcmillanInterp isUnrollBVar sampleBitRefutation) = false) ∧
    (∀ {n : ℕ} (M : FinTS n) (O : InterpolatorOracle M),
      (∀ {inv : StateMask n}, imcDecide M O.interp = .safe inv →
        IsInductiveInvariant M.toTS (maskMem inv) ∧ Safe M.toTS) ∧
      (∀ {π : List (Fin n)}, imcDecide M O.interp = .unsafePath π →
        IsPathCounterexample M.toTS π ∧ ¬ Safe M.toTS)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun hA hB p => mcmillan_resolution_interpolation_theorem hA hB p,
   sampleBitRefutation_interp_eval,
   fun M O =>
     ⟨(mcmillan03_imc_soundness M O).2.2.1,
      (mcmillan03_imc_soundness M O).2.2.2⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Alternating Time/Space Reachability vs. BMC
Diameter Completeness & Reverse-Diameter IMC Termination):**
Pairs Chandra–Kozen–Stockmeyer alternating time/space closure and DFS evaluation
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with finite-state BMC diameter
completeness (`bmc_sound_and_complete_card`), reverse-diameter IMC completeness
(`mcmillan03_imc_termination_and_completeness`), and the 5-state spurious-SAT sharpness witness
(`spurious5TS`). -/
theorem mcmillan03_bridge_cks_alternation_and_reverse_diameter :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ {S : Type u} [Fintype S] (TS : TransitionSystem S),
      Safe TS ↔ ∀ k ≤ Fintype.card S, ¬ BMC TS k) ∧
    (∀ {n : ℕ} (M : FinTS n) (O : InterpolatorOracle M),
      reverseDiameter M.toTS ≤ n - 1 ∧
      (Safe M.toTS ↔ ∃ inv, imcDecide M O.interp = .safe inv) ∧
      (imcDecideBool M O.interp = true ↔ Safe M.toTS)) ∧
    (reverseDiameter spurious5TS.toTS = 1 ∧
     imcInner spurious5TS (maxOracle spurious5TS).interp 1 = .spurious ∧
     imcInner spurious5TS (maxOracle spurious5TS).interp 2 = .safe spurious5Inv) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   fun TS => bmc_sound_and_complete_card TS,
   fun M O =>
     let h := mcmillan03_imc_termination_and_completeness M O
     ⟨h.1.1, h.2.2.2.1, h.2.2.2.2.2⟩,
   ⟨spurious5TS_reverseDiameter_eq_one,
    spurious5TS_k1_eq_spurious,
    spurious5TS_k2_eq_safe⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — Local Downward Self-Testing vs. Step-Local
Inductive Invariants, State-Interpolant Sandwich, and Bitvector Extraction):**
Pairs local 1-step Bellman self-testing for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with step-local inductive invariant safety certification
(`safe_iff_exists_inductiveInvariant`), the state-interpolant sandwich characterization
(`stateInterpolant_sandwich_iff`), and bitvector resolution-to-state-interpolant extraction
(`bitvec_resolution_gives_stateInterpolant`). -/
theorem mcmillan03_bridge_self_reducible_local_invariants :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {S : Type u} (TS : TransitionSystem S),
      Safe TS ↔ ∃ Inv, IsInductiveInvariant TS Inv) ∧
    (∀ {S : Type u} (TS : TransitionSystem S) (k : ℕ) (R P : S → Prop),
      IsStateInterpolant TS k R P ↔
        SubsetP (minInterpolant TS R) P ∧ SubsetP P (maxInterpolant TS k)) ∧
    (∀ {n : ℕ} {TS : TransitionSystem (BitState n)} {k : ℕ} {R : BitState n → Prop}
        {A B : CNF (UnrollVar n)},
      CNFUsesVars isUnrollAVar A → CNFUsesVars isUnrollBVar B →
      (∀ s₀ s₁, PrefixRel TS R s₀ s₁ →
        ∃ σ : UnrollVar n → Bool, (∀ i, σ (.common i) = s₁ i) ∧ evalCNF σ A = true) →
      (∀ s₁, CumSuffix TS k s₁ →
        ∃ σ : UnrollVar n → Bool, (∀ i, σ (.common i) = s₁ i) ∧ evalCNF σ B = true) →
      ∀ p : ResProof (UnrollVar n) A B [],
        IsStateInterpolant TS k R (extractBitStateInterpolant p)) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun TS => safe_iff_exists_inductiveInvariant TS,
   fun TS k R P => stateInterpolant_sandwich_iff TS k R P,
   fun hA hB hAe hBe p => bitvec_resolution_gives_stateInterpolant hA hB hAe hBe p⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites the entire McMillan (2003) IMC formalization — BMC soundness and diameter completeness,
resolution Craig interpolation, Flagship Theorem 1 (Soundness of `imcInner` and `imcDecide`),
Flagship Theorem 2 (Reverse-Diameter Termination & Exact Bidirectional Completeness), and
Flagship Theorem 3 (5-State Spurious-SAT Sharpness & `decide` Traces) — with the repository's
unconditional constructive complexity separations (`satActiveVars`, `¬ InPPoly`, and explicit
circuit-size lower bounds). -/
theorem interpolantModelCheck_mcmillan03_grand_atlas :
    -- 1. BMC Soundness, Diameter Completeness & Resolution Craig Interpolation
    ((∀ {S : Type u} [Fintype S] (TS : TransitionSystem S),
        Safe TS ↔ ∀ k ≤ Fintype.card S, ¬ BMC TS k) ∧
     (∀ {V : Type u} [DecidableEq V] {A B : CNF V} {isAVar isBVar : V → Bool},
        CNFUsesVars isAVar A → CNFUsesVars isBVar B →
        ∀ p : ResProof V A B [],
          let I := mcmillanInterp isBVar p
          UsesOnlyVars (fun v => isAVar v && isBVar v) I ∧
          (∀ σ, evalCNF σ A = true → evalFormula σ I = true) ∧
          (∀ σ, evalCNF σ B = true → evalFormula σ I = false))) ∧
    -- 2. Flagship Theorem 1: Soundness of `imcInner` & `imcDecide`
    (∀ {n : ℕ} (M : FinTS n) (O : InterpolatorOracle M),
      (∀ {inv : StateMask n}, imcDecide M O.interp = .safe inv →
        IsInductiveInvariant M.toTS (maskMem inv) ∧ Safe M.toTS) ∧
      (∀ {π : List (Fin n)}, imcDecide M O.interp = .unsafePath π →
        IsPathCounterexample M.toTS π ∧ ¬ Safe M.toTS)) ∧
    -- 3. Flagship Theorem 2: Reverse-Diameter Termination & Bidirectional Completeness
    (∀ {n : ℕ} (M : FinTS n) (O : InterpolatorOracle M),
      reverseDiameter M.toTS ≤ n - 1 ∧
      (Safe M.toTS ↔ ∃ inv, imcDecide M O.interp = .safe inv) ∧
      (¬ Safe M.toTS ↔ ∃ π, imcDecide M O.interp = .unsafePath π) ∧
      (imcDecideBool M O.interp = true ↔ Safe M.toTS)) ∧
    -- 4. Flagship Theorem 3: 5-State Spurious-SAT Sharpness & Executable Witnesses
    ((Safe spurious5TS.toTS ∧
      reverseDiameter spurious5TS.toTS = 1 ∧
      imcInner spurious5TS (maxOracle spurious5TS).interp 1 = .spurious ∧
      imcInner spurious5TS (maxOracle spurious5TS).interp 2 = .safe spurious5Inv ∧
      imcDecide spurious5TS (maxOracle spurious5TS).interp = .safe spurious5Inv) ∧
     (¬ Safe buggy4TS.toTS ∧
      IsPathCounterexample buggy4TS.toTS [0, 1, 2, 3] ∧
      imcDecide buggy4TS (maxOracle buggy4TS).interp = .unsafePath [0, 1, 2, 3])) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separations
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  have hbar := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨fun TS => bmc_sound_and_complete_card TS,
          fun hA hB p => mcmillan_resolution_interpolation_theorem hA hB p⟩,
         fun M O =>
           ⟨(mcmillan03_imc_soundness M O).2.2.1,
            (mcmillan03_imc_soundness M O).2.2.2⟩,
         fun M O =>
           let h := mcmillan03_imc_termination_and_completeness M O
           ⟨h.1.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
         ⟨⟨mcmillan03_spurious_sat_sharpness_and_traces.1.1,
           spurious5TS_reverseDiameter_eq_one,
           spurious5TS_k1_eq_spurious,
           spurious5TS_k2_eq_safe,
           spurious5TS_decide_eq_safe⟩,
          mcmillan03_spurious_sat_sharpness_and_traces.2.1⟩,
         ⟨hbar.1, hbar.2.1, fun c k => (hbar.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs McMillan's bidirectional IMC completeness, 5-state spurious-SAT sharpness, and real bug
counterexample extraction with the consistency-conditional four-barrier synthesis under
`[Entailment.Consistent Peano]`. -/
theorem interpolantModelCheck_mcmillan03_with_barriers [Entailment.Consistent Peano] :
    ((∀ {n : ℕ} (M : FinTS n) (O : InterpolatorOracle M),
        imcDecideBool M O.interp = true ↔ Safe M.toTS) ∧
     imcInner spurious5TS (maxOracle spurious5TS).interp 1 = .spurious ∧
     imcInner spurious5TS (maxOracle spurious5TS).interp 2 = .safe spurious5Inv ∧
     imcDecide buggy4TS (maxOracle buggy4TS).interp = .unsafePath [0, 1, 2, 3]) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun M O => (mcmillan03_imc_termination_and_completeness M O).2.2.2.2.2,
          spurious5TS_k1_eq_spurious,
          spurious5TS_k2_eq_safe,
          buggy4TS_decide_eq_unsafe⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.InterpolantModelCheckMcMillan03Atlas
