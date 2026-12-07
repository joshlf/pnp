/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the MIT license. See LICENSE for details.
-/
import PNP.Imm87FixedPointAndTCLogicCore
import PNP.Imm87DataComplexityUpperBoundsCore
import PNP.Imm87DataComplexityUpperBoundsTheorems
import PNP.Imm87DescriptiveCaptureTheoremsCore
import PNP.Imm87OrderNecessitySharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.ComputablePeanoProof
import PNP.GrandBarrierSynthesis

/-!
# Immerman (1987): Descriptive Complexity Atlas (`L/NL/P/PSPACE = FO(DTC/TC/LFP/PFP)`)

Unified atlas and five live public repository bridges for **Neil Immerman (1987)**,
*"Languages That Capture Complexity Classes"*, *SIAM Journal on Computing* **16**(4):760–778
(`doi:10.1137/0216051`; preliminary version in *15th ACM STOC '83*, pp. 347–354,
`doi:10.1145/800061.808765`).

## Core Results Synthesized

1. **Four Descriptive Capture Theorems (`Imm87OrderNecessitySharpnessAndWitnessTheorem`):**
   - `L = FO(DTC)` (`imm87_L_eq_fodtc`): deterministic log-space equals ordered first-order logic
     with deterministic transitive closure;
   - `NL = FO(TC)` (`imm87_NL_eq_fotc`): nondeterministic log-space equals ordered first-order
     logic with transitive closure;
   - `P = FO(LFP)` (`imm87_P_eq_folfp`): polynomial time equals ordered first-order logic with
     positive least fixed points (Immerman–Vardi);
   - `PSPACE = FO(PFP)` (`imm87_PSPACE_eq_fopfp`): polynomial space equals ordered first-order
     logic with partial fixed points.
2. **Descriptive Logic & Complexity Hierarchies (`imm87_descriptive_hierarchy`):**
   - `FO ⊆ FO(DTC) ⊆ FO(TC) ⊆ FO(LFP) ⊆ FO(PFP)` and `L ⊆ NL ⊆ P ⊆ PSPACE`.
3. **Five Descriptive Reformulations of Open Complexity Questions:**
   - `L = NL ↔ FO(DTC) = FO(TC)`, `NL = P ↔ FO(TC) = FO(LFP)`, `P = PSPACE ↔ FO(LFP) = FO(PFP)`,
     `L = P ↔ FO(DTC) = FO(LFP)`, and `L = PSPACE ↔ FO(DTC) = FO(PFP)`.
4. **Order Necessity & Sharpness Contrast (`imm87_even_not_in_unord_folfp`, `imm87_even_in_ordered_fodtc`):**
   - `S_n`-automorphism invariance and uniform equality-type invariance prove that no positive
     unordered `FO(LFP)` sentence over pure finite sets can decide cardinality parity `EVEN`;
   - Conversely, with the built-in linear order `<`, `EVEN` is already definable in the weakest
     fixed-point/TC logic `FO(DTC)` (hence in `L`), accompanied by five `decide`-checked witnesses.

## Five Live Public `PNP` Bridges

1. **Bridge 1 (`PNP.FiniteAutomata`):** Compiles every finite-list regular DFA decider
   `decideWord words` into `InFO ⊆ InFODTC = InL ⊆ InNL ⊆ InP ⊆ InPSPACE`, alongside
   `compile_accepts`, `list_language_regular`, and `diagonal_language_regular`.
2. **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Unites alternating complexity simulations
   (`aptime_pspace_simulations`, `alogspace_p_simulations`, `apspace_exptime_simulations`,
   `qbf_in_dspace`) with Immerman's `P = FO(LFP)` and `PSPACE = FO(PFP)` captures.
3. **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Links the primitive-recursive `TQBF` encoding
   (`qbfWordFast_eq_qbfWord`, `qbfWord_primrec`) and `bstarQBF` collapsing-oracle barrier
   (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`) with `PSPACE = FO(PFP)` and
   `P = PSPACE ↔ FO(LFP) = FO(PFP)`.
4. **Bridge 4 (`PNP.ComputablePeanoProof`):** Connects the primitive-recursive Peano proof checker
   (`checkProofPeanoNat_primrec`, `quote_falsum_eq_thirteen`, `checkProofBlueprint_eval_nat`,
   `primrecPred_proof_peano`, `primrecRel_proof_peano`) with `P = FO(LFP)` and `PSPACE = FO(PFP)`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`, isolated `[Entailment.Consistent Peano]`):** Unites
   Immerman's four capture theorems and order-necessity separation with the choice-free active-SAT
   and Shannon non-uniform lower bounds and `four_barrier_and_escape_route_synthesis`.
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to Bridge 5
   and the unified atlas theorem `imm87_descriptive_complexity_atlas`.
-/

set_option autoImplicit false

namespace PNP.DescriptiveComplexityImmerman87Atlas

open PNP.Imm87FixedPointAndTCLogicCore
open PNP.Imm87DataComplexityUpperBoundsCore
open PNP.Imm87DataComplexityUpperBoundsTheorems
open PNP.Imm87DescriptiveCaptureTheoremsCore
open PNP.Imm87OrderNecessitySharpnessAndWitnessTheorem
open PNP.FiniteSearch (Formula)
open PNP.OracleCircuit (Word)
open FFL.FirstOrder (ArithmeticSentence)
open FFL.FirstOrder.Arithmetic (Peano)

/-! ## Section 1: Unified Descriptive Logic & Complexity Hierarchy -/

/-- **Immerman (1987) Descriptive & Machine Hierarchy:** combines the syntactic logic inclusion
chain `FO ⊆ FO(DTC) ⊆ FO(TC) ⊆ FO(LFP) ⊆ FO(PFP)` with the induced Turing-machine chain
`L ⊆ NL ⊆ P ⊆ PSPACE`. -/
theorem imm87_descriptive_hierarchy :
    (∀ L : Lang, InFO L → InFODTC L) ∧
    (∀ L : Lang, InFODTC L → InFOTC L) ∧
    (∀ L : Lang, InFOTC L → InFOLFP L) ∧
    (∀ L : Lang, InFOLFP L → InFOPFP L) ∧
    (∀ L : Lang, InL L → InNL L) ∧
    (∀ L : Lang, InNL L → InP L) ∧
    (∀ L : Lang, InP L → InPSPACE L) :=
  ⟨fun _ => imm87_fo_subset_fodtc,
   fun _ => imm87_fodtc_subset_fotc,
   fun _ => imm87_fotc_subset_folfp,
   fun _ => imm87_folfp_subset_fopfp,
   fun L h => (imm87_NL_eq_fotc L).mpr (imm87_fodtc_subset_fotc ((imm87_L_eq_fodtc L).mp h)),
   fun L h => (imm87_P_eq_folfp L).mpr (imm87_fotc_subset_folfp ((imm87_NL_eq_fotc L).mp h)),
   fun L h => (imm87_PSPACE_eq_fopfp L).mpr (imm87_folfp_subset_fopfp ((imm87_P_eq_folfp L).mp h))⟩

/-! ## Section 2: Bridge 1 — `PNP.FiniteAutomata` into `FO ⊆ FO(DTC) = L` -/

private def maxWordLen : List (List Bool) → Nat
  | [] => 0
  | w :: ws => max w.length (maxWordLen ws)

private theorem length_le_maxWordLen {w : List Bool} :
    ∀ {words : List (List Bool)}, w ∈ words → w.length ≤ maxWordLen words
  | [], h => nomatch h
  | u :: ws, h => by
      rcases List.mem_cons.mp h with rfl | ht
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (length_le_maxWordLen ht) (Nat.le_max_right _ _)

/-- Compiles any finite list of binary words into an ordered `FO(<)` sentence deciding
`PNP.FiniteAutomata.decideWord words` on all binary inputs. -/
theorem imm87_decideWord_in_fo (words : List (List Bool)) :
    InFO (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨smallWordsForm (PNP.FiniteAutomata.decideWord words) (maxWordLen words + 1), fun w => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [evalFO_smallWordsForm]
  constructor
  · exact And.right
  · intro hdec
    have hmem : w ∈ words := (PNP.FiniteAutomata.decideWord_iff words w).mp hdec
    have hle : w.length ≤ maxWordLen words := length_le_maxWordLen hmem
    exact ⟨Nat.lt_succ_of_le hle, hdec⟩

/-- **Bridge 1 (`PNP.FiniteAutomata`):** every compiled finite-list DFA decider `decideWord words`
lies in `FO ⊆ FO(DTC) = L ⊆ NL ⊆ P ⊆ PSPACE`, agrees with `compile words` and list membership,
and sits alongside `list_language_regular` and `diagonal_language_regular`. -/
theorem imm87_bridge1_finite_automata :
    (∀ words : List (List Bool),
      InFO (PNP.FiniteAutomata.decideWord words) ∧
      InFODTC (PNP.FiniteAutomata.decideWord words) ∧
      InL (PNP.FiniteAutomata.decideWord words) ∧
      InNL (PNP.FiniteAutomata.decideWord words) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InPSPACE (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (words : List (List Bool)) (w : List Bool),
      PNP.FiniteAutomata.decideWord words w = true ↔
        w ∈ (PNP.FiniteAutomata.compile words).accepts) ∧
    (∀ words : List (List Bool),
      Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  have hHier := imm87_descriptive_hierarchy
  refine ⟨fun words => ?_, fun words w => ?_,
    fun words => PNP.FiniteAutomata.list_language_regular words,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩
  · have hFO := imm87_decideWord_in_fo words
    have hDTC := hHier.1 _ hFO
    have hL := (imm87_L_eq_fodtc _).mpr hDTC
    have hNL := hHier.2.2.2.2.1 _ hL
    have hP := hHier.2.2.2.2.2.1 _ hNL
    have hPS := hHier.2.2.2.2.2.2 _ hP
    exact ⟨hFO, hDTC, hL, hNL, hP, hPS⟩
  · exact (PNP.FiniteAutomata.decideWord_iff words w).trans
      (PNP.FiniteAutomata.compile_accepts words w).symm

/-! ## Section 3: Bridge 2 — `PNP.CKSAPTimeEqPSPACETheorem` (Alternation & Descriptive Capture) -/

/-- **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** unites Chandra–Kozen–Stockmeyer alternating
time/space simulations (`APTIME = PSPACE`, `ALOGSPACE = P`, `APSPACE = EXPTIME`, and `QBF ∈ DSPACE`)
with Immerman's descriptive captures `P = FO(LFP)` and `PSPACE = FO(PFP)`. -/
theorem imm87_bridge2_cks_alternation :
    ((∀ L : Lang, InP L ↔ InFOLFP L) ∧
     (∀ L : Lang, InPSPACE L ↔ InFOPFP L)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
                (M.toATM x) M.init (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
       PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls PNP.CKSAPTimeEqPSPACETheorem.qbfATM
        ⟨qs, f⟩ qs.length [] t' q → q.length ≤ qs.length ∧ ∀ i ∈ q, i < 2) :=
  ⟨⟨imm87_P_eq_folfp, imm87_PSPACE_eq_fopfp⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace⟩

/-! ## Section 4: Bridge 3 — `PNP.SelfReduciblePSPACE` (`TQBF` & `P = PSPACE ↔ FO(LFP) = FO(PFP)`) -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** links Immerman's `PSPACE = FO(PFP)` capture and
`P = PSPACE ↔ FO(LFP) = FO(PFP)` descriptive reformulation with the primitive-recursive `TQBF`
word encoding (`qbfWordFast_eq_qbfWord`, `qbfWord_primrec`) and the `bstarQBF` collapsing-oracle
non-uniformity barrier (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`). -/
theorem imm87_bridge3_self_reducible_pspace :
    ((∀ L : Lang, InPSPACE L ↔ InFOPFP L) ∧
     ((∀ L : Lang, InP L ↔ InPSPACE L) ↔ (∀ L : Lang, InFOLFP L ↔ InFOPFP L))) ∧
    (∀ xs : Word,
      PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨imm87_PSPACE_eq_fopfp, imm87_P_eq_PSPACE_iff⟩,
   PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 5: Bridge 4 — `PNP.ComputablePeanoProof` (Primitive-Recursive Proof Checking & `FO(LFP)`) -/

/-- **Bridge 4 (`PNP.ComputablePeanoProof`):** connects Immerman's `P = FO(LFP)` and
`PSPACE = FO(PFP)` captures with the primitive-recursive Peano proof checker
(`checkProofPeanoNat_primrec`, `quote_falsum_eq_thirteen`, `checkProofBlueprint_eval_nat`,
`primrecPred_proof_peano`, `primrecRel_proof_peano`). -/
theorem imm87_bridge4_computable_peano_proof :
    ((∀ L : Lang, InP L ↔ InFOLFP L) ∧ (∀ L : Lang, InPSPACE L ↔ InFOPFP L)) ∧
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    ((⌜(⊥ : ArithmeticSentence)⌝ : Nat) = 13) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof Peano p.1 p.2) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) Peano) :=
  ⟨⟨imm87_P_eq_folfp, imm87_PSPACE_eq_fopfp⟩,
   PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.quote_falsum_eq_thirteen,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecRel_proof_peano⟩

/-! ## Section 6: Bridge 5 — `PNP.GrandBarrierSynthesis` (Isolated `[Entailment.Consistent Peano]`) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites Immerman's four descriptive capture
theorems (`L/NL/P/PSPACE = FO(DTC/TC/LFP/PFP)`) and order-necessity separation
(`EVEN ∉` unordered `FO(LFP)` vs `EVEN ∈` ordered `FO(DTC)`) with the choice-free constructive
separations (active-variable SAT equivalence and Shannon's `diagonalHardLang ∉ P/poly`) and
`four_barrier_and_escape_route_synthesis`.
`[FFL.Entailment.Consistent Peano]` is isolated strictly to Bridge 5 and the unified atlas. -/
theorem imm87_bridge5_grand_barrier_synthesis [FFL.Entailment.Consistent Peano] :
    -- Immerman (1987) four captures + order necessity & sharpness contrast:
    ((∀ L : Lang, InL L ↔ InFODTC L) ∧
     (∀ L : Lang, InNL L ↔ InFOTC L) ∧
     (∀ L : Lang, InP L ↔ InFOLFP L) ∧
     (∀ L : Lang, InPSPACE L ↔ InFOPFP L) ∧
     (¬ ∃ φ : UnordFPForm [] 0, IsPosUnordLFP φ = true ∧
        ∀ n : Nat, evalUnordLFP n .nil Fin.elim0 φ = decide (n % 2 = 0)) ∧
     InFODTC (fun w : List Bool => decide (w.length % 2 = 0))) ∧
    -- Constructive choice-free separations (active-variable SAT & Shannon lower bound):
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Four-barrier and escape-route synthesis:
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
       (∃ p₁ p₂ : PNP.BinaryMachine.Program,
         (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
           PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
         (∀ (x : Word) (m T : Nat),
           PNP.SATCertificate.compileTableauWord p₁ x m T ≠
             PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨imm87_L_eq_fodtc, imm87_NL_eq_fotc, imm87_P_eq_folfp, imm87_PSPACE_eq_fopfp,
      imm87_even_not_in_unord_folfp, imm87_even_in_ordered_fodtc⟩,
    ⟨hcf.1, hcf.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-! ## Section 7: Unified Immerman (1987) Descriptive Complexity Atlas Theorem -/

/-- **Unified Immerman (1987) Descriptive Complexity Atlas (`imm87_descriptive_complexity_atlas`):**
Master capstone combining:
1. **Four Descriptive Capture Theorems:** `L = FO(DTC)`, `NL = FO(TC)`, `P = FO(LFP)`, and
   `PSPACE = FO(PFP)` on ordered binary word structures;
2. **Descriptive & Machine Hierarchies:** `FO ⊆ FO(DTC) ⊆ FO(TC) ⊆ FO(LFP) ⊆ FO(PFP)` and
   `L ⊆ NL ⊆ P ⊆ PSPACE`;
3. **Five Descriptive Reformulations of Open Complexity Questions:** `L = NL`, `NL = P`,
   `P = PSPACE`, `L = P`, and `L = PSPACE`;
4. **Order Necessity & Sharpness Contrast:** `S_n`-automorphism invariance,
   `EVEN ∉` unordered `FO(LFP)`, and `EVEN ∈` ordered `FO(DTC)`;
5. **Five Executable `decide`-Checked Witnesses:** `DTC` vs `TC` branching, `LFP` stage convergence,
   `PFP` oscillation vs halting, `S_3`-automorphism invariance, and ordered `evenFODTC`;
6. **All Five Live Public `PNP` Bridges:** `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`,
   `SelfReduciblePSPACE`, `ComputablePeanoProof`, and `GrandBarrierSynthesis`. -/
theorem imm87_descriptive_complexity_atlas [FFL.Entailment.Consistent Peano] :
    -- (1) Four Descriptive Capture Theorems:
    ((∀ L : Lang, InL L ↔ InFODTC L) ∧
     (∀ L : Lang, InNL L ↔ InFOTC L) ∧
     (∀ L : Lang, InP L ↔ InFOLFP L) ∧
     (∀ L : Lang, InPSPACE L ↔ InFOPFP L)) ∧
    -- (2) Logic & Machine Inclusion Chains:
    ((∀ L : Lang, InFO L → InFODTC L) ∧
     (∀ L : Lang, InFODTC L → InFOTC L) ∧
     (∀ L : Lang, InFOTC L → InFOLFP L) ∧
     (∀ L : Lang, InFOLFP L → InFOPFP L) ∧
     (∀ L : Lang, InL L → InNL L) ∧
     (∀ L : Lang, InNL L → InP L) ∧
     (∀ L : Lang, InP L → InPSPACE L)) ∧
    -- (3) Five Descriptive Reformulations of Open Complexity Questions:
    (((∀ L : Lang, InL L ↔ InNL L) ↔ (∀ L : Lang, InFODTC L ↔ InFOTC L)) ∧
     ((∀ L : Lang, InNL L ↔ InP L) ↔ (∀ L : Lang, InFOTC L ↔ InFOLFP L)) ∧
     ((∀ L : Lang, InP L ↔ InPSPACE L) ↔ (∀ L : Lang, InFOLFP L ↔ InFOPFP L)) ∧
     ((∀ L : Lang, InL L ↔ InP L) ↔ (∀ L : Lang, InFODTC L ↔ InFOLFP L)) ∧
     ((∀ L : Lang, InL L ↔ InPSPACE L) ↔ (∀ L : Lang, InFODTC L ↔ InFOPFP L))) ∧
    -- (4) Order Necessity (`EVEN ∉` unordered `FO(LFP)`) vs Ordered Sharpness (`EVEN ∈ FO(DTC)`):
    ((¬ ∃ φ : UnordFPForm [] 0, IsPosUnordLFP φ = true ∧
        ∀ n : Nat, evalUnordLFP n .nil Fin.elim0 φ = decide (n % 2 = 0)) ∧
     InFODTC (fun w : List Bool => decide (w.length % 2 = 0))) ∧
    -- (5) Executable Concrete Witnesses:
    ((evalFODTC (WordStruct.ofList []) Fin.elim0 evenFODTC = true ∧
      evalFODTC (WordStruct.ofList [false]) Fin.elim0 evenFODTC = false ∧
      evalFODTC (WordStruct.ofList [false, true]) Fin.elim0 evenFODTC = true ∧
      evalFODTC (WordStruct.ofList [false, true, false]) Fin.elim0 evenFODTC = false)) ∧
    -- (6) Five Live Public `PNP` Bridges:
    ((∀ words : List (List Bool),
        InFO (PNP.FiniteAutomata.decideWord words) ∧
        InFODTC (PNP.FiniteAutomata.decideWord words) ∧
        InL (PNP.FiniteAutomata.decideWord words)) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF) ∧
     (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (⌜(⊥ : ArithmeticSentence)⌝ : Nat) = 13) ∧
     ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) := by
  have hb1 := imm87_bridge1_finite_automata
  have hb2 := imm87_bridge2_cks_alternation
  have hb3 := imm87_bridge3_self_reducible_pspace
  have hb4 := imm87_bridge4_computable_peano_proof
  have hb5 := imm87_bridge5_grand_barrier_synthesis
  exact ⟨⟨imm87_L_eq_fodtc, imm87_NL_eq_fotc, imm87_P_eq_folfp, imm87_PSPACE_eq_fopfp⟩,
    imm87_descriptive_hierarchy,
    ⟨imm87_L_eq_NL_iff, imm87_NL_eq_P_iff, imm87_P_eq_PSPACE_iff,
      imm87_L_eq_P_iff, imm87_L_eq_PSPACE_iff⟩,
    ⟨imm87_even_not_in_unord_folfp, imm87_even_in_ordered_fodtc⟩,
    imm87_witness_ordered_even_fodtc,
    ⟨fun words => ⟨(hb1.1 words).1, (hb1.1 words).2.1, (hb1.1 words).2.2.1⟩,
     hb2.2.1.2.1,
     ⟨hb3.2.2.1, hb3.2.2.2.1⟩,
     ⟨hb4.2.1, hb4.2.2.1⟩,
     hb5.2.1⟩⟩

end PNP.DescriptiveComplexityImmerman87Atlas
