/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PY91MaxSNPAndLReductionCore
import PNP.PY91ConstantApproxAndAPXCore
import PNP.PY91MaxSNPCompletenessTheorem
import PNP.PY91MaxCutAndPTASCollapseTheorem
import PNP.ConsFreeFirstOrderPTimeEquiv
import PNP.SATTimeSpaceTradeoff
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.ProbabilisticBoundedArithmeticAPX1
import PNP.GrandBarrierSynthesis

/-!
# Grand `MAX SNP`-Completeness Atlas (Papadimitriou–Yannakakis 1991)

Unified Lean 4 synthesis of Christos H. Papadimitriou and Mihalis Yannakakis's theory of
combinatorial optimization, approximation, and descriptive complexity (*"Optimization,
approximation, and complexity classes"*, *J. Comput. Syst. Sci.* 43(3):425–440, 1991,
`doi:10.1016/0022-0000(91)90023-x`; *20th ACM STOC '88*, pp. 229–234,
`doi:10.1145/62212.62233`), together with structural and complexity-barrier bridges across
the repository:

1. **Descriptive Optimization Core (`PNP.PY91MaxSNPAndLReductionCore`):**
   - `MAX SNP_0` via quantifier-free first-order formulas `QFForm` over finite relational
     structures `RelStruct` and existential second-order witness maximization;
   - Exact `L`-reductions `LReduction A B α β`, composition (`lReduction_trans`),
     constant-factor approximation preservation, PTAS pullback
     (`lReduction_preserves_ptas` mapping `ε ↦ ε / (α · β)`), and the closure `InMaxSNP`.

2. **`MAX SNP ⊆ APX` & Universal Reduction to `MAX-3SAT` (`PNP.PY91ConstantApproxAndAPXCore`):**
   - **Theorem 1 (`py91_maxSNP0_subset_APX`, `py91_maxSNP_subset_APX`):** deterministic
     polynomial-time constant-factor approximation via exact `𝔼[val] ≥ 2^{-k} · OPT` and
     constructive method-of-conditional-expectations derandomization, lifted across `L`-reductions;
   - Concrete tight bounds: `7/8` (`MAX-E3SAT`), `1/2` (`MAX-3SAT`, `MAX-2SAT`, `MAX-CUT`),
     `3/4` (`MAX-E2SAT`), and `1/(B + 1)` (`MAX-IS-B`);
   - **Theorem 2 (`py91_maxSNP0_lReduces_to_max3sat`):** universal `L`-reduction from every
     `MAX SNP_0` optimization problem to `MAX-3SAT`.

3. **Flagship `MAX SNP`-Completeness Web & PTAS Collapse
   (`PNP.PY91MaxSNPCompletenessTheorem`, `PNP.PY91MaxCutAndPTASCollapseTheorem`):**
   - **Theorems 2 & 3:** `MAX-3SAT`, bounded-occurrence `MAX-3SAT(2377)` (via an explicit
     2D-DFT Gabber–Galil expander variable-splitting gadget `gg_expander_cut`), bounded-degree
     independent set `MAX-IS(7133)`, `MAX-2SAT` (via Garey–Johnson–Stockmeyer's 10-clause
     `7`-vs.-`6` gadget), `MAX-NAE-3SAT`, and simple-graph `MAX-CUT` are all `MAX SNP`-complete
     under `L`-reductions;
   - **PTAS Equivalence (`py91_ptas_collapse`):** a `PTAS` for any of the six complete problems
     implies a `PTAS` for every problem in `MAX SNP`;
   - Concrete GJS (`7`-vs.-`6`), `C₄`/`K₃` witnesses, `IS ↔ VertexCover` ratio-non-transfer
     sharpness (`py91_is_vc_opt_ratio_sharpness`), and threshold `(α, β, c)` sharpness
     (`py91_lred_gap_threshold_sharpness`).

4. **Repository Complexity-Class & Proof-Complexity Bridges:**
   - `PNP.ConsFreeFirstOrderPTimeEquiv`: syntactic characterization `CF₁ = PTIME`
     (`consFreeFO_iff_inBM_P`, `consFreeFO_iff_secondOrderInBM_P`);
   - `PNP.SATTimeSpaceTradeoff`: indirect-diagonalization `c^k < 2` ceiling and `barrierModel`;
   - `PNP.GraphIndependentSetProofComplexityAtlas`: BIS/CDCL resolution lower bounds vs.
     clique-cover upper bounds (`graph_independent_set_proof_complexity_grand_atlas`) juxtaposed
     with `MAX-IS(B)` `MAX SNP`-completeness and `IS ↔ VC` approximation non-equivalence;
   - `PNP.ProbabilisticBoundedArithmeticAPX1`: bounded-arithmetic `APX_1 ⊊ APC_1` separation
     (`apx1_cannot_prove_relativized_rwphp`, `apc1_strictly_stronger_than_apx1_relativized`,
     `i13_apx1_vs_apc1_rwphp_synthesis`);
   - `PNP.GrandBarrierSynthesis`: 7-way `SAT ∉ P` equivalence and 4-barrier synthesis.

## Scope & Attribution

- **ALMSS PCP Theorem Scope Boundary:** This development formalizes Papadimitriou–Yannakakis
  (1991): `MAX SNP_0`, `MAX SNP`, `L`-reductions, `MAX SNP ⊆ APX`, the `MAX SNP`-completeness
  web, and the PTAS collapse equivalence (`py91_ptas_collapse`). Deriving `HasPTAS max3SAT →
  P = NP` requires the subsequent Arora–Lund–Motwani–Sudan–Szegedy (ALMSS 1992/1998) PCP
  Theorem, which is NOT formalized here and remains external to this atlas.
- **Downstream Attribution (`cslib-frontier`):** Distinct downstream algorithms and PCP
  inapproximability developments in `cslib-frontier`—specifically
  `Algorithms/Lean/MaxCut/Derandomized.lean`, `Algorithms/Lean/MaxCut/GoemansWilliamson.lean`,
  and `PCP/Approximation/SetCover/LundYannakakis.lean`—cover concrete SDP/derandomized `MAX-CUT`
  algorithms and `SetCover` hardness, complementing the descriptive `MAX SNP_0` / `MAX SNP`
  and `L`-reduction foundation formalized here.
-/

set_option autoImplicit false

namespace PNP.PY91Atlas

open PNP
open PNP.PY91
open PNP.ConsFreePrograms
open PNP.SATTimeSpaceTradeoff
open PNP.GraphIndependentSetProofComplexityAtlas
open PNP.ProbabilisticBoundedArithmeticAPX1
open PNP.GrandBarrierSynthesis
open PNP.PigeonholeTreeResolution
open PNP.ParallelKtAndWeakProofBarrier
open PNP.NaturalProofsBarrier
open PNP.FiniteSearch (Formula)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Unified `MAX SNP`-completeness, constant-factor approximability, PTAS-collapse, and
repository barrier-synthesis package (`MaxSNPCompletenessPY91Atlas`). -/
structure MaxSNPCompletenessPY91Atlas [Entailment.Consistent Peano] :
    Type 1 where
  -- Universal constant-factor approximability for `MAX SNP_0` (`𝔼[val] ≥ 2^{-k} · OPT`).
  maxSNP0_subset_APX :
    ∀ (sig : MaxSNPSig) (φ : QFForm sig), InAPX (maxSNP0Problem sig φ)
  -- Full `MAX SNP ⊆ APX` theorem under the sharp error-contraction threshold (`c' ≥ c / ((α+1)·β)`).
  maxSNP_subset_APX :
    ∀ {A : MaxOptProblem} (h : InMaxSNP A),
      h.α * h.β * (1 - 1 / ((2 : Rat) ^ h.φ.numSAtoms)) < 1 → InAPX A
  -- Unit/contractive `MAX SNP ⊆ APX` theorem (`α ≤ 1` and `β ≤ 1`).
  maxSNP_unit_subset_APX :
    ∀ {A : MaxOptProblem} (h : InMaxSNP A), h.α ≤ 1 → h.β ≤ 1 → InAPX A
  -- Concrete `7/8`, `1/2`, `3/4`, and `1/(B + 1)` constant-factor approximations.
  concrete_approx :
    ConstApprox maxE3SAT (7 / 8 : Rat) ×
      ConstApprox max3SAT (1 / 2 : Rat) ×
      ConstApprox max2SAT (1 / 2 : Rat) ×
      ConstApprox maxE2SAT (3 / 4 : Rat) ×
      ConstApprox maxCut (1 / 2 : Rat) ×
      (∀ B : Nat, ConstApprox (maxISB B) (1 / ((B : Rat) + 1)))
  -- Universal `L`-reduction from every `MAX SNP_0` problem to `MAX-3SAT`.
  maxSNP0_to_max3sat :
    ∀ (sig : MaxSNPSig) (φ : QFForm sig),
      LReduction (maxSNP0Problem sig φ) max3SAT (↑(2 ^ (2 * φ.numSAtoms) * max 1 φ.numSAtoms)) 1
  -- Explicit expander-gadget `L`-reduction `MAX-3SAT ≤_L MAX-3SAT(2377)`.
  max3sat_to_max3satB : LReduction max3SAT (max3SATB ggSatBound) 28514 1
  -- `MAX SNP`-completeness of all six benchmark optimization problems under `L`-reductions.
  completeness_web :
    MaxSNPComplete max3SAT ×
      MaxSNPComplete (max3SATB ggSatBound) ×
      MaxSNPComplete (maxISB (3 * ggSatBound + 2)) ×
      MaxSNPComplete max2SAT ×
      MaxSNPComplete maxNAE3SAT ×
      MaxSNPComplete maxCut
  -- PTAS equivalence corollary across all six `MAX SNP`-complete problems.
  ptas_collapse :
    (HasPTAS max3SAT → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
      (HasPTAS (max3SATB ggSatBound) → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
      (HasPTAS max2SAT → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
      (HasPTAS maxNAE3SAT → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
      (HasPTAS maxCut → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
      (HasPTAS (maxISB (3 * ggSatBound + 2)) → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A)
  -- Concrete GJS `7`-vs.-`6` gadget witness and `C₄`/`K₃` optimization witnesses.
  concrete_witnesses :
    ((gjs10 ⟨0, false⟩ ⟨1, false⟩ ⟨2, false⟩ ⟨3, false⟩).countP
        (Clause2.eval [true, false, false, false]) = 7 ∧
      ∀ b : Bool, (gjs10 ⟨0, false⟩ ⟨1, false⟩ ⟨2, false⟩ ⟨3, false⟩).countP
        (Clause2.eval [false, false, false, b]) ≤ 6) ∧
    (maxCut.val cycleC4Graph [true, false, true, false] = 4 ∧
      isIndSetBool cycleC4Graph.val.edges [true, false, true, false] = true ∧
      maxCut.val triangleK3Graph [true, false, false] = 2 ∧
      (∀ (s0 s1 s2 : Bool), maxCut.val triangleK3Graph [s0, s1, s2] ≤ 2) ∧
      ∀ (s0 s1 s2 : Bool),
        isIndSetBool triangleK3Graph.val.edges [s0, s1, s2] = true →
          List.countP (fun b => b) [s0, s1, s2] ≤ 1)
  -- Sharpness counterexamples: `IS ↔ VertexCover` non-transfer and `(α, β, c)` gap threshold.
  sharpness_counterexamples :
    ((∀ (n : Nat) (S : List Bool), isIndSetBool (completeGraph n).val.edges S = true →
        ((List.range n).countP fun u => S.getD u false) ≤ 1) ∧
      (∀ (n : Nat) (C : List Bool),
        ((completeGraph n).val.edges.all fun e => C.getD e.1 false || C.getD e.2 false) = true →
        n - 1 ≤ (List.range n).countP fun u => C.getD u false) ∧
      (∀ α : Rat, ∃ n : Nat, 2 ≤ n ∧ ¬ (((n - 1 : Nat) : Rat) ≤ α * (1 : Rat)))) ∧
    (∀ k : Nat, 2 ≤ k →
      Nonempty (Σ' (red : LReduction (probGapA k) (probGapB k) 1 (k : Rat))
          (algB : ConstApprox (probGapB k) (((k : Rat) - 1) / (k : Rat))),
        PLift ((1 : Rat) * (k : Rat) * (1 - (((k : Rat) - 1) / (k : Rat))) = 1 ∧
          ∀ c : Rat, 0 < c →
            ((probGapA k).val (1 : Nat) (red.g (1 : Nat) (algB.alg (red.f (1 : Nat)))) : Rat) <
              c * ((probGapA k).optVal (1 : Nat) : Rat))))
  -- Bridge 1 (`ConsFreeFirstOrderPTimeEquiv`): syntactic characterization `CF₁ = PTIME`.
  cons_free_fo_eq_ptime :
    ∀ L : ConsFreePrograms.Word → Bool,
      (InConsFreeFO L ↔ ClockedAlternationCore.InBM_P L) ∧
        (InConsFreeFO L ↔ SecondOrderBoundedArith.InBM_P L)
  -- Bridge 2 (`SATTimeSpaceTradeoff`): indirect-diagonalization barrier model and ceiling.
  time_space_indirect_diag :
    SATInDTIMESpace barrierModel 2 0 ∧
      ∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        (∀ r : Nat, a₀ ≤ iterOneRoundExp D c ε a₀ r) ∧
          (∀ r : Nat, a₀ ≤ iterTwoRoundExp D c ε a₀ r) ∧
          ¬ (D ^ 2 * c * (c + ε) < 2) ∧
          ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
          ¬ (c ^ 2 < c + 1)
  -- Bridge 3 (`GraphIndependentSetProofComplexityAtlas`): `MAX-IS` proof-complexity atlas.
  ind_set_proof_complexity_atlas : GraphIndependentSetProofComplexityAtlasPackage
  -- Bridge 4 (`ProbabilisticBoundedArithmeticAPX1`): relativized `APX_1 ⊊ APC_1` separation.
  apx1_vs_apc1_separation :
    ¬ APX1Proof [] rwphpSentence ∧
      ((∀ {ctx : List SortTy} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx},
          APX1Proof Γ φ → APC1Proof (Γ.map compileToAPC1) (compileToAPC1 φ)) ∧
        (∀ (n m : Nat), n < m → ∀ (inst : RWPHPInstance n m),
          ∃ y : BitWord m, inst.f (inst.g y) ≠ y) ∧
        APC1Proof [] rwphpSentence ∧
        ¬ APX1Proof [] rwphpSentence) ∧
      (((∀ {ctx : List SortTy} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx},
          APX1Proof Γ φ → APC1Proof (Γ.map compileToAPC1) (compileToAPC1 φ)) ∧
        APC1Proof [] rwphpSentence ∧ ¬ APX1Proof [] rwphpSentence ∧
        ¬ APX1ClassicalProof [] rwphpSentence ∧
        (∀ Φ : CombPrinciple, Nonempty (RiisCountermodel Φ) → ¬ APX1Proof [] Φ.sentence) ∧
        (∀ (n m : Nat), n < m → ∀ (inst : RWPHPInstance n m),
          ∃ y : BitWord m, inst.f (inst.g y) ≠ y) ∧
        (∀ (n m : Nat), n ≤ m → ∀ T : RWPHPDecisionTree n m, T.depth + 1 ≤ 2 ^ n →
          ∃ inst : RWPHPInstance n m, inst.f (inst.g (T.run inst)) = T.run inst) ∧
        (∀ (n m : Nat), 2 ≤ n → n < m →
          ∀ (π : SemanticRefutation (ParallelKtAndWeakProofBarrier.clauseLineLang
            (2 ^ m * 2 ^ n)) (ParallelKtAndWeakProofBarrier.weakPhpCNF (2 ^ m) (2 ^ n))),
          π.maxAxiomFanIn ≤ 1 → π.maxInferArity ≤ 2 → 2 ^ n / 3 < π.maxMeasure) ∧
        (∀ n : Nat, OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (phpFormula n)) = true)) ∧
        ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
            ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
              (ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S) ∧
          (∀ K : ℕ, FFL.FirstOrder.Arithmetic.Peano ⊢ ∼FiniteObstruction.boundedProofLE K) ∧
          (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedNonCollapsePiSentence) ∧
          (FFL.FirstOrder.Arithmetic.Peano ⊬ OptimalProofSystems.switchedSoundnessSentence)))
  -- Bridge 5 (`GrandBarrierSynthesis`): 7-way `SAT ∉ P` equivalence and 4-barrier synthesis.
  grand_barrier_and_seven_way :
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        CounterexampleSearch.HasComputableBound SATPerturbation.satCheck) ∧
      (CounterexampleSearch.HasComputableBound SATPerturbation.satCheck ↔
        ComputablePred (CounterexampleSearch.Correct SATPerturbation.satCheck)) ∧
      (ComputablePred (CounterexampleSearch.Correct SATPerturbation.satCheck) ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ UniformSATRefuter.gstRefuterCandidates w m,
          CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
      ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ UniformSATRefuter.gstRefuterCandidates w m,
          CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ↔
        (∀ w N₀ : Nat, ∃ xs : ConsFreePrograms.Word, N₀ ≤ xs.length ∧
          CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs))) ∧
      ((∀ w N₀ : Nat, ∃ xs : ConsFreePrograms.Word, N₀ ≤ xs.length ∧
          CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : ConsFreePrograms.Word, N₀ ≤ xs.length ∧
          UniformSATRefuter.hasLocalDefect w xs = true))) ∧
    (((OracleComplexityClasses.InPA OracleCounterexample.counterexampleOracle
          (CircuitClosureOracle.satBool OracleCounterexample.counterexampleOracle) ∧
        ¬ OracleCounterexample.RelativizedQ1 ∧ ¬ OracleCounterexample.RelativizedQ2 ∧
        ¬ OracleCounterexample.RelativizedQ3 ∧ ¬ OracleCounterexample.RelativizedQ4 ∧
        (∀ q : ConsFreePrograms.Word,
          OracleCounterexample.counterexampleOracle q = CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬ OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : BinaryMachine.Program,
          (∀ (x : ConsFreePrograms.Word) (m T : Nat) (w : ConsFreePrograms.Word), w.length = m →
            BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : ConsFreePrograms.Word) (m T : Nat),
            SATCertificate.compileTableauWord p₁ x m T ≠
              SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
          NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : NaturalProofsBarrier.TruthTableProperty,
            ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
              NaturalProofsBarrier.LargeDensity P invDenom ∧
              NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          NaturalProofsBarrier.UsefulAgainstBitSize (NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            NaturalProofsBarrier.uniformHits (NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : BinaryMachine.Program) (x : ConsFreePrograms.Word) (m T : Nat),
          20 * T ^ 2 ≤ (WhiteBoxTableauDiagonal.usedVars
            (SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        SATInDTIMESpace barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
        (∀ {M : Nat} (f : Formula M) (n : Nat),
          WhiteBoxTableauDiagonal.evalOverVarsCount
            (WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (ConstructiveKarpLipton.firstHardTable n S)) ∧
        (SATCertificate.InNP (fun x => ! SATCertificate.satWord x) ↔
          CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])))

/-- **Grand `MAX SNP`-Completeness Synthesis (`maxSNP_completeness_py91_grand_atlas`):**
Constructive master inhabitant of `MaxSNPCompletenessPY91Atlas` uniting Papadimitriou–Yannakakis
(1991) Theorems 1–3 (`MAX SNP ⊆ APX`, universal `L`-reduction to `MAX-3SAT`, and `MAX SNP`-completeness
of `MAX-3SAT`, `MAX-3SAT(2377)`, `MAX-IS(7133)`, `MAX-2SAT`, `MAX-NAE-3SAT`, and `MAX-CUT`
together with `py91_ptas_collapse`) and all five repository complexity-class and barrier bridges. -/
def maxSNP_completeness_py91_grand_atlas [Entailment.Consistent Peano] :
    MaxSNPCompletenessPY91Atlas where
  maxSNP0_subset_APX := py91_maxSNP0_subset_APX
  maxSNP_subset_APX := @py91_maxSNP_subset_APX
  maxSNP_unit_subset_APX := @py91_maxSNP_unit_subset_APX
  concrete_approx :=
    ⟨py91_maxE3SAT_seven_eighths_approx, py91_max3SAT_half_approx, py91_max2SAT_half_approx,
     py91_maxE2SAT_three_quarters_approx, py91_maxCut_half_approx, py91_maxISB_approx⟩
  maxSNP0_to_max3sat := py91_maxSNP0_lReduces_to_max3sat
  max3sat_to_max3satB := py91_max3sat_to_max3satB
  completeness_web :=
    ⟨py91_max3sat_is_maxSNP_complete, py91_max3satB_is_maxSNP_complete, py91_maxISB_is_maxSNP_complete,
     py91_max2sat_is_maxSNP_complete, py91_maxNAE3sat_is_maxSNP_complete, py91_maxCut_is_maxSNP_complete⟩
  ptas_collapse := py91_ptas_collapse
  concrete_witnesses := ⟨py91_gjs10_seven_vs_six_witness, py91_concrete_c4_k3_witnesses⟩
  sharpness_counterexamples := ⟨py91_is_vc_opt_ratio_sharpness, py91_lred_gap_threshold_sharpness⟩
  cons_free_fo_eq_ptime := fun L => ⟨consFreeFO_iff_inBM_P L, consFreeFO_iff_secondOrderInBM_P L⟩
  time_space_indirect_diag := ⟨indirect_diag_barrier_model, indirect_diag_ceiling_barrier⟩
  ind_set_proof_complexity_atlas := graph_independent_set_proof_complexity_grand_atlas
  apx1_vs_apc1_separation :=
    ⟨apx1_cannot_prove_relativized_rwphp, apc1_strictly_stronger_than_apx1_relativized,
     i13_apx1_vs_apc1_rwphp_synthesis⟩
  grand_barrier_and_seven_way :=
    ⟨seven_way_not_inP_satWord_equivalence, four_barrier_and_escape_route_synthesis⟩

end PNP.PY91Atlas
