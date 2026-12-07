/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BG81RandomOracleMeasureCore
import PNP.BG81RandomOracleBPPCollapseCore
import PNP.BG81RandomOracleMainTheoremsAndSharpness
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Bennett & Gill (1981) Random-Oracle Atlas and Public `PNP` Bridges

This atlas module packages the complete formalization of Charles H. Bennett and John Gill (1981),
*"Relative to a Random Oracle `A`, `P^A ≠ NP^A ≠ co-NP^A` with Probability `1`"* (*SIAM Journal on
Computing*, Vol. 10, Issue 1, pp. 96–113, `doi:10.1137/0210008`), and connects it through five
live bridges to the public `PNP` complexity-barrier repository:

1. **`PNP.FiniteAutomata` (`bg81_bridge_finite_automata`)**:
   Every finite exception-patch table `exc` used by Bennett–Gill's deterministic oracle-coin
   simulator `detSimProg M exc` compiles to a regular language and executable DFA via
   `FiniteAutomata.compile` and `FiniteAutomata.decideWord`, paired with
   `FiniteAutomata.diagonal_language_regular` and `Pr_A[P^A = BPP^A] = 1`.
2. **`PNP.ComputablePeanoProof` (`bg81_bridge_computable_peano_proof`)**:
   Pairs the primitive-recursive arithmetization of Peano proof checking (`primrecRel_proof_peano`,
   `primrecPred_candidate`, `primrecPred_badCode`) with the countable bijective enumerations
   (`detProgEquiv`, `npProgEquiv`, `bppProgEquiv`) that drive the countable-union Cantor
   measure-zero reductions.
3. **`PNP.CKSAPTimeEqPSPACETheorem` (`bg81_bridge_cks_aptime_pspace`)**:
   Pairs the Chandra–Kozen–Stockmeyer alternating-time `PSPACE` characterization
   (`sigma_in_dspace`, `sigmaATM_levels`) with Bennett–Gill's joint measure-1 random-oracle event
   and cylinder-dense witness existence.
4. **`PNP.SelfReduciblePSPACE` (`bg81_bridge_self_reducible_pspace`)**:
   Contrasts the non-existence of uniform polynomial-time `QBF`-collapsing oracle solvers
   (`OracleQBFClosure.no_uniform_qbf_collapsing_solver` and its unbounded-fuel strengthening)
   against both measure-1 random-oracle witnesses and deterministic exception oracles
   (`allFalseOracle`, `allTrueOracle`).
5. **`PNP.GrandBarrierSynthesis` (`bg81_bridge_grand_barrier_synthesis`)**:
   Projects strictly the relativization + white-box non-extensionality conjunct and the
   Razborov–Rudich natural-proofs conjunct from `four_barrier_and_escape_route_synthesis`
   and unifies them with Bennett–Gill's measure-1 separations and `BPP` collapse.

## Honest Scope Notes

- **Concrete clocked oracle-machine model**: `P^A`, `NP^A`, `co-NP^A`, `BPP^A`, and `RP^A` are
  formalized over the concrete inductive `OracleTerm` evaluator (`evalTerm` / `evalIter2`) with
  explicit polynomial step bounds `polyBound c d n = c * (n + 1)^d + c`, explicit polynomial
  witness and coin lengths, and total polynomial-time halting for deterministic and bounded-error
  probabilistic machines.
- **Exact dyadic Cantor outer measure zero**: `IsMeasureZero S` is defined directly via countable
  dyadic cylinder covers (`Cylinder`, weight `(1 / 2)^|dom|`) with rational partial sums `< ε`
  and proved closed under subsets, finite unions, and countable unions (`isMeasureZero_iUnion`).
  The conditional-weight martingale (`not_isMeasureZero_cylinder`) proves every nonempty cylinder
  has strictly positive outer measure, yielding nonempty witness extraction inside every cylinder.
- **Historical contrast — refutation of the Random Oracle Hypothesis**: Bennett and Gill (1981)
  proposed the Random Oracle Hypothesis (conjecturing that structural complexity relations holding
  with probability `1` relative to a random oracle also hold unrelativized). Subsequent work by
  Kurtz (1983) and Chang, Chor, Goldreich, Hartmanis, Håstad, Ranjan, and Rohatgi (1994,
  *"The Random Oracle Hypothesis is False"*, *Journal of Computer and System Sciences* 49(1):24–39)
  refuted that hypothesis—most notably because `IP = PSPACE` unconditionally (Shamir 1992), while
  `Pr_A[IP^A ≠ PSPACE^A] = 1`. Accordingly, the random-oracle measure-1 results formalized here
  establish a strong relativization and probabilistic-derandomization benchmark rather than an
  unrelativized separation of `P` from `NP` or `NP` from `co-NP`.
-/

namespace PNP.RandomOracleBennettGill81Atlas

open PNP.BG81RandomOracleMeasureCore
open PNP.BG81RandomOracleBPPCollapseCore
open PNP.BG81RandomOracleMainTheoremsAndSharpness
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic

/-! ## Section 1: Five Live Public `PNP` Bridges -/

/-- Positive exception words extracted from a finite exception table `exc : List (Word × Bool)`
used by Bennett–Gill's deterministic oracle-coin simulator `detSimProg M exc`. -/
def excTrueWords (exc : List (Word × Bool)) : List Word :=
  (exc.filter (fun p => p.2)).map Prod.fst

/-- **Bridge 1 (`PNP.FiniteAutomata`)**:
For every finite exception table `exc` patched by `detSimProg`, the accepted exception words form a
regular language compiled to an executable DFA (`FiniteAutomata.compile` / `decideWord`), paired
with `FiniteAutomata.diagonal_language_regular` and `Pr_A[P^A = BPP^A] = 1`. -/
theorem bg81_bridge_finite_automata (exc : List (Word × Bool))
    (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    (∀ w : Word, w ∈ (PNP.FiniteAutomata.compile (excTrueWords exc)).accepts ↔
        w ∈ excTrueWords exc) ∧
    (∀ w : Word, PNP.FiniteAutomata.decideWord (excTrueWords exc) w = true ↔
        w ∈ excTrueWords exc) ∧
    Language.IsRegular ({w : Word | w ∈ excTrueWords exc} : Language Bool) ∧
    Language.IsRegular
      ({w : Word | PNP.FiniteDiagonal.language run p w = true} : Language Bool) ∧
    IsMeasureZero {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InBPP A L)} :=
  ⟨fun w => PNP.FiniteAutomata.compile_accepts (excTrueWords exc) w,
   fun w => PNP.FiniteAutomata.decideWord_iff (excTrueWords exc) w,
   PNP.FiniteAutomata.list_language_regular (excTrueWords exc),
   PNP.FiniteAutomata.diagonal_language_regular run p,
   bg81_random_oracle_P_eq_BPP_measure_one⟩

/-- **Bridge 2 (`PNP.ComputablePeanoProof`)**:
Pairs the primitive-recursive arithmetization of Peano proof checking with the countable bijective
Gödel enumerations of deterministic, nondeterministic, and probabilistic oracle programs enabling
countable-union Cantor measure-zero reductions. -/
theorem bg81_bridge_computable_peano_proof :
    PrimrecRel (Proof (V := Nat) Peano) ∧
    PrimrecPred (fun p : Nat × Nat => PNP.EffectiveWitnessSearch.Candidate p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    Nonempty (DetOracleProg ≃ Nat) ∧
    Nonempty (NPOracleProg ≃ Nat) ∧
    Nonempty (BPPOracleProg ≃ Nat) ∧
    IsMeasureZero {A : Oracle | ∀ L : Word → Prop, InP A L ↔ InNP A L} ∧
    IsMeasureZero {A : Oracle | ∀ L : Word → Prop, InNP A L ↔ InCoNP A L} :=
  ⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_candidate,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   ⟨detProgEquiv⟩,
   ⟨npProgEquiv⟩,
   ⟨bppProgEquiv⟩,
   bg81_random_oracle_P_ne_NP_measure_one,
   bg81_random_oracle_NP_ne_coNP_measure_one⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`)**:
Pairs the Chandra–Kozen–Stockmeyer alternating-machine `PSPACE` characterization
(`sigma_in_dspace`, `sigmaATM_levels`) with Bennett–Gill's joint measure-1 event and
cylinder-dense witness existence. -/
theorem bg81_bridge_cks_aptime_pspace (m : Nat) (V : List (List Bool) → Bool)
    (k : Nat) (ex : Bool) (c : Cylinder) :
    ((PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
          q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ (ys₀ : List (List Bool)) (n : Nat) (cfg : PNP.CKSAPTimeEqPSPACETheorem.QCfg),
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).Reach n ⟨k, ex, ys₀, []⟩ cfg →
      PNP.CKSAPTimeEqPSPACETheorem.SigmaInv k ex cfg ∧
        (((PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).mode cfg).IsActive →
          k - cfg.k < k ∧
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).mode cfg =
              (if cfg.ex then .exist else .univ))) ∧
    IsMeasureZero {A : Oracle | ¬ (
      (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
      (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InRP A L))} ∧
    (∃ A : Oracle, c.mem A ∧
      (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
      (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InRP A L)) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
   fun ys₀ _ _ h => PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_levels m V k ex ys₀ h,
   bg81_random_oracle_joint_measure_one,
   bg81_exists_random_oracle_in_cylinder c⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`)**:
Contrasts the impossibility of a uniform polynomial-time `QBF`-collapsing oracle solver
(`no_uniform_qbf_collapsing_solver` and its unbounded-fuel form) with both Bennett–Gill's
nonempty random-oracle witness and deterministic exception-oracle sharpness. -/
theorem bg81_bridge_self_reducible_pspace :
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (¬ ∃ e : Nat,
      (∃ c₀ k₀ : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e
          PNP.SelfReduciblePSPACE.bstarQBF x (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat
          PNP.SelfReduciblePSPACE.bstarQBF x)) ∧
      (∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∀ x : Word, ∃ t : Nat, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x t = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))) ∧
    (∃ A : Oracle,
      (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
      (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
      (∀ L : Word → Prop, InP A L ↔ InRP A L)) ∧
    InP allFalseOracle (L_block allFalseOracle) ∧
    InP allTrueOracle (L_block allTrueOracle) :=
  ⟨PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver_unbounded_fuel,
   bg81_exists_random_oracle_witness,
   allFalseOracle_L_block_in_P,
   allTrueOracle_L_block_in_P⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`)**:
Projects strictly the relativization/white-box non-extensionality conjunct and the
Razborov–Rudich natural-proofs conjunct of `four_barrier_and_escape_route_synthesis`
and unites them with Bennett–Gill's measure-1 separations and `BPP` collapse. -/
theorem bg81_bridge_grand_barrier_synthesis [Entailment.Consistent Peano] :
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) ∧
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
    IsMeasureZero {A : Oracle | ∀ L : Word → Prop, InP A L ↔ InNP A L} ∧
    IsMeasureZero {A : Oracle | ∀ L : Word → Prop, InNP A L ↔ InCoNP A L} ∧
    IsMeasureZero {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InBPP A L)} ∧
    IsMeasureZero {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InRP A L)} := by
  have hsyn := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hsyn.1, hsyn.2.1,
    bg81_random_oracle_P_ne_NP_measure_one,
    bg81_random_oracle_NP_ne_coNP_measure_one,
    bg81_random_oracle_P_eq_BPP_measure_one,
    bg81_random_oracle_P_eq_RP_measure_one⟩

/-! ## Section 2: Grand Bennett & Gill (1981) Random-Oracle Atlas Theorem -/

/-- **Grand Bennett & Gill (1981) Random-Oracle Atlas Theorem**:
Unifies all headline measure-1 separations and collapses (`Pr_A[P^A ≠ NP^A] = 1`,
`Pr_A[NP^A ≠ co-NP^A] = 1`, `Pr_A[P^A = BPP^A] = 1`, `Pr_A[P^A = RP^A] = 1`), simultaneous
cylinder-dense witness existence, exception-oracle and query-budget sharpness, kernel-checked
`n = 2` witnesses, and all five public `PNP` complexity-barrier bridges. -/
theorem bg81_random_oracle_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Measure-1 separations and collapses in Cantor space `{0,1}^ℕ`:
    (IsMeasureZero {A : Oracle | ∀ L : Word → Prop, InP A L ↔ InNP A L} ∧
     IsMeasureZero {A : Oracle | ∀ L : Word → Prop, InNP A L ↔ InCoNP A L} ∧
     IsMeasureZero {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InBPP A L)} ∧
     IsMeasureZero {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InRP A L)} ∧
     IsMeasureZero {A : Oracle | ¬ (
       (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
       (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
       (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
       (∀ L : Word → Prop, InP A L ↔ InRP A L))}) ∧
    -- (2) Simultaneous witness existence and cylinder density:
    ((∃ A : Oracle,
       (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
       (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
       (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
       (∀ L : Word → Prop, InP A L ↔ InRP A L)) ∧
     (∀ c : Cylinder, ∃ A : Oracle, c.mem A ∧
       (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
       (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
       (∀ L : Word → Prop, InP A L ↔ InBPP A L) ∧
       (∀ L : Word → Prop, InP A L ↔ InRP A L))) ∧
    -- (3) Exception-oracle sharpness, query-budget sharpness, and `n = 2` witnesses:
    (InP allFalseOracle (L_block allFalseOracle) ∧
     InP allTrueOracle (L_block allTrueOracle) ∧
     (∀ n : Nat, ∃ M : DetOracleProg, ∀ A : Oracle,
       M.decides A (fun x : Word => x = List.replicate n true ∧ L_block A x)) ∧
     (Finset.univ.filter (fun s : BlockSlice 2 => isZeroFree s)).card = 81 ∧
     (Finset.univ.filter (fun s : BlockSlice 2 => ∃ y : Fin 4, isUniqueZero s y)).card = 108 ∧
     (Finset.univ.filter (fun s : BlockSlice 2 =>
       ¬ ((s 0 0 = true ∨ s 0 1 = true) ↔ isZeroFree s))).card = 111) ∧
    -- (4) Five live public `PNP` bridges (DFA exception tables, Peano proof checking, CKS PSPACE,
    -- QBF non-uniformity, and relativization + natural-proofs synthesis):
    ((∀ exc : List (Word × Bool),
        Language.IsRegular ({w : Word | w ∈ excTrueWords exc} : Language Bool)) ∧
     PrimrecRel (Proof (V := Nat) Peano) ∧
     (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
     (¬ ∃ e : Nat, ∀ A : Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x
            (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
     (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) := by
  have h5 := bg81_bridge_grand_barrier_synthesis
  exact ⟨⟨bg81_random_oracle_P_ne_NP_measure_one,
          bg81_random_oracle_NP_ne_coNP_measure_one,
          bg81_random_oracle_P_eq_BPP_measure_one,
          bg81_random_oracle_P_eq_RP_measure_one,
          bg81_random_oracle_joint_measure_one⟩,
         ⟨bg81_exists_random_oracle_witness,
          bg81_exists_random_oracle_in_cylinder⟩,
         ⟨allFalseOracle_L_block_in_P,
          allTrueOracle_L_block_in_P,
          exact_slice_decidable_with_exp_queries,
          witness_n2_zeroFree_card,
          witness_n2_uniqueZero_card,
          witness_n2_oneQuery_err_card⟩,
         ⟨fun exc => PNP.FiniteAutomata.list_language_regular (excTrueWords exc),
          PNP.ComputablePeanoProof.primrecRel_proof_peano,
          fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1,
          PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
          h5.1.2⟩⟩

end PNP.RandomOracleBennettGill81Atlas
