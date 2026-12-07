/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Kurtz83CantorMeasureOracleCore
import PNP.Kurtz83BiImmunityAndSplittingCore
import PNP.Kurtz83ROHCounterexamplesAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Kurtz (1983) Random-Oracle Hypothesis Refutation Atlas and Public `PNP` Bridges

This atlas module packages the complete formalization of Stuart A. Kurtz (1983), *"On the random
oracle hypothesis"*, *Information and Control* **57**(1):40–47 (April 1983,
`doi:10.1016/s0019-9958(83)80023-0`), and connects it through five live bridges to the public
`PNP` complexity-barrier repository:

1. **`PNP.FiniteAutomata` (`kurtz83_bridge_finite_automata`)**:
   Every finite word list `ws : List Word` compiles to an executable DFA
   (`FiniteAutomata.compile` / `FiniteAutomata.decideWord`), defines a regular language, and lies
   in `P^A` for every oracle `A` (`inP_mem_list`), contrasting sharply with measure-1 `P^A`-immunity
   of `L_Kurtz A ∈ NP^A` (which contains no infinite subset in `P^A`).
2. **`PNP.ComputablePeanoProof` (`kurtz83_bridge_computable_peano_proof`)**:
   Pairs the primitive-recursive arithmetization of Peano proof checking (`primrecRel_proof_peano`,
   `primrecPred_candidate`, `primrecPred_badCode`) with the bijective Gödel enumerations
   (`detProgEquivNat`, `npProgEquivNat`, `pspaceProgEquivNat`) driving the countable-union Cantor
   measure-zero reductions behind `¬ RelativizedROH` and `¬ UnrelativizedROH`.
3. **`PNP.CKSAPTimeEqPSPACETheorem` (`kurtz83_bridge_cks_aptime_pspace`)**:
   Pairs the Chandra–Kozen–Stockmeyer alternating-time `PSPACE` characterization
   (`sigma_in_dspace`, `sigmaATM_levels`) with the universal alternating-quantification base oracle
   `collapseOracle` (`P^B = NP^B = co-NP^B = PSPACE^B`), Kurtz's relativized ROH refutation over
   `B ⊕ A`, and cylinder-dense witness existence.
4. **`PNP.SelfReduciblePSPACE` (`kurtz83_bridge_self_reducible_pspace`)**:
   Contrasts the non-existence of uniform polynomial-time `QBF`-collapsing oracle solvers
   (`no_uniform_qbf_collapsing_solver` and its unbounded-fuel strengthening) with Kurtz's concrete
   collapsing base oracle `collapseOracle`, measure-1 sparse `P^A`-immunity in `NP^A`, and
   measure-0 exception-oracle sharpness (`symOracle`).
5. **`PNP.GrandBarrierSynthesis` (`kurtz83_bridge_grand_barrier_synthesis`)**:
   Projects strictly the relativization/white-box non-extensionality conjunct and the
   Razborov–Rudich natural-proofs conjunct of `four_barrier_and_escape_route_synthesis` and unites
   them with Kurtz's refutations of both forms of the Random Oracle Hypothesis and measure-1
   `P^A`-immunity in `NP^A`.

## Honest Scope Notes

- **Concrete clocked oracle-machine model**: `P^A`, `NP^A`, `co-NP^A`, `PSPACE^A`, polynomial-time
  many-one and Turing reducibilities, sparsity, `P^A`-immunity, and `P^A`-bi-immunity are
  formalized over the concrete inductive `OracleTerm` evaluator with explicit `PolyBound` step and
  witness bounds.
- **Exact dyadic Cantor outer measure zero**: `HasMeasureZero` and `HasMeasureOne` are defined
  directly via countable dyadic cylinder covers with rational partial sums `< ε`, paired with a
  conditional-weight martingale (`not_hasMeasureZero_cylinder`) guaranteeing witness extraction
  inside every finite cylinder.
- **Invariance scope and historical context**:
  - `kurtz83_relativized_roh_refuted_by_P_ne_NP` (`¬ RelativizedROH`) refutes the relativized
    Random Oracle Hypothesis (`∀ B, Pr_A[Φ(B ⊕ A)] = 1 → Φ(B)`) unconditionally using the
    canonical complexity-class separation `Φ(X) := (P^X ≠ NP^X)` and the computable base oracle
    `collapseOracle` (`P^B = NP^B = co-NP^B = PSPACE^B`).
  - `kurtz83_unrelativized_roh_refuted_finite_invariant` (`¬ UnrelativizedROH`) refutes the
    unrelativized Random Oracle Hypothesis over finite-perturbation-invariant statements via
    `P^{A_0} ≠ P^{A_1}` and `NP^{A_0} ≠ NP^{A_1}` (and `P^{A_1}`-bi-immunity of
    `L_left_only A ∈ P^{A_0}`). Because these predicates distinguish the left and right halves of
    `A` by the leading query bit, they are invariant under all finite oracle perturbations but are
    not invariant under arbitrary polynomial-time permutations (`P`-isomorphisms) of oracle queries.
  - Obtaining an unrelativized refutation using a natural complexity-class equality invariant under
    arbitrary polynomial-time oracle encodings required the later interactive-proof breakthrough
    `IP = PSPACE` (Shamir 1992) combined with `Pr_A[IP^A ≠ PSPACE^A] = 1` (Chang, Chor, Goldreich,
    Hartmanis, Håstad, Ranjan, and Rohatgi 1994).
-/

namespace PNP.RandomOracleRefutationKurtz83Atlas

open PNP.Kurtz83CantorMeasureOracleCore
open PNP.Kurtz83BiImmunityAndSplittingCore
open PNP.Kurtz83ROHCounterexamplesAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic

/-! ## Section 1: Five Live Public `PNP` Bridges -/

/-- **Bridge 1 (`PNP.FiniteAutomata`)**:
Every finite word list `ws : List Word` compiles to an executable DFA (`FiniteAutomata.compile` /
`FiniteAutomata.decideWord`), defines a regular language, and lies in `P^A` for every oracle `A`
(`inP_mem_list`), contrasted with Cantor measure-1 `P^A`-immunity of `L_Kurtz A ∈ NP^A`. -/
theorem kurtz83_bridge_finite_automata (ws : List Word)
    (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    (∀ w : Word, w ∈ (PNP.FiniteAutomata.compile ws).accepts ↔ w ∈ ws) ∧
    (∀ w : Word, PNP.FiniteAutomata.decideWord ws w = true ↔ w ∈ ws) ∧
    Language.IsRegular ({w : Word | w ∈ ws} : Language Bool) ∧
    Language.IsRegular
      ({w : Word | PNP.FiniteDiagonal.language run p w = true} : Language Bool) ∧
    (∀ A : Oracle, InP A (fun w => w ∈ ws)) ∧
    HasMeasureOne (fun A => InNP A (L_Kurtz A) ∧ IsPImmune A (L_Kurtz A)) :=
  ⟨fun w => PNP.FiniteAutomata.compile_accepts ws w,
   fun w => PNP.FiniteAutomata.decideWord_iff ws w,
   PNP.FiniteAutomata.list_language_regular ws,
   PNP.FiniteAutomata.diagonal_language_regular run p,
   fun A => inP_mem_list A ws,
   hasMeasureOne_mono (fun _ h => ⟨h.1.1, h.1.2.2⟩) kurtz83_random_oracle_np_p_immune.1⟩

/-- **Bridge 2 (`PNP.ComputablePeanoProof`)**:
Pairs the primitive-recursive arithmetization of Peano proof checking with the countable bijective
Gödel enumerations of `DetOracleProg`, `NPOracleProg`, and `PSPACEOracleProg` underlying Kurtz's
refutations of `RelativizedROH` and `UnrelativizedROH`. -/
theorem kurtz83_bridge_computable_peano_proof :
    PrimrecRel (Proof (V := Nat) Peano) ∧
    PrimrecPred (fun p : Nat × Nat => PNP.EffectiveWitnessSearch.Candidate p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    Nonempty (DetOracleProg ≃ Nat) ∧
    Nonempty (NPOracleProg ≃ Nat) ∧
    Nonempty (PSPACEOracleProg ≃ Nat) ∧
    ¬ RelativizedROH ∧
    ¬ UnrelativizedROH :=
  ⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_candidate,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   ⟨detProgEquivNat⟩,
   ⟨npProgEquivNat⟩,
   ⟨pspaceProgEquivNat⟩,
   kurtz83_not_relativized_roh,
   kurtz83_not_unrelativized_roh⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`)**:
Pairs the Chandra–Kozen–Stockmeyer alternating-time `PSPACE` characterization
(`sigma_in_dspace`, `sigmaATM_levels`) with Kurtz's collapsing `APTIME`/`PSPACE` base oracle
`collapseOracle` (`P^B = PSPACE^B`), the relativized ROH refutation over `B ⊕ A`, and
cylinder-dense witness extraction inside every `c : Cylinder`. -/
theorem kurtz83_bridge_cks_aptime_pspace (m : Nat) (V : List (List Bool) → Bool)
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
    (∀ L : Word → Prop, InP collapseOracle L ↔ InPSPACE collapseOracle L) ∧
    HasMeasureOne (fun A =>
      (∃ L : Word → Prop, InNP (oracleJoin collapseOracle A) L ∧
        ¬ InP (oracleJoin collapseOracle A) L) ∧
      (∃ L : Word → Prop, InCoNP (oracleJoin collapseOracle A) L ∧
        ¬ InNP (oracleJoin collapseOracle A) L)) ∧
    (∃ A_col : Oracle, c.mem A_col ∧
      (∀ L : Word → Prop, InP A_col L ↔ InNP A_col L)) ∧
    (∃ A_sep : Oracle, c.mem A_sep ∧
      InNP A_sep (L_Kurtz A_sep) ∧ IsPImmune A_sep (L_Kurtz A_sep)) := by
  have hcyl := kurtz83_cylinder_density_sharpness c
  refine ⟨PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
    fun ys₀ _ _ h => PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_levels m V k ex ys₀ h,
    collapseOracle_P_eq_PSPACE, ?_, ?_, ?_⟩
  · refine hasMeasureOne_mono (fun _ ⟨himm, hnotnp⟩ =>
      ⟨⟨L_Kurtz _, L_Kurtz_in_NP _, isPImmune_not_inP himm⟩,
       ⟨coL_Kurtz _, coL_Kurtz_in_CoNP _, hnotnp⟩⟩)
      (hasMeasureOne_and (hasMeasureOne_L_Kurtz_PImmune (some collapseOracle))
        (hasMeasureOne_coL_Kurtz_not_in_NP (some collapseOracle)))
  · rcases hcyl.1 with ⟨A_col, hmem, hpeq, _, _⟩
    exact ⟨A_col, hmem, hpeq⟩
  · rcases hcyl.2.2 with ⟨A_sep, hmem, ⟨hnp, _, himm⟩, _, _⟩
    exact ⟨A_sep, hmem, hnp, himm⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`)**:
Contrasts the impossibility of a uniform polynomial-time `QBF`-collapsing oracle solver
(`no_uniform_qbf_collapsing_solver` and its unbounded-fuel form) with Kurtz's collapsing
`collapseOracle`, measure-1 sparse `P^A`-immunity in `NP^A`, and non-empty split-collapsing
exception-oracle sharpness (`symOracle`). -/
theorem kurtz83_bridge_self_reducible_pspace :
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
    (∀ L : Word → Prop, InP collapseOracle L ↔ InNP collapseOracle L) ∧
    (¬ ∃ L : Word → Prop, InNP collapseOracle L ∧ IsPImmune collapseOracle L) ∧
    HasMeasureOne (fun A =>
      InNP A (L_Kurtz A) ∧ IsSparse (L_Kurtz A) ∧ IsPImmune A (L_Kurtz A)) ∧
    (symOracle ≠ emptyOracle ∧
      ∀ L : Word → Prop, InP (leftHalf symOracle) L ↔ InP (rightHalf symOracle) L) :=
  ⟨PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver_unbounded_fuel,
   collapseOracle_P_eq_NP,
   collapseOracle_no_PImmune_in_NP,
   hasMeasureOne_mono (fun _ h => h.1) kurtz83_random_oracle_np_p_immune.1,
   ⟨symOracle_sharpness.1, symOracle_sharpness.2.2.1⟩⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`)**:
Projects strictly the relativization/white-box non-extensionality conjunct and the
Razborov–Rudich natural-proofs conjunct of `four_barrier_and_escape_route_synthesis` and unites
them with Kurtz's refutations of `RelativizedROH` and `UnrelativizedROH` and measure-1
`P^A`-immunity in `NP^A`. -/
theorem kurtz83_bridge_grand_barrier_synthesis [Entailment.Consistent Peano] :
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
    ¬ RelativizedROH ∧
    ¬ UnrelativizedROH ∧
    HasMeasureOne (fun A => InNP A (L_Kurtz A) ∧ IsPImmune A (L_Kurtz A)) := by
  have hsyn := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hsyn.1, hsyn.2.1,
    kurtz83_not_relativized_roh,
    kurtz83_not_unrelativized_roh,
    hasMeasureOne_mono (fun _ h => ⟨h.1.1, h.1.2.2⟩) kurtz83_random_oracle_np_p_immune.1⟩

/-! ## Section 2: Grand Kurtz (1983) Random-Oracle Refutation Atlas Theorem -/

/-- **Grand Kurtz (1983) Random-Oracle Refutation Atlas Theorem**:
Unifies all headline results of Kurtz (1983, `doi:10.1016/s0019-9958(83)80023-0`):
1. Unconditional refutation of `RelativizedROH` via `P ≠ NP` over `collapseOracle`,
2. Unconditional refutation of `UnrelativizedROH` (finite-perturbation-invariant) via
   `P^{A_0} ≠ P^{A_1}` and `NP^{A_0} ≠ NP^{A_1}`,
3. Measure-1 sparse `P^A`-immunity in `NP^A` (`L_Kurtz A`), `NP^A ≠ co-NP^A`, and
   `P^{A_1}`-bi-immunity of `L_left_only A ∈ P^{A_0}`,
4. Measure-0 exception-oracle sharpness (`symOracle`), cylinder density of both collapsing and
   separating oracles in every cylinder, and executable `decide` witnesses, and
5. All five live public `PNP` complexity-barrier bridges. -/
theorem kurtz83_roh_refutation_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Refutations of both Relativized and Unrelativized Random Oracle Hypotheses:
    (¬ RelativizedROH ∧
     ¬ UnrelativizedROH ∧
     (∃ B : Oracle,
        (∀ L : Word → Prop, InP B L ↔ InNP B L) ∧
        (∀ L : Word → Prop, InNP B L ↔ InCoNP B L) ∧
        (∀ L : Word → Prop, InP B L ↔ InPSPACE B L) ∧
        (¬ ∃ L : Word → Prop, InNP B L ∧ IsPImmune B L) ∧
        HasMeasureOne (fun A =>
          (∃ L : Word → Prop, InNP (oracleJoin B A) L ∧ IsSparse L ∧
            IsPImmune (oracleJoin B A) L) ∧
          (∃ L : Word → Prop, InNP (oracleJoin B A) L ∧ ¬ InP (oracleJoin B A) L) ∧
          (∃ L : Word → Prop, InCoNP (oracleJoin B A) L ∧ ¬ InNP (oracleJoin B A) L)))) ∧
    -- (2) Bare random-oracle measure-1 sparse `P^A`-immunity, `co-NP^A \ NP^A`, and bi-immunity:
    (HasMeasureOne (fun A =>
        (InNP A (L_Kurtz A) ∧ IsSparse (L_Kurtz A) ∧ IsPImmune A (L_Kurtz A)) ∧
        (∃ L : Word → Prop, InNP A L ∧ ¬ InP A L) ∧
        (∃ L : Word → Prop, InCoNP A L ∧ ¬ InNP A L) ∧
        (InP (leftHalf A) (L_left_only A) ∧ IsPBiImmune (rightHalf A) (L_left_only A))) ∧
     (¬ ∃ L : Word → Prop, InNP collapseOracle L ∧ IsPImmune collapseOracle L)) ∧
    -- (3) Exception-oracle sharpness, cylinder density, and executable `decide` witnesses:
    ((symOracle ≠ emptyOracle ∧
        ∀ L : Word → Prop, InP (leftHalf symOracle) L ↔ InP (rightHalf symOracle) L) ∧
     (∀ c : Cylinder,
        (∃ A_col : Oracle, c.mem A_col ∧ (∀ L : Word → Prop, InP A_col L ↔ InNP A_col L)) ∧
        (∃ A_sep : Oracle, c.mem A_sep ∧
          InNP A_sep (L_Kurtz A_sep) ∧ IsPImmune A_sep (L_Kurtz A_sep))) ∧
     (towerLen 0 = 4 ∧ towerLen 1 = 16 ∧
      (Finset.univ.filter (fun β : BlockMap 2 => ¬ hasZeroBlock β)).card = 81 ∧
      (Finset.univ.filter (fun p : (Fin 3 → Bool) × (Fin 3 → Bool) => p.1 = p.2)).card = 8)) ∧
    -- (4) Five live public `PNP` bridges:
    ((∀ ws : List Word, Language.IsRegular ({w : Word | w ∈ ws} : Language Bool)) ∧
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
  have h5 := kurtz83_bridge_grand_barrier_synthesis
  have hw := kurtz83_decide_witnesses
  refine ⟨⟨kurtz83_not_relativized_roh, kurtz83_not_unrelativized_roh,
            kurtz83_relativized_roh_refuted_by_P_ne_NP⟩,
          kurtz83_random_oracle_np_p_immune,
          ⟨⟨symOracle_sharpness.1, symOracle_sharpness.2.2.1⟩,
           fun c => by
             have hc := kurtz83_cylinder_density_sharpness c
             exact ⟨let ⟨A_col, hmem, hpeq, _, _⟩ := hc.1; ⟨A_col, hmem, hpeq⟩,
                    let ⟨A_sep, hmem, ⟨hnp, _, himm⟩, _, _⟩ := hc.2.2; ⟨A_sep, hmem, hnp, himm⟩⟩,
           ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.2⟩⟩,
          ⟨fun ws => PNP.FiniteAutomata.list_language_regular ws,
           PNP.ComputablePeanoProof.primrecRel_proof_peano,
           fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1,
           PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
           h5.1.2⟩⟩

end PNP.RandomOracleRefutationKurtz83Atlas
