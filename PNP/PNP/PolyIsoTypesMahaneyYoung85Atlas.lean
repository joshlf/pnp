/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MY85SharpnessAndWitnessTheorem
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Reductions Among Polynomial Isomorphism Types: Mahaney–Young (1985) Atlas

This capstone module unites the formalization of Stephen R. Mahaney and Paul Young,
*"Reductions among polynomial isomorphism types"*, *Theoretical Computer Science* **39**:207–224,
1985 (`doi:10.1016/0304-3975(85)90139-2`), with five public complexity-theory modules in `PNP`:

1. **Bridge 1 (`PNP.SelfReduciblePSPACE`):** connects the prenex `TQBF` language
   `PNP.SelfReduciblePSPACE.qbfWord` and its `P`-paddable cylinder `cyl qbfWord` (the unique
   maximum `P`-isomorphism type of the `qbfWord` `≤_m^p`-degree under `isoTypeLe`) with
   `passesQBFLocalTests_iff_correct`, `qbfWordFast_eq_qbfWord`, and `bstarQBF_collapsing`.
2. **Bridge 2 (`PNP.FiniteAutomata`):** proves directly (`finiteAutomata_decideWord_inP`) that every
   compiled finite-support DFA decider `PNP.FiniteAutomata.decideWord words` lies in `InP` and is
   sparse, placing compiled finite-word DFAs alongside `finCardLang k`, `tallyLang`, `towerSet i`,
   and `densePaddableP` across infinitely many distinct `P`-isomorphism types inside `P`.
3. **Bridge 3 (`PNP.ComputablePeanoProof`):** connects primitive-recursive Peano proof checking
   (`primrecRel_proof_peano`, `checkProofPeanoNat_primrec`, `checkProofBlueprint_eval_nat`) with
   `P`-paddable Peano proof sets (via `cyl`) and Berman–Hartmanis Cantor–Bernstein isomorphism
   collapse.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** connects the concrete inclusion chain
   `InP ⊆ InUP ⊆ InNP ⊆ InEXP` and the Mahaney–Young equivalence
   `P = UP ↔ ¬ HasWorstCaseOneWayFn` with the Chandra–Kozen–Stockmeyer alternating hierarchy
   simulations (`APTIME = PSPACE`, `ALOGSPACE = P`, `APSPACE = EXPTIME`, `PSPACE ⊆ NPSPACE ⊆ APSPACE`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** unites Mahaney–Young (1985)'s Cantor–Bernstein
   isomorphism theorem, `P = UP` one-way-function collapse, and infinite `P`-isomorphism types
   inside `P` with the active-variable SAT and Shannon non-uniform lower-bound conjuncts of
   `unconditional_constructive_separations_choice_free` and, under the explicitly isolated
   hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, with
   `four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.PolyIsoTypesMahaneyYoung85Atlas

open PNP.MY85PolyIsoAndHonestRedCore
open PNP.MY85IsoTypesAndOneWayCollapseCore
open PNP.MY85SharpnessAndWitnessTheorem

/-! ## Bridge 1: `TQBF` Cylinder Paddability and Maximum `P`-Isomorphism Type (`SelfReduciblePSPACE`) -/

/-- The `P`-paddable cylinder `cyl PNP.SelfReduciblePSPACE.qbfWord` lies in the `≤_m^p`-degree of
`PNP.SelfReduciblePSPACE.qbfWord` and is the unique maximum `P`-isomorphism type in that degree. -/
theorem qbfWord_cyl_max_iso_type :
    EquivM PNP.SelfReduciblePSPACE.qbfWord (cyl PNP.SelfReduciblePSPACE.qbfWord) ∧
    IsPaddable (cyl PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ B : Lang, EquivM B (cyl PNP.SelfReduciblePSPACE.qbfWord) →
      IsOneOneLenIncInvRed B (cyl PNP.SelfReduciblePSPACE.qbfWord) ∧
      isoTypeLe (isoTypeOf B) (isoTypeOf (cyl PNP.SelfReduciblePSPACE.qbfWord))) ∧
    (∀ B : Lang, EquivM B (cyl PNP.SelfReduciblePSPACE.qbfWord) →
      IsPaddable B → isoTypeOf B = isoTypeOf (cyl PNP.SelfReduciblePSPACE.qbfWord)) :=
  ⟨cyl_equivM PNP.SelfReduciblePSPACE.qbfWord,
   cyl_paddable PNP.SelfReduciblePSPACE.qbfWord,
   (my85_paddable_unique_maximum_iso_type (cyl_paddable PNP.SelfReduciblePSPACE.qbfWord)).1,
   (my85_paddable_unique_maximum_iso_type (cyl_paddable PNP.SelfReduciblePSPACE.qbfWord)).2⟩

/-- **Bridge 1 (`PNP.SelfReduciblePSPACE`):**
Unites the `TQBF` local Bellman self-reducibility characterization, bottom-up fast evaluator
equivalence, `bstarQBF` collapsing oracle, and the Mahaney–Young maximum `P`-isomorphism type of
the `qbfWord` `≤_m^p`-degree (`cyl qbfWord`). -/
theorem bridge_self_reducible_pspace_and_paddable_max_iso :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      (∀ xs : Word, PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF) ∧
    (EquivM PNP.SelfReduciblePSPACE.qbfWord (cyl PNP.SelfReduciblePSPACE.qbfWord) ∧
      IsPaddable (cyl PNP.SelfReduciblePSPACE.qbfWord) ∧
      (∀ B : Lang, EquivM B (cyl PNP.SelfReduciblePSPACE.qbfWord) →
        IsOneOneLenIncInvRed B (cyl PNP.SelfReduciblePSPACE.qbfWord) ∧
        isoTypeLe (isoTypeOf B) (isoTypeOf (cyl PNP.SelfReduciblePSPACE.qbfWord)))) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing⟩,
   ⟨qbfWord_cyl_max_iso_type.1, qbfWord_cyl_max_iso_type.2.1, qbfWord_cyl_max_iso_type.2.2.1⟩⟩

/-! ## Bridge 2: Compiled Finite Automata Across Distinct `P`-Isomorphism Types (`FiniteAutomata`) -/

/-- Every finite list of words `words : List Word` is decided by an `InP` membership test. -/
theorem finiteList_mem_inP (words : List Word) : InP (fun x : Word => decide (x ∈ words)) := by
  induction words with
  | nil => exact (InFP.const [false]).congr fun _ => by simp
  | cons hd tl ih =>
      have heq : InP (fun x : Word => x == hd) := InFP.eqWord InFP.id (InFP.const hd)
      exact (heq.or ih).congr fun x => by
        apply Bool.eq_iff_iff.mpr
        simp [List.mem_cons]

/-- Every compiled finite-support DFA decider `PNP.FiniteAutomata.decideWord words` lies in `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  refine (finiteList_mem_inP words).congr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]

/-- Every compiled finite-support DFA decider `PNP.FiniteAutomata.decideWord words` is sparse
(bounded by the constant `words.length`). -/
theorem finiteAutomata_decideWord_sparse (words : List Word) :
    IsSparse (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨words.length, 0, fun m => ?_⟩
  simp only [polyBound, Nat.pow_zero, Nat.mul_one]
  refine countP_le_of_surj_fin (fun i : Fin words.length => words[i.val]) (fun w _ hw => ?_)
  have hmem : w ∈ words := (PNP.FiniteAutomata.decideWord_iff words w).mp hw
  obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨idx, hlt⟩, rfl⟩

/-- Every compiled finite-support DFA `decideWord words` for `words = [w₀, ...]` is non-`P`-paddable
and non-`P`-isomorphic to the dense `P`-paddable set `densePaddableP`. -/
theorem finiteAutomata_decideWord_not_polyIso_densePaddableP (words : List Word) :
    ¬ IsPolyIso (PNP.FiniteAutomata.decideWord words) densePaddableP :=
  fun hIso => densePaddableP_not_sparse
    (IsPolyIso.preserves_sparse hIso.symm (finiteAutomata_decideWord_sparse words))

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Every compiled finite-word DFA `PNP.FiniteAutomata.decideWord words` is regular, lies in `InP`,
is sparse, and is strictly non-`P`-isomorphic to `densePaddableP`; together with `finCardLang k`,
`tallyLang`, `towerSet i`, and `densePaddableP`, regular and `P` languages span infinitely many
distinct `P`-isomorphism types inside the single `≤_m^p`-degree of `P`. -/
theorem bridge_finite_automata_and_p_iso_types :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      IsSparse (PNP.FiniteAutomata.decideWord words) ∧
      ¬ IsPolyIso (PNP.FiniteAutomata.decideWord words) densePaddableP) ∧
    (∀ i j : Nat, i ≠ j →
      InP (towerSet i) ∧ InP (towerSet j) ∧ EquivM (towerSet i) (towerSet j) ∧
      ¬ IsPolyIso (towerSet i) (towerSet j)) ∧
    (InP tallyLang ∧ InP densePaddableP ∧ ¬ IsPolyIso tallyLang densePaddableP) :=
  ⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
      finiteAutomata_decideWord_inP words,
      finiteAutomata_decideWord_sparse words,
      finiteAutomata_decideWord_not_polyIso_densePaddableP words⟩,
   fun i j hne => ⟨towerSet_inP i, towerSet_inP j,
      my85_exp_sparse_p_sets_infinitely_many_iso_types.2.1 i j,
      my85_exp_sparse_p_sets_infinitely_many_iso_types.2.2 i j hne⟩,
   ⟨tallyLang_inP, densePaddableP_inP, tallyLang_not_polyIso_densePaddableP⟩⟩

/-! ## Bridge 3: Computable Peano Proof Sets and `P`-Paddable Isomorphism Types (`ComputablePeanoProof`) -/

/-- Binary-word encoding of the primitive-recursive Peano proof checker
`PNP.ComputablePeanoProof.checkProofPeanoNat`: accepts `pairWord d φ` iff `d` encodes a valid
`Peano` proof of formula code `φ`. -/
def peanoProofLang : Lang := fun w =>
  PNP.ComputablePeanoProof.checkProofPeanoNat (bitsToNat (fstWord w)) (bitsToNat (sndWord w))

/-- The cylinder `cyl peanoProofLang` is `P`-paddable and `≤_m^p`-equivalent to `peanoProofLang`,
so every `P`-paddable language in the `≤_m^p`-degree of `peanoProofLang` is `P`-isomorphic to it
by Berman–Hartmanis Cantor–Bernstein. -/
theorem peanoProofLang_cyl_paddable_iso :
    IsPaddable (cyl peanoProofLang) ∧
    EquivM peanoProofLang (cyl peanoProofLang) ∧
    (∀ B : Lang, IsPaddable B → EquivM B (cyl peanoProofLang) →
      IsPolyIso B (cyl peanoProofLang)) :=
  ⟨cyl_paddable peanoProofLang,
   cyl_equivM peanoProofLang,
   fun _ hB hEq => (my85_paddable_equivalences hB).2 _ (cyl_paddable peanoProofLang) hEq⟩

open scoped FFL.FirstOrder.Arithmetic in
/-- **Bridge 3 (`PNP.ComputablePeanoProof`):**
Unites primitive-recursive Peano proof verification (`primrecRel_proof_peano`,
`checkProofPeanoNat_primrec`, `checkProofBlueprint_eval_nat`) with the `P`-paddable cylinder
`cyl peanoProofLang` and Berman–Hartmanis Cantor–Bernstein isomorphism collapse. -/
theorem bridge_computable_peano_proof_and_paddable_iso :
    (PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ d φ : Nat,
        PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
            FFL.FirstOrder.Arithmetic.Peano d φ)) ∧
    (IsPaddable (cyl peanoProofLang) ∧
      EquivM peanoProofLang (cyl peanoProofLang) ∧
      (∀ B : Lang, IsPaddable B → EquivM B (cyl peanoProofLang) →
        IsPolyIso B (cyl peanoProofLang))) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩,
   peanoProofLang_cyl_paddable_iso⟩

/-! ## Bridge 4: Alternating Hierarchy (`CKS`) and `P ⊆ UP ⊆ NP ⊆ EXP` with `P = UP` Collapse -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects the concrete inclusion chain `InP ⊆ InUP ⊆ InNP ⊆ InEXP`, the Mahaney–Young equivalence
`PEqualsUP ↔ ¬ HasWorstCaseOneWayFn`, and the `≤_{1-li}^p` collapse under `P = UP` with the
Chandra–Kozen–Stockmeyer alternating hierarchy (`PSPACE ⊆ NPSPACE ⊆ APSPACE`, complementation
closures for `APTIME`/`ALOGSPACE`/`APSPACE`, and the `APTIME = PSPACE` path-replay simulation). -/
theorem bridge_cks_alternating_hierarchy_and_p_eq_up :
    ((∀ L : Lang, InP L → InUP L) ∧
      (∀ L : Lang, InUP L → InNP L) ∧
      (∀ L : Lang, InNP L → InEXP L) ∧
      (PEqualsUP ↔ ¬ HasWorstCaseOneWayFn) ∧
      (PEqualsUP → ∀ A B : Lang, IsLengthIncPolyRed A B → IsLengthIncPolyRed B A → IsPolyIso A B)) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE (fun x => !L x)) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.APSPACE (fun x => !L x)) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : Nat),
        ∀ x : Word,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
              (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) :=
  ⟨⟨fun _ => InP_subset_InUP,
    fun _ => InUP_subset_InNP,
    fun _ => InNP_subset_InEXP,
    my85_p_eq_up_iff_no_worst_case_owf,
    my85_iso_types_within_m_degree.2⟩,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.alogspace_compl,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.apspace_compl,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1⟩

/-! ## Bridge 5: Grand Barrier Synthesis (Isolated `Peano` Consistency) -/

/-- **Consistency-Free Core of Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Pairs the constructive choice-free SAT active-variable equivalence and Shannon non-uniform circuit
lower bound from `unconditional_constructive_separations_choice_free` with Mahaney–Young (1985)'s
Cantor–Bernstein theorem, `P = UP ↔` no-worst-case-OWF equivalence, and infinite `P`-isomorphism
types inside `P`. -/
theorem bridge_grand_barrier_constructive_core :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ A B : Lang, IsOneOneLenIncInvRed A B → IsOneOneLenIncInvRed B A → IsPolyIso A B) ∧
    (PEqualsUP ↔ ¬ HasWorstCaseOneWayFn) ∧
    (∀ i j : Nat, i ≠ j → isoTypeOf (towerSet i) ≠ isoTypeOf (towerSet j)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨hcf.1, hcf.2.1⟩,
    fun _ _ hAB hBA => my85_cantor_bernstein_poly_iso hAB hBA,
    my85_p_eq_up_iff_no_worst_case_owf,
    my85_infinite_iso_types_in_p_degree.2⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`, isolated `[FFL.Entailment.Consistent Peano]`):**
Unites Mahaney–Young (1985)'s Cantor–Bernstein isomorphism theorem, `P = UP` one-way-function
collapse, and infinite `P`-isomorphism types inside `P` with the constructive core of
`unconditional_constructive_separations_choice_free` and the barrier synthesis from
`four_barrier_and_escape_route_synthesis`. -/
theorem bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) ∧
    ((∀ A B : Lang, IsOneOneLenIncInvRed A B → IsOneOneLenIncInvRed B A → IsPolyIso A B) ∧
      (PEqualsUP ↔ ¬ HasWorstCaseOneWayFn) ∧
      (PEqualsUP → ∀ A B : Lang, IsLengthIncPolyRed A B → IsLengthIncPolyRed B A → IsPolyIso A B) ∧
      (∀ i j : Nat, i ≠ j → isoTypeOf (towerSet i) ≠ isoTypeOf (towerSet j))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hcf.1, hcf.2.1⟩,
    ⟨h4.1.1, h4.2.1.1, h4.2.2.2.1⟩,
    ⟨fun _ _ hAB hBA => my85_cantor_bernstein_poly_iso hAB hBA,
     my85_p_eq_up_iff_no_worst_case_owf,
     my85_iso_types_within_m_degree.2,
     my85_infinite_iso_types_in_p_degree.2⟩⟩

/-! ## Unified Mahaney–Young (1985) Atlas Theorems -/

/-- **Consistency-Free Core Mahaney–Young (1985) Atlas:**
Packages the complete Mahaney–Young (1985) formalization without any Peano consistency assumption:
1. Berman–Hartmanis Cantor–Bernstein isomorphism and invertible-padding collapse;
2. `P = UP ↔ ¬ HasWorstCaseOneWayFn` and unconditional `≤_{1-li}^p` collapse under `P = UP`;
3. Infinitely many distinct `P`-isomorphism types inside the single `≤_m^p`-degree of `P`
   (finite, co-finite, sparse vs. dense, and infinite/co-infinite `towerSet i` chain);
4. Partial order `isoTypeLe` on `IsoType` with unique `P`-paddable maximum in every `≤_m^p`-degree;
5. Sharpness contrasts (non-length-increasing cycle break, `EquivM ⊬ IsPolyIso`, and
   `P`-paddable implies non-sparse) plus all four `decide`-checked finite witnesses. -/
theorem poly_iso_types_mahaney_young_1985_core_atlas :
    (Equivalence IsPolyIso ∧
      (∀ A B : Lang, IsOneOneLenIncInvRed A B → IsOneOneLenIncInvRed B A → IsPolyIso A B) ∧
      (∀ A : Lang, IsPaddable A ↔ IsPolyIso A (cyl A))) ∧
    ((PEqualsUP ↔ ¬ HasWorstCaseOneWayFn) ∧
      (PEqualsUP → ∀ A B : Lang, IsLengthIncPolyRed A B → IsLengthIncPolyRed B A → IsPolyIso A B)) ∧
    ((∀ i j : Nat, i ≠ j →
        InP (towerSet i) ∧ InP (towerSet j) ∧ EquivM (towerSet i) (towerSet j) ∧
        ¬ IsPolyIso (towerSet i) (towerSet j)) ∧
      (∀ A : Lang, ∃ τmax : IsoType,
        isoTypeSameMDegree (isoTypeOf A) τmax ∧ isoTypePaddable τmax ∧
        (∀ τ : IsoType, isoTypeSameMDegree (isoTypeOf A) τ → isoTypeLe τ τmax) ∧
        (∀ τ : IsoType, isoTypeSameMDegree (isoTypeOf A) τ → isoTypePaddable τ → τ = τmax))) ∧
    ((EquivM singletonNil pairNilTrue ∧ ¬ IsPolyIso singletonNil pairNilTrue) ∧
      (∀ A : Lang, IsPaddable A → (∃ x₀ : Word, A x₀ = true) → ¬ IsSparse A)) ∧
    ((wordsOfLenLE 4).length = 31 ∧
      (wordsOfLenLE 3).countP singletonNil = 1 ∧
      (wordsOfLenLE 3).countP pairNilTrue = 2 ∧
      (List.finRange 8).countP sparseFin8 < (List.finRange 8).countP denseFin8) :=
  ⟨⟨isPolyIso_equivalence,
    fun _ _ hAB hBA => my85_cantor_bernstein_poly_iso hAB hBA,
    isPaddable_iff_polyIso_cyl⟩,
   my85_iso_types_within_m_degree,
   ⟨fun i j hne => ⟨towerSet_inP i, towerSet_inP j,
      my85_exp_sparse_p_sets_infinitely_many_iso_types.2.1 i j,
      my85_exp_sparse_p_sets_infinitely_many_iso_types.2.2 i j hne⟩,
    my85_m_degree_iso_partial_order.2.2⟩,
   ⟨⟨my85_equivM_does_not_imply_polyIso.2.2.1, my85_equivM_does_not_imply_polyIso.2.2.2⟩,
    fun _ hPad hne => my85_paddable_not_sparse hPad hne⟩,
   ⟨witness_cb_bijection_len_le_4.1,
    witness_cardinality_obstruction_singleton_vs_pair.1,
    witness_cardinality_obstruction_singleton_vs_pair.2.1,
    witness_sparse_vs_dense_fin8_no_bijection.2.2.1⟩⟩

/-- **Unified Mahaney–Young (1985) Atlas (`poly_iso_types_mahaney_young_1985_atlas`):**
Unites the consistency-free Mahaney–Young (1985) core atlas with all five live public `PNP`
bridges (`SelfReduciblePSPACE`, `FiniteAutomata`, `ComputablePeanoProof`,
`CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis` under isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`). -/
theorem poly_iso_types_mahaney_young_1985_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (Equivalence IsPolyIso ∧
      (∀ A B : Lang, IsOneOneLenIncInvRed A B → IsOneOneLenIncInvRed B A → IsPolyIso A B) ∧
      (∀ A : Lang, IsPaddable A ↔ IsPolyIso A (cyl A))) ∧
    ((PEqualsUP ↔ ¬ HasWorstCaseOneWayFn) ∧
      (PEqualsUP → ∀ A B : Lang, IsLengthIncPolyRed A B → IsLengthIncPolyRed B A → IsPolyIso A B)) ∧
    (∀ i j : Nat, i ≠ j → isoTypeOf (towerSet i) ≠ isoTypeOf (towerSet j)) ∧
    (EquivM PNP.SelfReduciblePSPACE.qbfWord (cyl PNP.SelfReduciblePSPACE.qbfWord) ∧
      IsPaddable (cyl PNP.SelfReduciblePSPACE.qbfWord)) ∧
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      ¬ IsPolyIso (PNP.FiniteAutomata.decideWord words) densePaddableP) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have hcore := poly_iso_types_mahaney_young_1985_core_atlas
  have hb1 := bridge_self_reducible_pspace_and_paddable_max_iso
  have hb2 := bridge_finite_automata_and_p_iso_types
  have hb3 := bridge_computable_peano_proof_and_paddable_iso
  have hb4 := bridge_cks_alternating_hierarchy_and_p_eq_up
  have hb5 := bridge_grand_barrier_synthesis
  exact ⟨hcore.1, hcore.2.1, my85_infinite_iso_types_in_p_degree.2,
    ⟨hb1.2.1, hb1.2.2.1⟩,
    fun words => ⟨(hb2.1 words).1, (hb2.1 words).2.1, (hb2.1 words).2.2.2⟩,
    hb3.1.1, hb4.2.1, hb5.1, hb5.2.1.1.2.2.2.2.2.2⟩

end PNP.PolyIsoTypesMahaneyYoung85Atlas
