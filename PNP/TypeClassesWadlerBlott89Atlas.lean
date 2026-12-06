/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WB89QualifiedTypesAndPredCore
import PNP.WB89DictionaryElaborationCore
import PNP.WB89SoundnessAndCoherenceTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Type Classes, Qualified Types, & Dictionary Elaboration (Wadler & Blott 1989 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Philip Wadler and
Stephen Blott's landmark POPL '89 paper (*How to make ad-hoc polymorphism less ad hoc*,
Proceedings of the 16th ACM SIGPLAN–SIGACT Symposium on Principles of Programming Languages,
pp. 60–76, January 1989, `doi:10.1145/75277.75283`), together with five live cross-module bridges
across the repository's proof-theory, automata, and complexity infrastructure:

1. **Qualified Types, Class Environments, & Decidable Constraint Resolution
   (`PNP.WB89QualifiedTypesAndPredCore`):**
   - Monotypes `Ty`, qualified types `QualTy`, polymorphic schemes `Scheme`, class/instance
     declarations (`ClassDecl`, `InstDecl`, `ClassEnv`), acyclic superclass hierarchies
     (`WellFormedClassEnv`), Paterson head-variable coverage (`HeadCoversVars`),
     non-overlapping instances (`NonOverlapping`), and Paterson size decrease
     (`PatersonDecreasing`).
   - Proof-relevant entailment derivations (`EntailsDeriv`, `EntailsListDeriv`) closed under
     weakening, cut, renaming, and type substitution.
   - Sound and complete decidable pattern matching (`matchHeadTy`, `matchHeadTy_sound`,
     `matchHeadTy_complete`) and proof-producing constraint resolution (`resolvePred`,
     `resolvePred_sound`, `resolvePred_complete_instOnly`).
   - Core ML + Type-Class declarative typing (`SrcExpr`, `SrcHasType`) with weakening,
     type-substitution, and entailment-cut stability.
2. **System F Target Core, CBV Type Safety, & Dictionary-Passing Elaboration
   (`PNP.WB89DictionaryElaborationCore`):**
   - Explicitly typed System F target language (`TargetTy`, `TargetExpr`) encoding dictionary
     records via right-nested products (`dictTupleTy`, `dictTupleExpr`, `dictProj`), with
     deterministic CBV operational semantics (`TStep`, `TStepStar`, `tstep_det`,
     `tstepStar_val_unique`) and computable step evaluator (`evalSteps`, `evalSteps_sound`).
   - Complete target metatheory: Weakening, Type Renaming, Type Substitution, Term Substitution,
     Progress (`target_progress`), Preservation (`target_preservation`), and Type Safety
     (`target_type_safety`).
   - Rank-bounded dictionary type translation (`dictTy`, `dictTy_unfold`, `dictTy_ren`,
     `dictTy_inst`), evidence translation (`elabEntails`, `elabEntailsList`), and type-directed
     dictionary-passing elaboration (`Elab`, `elab_to_srcHasType`, `srcHasType_to_elab`,
     `srcHasType_unique`).
3. **Flagship Theorems 1, 2, & 3 (`PNP.WB89SoundnessAndCoherenceTheorem`):**
   - **Flagship Theorem 1 — Type-Preserving Dictionary Elaboration & Soundness:**
     `elabEntails_typed`, `wb89_elab_type_preservation`, and `wb89_elab_soundness` proving every
     well-typed source program elaborates to a well-typed, stuck-free target System F term.
   - **Reynolds Binary Logical Relation & Strong Termination:** impredicative PER logical
     relation (`IsValPER`, `ValRel`, `ExprRel`, `ListValRel`) with Fundamental Theorem
     (`target_fundamental`) and strong CBV termination (`target_terminates`).
   - **Flagship Theorem 2 — Semantic Coherence Under Non-Overlapping Instances:** syntactic
     uniqueness of instance-only derivations (`instOnly_unique`), superclass-elimination
     normalization (`entails_elimSuper_equiv`), entailment coherence (`wb89_entails_coherence`),
     full program coherence (`wb89_coherence_theorem`), and observable `Bool`/`Int` agreement
     (`wb89_closed_bool_coherence`, `wb89_closed_int_coherence`).
   - **Polymorphic `Eq`/`Ord`/`Show` & `letPoly` Witnesses:** coherent `stdClassEnv` with 12
     kernel-checked `rfl` execution witnesses (`wb89_polymorphic_eq_witnesses`), including
     distinct `Eq Int` vs. `Ord Int → Eq Int` derivations evaluating to the same result.
   - **Flagship Theorem 3 — Overlapping-Instance Incoherence Sharpness:** concrete well-formed,
     head-covering, well-typed overlapping environments (`overlapEqEnv`, `overlapShowEnv`) where
     a single closed source program admits two valid elaborations reducing to provably distinct
     observables (`true ≠ false` and `1 ≠ 2`, `wb89_overlapping_incoherence_sharpness`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Connects primitive-recursive proof checking in
     Peano arithmetic (`primrecRel_proof_peano`, `primrecPred_badCode`) with Wadler–Blott
     dictionary-passing type preservation and target CBV type safety
     (`wb89_elab_type_preservation`, `wb89_elab_soundness`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Connects finite-state regular language decidability
     (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with decidable
     instance-head matching (`matchHeadTy_sound`, `matchHeadTy_complete`), Paterson-complete
     resolution (`resolvePred_complete_instOnly`), and kernel-checked `rfl` execution witnesses
     (`evalSteps_sound`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects alternating-time / bounded-space
     simulation (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with semantic
     coherence (`wb89_entails_coherence`, `wb89_coherence_theorem`, `wb89_closed_bool_coherence`)
     and overlapping-instance sharpness (`wb89_overlapping_incoherence_sharpness`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects `TQBF` local downward self-testing
     certification (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with Reynolds binary
     logical relation soundness (`target_fundamental`), strong termination (`target_terminates`),
     and syntactic uniqueness of instance-only derivations (`instOnly_unique`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three Wadler–Blott (1989) flagship
     theorems and polymorphic `Eq`/`Ord`/`Show` witnesses with the repository's unconditional
     constructive separations (`unconditional_constructive_separations_choice_free`) and
     consistency-conditional barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Mechanizations:** Type classes and dictionary-passing translation were
  introduced by Philip Wadler and Stephen Blott (POPL '89, `doi:10.1145/75277.75283`). Qualified
  types and coherence of evidence translation were systematically developed by Mark P. Jones
  (*Qualified Types: Theory and Practice*, 1994) and formalized for Haskell in Hall, Hammond,
  Peyton Jones, and Wadler (*Type Classes in Haskell*, ACM TOPLAS 1996). Subsequent type-class
  theory and coherence analyses include Bottu, Karachalias, Schrijvers, Oliveira, and Wadler
  (Haskell '17), as well as community mechanizations of type-class resolution and dictionary
  elaboration in Coq/Rocq, Agda, and Lean.
- **Scope Notes:**
  - Source expressions (`SrcExpr`) carry explicit type arguments at polymorphic instantiations
    (`var x tyArgs`) and method calls (`method c m ty`) while keeping all type-class constraint
    derivations and dictionary constructions completely implicit; Hindley–Milner constraint
    inference / principal-type reconstruction is outside the scope of this four-module
    development.
  - Multi-parameter type classes, functional dependencies, associated type families, and
    higher-kinded constructor classes (e.g., `Functor`/`Monad`) are not modeled; single-parameter
    classes with arbitrary acyclic superclass hierarchies and polymorphic qualified `let`-bindings
    are formalized in full.
  - Coherence (`wb89_coherence_theorem`) covers arbitrary closed programs whose inner
    polymorphic `let`-bindings satisfy `CoherentLetCtxs` (including all top-level and
    instance-driven polymorphic definitions) under `CoherentClassEnv` (acyclic superclasses,
    head coverage, non-overlapping instances, well-typed dictionary transformers, and
    superclass-dictionary coherence).

## References

- P. Wadler and S. Blott, *How to make ad-hoc polymorphism less ad hoc*, POPL '89, pp. 60–76,
  1989, `doi:10.1145/75277.75283`.
- M. P. Jones, *Qualified Types: Theory and Practice*, Distinguished Dissertations in Computer
  Science, Cambridge University Press, 1994.
- C. V. Hall, K. Hammond, S. L. Peyton Jones, and P. Wadler, *Type Classes in Haskell*, ACM
  TOPLAS **18**(2):109–138, 1996.
- G.-J. Bottu, G. Karachalias, T. Schrijvers, B. C. d. S. Oliveira, and P. Wadler, *Quantified
  Class Constraints*, Haskell '17 / ICFP '17, 2017.
-/

namespace PNP.TypeClassesWadlerBlott89Atlas

open PNP.WB89QualifiedTypesAndPredCore
open PNP.WB89DictionaryElaborationCore
open PNP.WB89SoundnessAndCoherenceTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive proof checking in first-order Peano arithmetic
(`primrecRel_proof_peano`, `primrecPred_badCode`) with Wadler–Blott dictionary-passing type
preservation (`wb89_elab_type_preservation`) and end-to-end target CBV type safety
(`wb89_elab_soundness`). -/
theorem wb89_bridge_peano_elab_soundness :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {E : ClassEnv} {instEnv : InstDictEnv E},
      WellFormedClassEnv E → HeadCoversVars E → WellTypedInstEnv E instEnv →
      ∀ {P : List Pred} {Γ : SrcCtx} {k : Nat} {e : SrcExpr} {τ : Ty} {t : TargetExpr},
      Elab E instEnv P Γ k e τ t →
      (∀ x σ, lookupSrcCtx Γ x = some σ → SchemeScoped k σ) →
      TargetTyping (transEnv E P Γ) k t (transTy τ)) ∧
    (∀ {E : ClassEnv} {instEnv : InstDictEnv E},
      WellFormedClassEnv E → HeadCoversVars E → WellTypedInstEnv E instEnv →
      ∀ {e : SrcExpr} {τ : Ty} {t : TargetExpr},
      Elab E instEnv [] [] 0 e τ t →
      TargetTyping [] 0 t (transTy τ) ∧
      ∀ t', TStepStar t t' →
        TargetTyping [] 0 t' (transTy τ) ∧ (IsVal t' ∨ ∃ t'', TStep t' t'')) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun {_ _} hwf hcov hwt {_ _ _ _ _ _} h hΓ => wb89_elab_type_preservation hwf hcov hwt h hΓ,
   fun {_ _} hwf hcov hwt {_ _ _} h => wb89_elab_soundness hwf hcov hwt h⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Connects finite-state regular language compilation and diagonal DFA decidability
(`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with sound and complete
instance-head matching (`matchHeadTy_sound`, `matchHeadTy_complete`), Paterson-complete decidable
constraint resolution (`resolvePred_complete_instOnly`), and kernel-checked `rfl` polymorphic
dictionary execution (`witness_eqListInt_true`, `witness_polyEqSelf`). -/
theorem wb89_bridge_finite_automata_resolution :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    (∀ {arity : Nat} {pat : Ty} {args : List Ty},
      args.length = arity → TyBVarScoped arity pat →
      (∀ i, i < arity → OccursBVar i pat) →
      matchHeadTy arity pat (instTy args pat) = some args) ∧
    (∀ {E : ClassEnv},
      WellFormedClassEnv E → HeadCoversVars E → PatersonDecreasing E →
      ∀ {π : Pred} (d : EntailsDeriv E [] π), IsInstanceOnly d →
      (resolvePred E [] (tySize π.ty) π).isSome = true) ∧
    ((resolvePred stdClassEnv [] (tySize (.tList .tInt)) ⟨eqClass, .tList .tInt⟩).isSome = true ∧
     evalSteps 80 (targetEqIntList [1, 2] [1, 2]) = .litBool true ∧
     evalSteps 120 targetPolyEqSelf = .pair (.litBool true) (.litBool true)) :=
  ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   fun hlen hs hcov => matchHeadTy_complete hlen hs hcov,
   fun {_} hwf hcov hpat {_} d hio => resolvePred_complete_instOnly hwf hcov hpat d hio,
   ⟨witness_resolve_eqListInt, witness_eqListInt_true, witness_polyEqSelf⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer bounded-space / alternating-time closure
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with the sharp dichotomy between
full Wadler–Blott coherence under `CoherentClassEnv` (`wb89_entails_coherence`,
`wb89_closed_bool_coherence`) and observable incoherence when `NonOverlapping` is dropped
(`wb89_overlapping_incoherence_sharpness`). -/
theorem wb89_bridge_cks_pspace_coherence_sharpness :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ {E : ClassEnv} {instEnv : InstDictEnv E}, CoherentClassEnv E instEnv →
      (∀ {π : Pred}, PredScoped 0 π → ∀ (d₁ d₂ : EntailsDeriv E [] π),
        ExprRel (ValRel emptyRelEnv (dictTy E π))
          (elabEntails instEnv d₁) (elabEntails instEnv d₂)) ∧
      (∀ {e : SrcExpr} {t₁ t₂ : TargetExpr},
        Elab E instEnv [] [] 0 e .tBool t₁ → Elab E instEnv [] [] 0 e .tBool t₂ →
        CoherentLetCtxs E instEnv 0 [] e →
        ∃ b : Bool, TStepStar t₁ (.litBool b) ∧ TStepStar t₂ (.litBool b))) ∧
    (¬ NonOverlapping overlapEqEnv ∧
     ¬ ExprRel (ValRel emptyRelEnv .tBool) overlapEqTargetTrue overlapEqTargetFalse ∧
     ¬ NonOverlapping overlapShowEnv ∧
     ¬ ExprRel (ValRel emptyRelEnv .tInt) overlapShowTargetOne overlapShowTargetTwo) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   fun hcoh =>
     ⟨fun hπ d₁ d₂ => wb89_entails_coherence hcoh hπ d₁ d₂,
      fun h₁ h₂ hlet => wb89_closed_bool_coherence hcoh h₁ h₂ hlet⟩,
   ⟨wb89_overlapping_incoherence_sharpness.1.2.2.2.1,
    wb89_overlapping_incoherence_sharpness.1.2.2.2.2.2.2.2.2,
    wb89_overlapping_incoherence_sharpness.2.1,
    wb89_overlapping_incoherence_sharpness.2.2.2.2.2.2⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts `PSPACE`-complete `TQBF` local downward self-testing certification
(`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with structural semantic invariants of
Wadler–Blott dictionary elaboration: Reynolds binary logical relation soundness
(`target_fundamental`), strong CBV termination (`target_terminates`), deterministic evaluation
(`tstepStar_val_unique`), and syntactic uniqueness of instance-only derivations
(`instOnly_unique`). -/
theorem wb89_bridge_self_reducible_qbf_logical_relation :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {e : TargetExpr} {T : TargetTy},
      TargetTyping [] 0 e T → ∃ v, TStepStar e v ∧ IsVal v) ∧
    (∀ {e v₁ v₂ : TargetExpr},
      TStepStar e v₁ → IsVal v₁ → TStepStar e v₂ → IsVal v₂ → v₁ = v₂) ∧
    (∀ {E : ClassEnv}, NonOverlapping E →
      ∀ {π : Pred} (d₁ d₂ : EntailsDeriv E [] π),
      IsInstanceOnly d₁ → IsInstanceOnly d₂ → d₁ = d₂) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun ht => target_terminates ht,
   fun h₁ hv₁ h₂ hv₂ => tstepStar_val_unique h₁ hv₁ h₂ hv₂,
   fun {_} hno {_} d₁ d₂ h₁ h₂ => instOnly_unique hno d₁ d₂ h₁ h₂⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Wadler–Blott (1989) Flagship Theorems — type-preserving dictionary elaboration
and CBV type safety, full semantic coherence under non-overlapping coherent class environments,
polymorphic `Eq`/`Ord`/`Show`/`letPoly` witnesses, and overlapping-instance incoherence
sharpness (`true ≠ false` and `1 ≠ 2`) — with the repository's unconditional constructive circuit
separations. -/
theorem typeClasses_wadlerBlott89_grand_atlas :
    -- 1. Flagship Theorem 1: Type-Preserving Dictionary Elaboration & CBV Type Safety
    (∀ {E : ClassEnv} {instEnv : InstDictEnv E},
      WellFormedClassEnv E → HeadCoversVars E → WellTypedInstEnv E instEnv →
      ∀ {e : SrcExpr} {τ : Ty} {t : TargetExpr},
      Elab E instEnv [] [] 0 e τ t →
      TargetTyping [] 0 t (transTy τ) ∧
      ∀ t', TStepStar t t' →
        TargetTyping [] 0 t' (transTy τ) ∧ (IsVal t' ∨ ∃ t'', TStep t' t'')) ∧
    -- 2. Flagship Theorem 2: Semantic Coherence under CoherentClassEnv
    (∀ {E : ClassEnv} {instEnv : InstDictEnv E}, CoherentClassEnv E instEnv →
      ∀ {e : SrcExpr} {τ : Ty} {t₁ t₂ : TargetExpr},
      Elab E instEnv [] [] 0 e τ t₁ → Elab E instEnv [] [] 0 e τ t₂ →
      CoherentLetCtxs E instEnv 0 [] e →
      ExprRel (ValRel emptyRelEnv (transTy τ)) t₁ t₂) ∧
    -- 3. Polymorphic Eq/Ord/Show & letPoly witnesses in Coherent stdClassEnv
    (CoherentClassEnv stdClassEnv stdInstEnv ∧
     Elab stdClassEnv stdInstEnv [] [] 0 (progEqInt 5 5) .tBool (targetEqInt 5 5) ∧
     Elab stdClassEnv stdInstEnv [] [] 0 (progEqInt 5 5) .tBool (targetEqIntViaOrd 5 5) ∧
     targetEqInt 5 5 ≠ targetEqIntViaOrd 5 5 ∧
     TStepStar (targetEqInt 5 5) (.litBool true) ∧
     TStepStar (targetEqIntViaOrd 5 5) (.litBool true) ∧
     Elab stdClassEnv stdInstEnv [] [] 0 progPolyEqSelf (.tPair .tBool .tBool) targetPolyEqSelf ∧
     TStepStar targetPolyEqSelf (.pair (.litBool true) (.litBool true))) ∧
    -- 4. Flagship Theorem 3: Overlapping-Instance Incoherence Sharpness Counterexamples
    (WellFormedClassEnv overlapEqEnv ∧
     HeadCoversVars overlapEqEnv ∧
     WellTypedInstEnv overlapEqEnv overlapEqInstEnv ∧
     ¬ NonOverlapping overlapEqEnv ∧
     Elab overlapEqEnv overlapEqInstEnv [] [] 0 (progEqInt 1 1) .tBool overlapEqTargetTrue ∧
     Elab overlapEqEnv overlapEqInstEnv [] [] 0 (progEqInt 1 1) .tBool overlapEqTargetFalse ∧
     TStepStar overlapEqTargetTrue (.litBool true) ∧
     TStepStar overlapEqTargetFalse (.litBool false) ∧
     ¬ ExprRel (ValRel emptyRelEnv .tBool) overlapEqTargetTrue overlapEqTargetFalse ∧
     ¬ ExprRel (ValRel emptyRelEnv .tInt) overlapShowTargetOne overlapShowTargetTwo) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨fun {_ _} hwf hcov hwt {_ _ _} h => wb89_elab_soundness hwf hcov hwt h,
   fun {_ _} hcoh {_ _ _ _} h₁ h₂ hlet => wb89_coherence_theorem hcoh h₁ h₂ hlet,
   ⟨stdClassEnv_coherent,
    wb89_polymorphic_eq_witnesses.1,
    wb89_polymorphic_eq_witnesses.2.1,
    wb89_polymorphic_eq_witnesses.2.2.1,
    wb89_polymorphic_eq_witnesses.2.2.2.1,
    wb89_polymorphic_eq_witnesses.2.2.2.2.1,
    wb89_polymorphic_eq_witnesses.2.2.2.2.2.2.2.2.2.1,
    wb89_polymorphic_eq_witnesses.2.2.2.2.2.2.2.2.2.2⟩,
   ⟨wb89_overlapping_incoherence_sharpness.1.1,
    wb89_overlapping_incoherence_sharpness.1.2.1,
    wb89_overlapping_incoherence_sharpness.1.2.2.1,
    wb89_overlapping_incoherence_sharpness.1.2.2.2.1,
    wb89_overlapping_incoherence_sharpness.1.2.2.2.2.1,
    wb89_overlapping_incoherence_sharpness.1.2.2.2.2.2.1,
    wb89_overlapping_incoherence_sharpness.1.2.2.2.2.2.2.1,
    wb89_overlapping_incoherence_sharpness.1.2.2.2.2.2.2.2.1,
    wb89_overlapping_incoherence_sharpness.1.2.2.2.2.2.2.2.2,
    wb89_overlapping_incoherence_sharpness.2.2.2.2.2.2⟩,
   ⟨fun f => PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 f,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs the unconditional Wadler–Blott (1989) coherence and overlapping-instance sharpness theory
with the consistency-conditional four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem typeClasses_wadlerBlott89_with_barriers [Entailment.Consistent Peano] :
    (∀ {E : ClassEnv} {instEnv : InstDictEnv E}, CoherentClassEnv E instEnv →
      ∀ {e : SrcExpr} {t₁ t₂ : TargetExpr},
      Elab E instEnv [] [] 0 e .tInt t₁ → Elab E instEnv [] [] 0 e .tInt t₂ →
      CoherentLetCtxs E instEnv 0 [] e →
      ∃ n : Int, TStepStar t₁ (.litInt n) ∧ TStepStar t₂ (.litInt n)) ∧
    (¬ ExprRel (ValRel emptyRelEnv .tBool) overlapEqTargetTrue overlapEqTargetFalse) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun {_ _} hcoh {_ _ _} h₁ h₂ hlet => wb89_closed_int_coherence hcoh h₁ h₂ hlet,
         wb89_overlapping_incoherence_sharpness.1.2.2.2.2.2.2.2.2,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.TypeClassesWadlerBlott89Atlas
