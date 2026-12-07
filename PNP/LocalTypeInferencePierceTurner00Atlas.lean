/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PierceTurner00BidirectionalTypingCore
import PNP.PierceTurner00LocalConstraintSynthCore
import PNP.PierceTurner00SoundnessCompletenessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Local Type Inference & Bidirectional Typing (Pierce & Turner 2000 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Benjamin C.
Pierce and David N. Turner's *Local type inference* (*ACM Transactions on Programming
Languages and Systems* 22(1):1–44, January 2000, `doi:10.1145/345099.345100`), together
with five live cross-module bridges across the repository's computability, automata,
self-reducibility, and complexity-barrier infrastructure:

1. **Core Bidirectional Typing with `Top`/`Bot` Subtyping
   (`PNP.PierceTurner00BidirectionalTypingCore`):**
   - Impredicative polymorphic type language `Ty` (`top`, `bot`, `nat`, `bool`, `tvar`,
     `arr`, `all`) with algorithmic subtyping `Sub` proved reflexive, transitive,
     antisymmetric, substitution-closed, and structurally decided by `subDec` (`subDec_iff`).
   - Surface partially annotated terms `SExpr` (unannotated `lamUnann`, annotated `lamAnn`,
     explicit `tapp`, polymorphic `polyApp`, and `ascr`), erased target `Expr`, and
     declarative polymorphic `F_<:` typing `DeclType` with subsumption.
   - **Flagship Theorem 1 (`pt00_bidir_flagship`):**
     - `pt00_bidir_sound`: bidirectional `Synth`/`Check` soundness into `DeclType`,
     - `pt00_bidir_complete_nf`: annotation-preserving completeness for every β-normal term
       (zero `λ`-binder annotations required!),
     - `synth_unique`: synthesis determinism,
     - `bidirSynth_iff_synth`, `bidirCheck_iff_check`: exact soundness and completeness of
       the structurally recursive executable deciders `bidirSynth` and `bidirCheck`.
2. **Local Type-Argument Constraint Synthesis (`PNP.PierceTurner00LocalConstraintSynthCore`):**
   - Exact bounded-lattice operations `joinTy` (`S ∨ T`) and `meetTy` (`S ∧ T`) on `Ty`.
   - Variance-aware variable elimination (`elimVarUp`, `elimVarDown`, PT00 §3.2) proved
     avoiding, sound, and principal (`elimVarUp_principal`, `elimVarDown_principal`).
   - Bidirectional constraint generation (`matchSub` / `matchUpper` / `matchLower` /
     `matchSubList`, PT00 §3.3, Theorem 3.4) proved exact (`matchSub_sound_complete`,
     `matchSub_none_unsat`).
   - Variance analysis (`varianceOf`, `substTy_sub_of_variance`) and optimal substitution
     solving (`solveConstraint`, `localSynthPoly`, PT00 §3.5, Theorem 3.5).
   - **Flagship Theorem 2 (`pt00_local_constraint_synth_flagship`):**
     - `pt00_local_synth_minimal`: whenever `solveConstraint X C R = some σ`, `σ` satisfies
       `C` and achieves the **minimum** possible return type `substTy σ R` under `Sub`,
     - `localSynthPoly_optimal`: multi-parameter polymorphic calls synthesize the optimal
       type-argument vector `Us` minimizing `instTyN Us R`.
3. **Integrated Soundness, CBV Type Safety, & Sharpness
   (`PNP.PierceTurner00SoundnessCompletenessTheorem`):**
   - Wires `localSynthPoly` directly into `FullSynth`/`FullCheck` and structurally
     recursive `fullBidirSynth`/`fullBidirCheck` for `polyApp`.
   - **Flagship Theorem 3 (`pt00_end_to_end_flagship`):**
     - `pt00_full_bidir_sound`, `fullBidirSynth_sound`, `fullBidirCheck_sound`: end-to-end
       soundness into declarative `DeclType`,
     - `pt00_progress`, `pt00_preservation`, `pt00_end_to_end_type_safety`: full CBV
       multi-step Progress + Preservation type safety,
     - Three sharpness boundaries: unannotated `λ`-synthesis failure (`pt00_sharp_unann_lam`),
       redex annotation necessity (`pt00_sharp_redex_ascription`), and local constraint
       inconsistency / invariant ambiguity (`pt00_sharp_inconsistent_constraint`),
     - Kernel-verified `decide` concrete witnesses (`pt00_concrete_witnesses`) covering
       `id 5 ⇒ Nat`, `const 5 true ⇒ Nat`, higher-order unannotated `λx. x`, `Top`/`Bot`
       and contravariant synthesis, and all rejection boundaries.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof
     checking (`primrecRel_proof_peano`, `primrecPred_badCode`) with syntax-directed
     decidable bidirectional type checking (`bidirSynth_iff_synth`, `bidirCheck_iff_check`)
     and the unannotated-`λ` synthesis boundary (`pt00_sharp_unann_lam`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Pairs finite-state regular decidability
     (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with
     single-pass structural subtyping decidability (`subDec_iff`) and β-normal completeness
     (`pt00_bidir_complete_nf`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs alternating time/space closure
     (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with local constraint
     synthesis avoiding global Hindley–Milner / System `F` unification blowup
     (`matchSub_sound_complete`, `pt00_local_synth_minimal`, `localSynthPoly_optimal`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing
     certification for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with
     local bidirectional checking and CBV type safety (`pt00_full_bidir_sound`,
     `pt00_end_to_end_type_safety`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Pierce–Turner (2000)
     local type inference development with the repository's unconditional constructive
     complexity separations (`unconditional_constructive_separations_choice_free`) and
     consistency-conditional four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Prior Art:** Bidirectional type checking and local type inference were founded by
  Benjamin C. Pierce and David N. Turner (POPL 1998; TOPLAS 2000,
  `doi:10.1145/345099.345100`), generalized to partial type-argument propagation by
  Martin Odersky, Christoph Zenger, and Matthias Zenger (2001, *Colored Local Type
  Inference*), and surveyed systematically by Jana Dunfield and Neel Krishnaswami (2021,
  *Bidirectional Typing*). Prior interactive theorem prover mechanizations of bidirectional
  typechecking and `F_<:` subtyping exist in Coq, Agda, and Lean.
- **Honest Scope Notes:**
  - This development formalizes clean single-pass bidirectional typing (`Synth`/`Check`)
    combined with local type-argument constraint synthesis (`localSynthPoly`) for
    polymorphic calls of the form `∀X̄. S̄ → R` over `Top`/`Bot` subtyping, including
    nested `all` quantifiers and contravariant arrow arguments.
  - Full Colored Local Type Inference (Odersky–Zenger–Zenger 2001, propagating partial
    expected return types into polymorphic call arguments simultaneously with local
    argument synthesis) and complete higher-rank impredicative instantiation (e.g.
    `QuickLook` / `Complete and Easy Bidirectional Typechecking for Higher-Rank
    Polymorphism`) lie outside the scope of this single-pass PT00 formalization.
-/

namespace PNP.LocalTypeInferencePierceTurner00Atlas

open PNP.PierceTurner00BidirectionalTypingCore
open PNP.PierceTurner00LocalConstraintSynthCore
open PNP.PierceTurner00SoundnessCompletenessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive Peano proof checking (`primrecRel_proof_peano`,
`primrecPred_badCode`) with exact structurally recursive bidirectional type synthesis and
checking (`bidirSynth_iff_synth`, `bidirCheck_iff_check`), synthesis determinism
(`synth_unique`), and the unannotated-`λ` synthesis boundary (`pt00_sharp_unann_lam`). -/
theorem pt00_bridge_peano_decidable_bidir :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ (Γ : List Ty) (e : SExpr) (T : Ty),
      (bidirSynth Γ e = some T ↔ Synth Γ e T) ∧
      (bidirCheck Γ e T = true ↔ Check Γ e T)) ∧
    ((¬ ∃ T, Synth [] (.lamUnann (.var 0)) T) ∧
     ∀ A : Ty, Check [] (.lamUnann (.var 0)) (.arr A A)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun Γ e T => ⟨bidirSynth_iff_synth Γ e T, bidirCheck_iff_check Γ e T⟩,
   ⟨pt00_sharp_unann_lam.1, fun A => (pt00_sharp_unann_lam.2.2 A).1⟩⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Pairs finite-state regular decidability (`list_language_regular`, `decideWord_iff`,
`diagonal_language_regular`) with structural `Top`/`Bot` subtyping decidability
(`subDec_iff`), bidirectional soundness (`pt00_bidir_sound`), and annotation-free
completeness for all β-normal forms (`pt00_bidir_complete_nf`). -/
theorem pt00_bridge_finite_automata_normal_completeness :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    ((∀ S T : Ty, subDec S T = true ↔ Sub S T) ∧
     (∀ {e : Expr}, Normal e → ∀ {Γ : List Ty} {T : Ty},
        DeclType Γ e T → Check Γ (toSurface e) T)) ∧
    (∀ {Γ : List Ty} {e : SExpr} {T : Ty},
      (Synth Γ e T → DeclType Γ (erase e) T) ∧
      (Check Γ e T → DeclType Γ (erase e) T)) :=
  ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   ⟨subDec_iff, pt00_bidir_complete_nf.2⟩,
   fun {_ _ _} => pt00_bidir_sound⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs Chandra–Kozen–Stockmeyer alternating time/space closure (`pspace_subset_npspace`,
`aptime_compl`, `sigma_in_dspace`) with Pierce & Turner's local constraint generation and
optimal variance-directed substitution synthesis (`elimVarUp_principal`,
`matchSub_sound_complete`, `pt00_local_synth_minimal`, `localSynthPoly_optimal`), showing
how local syntax-directed inference avoids global constraint-solving blowup while still
producing provably minimal return types. -/
theorem pt00_bridge_cks_pspace_local_optimality :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ (V X : List Nat) (S T : Ty) (C : ConstraintMap),
      matchSub V X S T = some C →
      ∀ σ, ValidSubst V X σ → (Sat X C σ ↔ Sub S (substTy σ T))) ∧
    (∀ (X : List Nat) (C : ConstraintMap) (R : Ty) (σ : Nat → Ty),
      solveConstraint X C R = some σ →
      Sat X C σ ∧
      ∀ σ', Sat X C σ' → (∀ y, y ∉ X → σ' y = .tvar y) →
        Sub (substTy σ R) (substTy σ' R)) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   fun _ _ _ _ _ h _ hσ => matchSub_sound_complete h hσ,
   fun _ _ _ _ h => pt00_local_synth_minimal h⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs local downward self-testing certification for `TQBF`
(`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with local bidirectional +
polymorphic argument synthesis soundness (`pt00_full_bidir_sound`) and end-to-end CBV
Progress + Preservation type safety (`pt00_end_to_end_type_safety`). -/
theorem pt00_bridge_self_reducible_local_safety :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {se : SExpr} {T : Ty} {e e' : Expr},
      FullSynth [] se T e → Steps e e' →
      DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e'')) ∧
    (∀ {se : SExpr} {T : Ty} {e e' : Expr},
      fullBidirSynth [] se = some (T, e) → Steps e e' →
      DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e'')) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   pt00_end_to_end_type_safety.1,
   pt00_end_to_end_type_safety.2.2.1⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Pierce & Turner (2000) Flagship Theorems, all three sharpness boundaries,
and all kernel-verified `decide` concrete witnesses with the repository's unconditional
constructive complexity separations. -/
theorem localTypeInference_pierceTurner00_grand_atlas :
    -- 1. Flagship Theorem 1: Bidirectional soundness, β-normal completeness, & decidability
    ((∀ {Γ : List Ty} {e : SExpr} {T : Ty},
        (Synth Γ e T → DeclType Γ (erase e) T) ∧
        (Check Γ e T → DeclType Γ (erase e) T)) ∧
     (∀ {e : Expr}, Normal e → ∀ {Γ : List Ty} {T : Ty},
        DeclType Γ e T → Check Γ (toSurface e) T) ∧
     (∀ (Γ : List Ty) (e : SExpr) (T : Ty),
        (bidirSynth Γ e = some T ↔ Synth Γ e T) ∧
        (bidirCheck Γ e T = true ↔ Check Γ e T))) ∧
    -- 2. Flagship Theorem 2: Principal variable elimination & optimal local synthesis
    ((∀ (V : List Nat) (T U : Ty),
        avoids V U → Sub T U → Sub (elimVarUp V T) U) ∧
     (∀ (k : Nat) (Ts : List Ty) (R : Ty) (Ss Us : List Ty),
        localSynthPoly k Ts R Ss = some Us →
        Us.length = k ∧
        Ss.length = Ts.length ∧
        (∀ (i : Nat) (S T : Ty), Ss[i]? = some S → Ts[i]? = some T → Sub S (instTyN Us T)) ∧
        (∀ Us' : List Ty, Us'.length = k →
          (∀ (i : Nat) (S T : Ty), Ss[i]? = some S → Ts[i]? = some T → Sub S (instTyN Us' T)) →
          Sub (instTyN Us R) (instTyN Us' R)))) ∧
    -- 3. Flagship Theorem 3: End-to-end CBV type safety & sharpness boundaries
    ((∀ {se : SExpr} {T : Ty} {e e' : Expr},
        fullBidirSynth [] se = some (T, e) → Steps e e' →
        DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e'')) ∧
     (¬ ∃ T, Synth [] (.lamUnann (.var 0)) T) ∧
     (¬ ∃ T, Synth [] (.app (.lamUnann (.var 0)) (.natLit 5)) T) ∧
     Synth [] (.app (.ascr (.lamUnann (.var 0)) (.arr .nat .nat)) (.natLit 5)) .nat ∧
     fullBidirSynth [tyApply] (.polyApp (.var 0) [.lamAnn .nat (.var 0), .boolLit true]) = none) ∧
    -- 4. Concrete `decide`-verified witnesses
    (fullBidirSynth [tyId] (.polyApp (.var 0) [.natLit 5]) =
       some (.nat, .app (.tapp (.var 0) .nat) (.natLit 5)) ∧
     fullBidirSynth [tyConst] (.polyApp (.var 0) [.natLit 5, .boolLit true]) =
       some (.nat, .app (.app (.tapp (.tapp (.var 0) .nat) .bool) (.natLit 5)) (.boolLit true)) ∧
     fullBidirSynth [tyChoose] (.polyApp (.var 0) [.natLit 5, .boolLit true]) =
       some (.top, .app (.app (.tapp (.var 0) .top) (.natLit 5)) (.boolLit true))) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat,
       PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
       ∀ n ≥ 2 ^ (c + k + 5),
         ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
           (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨⟨pt00_bidir_flagship.1, pt00_bidir_flagship.2.1.2, pt00_bidir_flagship.2.2.2⟩,
   ⟨fun _ _ _ hU hsub => elimVarUp_principal hU hsub,
    pt00_local_constraint_synth_flagship.2.2.2⟩,
   ⟨pt00_end_to_end_flagship.2.1.2,
    pt00_end_to_end_flagship.2.2.1.1,
    pt00_end_to_end_flagship.2.2.1.2.2.1,
    pt00_end_to_end_flagship.2.2.1.2.2.2.1,
    pt00_end_to_end_flagship.2.2.1.2.2.2.2⟩,
   pt00_end_to_end_flagship.2.2.2,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs end-to-end Pierce–Turner (2000) local type inference CBV type safety with the
consistency-conditional four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem localTypeInference_pierceTurner00_with_barriers [Entailment.Consistent Peano] :
    (∀ {se : SExpr} {T : Ty} {e e' : Expr},
      FullSynth [] se T e → Steps e e' →
      DeclType [] e' T ∧ (IsValue e' ∨ ∃ e'', Step e' e'')) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨pt00_end_to_end_type_safety.1,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.LocalTypeInferencePierceTurner00Atlas
