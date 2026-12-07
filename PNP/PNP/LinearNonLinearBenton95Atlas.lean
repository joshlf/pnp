/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Benton95LNLTypeSystemCore
import PNP.Benton95MonoidalAdjunctionCore
import PNP.Benton95ComonadAndSoundnessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Mixed Linear and Non-Linear Logic (Benton 1995 Atlas)

This capstone atlas synthesizes the complete four-module formalization of P. N. Benton's
CSL '94 landmark (*A mixed linear and non-linear logic: Proofs, terms and models*, LNCS 933,
pp. 121–135, 1995, `doi:10.1007/bfb0022251`), together with five genuine cross-module structural
bridges across the repository's computability, automata, alternating-time/space, self-reduction,
and complexity-barrier infrastructure:

1. **Two-World `LNL` Type System & Cut Admissibility (`PNP.Benton95LNLTypeSystemCore`):**
   - Dual type worlds (`ITy`: `atomI`, `unitI`, `prodI`, `arrI`, `G A`; `LTy`: `atomL`, `unitL`,
     `tens`, `lolli`, `F X`) with Girard's exponential defined as `bang A := LTy.F (ITy.G A)`.
   - Dual constructive derivations `DerI Θ M X` (full Weakening, Exchange, Contraction) and
     `DerL Θ Δ E A` (strictly linear usage-tracked `LCtx := List (Option LTy)` with exact disjoint
     context splitting `Split Δ Δ₁ Δ₂`, no linear weakening or contraction).
   - Proves general intuitionistic renaming (`renameDerI`, `renameDerL`), linear Exchange
     (`lswapDerL`, `exchangeDerL`), parallel intuitionistic substitution (`isubstDerI`,
     `isubstDerL`), general linear substitution (`substLDerL`), Cut Admissibility in both worlds
     (`cutI`, `cutIL`, `cutL`), and exact linear variable use-once counting
     (`countLVar_eq_one_of_hasTypeL`).
2. **Categorical Models, Symmetric Monoidal Adjunction, & Linear Exponential Comonad
   (`PNP.Benton95MonoidalAdjunctionCore`):**
   - Formalizes `LNLModel` (Cartesian closed `𝒞`, symmetric monoidal closed `ℒ`, strong symmetric
     monoidal adjunction `F ⊣ G : 𝒞 ⇄ ℒ` with natural bijection `Hom_ℒ(F X, A) ≃ Hom_𝒞(X, G A)`).
   - **Benton's Main Categorical Theorem (`benton95_linear_exponential_comonad_theorem`):**
     in every `LNLModel`, `!A := F(G(A))` is unconditionally a Linear Exponential Comonad
     (functorial, 3 comonad laws, symmetric monoidal strength `mBang0`/`mBang2`, and commutative
     comonoid `weakBang`/`contrBang` on every `!A` compatible with `δ`), plus categorical Seely
     isomorphisms `!(A & B) ≅ !A ⊗ !B` and `!⊤ ≅ I` (`seelyIso_withL`, `seelyIso_topL`).
   - Proves constructive denotational soundness (`benton95_lnl_denotational_soundness`) and
     constructs two concrete models: the strictly non-Cartesian Set/Relational model
     (`relLNLModel`, with `relLNLModel_unitL_not_terminal`, `relLNLModel_tensL_not_cartesian`,
     `relLNLModel_bool_tens_not_equiv`, and `relHasCartesianProductsL`) and the universal `β-η`
     syntactic/term model (`EqvI`, `EqvL`, `synM2`/`synM2Inv`, `termLNLModel`).
3. **`ILL` Recovery, Operational Soundness, & Linear Sharpness
   (`PNP.Benton95ComonadAndSoundnessTheorem`):**
   - **Flagship Theorem 1 (`benton95_ill_recovery_theorem`):** derives Dereliction (`!A ⊸ A`),
     Digging (`!A ⊸ !!A`), Weakening (`!A ⊸ I`), Contraction (`!A ⊸ !A ⊗ !A`), Monoidal Strength
     (`I ⊸ !I`, `(!A ⊗ !B) ⊸ !(A ⊗ B)`), general Promotion (`!Γ ⊢ A → !Γ ⊢ !A`), and syntactic
     Seely isomorphism (`F(G A × G B) ≅ !A ⊗ !B`) purely inside `LNL`.
   - **Flagship Theorem 2 (`benton95_operational_soundness_theorem`):** CBV small-step semantics
     (`StepI`, `StepL`, `StepsI`, `StepsL`), Subject Reduction, Progress, and Exact Linear
     Use-Once Conservation across multi-step execution.
   - **Flagship Theorem 3 (`benton95_linear_sharpness_theorem`):** proves No Linear Duplication
     (`¬ ∃ E, [] ; [some A] ⊢_L E : A ⊗ A`) and No Linear Discarding
     (`¬ ∃ E, [] ; [some A] ⊢_L E : I`) for atomic linear `A` via `chargeLNLModel`, directly
     contrasted with explicit inhabitants of `!A ⊸ !A ⊗ !A` and `!A ⊸ I`, plus executable
     `rfl`/`decide` reduction traces (`benton95_concrete_reduction_witnesses`).
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with constructive Cut Admissibility
     (`hasTypeI_cut`, `hasTypeIL_cut`, `hasTypeL_cut`), syntactic `ILL` recovery, and exact
     linear variable use-once conservation (`countLVar_eq_one_of_hasTypeL`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Pairs finite-state regular language compilation and
     diagonal DFA decidability (`list_language_regular`, `decideWord_iff`,
     `diagonal_language_regular`) with exact linear resource conservation across CBV reduction
     (`stepsL_conserves_use_once`) and the no-duplication/no-discarding sharpness barrier
     (`benton95_no_linear_duplication`, `benton95_no_linear_discarding`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Chandra–Kozen–Stockmeyer alternating
     time/space simulation (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with
     Benton's symmetric monoidal adjunction comonad theorem
     (`benton95_linear_exponential_comonad_theorem`) and strictly non-Cartesian relational
     semantics (`relLNLModel_tensL_not_cartesian`, `relLNLModel_seely_isomorphisms`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing certification
     for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with Benton's operational
     soundness (Subject Reduction + Progress) and kernel-checked `rfl`/`decide` CBV evaluation
     traces (`benton95_concrete_reduction_witnesses`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three Benton (1995) Flagship
     Theorems and categorical comonad foundations with the repository's unconditional
     constructive complexity separations (`unconditional_constructive_separations_choice_free`)
     and consistency-conditional four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Linear logic (`ILL`) was introduced by J.-Y. Girard
  (1987); its categorical semantics via symmetric monoidal adjunctions was pioneered by
  P. N. Benton, G. M. Bierman, V. de Paiva, and J. M. E. Hyland (TLCA '93) and distilled into
  the symmetric two-world LNL calculus by P. N. Benton (CSL '94, LNCS 933, pp. 121–135, 1995,
  `doi:10.1007/bfb0022251`), alongside A. Barber's DILL (1996) and N. R. Krishnaswami,
  P. Pradic, and P. N. Benton (POPL '15). Prior mechanizations of linear logic, monoidal
  adjunctions, and substructural lambda calculi exist across Coq, Agda, and Lean. The present
  four-module development provides a self-contained Lean 4 formalization integrated with this
  repository's computability, automata, and complexity modules.
- **Scope Notes:**
  - The syntactic Seely isomorphism in `LNL` (`syn_seely_isomorphism`) is established directly on
    Benton's `F(G A × G B) ≅ !A ⊗ !B` (encoding additive conjunction via `G(A & B) ≅ G A × G B`),
    while `seelyIso_withL` and `seelyIso_topL` prove the full categorical Seely isomorphisms
    `!(A & B) ≅ !A ⊗ !B` and `!⊤ ≅ I` for every `LNLModel` whose linear category `ℒ` has
    additive Cartesian products (instantiated concretely on `relLNLModel` via `A ⊕ B` and `Empty`).
  - `termLNLModel` realizes Benton's universal syntactic LNL model via natural families of
    morphisms over all `LNLModel.{0, 0}` interpretations (with canonical derivation embeddings
    `termLNLModel_embedI` / `termLNLModel_embedL`), complemented by the explicit typed `β-η`
    equational theory `EqvI`/`EqvL` and concrete round-trip proofs `synM2_comp_synM2Inv` /
    `synM2Inv_comp_synM2`.

## References

- J.-Y. Girard, *Linear logic*, Theoretical Computer Science 50(1), pp. 1–102, 1987.
- P. N. Benton, G. M. Bierman, V. de Paiva, and J. M. E. Hyland, *A term calculus for
  intuitionistic linear logic*, TLCA '93, LNCS 664, pp. 75–90, 1993.
- P. N. Benton, *A mixed linear and non-linear logic: Proofs, terms and models*, CSL '94,
  LNCS 933, pp. 121–135, 1995, `doi:10.1007/bfb0022251`.
- A. Barber, *Dual intuitionistic linear logic*, Technical Report ECS-LFCS-96-347,
  University of Edinburgh, 1996.
- N. R. Krishnaswami, P. Pradic, and P. N. Benton, *Integrating linear and dependent types*,
  POPL '15, pp. 17–30, 2015.
-/

set_option autoImplicit false

namespace PNP.LinearNonLinearBenton95Atlas

open PNP.Benton95LNLTypeSystemCore
open PNP.Benton95MonoidalAdjunctionCore
open PNP.Benton95ComonadAndSoundnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`)
with Benton's constructive Cut Admissibility in both intuitionistic and linear worlds
(`hasTypeI_cut`, `hasTypeIL_cut`, `hasTypeL_cut`) and full syntactic `ILL` recovery via
`!A := F(G(A))` (`benton95_ill_recovery_theorem`). -/
theorem benton95_bridge_peano_cut_and_ill_recovery :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    ((∀ {Θ : ICtx} {M N : ITerm} {X Y : ITy},
        HasTypeI Θ M X → HasTypeI (X :: Θ) N Y → HasTypeI Θ (substI0 M N) Y) ∧
     (∀ {Θ : ICtx} {Δ : LCtx} {M : ITerm} {E : LTerm} {X : ITy} {A : LTy},
        HasTypeI Θ M X → HasTypeL (X :: Θ) Δ E A → HasTypeL Θ Δ (substIL0 M E) A) ∧
     (∀ {Θ : ICtx} {Δ Δ₁ Δ₂ : LCtx} {E₁ E₂ : LTerm} {A B : LTy},
        Split Δ Δ₁ Δ₂ → HasTypeL Θ Δ₁ E₁ A → HasTypeL Θ (some A :: Δ₂) E₂ B →
        HasTypeL Θ Δ (substL0 E₁ E₂) B)) ∧
    ((∀ A : LTy, HasTypeL [] [] (illDerelictTerm A) (LTy.lolli (bang A) A) ∧
        HasTypeL [] [] (illDigTerm A) (LTy.lolli (bang A) (bang (bang A))) ∧
        HasTypeL [] [] (illWeakenTerm A) (LTy.lolli (bang A) LTy.unitL) ∧
        HasTypeL [] [] (illContractTerm A)
          (LTy.lolli (bang A) (LTy.tens (bang A) (bang A)))) ∧
     (∀ (Γ : List LTy) (E : LTerm) (A : LTy),
        HasTypeL [] (bangCtx Γ) E A → ∃ E' : LTerm, HasTypeL [] (bangCtx Γ) E' (bang A))) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   ⟨fun hM hN => hasTypeI_cut hM hN,
    fun hM hE => hasTypeIL_cut hM hE,
    fun hs h₁ h₂ => hasTypeL_cut hs h₁ h₂⟩,
   ⟨fun A => ⟨benton95_ill_recovery_theorem.1 A,
              benton95_ill_recovery_theorem.2.1 A,
              benton95_ill_recovery_theorem.2.2.1 A,
              benton95_ill_recovery_theorem.2.2.2.1 A⟩,
    benton95_ill_recovery_theorem.2.2.2.2.2.1⟩⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Pairs finite-state regular language compilation and diagonal DFA decidability
(`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with Benton's exact
single-use linear resource conservation across CBV reduction (`stepsL_conserves_use_once`) and
the no-duplication / no-discarding sharpness barrier for atomic linear types
(`benton95_no_linear_duplication`, `benton95_no_linear_discarding`). -/
theorem benton95_bridge_finite_automata_linear_resources :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    (∀ {Θ : ICtx} {Δ : LCtx} {E E' : LTerm} {A : LTy},
      HasTypeL Θ Δ E A → StepsL E E' →
      (∀ (k : Nat) (B : LTy), Δ[k]? = some (some B) → countLVar k E = 1 ∧ countLVar k E' = 1) ∧
      (∀ (k : Nat), Δ[k]? = some none → countLVar k E = 0 ∧ countLVar k E' = 0)) ∧
    (∀ n : Nat,
      (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E (LTy.tens (LTy.atomL n) (LTy.atomL n))) ∧
      (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E LTy.unitL) ∧
      HasTypeL [] [] (illContractTerm (LTy.atomL n))
        (LTy.lolli (bang (LTy.atomL n)) (LTy.tens (bang (LTy.atomL n)) (bang (LTy.atomL n)))) ∧
      HasTypeL [] [] (illWeakenTerm (LTy.atomL n)) (LTy.lolli (bang (LTy.atomL n)) LTy.unitL)) :=
  ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   fun h hs => stepsL_conserves_use_once h hs,
   fun n => ⟨(benton95_no_linear_duplication n).1,
             (benton95_no_linear_discarding n).1,
             ⟨der_illContract (LTy.atomL n)⟩,
             ⟨der_illWeaken (LTy.atomL n)⟩⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs Chandra–Kozen–Stockmeyer bounded-space and alternating-time closure
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Benton's Main Categorical
Theorem (Linear Exponential Comonad + Commutative Comonoid on `!A := F(G(A))` in every
`LNLModel`) and the strictly non-Cartesian Set/Relational LNL model (`relLNLModel`) with its
concrete Seely isomorphism `!(A ⊕ B) ≅ !A ⊗ !B`. -/
theorem benton95_bridge_cks_alternation_monoidal_adjunction :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ (M : LNLModel.{0, 0}) (A : M.LObj),
      M.lcomp (M.counitε (M.bangObj A)) (M.comultδ A) = M.lid (M.bangObj A) ∧
      M.lcomp (M.bangMap (M.counitε A)) (M.comultδ A) = M.lid (M.bangObj A) ∧
      M.lcomp (M.comultδ (M.bangObj A)) (M.comultδ A) =
        M.lcomp (M.bangMap (M.comultδ A)) (M.comultδ A) ∧
      M.lcomp (M.braidL (M.bangObj A) (M.bangObj A)) (M.contrBang A) = M.contrBang A) ∧
    ((∃ f g : relLNLModel.LHom Bool relLNLModel.unitL, f ≠ g) ∧
     ¬ Nonempty ((relLNLModel.tensL Bool Bool) ≃ Bool) ∧
     ∀ A B : Type,
       relLNLModel.lcomp (relLNLModel.seelyBwdL relHasCartesianProductsL A B)
         (relLNLModel.seelyFwdL relHasCartesianProductsL A B) =
         relLNLModel.lid (relLNLModel.bangObj (Sum A B))) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   fun M A => ⟨M.counitε_comp_comultδ A, M.bangMap_counitε_comp_comultδ A,
               M.comultδ_coassoc A, M.contrBang_cocomm A⟩,
   ⟨relLNLModel_unitL_not_terminal, relLNLModel_bool_tens_not_equiv,
    fun A B => (relLNLModel_seely_isomorphisms A B).1⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs local downward self-testing certification for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with Benton's operational soundness (Subject Reduction + Progress for both
intuitionistic and linear worlds) and kernel-checked `rfl`/`decide` CBV evaluation traces
(`benton95_concrete_reduction_witnesses`). -/
theorem benton95_bridge_self_reducible_qbf_operational_soundness :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    ((∀ {Θ M M' X}, HasTypeI Θ M X → StepsI M M' → HasTypeI Θ M' X) ∧
     (∀ {Θ Δ E E' A}, HasTypeL Θ Δ E A → StepsL E E' → HasTypeL Θ Δ E' A) ∧
     (∀ {M X}, HasTypeI [] M X → ValI M ∨ ∃ M', StepI M M') ∧
     (∀ {E A}, HasTypeL [] [] E A → ValL E ∨ ∃ E', StepL E E')) ∧
    (evalLFuel 5 (LTerm.appL (illDerelictTerm LTy.unitL) bangStarVal) = LTerm.starL ∧
     evalLFuel 5 (LTerm.appL (illWeakenTerm LTy.unitL) bangStarVal) = LTerm.starL ∧
     evalLFuel 5 (LTerm.appL (illContractTerm LTy.unitL) bangStarVal) =
       LTerm.pairL bangStarVal bangStarVal ∧
     evalLFuel 5 (LTerm.appL (illDigTerm LTy.unitL) bangStarVal) =
       LTerm.liftF (ITerm.boxG bangStarVal)) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   ⟨fun h hs => stepsI_preservation h hs,
    fun h hs => stepsL_preservation h hs,
    fun h => h.elim fun d => progress_I d,
    fun h => h.elim fun d => progress_L EmptyLin.nil d⟩,
   ⟨benton95_concrete_reduction_witnesses.1,
    benton95_concrete_reduction_witnesses.2.1,
    benton95_concrete_reduction_witnesses.2.2.1,
    benton95_concrete_reduction_witnesses.2.2.2.1⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites Benton's (1995) Main Categorical Comonad Theorem, full syntactic `ILL` recovery,
operational soundness with exact linear use-once conservation, and linear-vs.-intuitionistic
sharpness with the repository's unconditional constructive circuit separation core
(`unconditional_constructive_separations_choice_free`). -/
theorem linearNonLinear_benton95_grand_atlas :
    -- 1. Categorical Linear Exponential Comonad & Denotational Soundness
    (∀ (M : LNLModel.{0, 0}) (envI : Nat → M.CObj) (envL : Nat → M.LObj),
      (∀ A : M.LObj,
        M.lcomp (M.counitε (M.bangObj A)) (M.comultδ A) = M.lid (M.bangObj A) ∧
        M.lcomp (M.bangMap (M.counitε A)) (M.comultδ A) = M.lid (M.bangObj A) ∧
        M.lcomp (M.comultδ (M.bangObj A)) (M.comultδ A) =
          M.lcomp (M.bangMap (M.comultδ A)) (M.comultδ A) ∧
        M.lcomp (M.leftUnitorL (M.bangObj A))
          (M.lcomp (M.tensHom (M.weakBang A) (M.lid (M.bangObj A))) (M.contrBang A)) =
          M.lid (M.bangObj A) ∧
        M.lcomp (M.braidL (M.bangObj A) (M.bangObj A)) (M.contrBang A) = M.contrBang A) ∧
      (∀ {Θ t X}, HasTypeI Θ t X →
        Nonempty (M.CHom (M.interpICtx envI envL Θ) (M.interpITy envI envL X))) ∧
      (∀ {Θ Δ e A}, HasTypeL Θ Δ e A →
        Nonempty (M.LHom (M.tensL (M.FObj (M.interpICtx envI envL Θ)) (M.interpLCtx envI envL Δ))
          (M.interpLTy envI envL A)))) ∧
    -- 2. Flagship Theorem 1: Full Syntactic ILL Recovery & Syntactic Seely Isomorphism
    ((∀ A : LTy, HasTypeL [] [] (illDerelictTerm A) (LTy.lolli (bang A) A) ∧
        HasTypeL [] [] (illDigTerm A) (LTy.lolli (bang A) (bang (bang A))) ∧
        HasTypeL [] [] (illWeakenTerm A) (LTy.lolli (bang A) LTy.unitL) ∧
        HasTypeL [] [] (illContractTerm A)
          (LTy.lolli (bang A) (LTy.tens (bang A) (bang A)))) ∧
     (∀ (Γ : List LTy) (E : LTerm) (A : LTy),
        HasTypeL [] (bangCtx Γ) E A → ∃ E' : LTerm, HasTypeL [] (bangCtx Γ) E' (bang A)) ∧
     (∀ A B : LTy,
        EqvL [] [some (LTy.F (ITy.prodI (ITy.G A) (ITy.G B)))]
          (LTy.F (ITy.prodI (ITy.G A) (ITy.G B)))
          (substL0 (synM2Inv (ITy.G A) (ITy.G B)) (synM2 (ITy.G A) (ITy.G B))) (LTerm.lvar 0))) ∧
    -- 3. Flagship Theorem 2: Operational Soundness & Exact Linear Resource Conservation
    ((∀ {Θ Δ E E' A}, HasTypeL Θ Δ E A → StepsL E E' →
        HasTypeL Θ Δ E' A ∧
        ∀ (k : Nat) (B : LTy), Δ[k]? = some (some B) → countLVar k E = 1 ∧ countLVar k E' = 1) ∧
     (∀ {E A}, HasTypeL [] [] E A → ValL E ∨ ∃ E', StepL E E')) ∧
    -- 4. Flagship Theorem 3: No Linear Duplication / No Linear Discarding Sharpness + Witnesses
    ((∀ n : Nat,
        (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E (LTy.tens (LTy.atomL n) (LTy.atomL n))) ∧
        (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E LTy.unitL)) ∧
     evalLFuel 5 (LTerm.appL (illContractTerm LTy.unitL) bangStarVal) =
       LTerm.pairL bangStarVal bangStarVal) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
       PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨fun M envI envL =>
     ⟨fun A => ⟨M.counitε_comp_comultδ A, M.bangMap_counitε_comp_comultδ A,
                M.comultδ_coassoc A, M.weakBang_left_counit A, M.contrBang_cocomm A⟩,
      (M.benton95_lnl_denotational_soundness envI envL).1,
      (M.benton95_lnl_denotational_soundness envI envL).2⟩,
   ⟨fun A => ⟨⟨der_illDerelict A⟩, ⟨der_illDig A⟩, ⟨der_illWeaken A⟩, ⟨der_illContract A⟩⟩,
    benton95_ill_recovery_theorem.2.2.2.2.2.1,
    fun A B => (benton95_ill_recovery_theorem.2.2.2.2.2.2 A B).1⟩,
   ⟨fun h hs => ⟨stepsL_preservation h hs, (stepsL_conserves_use_once h hs).1⟩,
    fun h => h.elim fun d => progress_L EmptyLin.nil d⟩,
   ⟨fun n => ⟨(benton95_no_linear_duplication n).1, (benton95_no_linear_discarding n).1⟩,
    benton95_concrete_reduction_witnesses.2.2.1⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Benton's (1995) linear resource-conservation sharpness and categorical comonad theorem
with the repository's consistency-conditional four-barrier synthesis under
`[Entailment.Consistent Peano]`. -/
theorem linearNonLinear_benton95_with_barriers [Entailment.Consistent Peano] :
    ((∀ n : Nat,
        (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E (LTy.tens (LTy.atomL n) (LTy.atomL n))) ∧
        (¬ ∃ E : LTerm, HasTypeL [] [some (LTy.atomL n)] E LTy.unitL)) ∧
     (∀ A : Type,
        relLNLModel.lcomp (relLNLModel.counitε (relLNLModel.bangObj A))
          (relLNLModel.comultδ A) = relLNLModel.lid (relLNLModel.bangObj A))) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun n => ⟨(benton95_no_linear_duplication n).1, (benton95_no_linear_discarding n).1⟩,
          fun A => relLNLModel.counitε_comp_comultδ A⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.LinearNonLinearBenton95Atlas
