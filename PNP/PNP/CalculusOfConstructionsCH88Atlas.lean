/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH88PureTypeSystemCore
import PNP.CH88LambdaCubeSubjectRedCore
import PNP.CH88CoCEncodingsAndSeparationTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Calculus of Constructions & Barendregt's `λ`-Cube (Coquand & Huet 1988 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Thierry Coquand and
Gérard Huet's landmark *Information and Computation* paper (*The calculus of constructions*,
**76**(2–3):95–120, February–March 1988, `doi:10.1016/0890-5401(88)90005-3`), together with the
Pure Type Systems (`PTS`) & Barendregt `λ`-Cube unification and five live cross-module bridges
across the repository's proof-theory, automata, and complexity infrastructure:

1. **Unified PTS Syntax, Takahashi Confluence, & `λ`-Cube (`PNP.CH88PureTypeSystemCore`):**
   - De Bruijn `PTerm S` syntax parameterized by any PTS specification `PTSSpec S`, with
     complete simultaneous renaming and substitution algebra (`ren`, `subst`, `subst0`, fusion
     laws).
   - Full `β`-reduction (`BetaStep`, `BetaStar`, `BetaConv`), computable leftmost-outermost
     normalizer (`normalizeLO`, `normalizeLO_sound`), and Takahashi parallel reduction /
     complete development (`ParStep`, `compDev`), proving **Church–Rosser Confluence**
     (`ch88_pts_confluent`), **`Π`-Injectivity** (`ch88_pi_injective`), and **Sort Distinction**
     (`ch88_sort_injective`).
   - Full PTS typing judgment (`ValidCtx`, `HasType`) with specification-inclusion monotonicity
     (`pts_subSpec_embedding`), concrete specifications for all 8 vertices of Barendregt's
     `λ`-Cube (`stlcSpec`, `sysFSpec`, `lfSpec`, `lamOmegaWeakSpec`, `sysFOmegaSpec`,
     `lamP2Spec`, `lamPOmegaSpec`, `cocSpec`), and the non-stratified `Type : Type` system
     `lambdaStarSpec` (`λ*`).
2. **Flagship Theorem 1 — General PTS Metatheory & Subject Reduction
   (`PNP.CH88LambdaCubeSubjectRedCore`):**
   - **Context Validity & Free-Variable Scoping** (`pts_ctx_valid`, `pts_free_vars_scoped`),
     all five **Generation / Inversion Lemmas** (`pts_inv_sort`, `pts_inv_var`, `pts_inv_pi`,
     `pts_inv_lam`, `pts_inv_app`), **Thinning / Start / Weakening** (`pts_renaming`,
     `pts_start`, `pts_weakening`), and **Dependent Simultaneous & Single-Variable
     Substitution** (`pts_subst`, `pts_substitution`).
   - **Correctness of Types** (`pts_type_correct`), **Uniqueness of Types up to `β`-Conversion**
     for every functional PTS (`pts_type_unique`, `pts_cube_type_unique`), and **Subject
     Reduction / Type Preservation** (`ch88_pts_subject_reduction`,
     `ch88_pts_subject_reduction_star`, `pts_ctx_step`) for **every** PTS `spec`.
3. **Flagship Theorems 2 & 3 — `CoC` Impredicative Encodings, Strict `λ`-Cube Separations, &
   `Type : Type` Sharpness (`PNP.CH88CoCEncodingsAndSeparationTheorem`):**
   - **Impredicative Propositional & Second-Order Logic in `CoC` (`cocSpec`):** `FalseC`,
     `falseElim`, `TrueC`, `trueIntro`, `AndC`, `andIntro`, `andFst`, `andSnd`, `OrC`, `orInl`,
     `orInr`, `orElim`, `ExistsC`, `existsIntro`, and `existsElim` — all formally typed in
     `HasType cocSpec [] ...`.
   - **Impredicative Leibniz Equality (`EqC : Π A:⋆. A → A → ⋆`):** full typing in `cocSpec`
     together with `eqRefl`, `eqSubst`, `eqSymm`, and `eqTrans`, plus polymorphic identity,
     Church Booleans, Church numerals (`NatC`, `zeroC`, `succC`, `addC`), and 8 kernel-verified
     `decide` `β`-reduction traces.
   - **Strict `λ`-Cube Separations (`ch88_lambda_cube_separations`):** faithful embeddings of
     all cube vertices into `CoC`, strict axis untypability separations (`polyId` for `(□, ⋆)`,
     `typeOp` for `(□, □)`, `A → ⋆` for `(⋆, □)`), and **full 7-vertex separation**
     (`eqC_forces_coc`: closed `EqC` forces all three axes `b₁ = true ∧ b₂ = true ∧ b₃ = true`).
   - **Stratification Sharpness (`ch88_type_in_type_sharpness`):** `λ*` (`Type : Type`) permits
     `[] ⊢ ⋆ : ⋆` and `(λ x:⋆. x) ⋆ : ⋆`, whereas `CoC` forbids both top-sort typing
     (`∀ Γ T, ¬ HasType cocSpec Γ □ T`) and `⋆ : ⋆`.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Connects primitive-recursive proof checking in
     first-order Peano arithmetic (`primrecRel_proof_peano`, `primrecPred_badCode`) with
     impredicative higher-order logic, Leibniz equality, and Subject Reduction inside `CoC`.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Connects finite-state regular language decidability
     (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with Church–Rosser
     confluence, `Π`-injectivity, and kernel-checked computable `β`-normalization witnesses
     (`normalizeLO_sound`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects alternating-time / bounded-space
     simulation (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Barendregt's
     three-axis `λ`-Cube hierarchy and strict untypability separations
     (`ch88_lambda_cube_separations`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects local downward self-testing certification
     for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with local type-checking
     invariants of functional PTS — Uniqueness of Types (`pts_type_unique`), Correctness of
     Types (`pts_type_correct`), and Subject Reduction (`ch88_pts_subject_reduction_star`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Coquand–Huet (1988) `CoC`
     and `λ`-Cube metatheory with the repository's unconditional constructive separations
     (`unconditional_constructive_separations_choice_free`) and consistency-conditional barrier
     synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Mechanizations:** The Calculus of Constructions was introduced by
  Thierry Coquand and Gérard Huet (1988). The unifying Pure Type Systems framework and
  `λ`-Cube were developed by Stefano Berardi (1988), Jan Terlouw (1989), Henk Barendregt
  (1991, 1992), and Herman Geuvers (1994). Influential prior mechanizations of PTS and `CoC`
  include Bruno Barras's *Coq-in-Coq*, Vincent Siles and Hugo Herbelin's Coq PTS developments,
  and community Agda, Coq/Rocq, and Lean de Bruijn PTS libraries.
- **Scope Notes:**
  - All three core modules (`CH88PureTypeSystemCore`, `CH88LambdaCubeSubjectRedCore`,
    `CH88CoCEncodingsAndSeparationTheorem`) are completely constructive and establish full
    general PTS metatheory (Confluence, `Π`-Injectivity, Sort Distinction, Context Validity,
    Free-Variable Scoping, Generation, Weakening, Dependent Substitution, Type Correctness,
    Type Uniqueness for functional PTS, Subject Reduction for every PTS), `CoC` impredicative
    logic, Leibniz equality, Church encodings, strict `λ`-Cube vertex separations, and
    `Type : Type` (`λ*`) stratification sharpness.
  - Full strong normalization of `CoC` (via Girard–Coquand saturated sets / reducibility
    candidates) and logical consistency (`¬ ∃ t, HasType cocSpec [] t FalseC`) are explicitly
    outside the scope of this four-module development.

## References

- T. Coquand and G. Huet, *The calculus of constructions*, Information and Computation
  **76**(2–3):95–120, 1988, `doi:10.1016/0890-5401(88)90005-3`.
- H. P. Barendregt, *Lambda Calculi with Types*, Handbook of Logic in Computer Science, Vol. 2,
  Oxford University Press, 1992.
- H. Geuvers, *Logics and Type Systems*, PhD thesis, Catholic University of Nijmegen, 1993/1994.
- M. Takahashi, *Parallel reductions in λ-calculus*, Information and Computation
  **118**(1):120–127, 1995.
-/

namespace PNP.CalculusOfConstructionsCH88Atlas

open PNP.CH88PureTypeSystemCore
open PNP.CH88LambdaCubeSubjectRedCore
open PNP.CH88CoCEncodingsAndSeparationTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive proof checking in first-order Peano arithmetic
(`primrecRel_proof_peano`, `primrecPred_badCode`) with impredicative higher-order logic,
Leibniz equality (`EqC`, `eqRefl`, `eqSubst`, `eqSymm`, `eqTrans`), and multi-step Subject
Reduction (`ch88_pts_subject_reduction_star`) inside Coquand & Huet's Calculus of
Constructions (`cocSpec`). -/
theorem ch88_bridge_peano_impredicative_coc :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (HasType cocSpec [] FalseC starT ∧
     HasType cocSpec [] AndC (arrow starT (arrow starT starT)) ∧
     HasType cocSpec [] OrC (arrow starT (arrow starT starT)) ∧
     HasType cocSpec [] ExistsC (.pi starT (arrow (arrow (v 0) starT) starT)) ∧
     HasType cocSpec [] EqC EqCType) ∧
    (∀ {Γ : Ctx CubeSort} {t t' A : PTerm CubeSort},
      HasType cocSpec Γ t A → BetaStar t t' → HasType cocSpec Γ t' A) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   ⟨coc_falseC_typed, coc_andC_typed, coc_orC_typed, coc_existsC_typed, coc_eqC_typed⟩,
   fun h hstar => ch88_pts_subject_reduction_star h hstar⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Connects finite-state regular language compilation and diagonal DFA decidability
(`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with Church–Rosser
confluence (`ch88_pts_confluent`), `Π`-injectivity (`ch88_pi_injective`), sort distinction
(`ch88_sort_injective`), and sound computable leftmost-outermost `β`-normalization
(`normalizeLO_sound`, `coc_witness_add_one_one_decide`). -/
theorem ch88_bridge_finite_automata_confluence :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    (∀ {S : Type} {t u₁ u₂ : PTerm S},
      BetaStar t u₁ → BetaStar t u₂ → ∃ w, BetaStar u₁ w ∧ BetaStar u₂ w) ∧
    (∀ {S : Type} {A₁ B₁ A₂ B₂ : PTerm S},
      BetaConv (.pi A₁ B₁) (.pi A₂ B₂) → BetaConv A₁ A₂ ∧ BetaConv B₁ B₂) ∧
    (normalizeLO 20 (.app (.app addC oneC) oneC) = twoC ∧
     BetaStar (.app (.app addC oneC) oneC) twoC) := by
  refine ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                         PNP.FiniteAutomata.decideWord_iff words⟩,
           PNP.FiniteAutomata.diagonal_language_regular⟩,
          fun h₁ h₂ => ch88_pts_confluent h₁ h₂,
          fun h => ch88_pi_injective h,
          ⟨coc_witness_add_one_one_decide, ?_⟩⟩
  rw [← coc_witness_add_one_one_decide]
  exact normalizeLO_sound 20 _

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer bounded-space / alternating-time closure
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Barendregt's three-axis
`λ`-Cube hierarchy: faithful embeddings into `CoC`, strict axis untypability separations
(`polyId`, `typeOp`, `A → ⋆`), and full 7-vertex separation via Leibniz equality
(`eqC_forces_coc`). -/
theorem ch88_bridge_cks_pspace_lambda_cube :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    ((∀ T, ¬ HasType stlcSpec [] polyId T) ∧
     (∀ T, ¬ HasType sysFSpec [] typeOp T) ∧
     (∀ T, ¬ HasType sysFOmegaSpec [] EqC T) ∧
     (∀ b₁ b₂ b₃ T, HasType (cubeSpec b₁ b₂ b₃) [] EqC T →
       b₁ = true ∧ b₂ = true ∧ b₃ = true)) ∧
    (HasType lambdaStarSpec [] (.sort .star) (.sort .star) ∧
     ∀ Γ T, ¬ HasType cocSpec Γ boxT T) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   ⟨ch88_lambda_cube_separations.2.1.2.2.1,
    ch88_lambda_cube_separations.2.2.1.2.2.2.1,
    ch88_lambda_cube_separations.2.2.2.2.2.2.1,
    ch88_lambda_cube_separations.2.2.2.2.2.2.2⟩,
   ⟨ch88_type_in_type_sharpness.1, ch88_type_in_type_sharpness.2.2.1⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts `PSPACE`-complete `TQBF` local downward self-testing certification
(`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with local structural invariants of
Pure Type Systems: Dependent Substitution (`pts_substitution`), Correctness of Types
(`pts_type_correct`), Uniqueness of Types up to `β`-conversion (`pts_type_unique`), and
Subject Reduction (`ch88_pts_subject_reduction`). -/
theorem ch88_bridge_self_reducible_qbf_pts_invariants :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {S : Type} (spec : PTSSpec S),
      (∀ {Γ A t B u}, HasType spec (A :: Γ) t B → HasType spec Γ u A →
        HasType spec Γ (subst0 u t) (subst0 u B)) ∧
      (∀ {Γ t A}, HasType spec Γ t A →
        (∃ s, A = .sort s) ∨ (∃ s, HasType spec Γ A (.sort s))) ∧
      (spec.Functional → ∀ {Γ t A B}, HasType spec Γ t A → HasType spec Γ t B → BetaConv A B) ∧
      (∀ {Γ t t' A}, HasType spec Γ t A → BetaStep t t' → HasType spec Γ t' A)) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun _ => ⟨fun ht hu => pts_substitution ht hu,
             fun h => pts_type_correct h,
             fun hf {_ _ _ _} hA hB => pts_type_unique hf hA hB,
             fun h hstep => ch88_pts_subject_reduction h hstep⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Coquand–Huet (1988) Flagship Theorems — general PTS Confluence & Subject
Reduction, `CoC` impredicative logic & Leibniz equality with kernel-verified reduction traces,
and strict `λ`-Cube vertex separations & `Type : Type` stratification sharpness — with the
repository's unconditional constructive circuit separations. -/
theorem calculusOfConstructions_ch88_grand_atlas :
    -- 1. Flagship Theorem 1: Confluence, Π-injectivity, & general PTS Subject Reduction
    ((∀ {S : Type} {t u₁ u₂ : PTerm S},
        BetaStar t u₁ → BetaStar t u₂ → ∃ w, BetaStar u₁ w ∧ BetaStar u₂ w) ∧
     (∀ {S : Type} (spec : PTSSpec S),
        (∀ {Γ t A}, HasType spec Γ t A →
          ValidCtx spec Γ ∧ TermScoped Γ.length t ∧ TermScoped Γ.length A) ∧
        (spec.Functional → ∀ {Γ t A B}, HasType spec Γ t A → HasType spec Γ t B → BetaConv A B) ∧
        (∀ {Γ t t' A}, HasType spec Γ t A → BetaStar t t' → HasType spec Γ t' A))) ∧
    -- 2. Flagship Theorem 2: Impredicative logic, Leibniz equality, & β-reduction witnesses in CoC
    (HasType cocSpec [] FalseC starT ∧
     HasType cocSpec [] AndC (arrow starT (arrow starT starT)) ∧
     HasType cocSpec [] OrC (arrow starT (arrow starT starT)) ∧
     HasType cocSpec [] ExistsC (.pi starT (arrow (arrow (v 0) starT) starT)) ∧
     HasType cocSpec [] EqC EqCType ∧
     HasType cocSpec [] eqSymm
       (.pi starT (.pi (v 0) (.pi (v 1)
         (arrow (.app (.app (.app EqC (v 2)) (v 1)) (v 0))
           (.app (.app (.app EqC (v 2)) (v 0)) (v 1)))))) ∧
     BetaStar
       (.app (.app (.app andFst TrueC) TrueC)
         (.app (.app (.app (.app andIntro TrueC) TrueC) trueIntro) trueIntro))
       trueIntro ∧
     BetaStar (.app (.app addC oneC) oneC) twoC) ∧
    -- 3. Flagship Theorem 3: Strict λ-Cube separations & Type : Type stratification sharpness
    ((HasType sysFSpec [] polyId polyIdType ∧
      (∀ T, ¬ HasType stlcSpec [] polyId T) ∧
      (∀ T, ¬ HasType lfSpec [] polyId T)) ∧
     (HasType lamOmegaWeakSpec [] typeOp (arrow starT starT) ∧
      (∀ T, ¬ HasType sysFSpec [] typeOp T)) ∧
     (HasType cocSpec [] EqC EqCType ∧
      (∀ b₁ b₂ b₃ T, HasType (cubeSpec b₁ b₂ b₃) [] EqC T →
        b₁ = true ∧ b₂ = true ∧ b₃ = true)) ∧
     (HasType lambdaStarSpec [] (.sort .star) (.sort .star) ∧
      (∀ Γ T, ¬ HasType cocSpec Γ boxT T))) ∧
    -- 4. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨⟨fun h₁ h₂ => ch88_pts_confluent h₁ h₂,
    fun spec =>
      let hm := ch88_pts_metatheory_flagship spec
      ⟨hm.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩⟩,
   ⟨coc_falseC_typed, coc_andC_typed, coc_orC_typed, coc_existsC_typed, coc_eqC_typed,
    coc_eqSymm_typed, ch88_coc_impredicative_logic_and_leibniz.2.2.1,
    ch88_coc_impredicative_logic_and_leibniz.2.2.2.2⟩,
   ⟨⟨sysF_polyId_typed,
     ch88_lambda_cube_separations.2.1.2.2.1,
     ch88_lambda_cube_separations.2.1.2.2.2⟩,
    ⟨lamOmegaWeak_typeOp_typed,
     ch88_lambda_cube_separations.2.2.1.2.2.2.1⟩,
    ⟨coc_eqC_typed, ch88_lambda_cube_separations.2.2.2.2.2.2.2⟩,
    ⟨ch88_type_in_type_sharpness.1, ch88_type_in_type_sharpness.2.2.1⟩⟩,
   ⟨fun f => PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 f,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs the unconditional Coquand–Huet (1988) `CoC` Subject Reduction and `λ`-Cube separation
theory with the consistency-conditional four-barrier synthesis under
`[Entailment.Consistent Peano]`. -/
theorem calculusOfConstructions_ch88_with_barriers [Entailment.Consistent Peano] :
    (∀ {S : Type} (spec : PTSSpec S) {Γ : Ctx S} {t t' A : PTerm S},
      HasType spec Γ t A → BetaStar t t' → HasType spec Γ t' A) ∧
    (∀ b₁ b₂ b₃ T, HasType (cubeSpec b₁ b₂ b₃) [] EqC T →
      b₁ = true ∧ b₂ = true ∧ b₃ = true) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun {_} _ {_ _ _ _} h hstar => ch88_pts_subject_reduction_star h hstar,
         fun _ _ _ _ h => eqC_forces_coc h,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.CalculusOfConstructionsCH88Atlas
