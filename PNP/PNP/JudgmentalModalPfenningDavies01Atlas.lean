/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PD01DualContextModalCore
import PNP.PD01PossibilityAndLaxCore
import PNP.PD01NormalizationKripkeSoundnessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Judgmental Reconstruction of Modal Logic (Pfenning & Davies 2001 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Frank Pfenning
and Rowan Davies's landmark reconstruction of intuitionistic modal logic (*A judgmental
reconstruction of modal logic*, *Mathematical Structures in Computer Science* **11**(4):511–540,
August 2001, `doi:10.1017/s0960129501003322`), together with five genuine structural bridges to
live modules in this repository's computability, automata, and complexity infrastructure:

1. **Dual-Context Intuitionistic `S4` Core (`PNP.PD01DualContextModalCore`):**
   - De Bruijn dual-context typing judgments `Δ ; Γ ⊢ M : A` (truth), `Δ ; Γ ⊢ E ÷ A`
     (possibility), and `Δ ; Γ ⊢ L : A lax` (lax truth) separating global validity hypotheses `Δ`
     from local truth hypotheses `Γ`.
   - Simultaneous weakening (`hasTy_ren`, `hasTy_weakenV`, `hasTy_weakenT`, `hasTy_weakenT_nil`),
     **Truth Substitution Principle (`truth_subst`)**, and **Validity Substitution Principle
     (`validity_subst`)**.
   - Characteristic `S4` axioms and rules as explicit well-typed terms: `K` (`axiomK_ty`), `T`
     (`axiomT_ty`), `4` (`axiom4_ty`), Necessitation (`necessitation_ty`), `□A → ◇A`
     (`boxToDia_ty`), `□A × ◇B → ◇(A × B)` (`boxStrengthDia_ty`), and `□(A → B) → ◇A → ◇B`
     (`diaK_ty`).
2. **Possibility, Lax Logic, Faithful `◇□` Embedding, Strong Monad, & Reduction
   (`PNP.PD01PossibilityAndLaxCore`):**
   - Exact possibility substitution (`poss_subst`) and lax substitution (`lax_subst`) with
     associativity (`substPoss_assoc`, `substLax_assoc`) and right identity laws.
   - **Pfenning–Davies §5.3 Faithful Embedding (`lax_embedding_faithful_truth`,
     `lax_embedding_faithful_lax`):** two-way provability equivalence translating standalone
     Propositional Lax Logic `◯A` into `◇□A*` in intuitionistic `S4`, proved via forward
     translation `laxToS4_ty` and forgetful collapse `s4ToLax_ty` with exact left inverse
     `s4ToLaxTy (laxToS4Ty A) = A`.
   - **Strong Monad Structure of `◯` (`lax_strong_monad_typing`, `lax_strong_monad_laws`):**
     well-typed `return`, `bind`, `join`, `map`, and tensorial `strength : A × ◯B → ◯(A × B)`
     together with operational reduction laws.
   - **Local Soundness (`β`), Local Completeness (`η`), Subject Reduction, & Confluence:**
     `local_soundness_and_completeness` for `→`, `□`, `◇`, `◯`; `subject_reduction_T/P/L`; and
     full Church–Rosser confluence (`stepT_confluent`, `hasTy_confluent`, `stepP_confluent`,
     `stepL_confluent`) via Takahashi's parallel reduction and complete development.
3. **Birelational Kripke Soundness, Sharpness Separations, & `λ^{□}` Strong Normalization
   (`PNP.PD01NormalizationKripkeSoundnessTheorem`):**
   - **Flagship Theorem 1 (Birelational Kripke Soundness & 6 Sharpness Separations):**
     `kripke_soundness_T/P/L`, full-system consistency (`full_system_consistent`), and explicit
     2-world countermodels refuting `A → □A`, `◇A → □◇A` (`S5`), `A ∨ ¬A`, `¬¬A → A`, `◯A → A`,
     and `A × ◇B → ◇(A × B)` (`kripke_non_provability_separations`).
   - **Flagship Theorem 2 (`λ^{□}` Strong Normalization, Canonical Forms, & Staged Computation):**
     constructive dual-context Tait/Girard reducibility proof (`fundamental_reducibility`,
     `lambdaBox_strong_normalization`), constructive normal-form existence via verified
     leftmost-outermost `stepOnce?` (`lambdaBox_exists_normal`), canonical closed forms and
     purely syntactic consistency (`lambdaBox_canonical_forms`), and `decide`-verified staged
     computation traces (`staged_computation_traces_rfl`, `staged_computation_traces_multistep`)
     including `K`/`T`/`4` and the Davies–Pfenning staged `stagedPow` generator.
4. **Five Live Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`, `quote_falsum_eq_thirteen`) with
     dual-context `IS4` substitution principles, `S4` Hilbert axioms (`K`, `T`, `4`,
     Necessitation), and full-system consistency.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Pairs finite-state regular decidability
     (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with finite
     2-world birelational Kripke countermodels certifying all six modal/intuitionistic
     non-provability separations.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs alternating-time/space closure and
     universal/existential game evaluation (`pspace_subset_npspace`, `aptime_compl`,
     `sigma_in_dspace`) with dual `□`/`◇` Kripke soundness, `λ^{□}` strong normalization, and
     Church–Rosser confluence.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing certification
     for `TQBF` (`passesQBFLocalTests_iff_correct`, `decodeQBF_sound`, `qbfWord_primrec`) with
     Pfenning–Davies local soundness/completeness (`β`/`η`), the two-way faithful `◯A ↦ ◇□A*`
     embedding, and the `◯` strong monad laws.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Pfenning–Davies (2001)
     reconstruction with constructive separations (`unconditional_constructive_separations_choice_free`),
     and under `[Entailment.Consistent Peano]` directly pairs intuitionistic `IS4` non-classicality
     (`⊬ A ∨ ¬A`, `⊬ ¬¬A → A`) with Friedman `Π₂⁰` conservativity and the `Heyting` double-negation
     unextractability gap (`Heyting ⊢ ∼∼(∃¹ ...)` yet `Heyting ⊬ ∃¹ ...`) plus the four
     relativization barriers (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Mechanizations:** Dual-context judgmental modal logic was developed by
  Frank Pfenning and Rowan Davies (MSCS 2001, `doi:10.1017/s0960129501003322`), building on
  Davies & Pfenning (2001 JACM staged computation), Fairtlough & Mendler (1997 lax logic), and
  Benton–Bierman–de Paiva (1998). Existing interactive-prover mechanizations of modal type
  theories and judgmental `IS4` include Coq, Agda, and Beluga developments by G. A. Kavvos,
  D. Gratzer, and J. Hu & B. Pientka. This four-module development provides a self-contained
  Lean 4 mechanization integrated with this repository's computability, automata, and complexity
  modules.
- **Scope Notes:**
  - All three core modules (`PD01DualContextModalCore`, `PD01PossibilityAndLaxCore`, and
    `PD01NormalizationKripkeSoundnessTheorem`) are completely constructive (requiring zero
    `Classical.choice` — only `propext` and `Quot.sound` if any).
  - Strong normalization and canonical closed forms (`lambdaBox_strong_normalization`,
    `lambdaBox_canonical_forms`) are proved for the staged `λ^{□}` fragment (`→, ×, ⊥, □`),
    matching Pfenning & Davies's staged computation calculus; Kripke soundness, consistency,
    subject reduction, local soundness/completeness, and Church–Rosser confluence are proved for
    the full unified calculus including `∨`, `◇`, and `◯`.

## References

- F. Pfenning and R. Davies, *A judgmental reconstruction of modal logic*, Mathematical Structures
  in Computer Science 11(4):511–540, August 2001, `doi:10.1017/s0960129501003322`.
- R. Davies and F. Pfenning, *A modal analysis of staged computation*, J. ACM 48(3):555–604,
  2001, `doi:10.1145/382780.382785`.
- M. Fairtlough and M. Mendler, *Propositional lax logic*, Information and Computation
  137(1):1–33, 1997.
- N. Benton, G. M. Bierman, and V. de Paiva, *Computational types from a logical perspective*,
  Journal of Functional Programming 8(2):177–193, 1998.
- G. M. Bierman and V. de Paiva, *On an intuitionistic modal logic*, Studia Logica 65:383–416,
  2000.
-/

namespace PNP.JudgmentalModalPfenningDavies01Atlas

open PNP.PD01DualContextModalCore
open PNP.PD01PossibilityAndLaxCore
open PNP.PD01NormalizationKripkeSoundnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive proof verification in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`, `quote_falsum_eq_thirteen`) with dual-context `IS4` structural
substitution principles (`truth_subst`, `validity_subst`), characteristic `S4` modal axioms
(`K`, `T`, `4`, Necessitation), and full-system consistency (`full_system_consistent`). -/
theorem pd01_bridge_peano_modal_proof_theory :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode ∧
     (⌜(⊥ : ArithmeticSentence)⌝ : Nat) = 13) ∧
    (∀ {Δ Γ : Ctx} {M N : Term} {A C : Ty},
      HasTy Δ Γ M A → HasTy Δ (A :: Γ) N C → HasTy Δ Γ (substTT M N) C) ∧
    (∀ {Δ Γ : Ctx} {M N : Term} {A C : Ty},
      HasTy Δ [] M A → HasTy (A :: Δ) Γ N C → HasTy Δ Γ (substVT M N) C) ∧
    (∀ (Δ Γ : Ctx) (A B : Ty),
      HasTy Δ Γ (axiomKTerm A B) (.arr (.box (.arr A B)) (.arr (.box A) (.box B))) ∧
      HasTy Δ Γ (axiomTTerm A) (.arr (.box A) A) ∧
      HasTy Δ Γ (axiom4Term A) (.arr (.box A) (.box (.box A)))) ∧
    (¬ ∃ M : Term, HasTy [] [] M .bot) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode,
    PNP.ComputablePeanoProof.quote_falsum_eq_thirteen⟩,
   pd01_s4_core_summary.1,
   pd01_s4_core_summary.2.1,
   pd01_s4_core_summary.2.2.2,
   full_system_consistent⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Pairs finite-state regular language compilation and diagonal DFA decidability
(`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with finite 2-world
birelational Kripke countermodels (`modalTwoWorldModel`, `intuitTwoWorldModel`) refuting
`A → □A`, `◇A → □◇A` (`S5`), `A ∨ ¬A`, `¬¬A → A`, `◯A → A`, and `A × ◇B → ◇(A × B)`. -/
theorem pd01_bridge_finite_automata_kripke_separations :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    ((∀ (K : KripkeModel) {M : Term} {A : Ty}, HasTy [] [] M A → ∀ w : K.W, K.forces w A) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.arr (.atom 0) (.box (.atom 0)))) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.arr (.dia (.atom 0)) (.box (.dia (.atom 0))))) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.sum (.atom 0) (.neg (.atom 0)))) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.arr (.neg (.neg (.atom 0))) (.atom 0))) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.arr (.lax (.atom 0)) (.atom 0))) ∧
     (¬ ∃ M : Term, HasTy [] [] M
       (.arr (.prod (.atom 0) (.dia (.atom 1))) (.dia (.prod (.atom 0) (.atom 1)))))) :=
  ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   ⟨fun K {_ _} h w => kripke_soundness_closed K h w,
    not_provable_truth_to_box,
    not_provable_s5_axiom,
    not_provable_lem,
    not_provable_dne,
    not_provable_lax_to_truth,
    not_provable_dia_strength⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs Chandra–Kozen–Stockmeyer bounded-space and alternating-time closure (`pspace_subset_npspace`,
`aptime_compl`, `sigma_in_dspace` universal/existential alternation) with dual-modality `IS4`
normalization (`lambdaBox_strong_normalization`, `lambdaBox_canonical_forms`), Church–Rosser
confluence (`hasTy_confluent`), and staged computation traces
(`staged_computation_traces_multistep`). -/
theorem pd01_bridge_cks_alternation_modal_normalization :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    ((∀ {Δ Γ : Ctx} {M : Term} {A : Ty}, HasTyBox Δ Γ M A → SN M) ∧
     (∀ {Δ Γ : Ctx} {M M₁ M₂ : Term} {A : Ty},
        HasTy Δ Γ M A → MultiStepT M M₁ → MultiStepT M M₂ →
          ∃ M₃, MultiStepT M₁ M₃ ∧ MultiStepT M₂ M₃) ∧
     (∀ {M : Term} {A : Ty}, HasTyBox [] [] M (.box A) →
        ∃ body, MultiStepT M (.box body) ∧ Normal (.box body))) ∧
    (MultiStepT (.app (stagedPow (.atom 0) 3) (.box (.vvar 0)))
      (.box (.lam (.atom 0) (.app (.vvar 0) (.app (.vvar 0) (.app (.vvar 0) (.tvar 0))))))) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   ⟨fun h => lambdaBox_strong_normalization h,
    fun ht h1 h2 => hasTy_confluent ht h1 h2,
    lambdaBox_canonical_forms.2.1⟩,
   staged_computation_traces_multistep.2.2.2.2⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs local downward self-testing certification for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with Pfenning–Davies local soundness/completeness (`β`/`η`), subject reduction,
the two-way faithful embedding of Propositional Lax Logic (`◯A`) into `IS4` (`◇□A*`), and the
strong monad structure of `◯` (`return`, `bind`, `strength`). -/
theorem pd01_bridge_self_reducible_local_soundness_lax_embedding :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    ((∀ (Γ : LaxCtx) (A : LaxTy),
        (∃ M, HasLaxOnlyTy Γ M A) ↔ (∃ N, HasTy (Γ.map laxToS4Ty) [] N (laxToS4Ty A))) ∧
     (∀ (Γ : LaxCtx) (A : LaxTy),
        (∃ E, HasLaxOnlyExpr Γ E A) ↔
          (∃ F, HasPoss (Γ.map laxToS4Ty) [] F (.box (laxToS4Ty A))))) ∧
    ((∀ (Δ Γ : Ctx) (A B : Ty),
        HasTy Δ Γ (laxReturnTerm A) (.arr A (.lax A)) ∧
        HasTy Δ Γ (laxBindTerm A B) (.arr (.lax A) (.arr (.arr A (.lax B)) (.lax B))) ∧
        HasTy Δ Γ (laxStrengthTerm A B) (.arr (.prod A (.lax B)) (.lax (.prod A B)))) ∧
     (∀ {Δ Γ : Ctx} {M M' : Term} {A : Ty}, HasTy Δ Γ M A → StepT M M' → HasTy Δ Γ M' A) ∧
     (∀ (M : Term), StepT (etaBox (.box M)) (.box M)) ∧
     (∀ (E : PossTerm), StepT (etaDia (.dia E)) (.dia E)) ∧
     (∀ (L : LaxTerm), StepT (etaLax (.val L)) (.val L))) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   ⟨lax_embedding_faithful_truth, lax_embedding_faithful_lax⟩,
   ⟨fun Δ Γ A B =>
      let hm := lax_strong_monad_typing Δ Γ A B
      ⟨hm.1, hm.2.1, hm.2.2.2.2⟩,
    fun h hs => subject_reduction_T h hs,
    local_soundness_and_completeness.2.2.2.2.2.1,
    local_soundness_and_completeness.2.2.2.2.2.2.1,
    local_soundness_and_completeness.2.2.2.2.2.2.2⟩⟩

/-- **Bridge 5a (Unconditional Constructive Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites the complete Pfenning–Davies (2001) judgmental modal logic formalization (dual-context
substitution, `S4` axioms, faithful `◯A ↦ ◇□A*` embedding, `◯` strong monad, subject reduction,
confluence, Kripke soundness and six non-provability separations, `λ^{□}` strong normalization,
canonical forms, and staged computation traces) with the repository's choice-free constructive
SAT and non-uniform circuit lower-bound core. -/
theorem judgmentalModal_pfenningDavies01_grand_atlas :
    -- 1. Dual-context substitution, Necessitation, & S4 axioms (K, T, 4)
    ((∀ {Δ Γ : Ctx} {M N : Term} {A C : Ty},
        HasTy Δ Γ M A → HasTy Δ (A :: Γ) N C → HasTy Δ Γ (substTT M N) C) ∧
     (∀ {Δ Γ : Ctx} {M N : Term} {A C : Ty},
        HasTy Δ [] M A → HasTy (A :: Δ) Γ N C → HasTy Δ Γ (substVT M N) C) ∧
     (∀ (Δ Γ : Ctx) (A B : Ty),
        HasTy Δ Γ (axiomKTerm A B) (.arr (.box (.arr A B)) (.arr (.box A) (.box B))) ∧
        HasTy Δ Γ (axiomTTerm A) (.arr (.box A) A) ∧
        HasTy Δ Γ (axiom4Term A) (.arr (.box A) (.box (.box A))))) ∧
    -- 2. Faithful Lax ↦ ◇□ embedding, strong monad, subject reduction, & confluence
    ((∀ (Γ : LaxCtx) (A : LaxTy),
        (∃ M, HasLaxOnlyTy Γ M A) ↔ (∃ N, HasTy (Γ.map laxToS4Ty) [] N (laxToS4Ty A))) ∧
     (∀ (Δ Γ : Ctx) (A B : Ty),
        HasTy Δ Γ (laxReturnTerm A) (.arr A (.lax A)) ∧
        HasTy Δ Γ (laxBindTerm A B) (.arr (.lax A) (.arr (.arr A (.lax B)) (.lax B))) ∧
        HasTy Δ Γ (laxStrengthTerm A B) (.arr (.prod A (.lax B)) (.lax (.prod A B)))) ∧
     (∀ {Δ Γ : Ctx} {M M' : Term} {A : Ty}, HasTy Δ Γ M A → StepT M M' → HasTy Δ Γ M' A) ∧
     (∀ {Δ Γ : Ctx} {M M₁ M₂ : Term} {A : Ty},
        HasTy Δ Γ M A → MultiStepT M M₁ → MultiStepT M M₂ →
          ∃ M₃, MultiStepT M₁ M₃ ∧ MultiStepT M₂ M₃)) ∧
    -- 3. Birelational Kripke soundness, consistency, & all six non-provability separations
    ((∀ (K : KripkeModel) {M : Term} {A : Ty}, HasTy [] [] M A → ∀ w : K.W, K.forces w A) ∧
     (¬ ∃ M : Term, HasTy [] [] M .bot) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.arr (.atom 0) (.box (.atom 0)))) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.arr (.dia (.atom 0)) (.box (.dia (.atom 0))))) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.sum (.atom 0) (.neg (.atom 0)))) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.arr (.neg (.neg (.atom 0))) (.atom 0))) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.arr (.lax (.atom 0)) (.atom 0))) ∧
     (¬ ∃ M : Term, HasTy [] [] M
       (.arr (.prod (.atom 0) (.dia (.atom 1))) (.dia (.prod (.atom 0) (.atom 1)))))) ∧
    -- 4. Strong normalization, canonical closed forms, & staged computation traces for λ^{□}
    ((∀ {Δ Γ : Ctx} {M : Term} {A : Ty}, HasTyBox Δ Γ M A → SN M) ∧
     (∀ {M : Term} {A : Ty}, HasTyBox [] [] M (.box A) →
        ∃ body, MultiStepT M (.box body) ∧ Normal (.box body)) ∧
     (¬ ∃ M : Term, HasTyBox [] [] M .bot) ∧
     (∀ (A : Ty) (n : Nat),
        HasTyBox [] [] (stagedPow A n) (.arr (.box (.arr A A)) (.box (.arr A A))))) ∧
    -- 5. Live GrandBarrierSynthesis choice-free constructive core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨pd01_s4_core_summary.1, pd01_s4_core_summary.2.1, pd01_s4_core_summary.2.2.2⟩,
   ⟨lax_embedding_faithful_truth,
    fun Δ Γ A B =>
      let hm := lax_strong_monad_typing Δ Γ A B
      ⟨hm.1, hm.2.1, hm.2.2.2.2⟩,
    fun h hs => subject_reduction_T h hs,
    fun ht h1 h2 => hasTy_confluent ht h1 h2⟩,
   ⟨fun K {_ _} h w => kripke_soundness_closed K h w,
    full_system_consistent, not_provable_truth_to_box, not_provable_s5_axiom,
    not_provable_lem, not_provable_dne, not_provable_lax_to_truth, not_provable_dia_strength⟩,
   ⟨fun h => lambdaBox_strong_normalization h,
    lambdaBox_canonical_forms.2.1,
    lambdaBox_canonical_forms.2.2.2,
    stagedPow_ty⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Bridge 5b (Intuitionistic Heyting–Peano Separation & Barriers —
`PNP.GrandBarrierSynthesis`):**
Under `[Entailment.Consistent Peano]`, directly juxtaposes our intuitionistic modal
non-classicality separations (`⊬ A ∨ ¬A`, `⊬ ¬¬A → A`) and consistency with the repository's
Friedman `Π₂⁰` conservativity theorem, Heyting double-negation witness unextractability
(`Heyting ⊢ ∼∼(∃¹ ...)` yet `Heyting ⊬ ∃¹ ...`), and the four relativization barriers. -/
theorem judgmentalModal_pfenningDavies01_heyting_and_barriers [Entailment.Consistent Peano] :
    ((¬ ∃ M : Term, HasTy [] [] M (.sum (.atom 0) (.neg (.atom 0)))) ∧
     (¬ ∃ M : Term, HasTy [] [] M (.arr (.neg (.neg (.atom 0))) (.atom 0))) ∧
     (¬ ∃ M : Term, HasTy [] [] M .bot)) ∧
    ((∀ (R : ArithmeticSemisentence 2),
        PNP.BoundedTranslation.Bounded R →
        ((Peano ⊢ ∀¹ (∃¹ R)) ↔
          (PNP.StandardRoot.Heyting ⊢
            ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R)))) ∧
     (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
     (PNP.StandardRoot.Heyting ⊬ ∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨not_provable_lem, not_provable_dne, full_system_consistent⟩,
         ⟨hpan.2.2.1.1, hpan.2.2.1.2.2.1, hpan.2.2.1.2.2.2⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.JudgmentalModalPfenningDavies01Atlas
