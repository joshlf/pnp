/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ACCL91LambdaSigmaSyntaxCore
import PNP.ACCL91SigmaConfluenceSNCore
import PNP.ACCL91BetaSimulationAndSharpnessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

set_option autoImplicit false

/-!
# Explicit Substitutions and the `λσ`-Calculus (Abadi–Cardelli–Curien–Lévy 1991 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Martín Abadi,
Luca Cardelli, Pierre-Louis Curien, and Jean-Jacques Lévy, *"Explicit substitutions"*,
*Journal of Functional Programming* **1**(4):375–416 (October 1991),
`doi:10.1017/s0956796800000186` (preliminary POPL 1990), together with five live structural
bridges across the repository's computability, automata, alternating/space-complexity,
self-reducibility, and barrier infrastructure:

1. **`λσ`-Calculus Syntax, Rewrite Systems, & Evaluator (`PNP.ACCL91LambdaSigmaSyntaxCore`):**
   - Mutually inductive `λσ`-terms `LTerm` (`one`, `app`, `lam`, `clos`) and explicit
     substitutions `LSubst` (`id`, `shift`, `cons`, `comp`).
   - Exact 10-rule `σ`-calculus (`VarId`, `VarCons`, `App`, `Abs`, `Clos`, `IdL`, `ShiftId`,
     `ShiftCons`, `Map`, `Ass`), extended `σ_SP`-calculus (`IdR`, `VarShift`, `SCons`) with
     explicit separation witness (`sigma_vs_sigmaSP_separation`), and full 11-rule `λσ`-calculus
     adding `Beta` (`(λ a) b → a[b · id]`).
   - Pure de Bruijn `λ`-terms `PureTerm`, capture-avoiding substitution (`substPure`, `subst0`),
     injective embedding (`embedPure`, `embedPure_inj`), exact `σ`-normal characterization
     (`sigmaNormalT_iff_isPureTerm`), and canonical meta-level evaluator (`evalSigma`, `evalSubst`,
     `nfSigma`) proved invariant under both `σ` and `σ_SP`.
2. **`σ`-Calculus Strong Normalization & Confluence (`PNP.ACCL91SigmaConfluenceSNCore`):**
   - **Flagship Theorem 1 (`SN_sigmaT`, `SN_sigmaS`, `sigmaRankT_strict_decrease`,
     `sigmaRankS_strict_decrease`):** unconditional strong normalization of `σ` via `λ`-depth
     stratification and combined reduction/subterm accessibility, closed-form exponential measure
     (`expWeightT` / `expWeightS`) strictly decreasing on `σ \ {Abs}`, and constructive `ℕ`-valued
     strict Lyapunov measures (`sigmaRankT`, `sigmaRankS`) decreasing on every single `σ`-step.
   - **Flagship Theorem 2 (`Confluent_sigmaT`, `Confluent_sigmaS`, `sigma_unique_pure_nf`,
     `sigmaConvT_iff_nfSigma_eq`):** explicit joinability of all 10 critical pairs (`WCR_sigmaT`,
     `WCR_sigmaS`), Newman's Lemma (`newman_lemma`), global confluence, unique pure `σ`-normal
     forms matching `embedPure (nfSigma a)`, and decidable `σ`-convertibility.
3. **`λσ ↔ λ_β` Simulation, Ground Confluence, & Sharpness
   (`PNP.ACCL91BetaSimulationAndSharpnessTheorem`):**
   - **Flagship Theorem 3 (`betaStep_simulated_by_lambdaSigma`,
     `lambdaSigmaStepT_projects_to_betaStar`, `lambdaSigmaStarT_embedPure_iff_betaStar`,
     `lambdaSigmaConvT_iff_betaConv`, `confluent_lambdaSigmaT`):** Takahashi parallel-reduction
     confluence of pure `λ_β` (`confluent_beta`), exact `1`-`Beta` + `σ*` simulation completeness,
     exact `nfSigma` projection soundness, equational equivalence, and Church–Rosser ground
     confluence of `λσ` via Hardin's interpretation method.
   - **Flagship Theorem 4 (`sigmaNoAss_not_WCR`, `sigmaNoAss_not_confluent`,
     `open_lambdaSigma_not_confluent`, `accl91_concrete_traces`):** omitting `Ass` breaks local
     and global confluence on `((1[↑])[↑])[↑]`; open `λσ` with metavariables breaks confluence on
     `((λ X) 1)[S]` reaching distinct normal forms `X[1[S] · S] ≠ X[1[S] · (S ∘ id)]`; plus
     kernel-checked `rfl` traces for Church `I`, `K`, `S`, `add 2 3 = 5`, and nested closure
     shifting `(λ 1)[↑]` and `(λ 1[↑])[↑]`.
4. **Five Live Structural Cross-Module Atlas Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs unconditional `σ`-termination, strict
     `ℕ`-valued reduction rank, unique pure normal forms, and decidable `σ`-convertibility with
     primitive-recursive Peano proof checking (`checkProofPeanoNat_primrec`,
     `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Injective encoding of boolean words into zero-rank
     `σ`-normal pure `λσ`-terms (`encodeBoolWordLTerm_inj`, `encodeBoolLTerm_sigma_normal`,
     `encodeBoolLTerm_rank_zero`) contrasted against DFA compilation and regular language
     recognition (`compile_accepts`, `decideWord_iff`, `list_language_regular`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs `λσ` ground confluence, exact
     simulation, and `Ass`-omission sharpness with Chandra–Kozen–Stockmeyer alternating-time and
     space simulations (`aptime_pspace_simulations`, `qbfATM_eval`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts local-to-global Newman/Hardin confluence
     certification (and its open-term boundary) with downward local-test certification for
     `PSPACE`-complete `TQBF` (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete ACCL (1991) `λσ` theory with
     the repository's unconditional constructive separation core (`accl91_grand_atlas_synthesis`)
     and consistency-conditional four-barrier synthesis (`accl91_four_barrier_bridge`).

## Prior Art Credit & Honest Scope Notes

- **Prior Art Credit:** Explicit substitutions and `λσ` were introduced by M. Abadi, L. Cardelli,
  P.-L. Curien, and J.-J. Lévy (POPL 1990; *JFP* **1**(4):375–416, 1991,
  `doi:10.1017/s0956796800000186`), building on Hardin & Laville (1986). Ground vs. open-term
  confluence was analyzed by T. Hardin (1992) and P.-L. Curien, T. Hardin, & J.-J. Lévy
  (*JACM* 1996); non-preservation of strong normalization (non-PSN) was shown by P.-A. Melliès
  (TLCA 1995); comprehensive surveys appear in D. Kesner (CSL 2007). Prior mechanizations of
  explicit substitution calculi exist across Coq, Agda, Isabelle/HOL, and Lean (notably the
  `Autosubst` and `Autosubst 2` frameworks).
- **Honest Scope Notes:**
  - *Closed/ground vs. open terms:* `SN_sigmaT`/`SN_sigmaS`, `Confluent_sigmaT`/`Confluent_sigmaS`,
    and `confluent_lambdaSigmaT` hold unconditionally on all ground `LTerm` and `LSubst` values
    (containing no term or substitution metavariables). As witnessed by
    `open_lambdaSigma_not_confluent`, adding metavariables breaks confluence of `λσ`.
  - *Non-PSN:* Unlike `σ` alone (which is unconditionally strongly normalizing), full `λσ` does
    not preserve strong normalization of `λ_β` (Melliès 1995); this development focuses on
    ACCL (1991)'s `σ`-SN, `σ`-confluence, `λσ ↔ λ_β` simulation, ground confluence via Hardin's
    method, and `Ass`/open-term sharpness.

## References

- M. Abadi, L. Cardelli, P.-L. Curien, and J.-J. Lévy, *Explicit substitutions*, *Journal of
  Functional Programming* **1**(4):375–416, October 1991, `doi:10.1017/s0956796800000186`.
- P.-L. Curien, T. Hardin, and J.-J. Lévy, *Confluence properties of weak and strong calculi of
  explicit substitutions*, *Journal of the ACM* **43**(2):362–397, 1996.
- P.-A. Melliès, *Typed `λ`-calculi with explicit substitutions may not terminate*, TLCA 1995,
  LNCS 902, pp. 328–334, 1995.
- D. Kesner, *The theory of calculi with explicit substitutions revisited*, CSL 2007, LNCS 4646,
  pp. 238–252, 2007.
- M. Takahashi, *Parallel reductions in `λ`-calculus*, *Information and Computation*
  **118**(1):120–127, 1995.
-/

namespace PNP.ExplicitSubstACCL91Atlas

open PNP.ACCL91LambdaSigmaSyntaxCore
open PNP.ACCL91SigmaConfluenceSNCore
open PNP.ACCL91BetaSimulationAndSharpnessTheorem
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  checkProofBlueprint checkProofBlueprint_eval_nat primrecRel_proof_peano)
open PNP.FiniteAutomata (compile_accepts decideWord decideWord_iff list_language_regular)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` (`σ`-Normalization & Peano Proof Checking) -/

/-- **Bridge 1 (`bridge_computable_peano_vs_explicit_subst`):**
Pairs unconditional strong normalization of ACCL's `σ`-calculus (`SN_sigmaT`), strict `ℕ`-valued
reduction height (`sigmaRankT_strict_decrease`), unique pure `σ`-normal forms
(`sigma_unique_pure_nf`), and decidable `σ`-convertibility (`sigmaConvT_iff_nfSigma_eq`) with
primitive-recursive Peano proof verification (`checkProofPeanoNat_primrec`,
`primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`). -/
theorem bridge_computable_peano_vs_explicit_subst :
    (∀ a : LTerm, SNT a) ∧
    (∀ {a a' : LTerm}, SigmaStepT a a' → sigmaRankT a' < sigmaRankT a) ∧
    (∀ a : LTerm,
      SigmaStarT a (embedPure (nfSigma a)) ∧
      IsPureTerm (embedPure (nfSigma a)) ∧
      SigmaNormalT (embedPure (nfSigma a))) ∧
    (∀ a b : LTerm, SigmaConvT a b ↔ nfSigma a = nfSigma b) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ d φ : Nat,
      checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ) :=
  ⟨SN_sigmaT,
   fun h => sigmaRankT_strict_decrease h,
   fun a => ⟨(sigma_unique_pure_nf a).1, (sigma_unique_pure_nf a).2.1,
     (sigma_unique_pure_nf a).2.2.1⟩,
   sigmaConvT_iff_nfSigma_eq,
   checkProofPeanoNat_primrec,
   primrecRel_proof_peano,
   checkProofBlueprint_eval_nat⟩

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (Finite-State DFA vs. `λσ` Terms) -/

/-- Encode a single boolean bit as a pure `σ`-normal `λσ` variable term
(`false ↦ 1`, `true ↦ 1[↑]`). -/
def encodeBoolLTerm (b : Bool) : LTerm :=
  embedPure (.var (if b then 1 else 0))

/-- Encode a boolean word `List Bool` as a list of pure `σ`-normal `λσ`-terms. -/
def encodeBoolWordLTerm (w : List Bool) : List LTerm :=
  w.map encodeBoolLTerm

/-- `encodeBoolWordLTerm` is injective on boolean words. -/
theorem encodeBoolWordLTerm_inj {w₁ w₂ : List Bool}
    (h : encodeBoolWordLTerm w₁ = encodeBoolWordLTerm w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons _ _ => simp [encodeBoolWordLTerm] at h
  | cons b₁ t₁ ih =>
      cases w₂ with
      | nil => simp [encodeBoolWordLTerm] at h
      | cons b₂ t₂ =>
          simp only [encodeBoolWordLTerm, List.map_cons, List.cons.injEq] at h
          have hb : b₁ = b₂ := by
            cases b₁ <;> cases b₂ <;> simp [encodeBoolLTerm, embedPure, embedVar] at h ⊢
          rw [hb, ih h.2]

/-- Every encoded boolean bit is already `σ`-normal and pure. -/
theorem encodeBoolLTerm_sigma_normal (b : Bool) :
    SigmaNormalT (encodeBoolLTerm b) ∧ IsPureTerm (encodeBoolLTerm b) :=
  ⟨embedPure_normalT _, isPureTerm_embedPure _⟩

/-- Every encoded boolean bit has `sigmaRankT = 0` (`0` `σ`-reduction steps remaining). -/
theorem encodeBoolLTerm_rank_zero (b : Bool) : sigmaRankT (encodeBoolLTerm b) = 0 := by
  unfold sigmaRankT
  rw [WellFounded.fix_eq]
  cases b <;> rfl

/-- **Bridge 2 (`bridge_finite_automata_vs_lambda_sigma`):**
Contrasts finite-state DFA compilation and regular language recognition
(`compile_accepts`, `decideWord_iff`, `list_language_regular`) with ACCL's `λσ`-calculus, where
ground boolean words embed injectively as zero-rank `σ`-normal pure terms while general terms
faithfully simulate full untyped `λ_β`-reduction (`lambdaSigmaStarT_embedPure_iff_betaStar`). -/
theorem bridge_finite_automata_vs_lambda_sigma :
    (∀ {w₁ w₂ : List Bool}, encodeBoolWordLTerm w₁ = encodeBoolWordLTerm w₂ → w₁ = w₂) ∧
    (∀ b : Bool, SigmaNormalT (encodeBoolLTerm b) ∧ sigmaRankT (encodeBoolLTerm b) = 0) ∧
    (∀ M N : PureTerm, LambdaSigmaStarT (embedPure M) (embedPure N) ↔ BetaStar M N) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      (PNP.FiniteAutomata.compile words).accepts input ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      decideWord words input = true ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)),
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = {w | w ∈ words}) :=
  ⟨encodeBoolWordLTerm_inj,
   fun b => ⟨(encodeBoolLTerm_sigma_normal b).1, encodeBoolLTerm_rank_zero b⟩,
   lambdaSigmaStarT_embedPure_iff_betaStar,
   compile_accepts,
   decideWord_iff,
   list_language_regular⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Confluence, Sharpness, & CKS) -/

/-- **Bridge 3 (`bridge_cks_pspace_vs_sigma_normalization_and_confluence`):**
Pairs exact `1`-`Beta`-plus-`σ*` simulation (`betaStep_simulated_by_lambdaSigma`), ground
Church–Rosser confluence of `λσ` (`confluent_lambdaSigmaT`), and associativity critical-pair
sharpness (`sigmaNoAss_not_WCR`, `sigmaNoAss_not_confluent`) with the Chandra–Kozen–Stockmeyer
bounded-space / alternating-time hierarchy (`aptime_pspace_simulations`, `qbfATM_eval`). -/
theorem bridge_cks_pspace_vs_sigma_normalization_and_confluence :
    (∀ {M N : PureTerm}, BetaStep M N →
      ∃ t : LTerm, LambdaSigmaStepT (embedPure M) t ∧ SigmaStarT t (embedPure N)) ∧
    (∀ {a b c : LTerm}, LambdaSigmaStarT a b → LambdaSigmaStarT a c →
      ∃ d : LTerm, LambdaSigmaStarT b d ∧ LambdaSigmaStarT c d) ∧
    (¬ WCR SigmaNoAssStepT ∧ ¬ Confluent SigmaNoAssStepT) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun h => betaStep_simulated_by_lambdaSigma h,
   fun hb hc => confluent_lambdaSigmaT hb hc,
   ⟨sigmaNoAss_not_WCR, sigmaNoAss_not_confluent⟩,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Local-to-Global Confluence vs. QBF Tests) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_vs_hardin_projection`):**
Contrasts two local-to-global certification principles:
1. In ACCL's `λσ`-calculus, local critical-pair joinability (`WCR_sigmaT`) and `σ`-termination
   certify global confluence, equational equivalence (`lambdaSigmaConvT_iff_betaConv`), and ground
   Hardin confluence (`confluent_lambdaSigmaT`), sharply bounded by open-term non-confluence
   (`open_lambdaSigma_not_confluent`);
2. In `PSPACE`-complete `TQBF` self-reducibility, passing all local downward self-reduction tests
   (`qbfLocalTest`) certifies global evaluation correctness (`passesQBFLocalTests_iff_correct`,
   `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_vs_hardin_projection :
    (Confluent SigmaStepT ∧ Confluent SigmaStepS) ∧
    (∀ a b : LTerm, LambdaSigmaConvT a b ↔ BetaConv (nfSigma a) (nfSigma b)) ∧
    ¬ Confluent OpenLambdaSigmaStepT ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨⟨Confluent_sigmaT, Confluent_sigmaS⟩,
   lambdaSigmaConvT_iff_betaConv,
   open_lambdaSigma_not_confluent,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`accl91_grand_atlas_synthesis`):**
Unites every flagship theorem of the Abadi–Cardelli–Curien–Lévy (1991) `λσ`-calculus formalization:
- Flagship Theorem 1: unconditional `σ` strong normalization (`SN_sigmaT`, `SN_sigmaS`) and strict
  `ℕ`-valued Lyapunov measure (`sigmaRankT_strict_decrease`, `sigmaRankS_strict_decrease`);
- Flagship Theorem 2: `σ` confluence (`Confluent_sigmaT`, `Confluent_sigmaS`), unique pure
  `σ`-normal forms (`sigma_unique_pure_nf`), and decidable `σ`-convertibility
  (`sigmaConvT_iff_nfSigma_eq`);
- Flagship Theorem 3: exact `λσ ↔ λ_β` simulation (`betaStep_simulated_by_lambdaSigma`,
  `lambdaSigmaStarT_embedPure_iff_betaStar`, `lambdaSigmaConvT_iff_betaConv`) and ground confluence
  via Hardin's method (`confluent_lambdaSigmaT`);
- Flagship Theorem 4: `Ass`-omission sharpness (`sigmaNoAss_not_WCR`, `sigmaNoAss_not_confluent`),
  open-term non-confluence sharpness (`open_lambdaSigma_not_confluent`), `σ` vs. `σ_SP` separation
  (`sigma_vs_sigmaSP_separation`), and kernel-verified concrete traces (`accl91_concrete_traces`)
with the repository's unconditional constructive separation core
(`unconditional_constructive_separations_choice_free`). -/
theorem accl91_grand_atlas_synthesis :
    -- (1) Flagship Theorem 1 (Strong Normalization of `σ` & Strict `ℕ`-Lyapunov Rank):
    ((∀ a : LTerm, SNT a) ∧
      (∀ s : LSubst, SNS s) ∧
      (∀ {a a' : LTerm}, SigmaStepT a a' → sigmaRankT a' < sigmaRankT a) ∧
      (∀ {s s' : LSubst}, SigmaStepS s s' → sigmaRankS s' < sigmaRankS s)) ∧
    -- (2) Flagship Theorem 2 (Confluence of `σ`, Unique Pure Normal Forms, & Convertibility):
    (Confluent SigmaStepT ∧
      Confluent SigmaStepS ∧
      (∀ a : LTerm,
        SigmaStarT a (embedPure (nfSigma a)) ∧
        IsPureTerm (embedPure (nfSigma a)) ∧
        SigmaNormalT (embedPure (nfSigma a)) ∧
        (∀ b, SigmaStarT a b → SigmaNormalT b → b = embedPure (nfSigma a))) ∧
      (∀ a b : LTerm, SigmaConvT a b ↔ nfSigma a = nfSigma b)) ∧
    -- (3) Flagship Theorem 3 (`λσ ↔ λ_β` Exact Simulation & Hardin Ground Confluence):
    ((∀ {M N : PureTerm}, BetaStep M N →
        ∃ t : LTerm, LambdaSigmaStepT (embedPure M) t ∧ SigmaStarT t (embedPure N)) ∧
      (∀ M N : PureTerm, LambdaSigmaStarT (embedPure M) (embedPure N) ↔ BetaStar M N) ∧
      (∀ a b : LTerm, LambdaSigmaConvT a b ↔ BetaConv (nfSigma a) (nfSigma b)) ∧
      (∀ {a b c : LTerm}, LambdaSigmaStarT a b → LambdaSigmaStarT a c →
        ∃ d : LTerm, LambdaSigmaStarT b d ∧ LambdaSigmaStarT c d)) ∧
    -- (4) Flagship Theorem 4 (Associativity, Open-Term, `σ_SP` Sharpness & Concrete Traces):
    (¬ WCR SigmaNoAssStepT ∧
      ¬ Confluent SigmaNoAssStepT ∧
      ¬ Confluent OpenLambdaSigmaStepT ∧
      (SigmaNormalS (.cons .one .shift) ∧ SigmaSPStepS (.cons .one .shift) .id) ∧
      (lsigEvalFuel 30 (.app (.app churchAddL (churchNatL 2)) (churchNatL 3)) = churchNatL 5 ∧
        LambdaSigmaStarT (.app (.app churchAddL (churchNatL 2)) (churchNatL 3)) (churchNatL 5) ∧
        nfSigma shiftBoundWitness = .lam (.var 0) ∧
        nfSigma shiftFreeWitness = .lam (.var 2))) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨SN_sigmaT, SN_sigmaS,
    fun h => sigmaRankT_strict_decrease h,
    fun h => sigmaRankS_strict_decrease h⟩,
   ⟨Confluent_sigmaT, Confluent_sigmaS, sigma_unique_pure_nf, sigmaConvT_iff_nfSigma_eq⟩,
   ⟨fun h => betaStep_simulated_by_lambdaSigma h,
    lambdaSigmaStarT_embedPure_iff_betaStar,
    lambdaSigmaConvT_iff_betaConv,
    fun hb hc => confluent_lambdaSigmaT hb hc⟩,
   ⟨sigmaNoAss_not_WCR,
    sigmaNoAss_not_confluent,
    open_lambdaSigma_not_confluent,
    sigma_vs_sigmaSP_separation,
    ⟨accl91_concrete_traces.2.2.2.1.1,
     accl91_concrete_traces.2.2.2.1.2,
     accl91_concrete_traces.2.2.2.2.1,
     accl91_concrete_traces.2.2.2.2.2.2.1⟩⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`accl91_four_barrier_bridge`):**
Pairs the ACCL (1991) `σ`-SN, `λσ ↔ λ_β` simulation equivalence, ground confluence, and sharpness
theorems with the repository's consistency-conditional four-barrier complexity synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem accl91_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ a : LTerm, SNT a) ∧
    (∀ M N : PureTerm, LambdaSigmaStarT (embedPure M) (embedPure N) ↔ BetaStar M N) ∧
    (∀ {a b c : LTerm}, LambdaSigmaStarT a b → LambdaSigmaStarT a c →
      ∃ d : LTerm, LambdaSigmaStarT b d ∧ LambdaSigmaStarT c d) ∧
    (¬ WCR SigmaNoAssStepT ∧ ¬ Confluent OpenLambdaSigmaStepT) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨SN_sigmaT,
   lambdaSigmaStarT_embedPure_iff_betaStar,
   fun hb hc => confluent_lambdaSigmaT hb hc,
   ⟨sigmaNoAss_not_WCR, open_lambdaSigma_not_confluent⟩,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.ExplicitSubstACCL91Atlas
