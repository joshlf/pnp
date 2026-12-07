/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CR36UntypedLambdaCore
import PNP.CR36ParallelReductionDiamondCore
import PNP.CR36ChurchRosserAndNormalFormTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Untyped Lambda Calculus & Church–Rosser Theorem (Church & Rosser 1936 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Alonzo Church and
J. Barkley Rosser, *"Some properties of conversion"*, *Transactions of the American Mathematical
Society* **39**(3):472–482 (May 1936), `doi:10.1090/s0002-9947-1936-1501858-0`, together with
Tait–Martin-Löf parallel reduction, Masako Takahashi's complete-development triangle and
standardization proofs (1995), Hindley–Rosen `β`/`η` commutation, and five live cross-module
bridges across the repository:

1. **De Bruijn Syntax, Reductions, Church Encodings, & Failure of One-Step Diamond
   (`PNP.CR36UntypedLambdaCore`):**
   - Concrete untyped `λ`-terms `LTerm` (`var`, `lam`, `app`), capture-avoiding `shift` /
     `unshift0`, parallel renaming `ren`, simultaneous substitution `subst`, single `β`-substitution
     `subst0`, and full algebraic substitution composition laws (`subst_comp`, `subst_subst0`).
   - Full non-deterministic one-step `β`-reduction (`BetaStep`), `η`-reduction (`EtaStep`),
     combined `β-η`-reduction (`BetaEtaStep`), reflexive-transitive closures (`BetaStar`,
     `EtaStar`, `BetaEtaStar`), conversions (`BetaConv`, `EtaConv`, `BetaEtaConv`), and
     decidable normal-form recognizers (`isBetaNF_iff`, `isBetaEtaNF_iff`).
   - Classic Church encodings (`churchTrue` = `K`, `churchFalse` = `KI`, `churchNum`,
     `churchAdd`, `churchMul`), Curry's fixed-point combinator `YComb` (`yComb_fixed_point_conv`),
     non-terminating `Omega` (`omega_no_betaNF`), and the concrete counterexample
     `(λ x. x x) ((λ y. y) z)` proving one-step `β`-reduction fails the Diamond Property
     (`betaStep_not_diamond`).
2. **Parallel Reduction, Takahashi Complete Development, & `β`/`β-η` Diamond
   (`PNP.CR36ParallelReductionDiamondCore`):**
   - Tait–Martin-Löf parallel `β`-reduction `ParBeta`, parallel substitution congruence
     (`parBeta_subst`), **Flagship Lemma 1 (Takahashi's Triangle Property, 1995):**
     `parBeta_completeDev` (`ParBeta t u → ParBeta u (completeDev t)`), yielding
     `parBeta_diamond` and `betaStep_confluent`.
   - Parallel `β-η`-reduction `ParBetaEta`, Takahashi's complete `β-η`-development
     `completeDevBetaEta`, `parBetaEta_completeDevBetaEta`, `parBetaEta_diamond`, and
     `betaEtaStep_confluent`.
   - Pure `η`-confluence (`etaStep_confluent`), exact `β`/`η` commutation (`beta_eta_commute`),
     and the abstract Hindley–Rosen Lemma (`hindley_rosen_lemma`,
     `betaEtaStep_confluent_via_hindley_rosen`).
3. **Church–Rosser (1936), Unique Normal Forms, Consistency, & Normal-Order Normalization
   (`PNP.CR36ChurchRosserAndNormalFormTheorem`):**
   - **Flagship Theorem 1 (`cr36_church_rosser_beta`, `cr36_church_rosser_beta_eta`):** full
     Church–Rosser and confluence for both `β` and `β-η`.
   - **Flagship Theorem 2 (`cr36_unique_normal_form`, `cr36_unique_beta_eta_normal_form`,
     `cr36_lambda_consistency`):** every `λ`-term has at most one `β`-normal form and at most one
     `β-η`-normal form; `K ≠_β KI`, `K ≠_{βη} KI`, and Church numerals are pairwise distinct
     under both `β`-conversion and `β-η`-conversion.
   - **Flagship Theorem 3 (`cr36_normal_order_normalization`,
     `weak_vs_strong_normalization_separation`):** full Curry–Feys–Takahashi Standardization and
     Leftmost-Outermost Normalization Guarantee (`BetaStar t n → IsBetaNF n → NormOrderStar t n`),
     paired with the Weak vs. Strong Normalization Separation on `(λ x. y) Ω`, plus
     kernel-verified concrete witnesses (`cr36_concrete_witnesses`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Contrasts the equational consistency of untyped
     `λ`-calculus (`cr36_lambda_consistency`, Church arithmetic `churchAdd_betaStar` /
     `churchMul_betaStar`) and its untyped recursion/divergence (`yComb_fixed_point_conv`,
     `omega_no_betaNF`) against primitive-recursive proof verification in Peano Arithmetic
     (`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Contrasts decidable finite-state language recognition
     (`FiniteAutomata.compile_accepts`, `decideWord_iff`, `list_language_regular`) with untyped
     `λ`-calculus evaluation, where confluence guarantees result-uniqueness for terminating
     functional programs while `YComb` and `Omega` introduce Turing-complete non-termination
     (`weak_vs_strong_normalization_separation`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs deterministic leftmost-outermost
     evaluation (`normOrderStep_deterministic`, `cr36_normal_order_normalization`) and `β`/`β-η`
     Church–Rosser confluence with the Chandra–Kozen–Stockmeyer alternating time / space
     hierarchy (`aptime_pspace_simulations`, `qbfATM_eval`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts Takahashi's one-step parallel diamond
     witness (`parBeta_completeDev`, `parBetaEta_completeDevBetaEta`) certifying global
     Church–Rosser confluence with downward local-test self-reducibility of `PSPACE`-complete
     `TQBF` (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis uniting all Church–Rosser
     (1936) landmarks with the repository's unconditional constructive separation core
     (`cr36_grand_atlas_synthesis`) and consistency-conditional four-barrier synthesis
     (`cr36_four_barrier_bridge`).

## Prior Art & Honest Scope Disclosure

- **Mathematical Foundations & Mechanized Prior Art:** The Church–Rosser theorem was originally
  proved by Alonzo Church and J. Barkley Rosser (1936) via residuals; the modern parallel-reduction
  proof is due to W. W. Tait and P. Martin-Löf, streamlined into the complete-development triangle
  and standardization proofs of Masako Takahashi (1995), with comprehensive exposition in H. P.
  Barendregt (*The Lambda Calculus: Its Syntax and Semantics*, 1984). Extensive prior
  mechanizations exist across proof assistants — including Coq's classic `Lambda` contribution
  (Gérard Huet, 1994, and later AutoSubst / `PLF` developments) and Isabelle/HOL's `Lambda`
  formalizations (Tobias Nipkow, *"More Church–Rosser Proofs (in Isabelle/HOL)"*, *JAR* 2001).
  Within this repository, general abstract rewriting theory (Newman's Lemma, strong confluence,
  Knuth–Bendix critical pairs, and orthogonal first-order TRSs) is formalized in
  `PNP.Huet80AbstractRewritingCore` and its companion Huet (1980) modules. The present four-module
  development provides a self-contained Lean 4 formalization specialized to the concrete de Bruijn
  untyped `λ`-calculus (`β`, `η`, `β-η`, Church encodings, `Y`/`Ω`, Takahashi triangle,
  Hindley–Rosen `β`/`η` commutation, and full leftmost-outermost standardization/normalization),
  integrated directly with the repository's arithmetic, automata, and complexity modules.
- **Scope Notes:**
  - Undecidability of `β`-equivalence (Scott–Curry theorem) and full Turing-machine ↔ `λ`-term
    bi-simulation are not duplicated here; Bridge 1 and Bridge 2 explicitly witness the structural
    mechanism (`YComb` fixed-point conversion `Y f =_β f (Y f)` and non-normalizing `Omega`
    alongside `cr36_lambda_consistency`) that powers Turing-complete untyped recursion.
  - `cr36_normal_order_normalization` establishes the exact Church–Rosser / Curry–Feys–Takahashi
    leftmost-outermost normalization guarantee for `β`-reduction; standardization for combined
    `β-η`-reduction and Böhm tree separability are left for future extensions.

## References

- A. Church and J. B. Rosser, *Some properties of conversion*, *Transactions of the American
  Mathematical Society* **39**(3):472–482, 1936, `doi:10.1090/s0002-9947-1936-1501858-0`.
- H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, Studies in Logic and the
  Foundations of Mathematics **103**, North-Holland, 1984.
- M. Takahashi, *Parallel reductions in `λ`-calculus*, *Information and Computation*
  **118**(1):120–127, 1995.
- T. Nipkow, *More Church–Rosser proofs (in Isabelle/HOL)*, *Journal of Automated Reasoning*
  **26**(1):51–66, 2001.
-/

namespace PNP.ChurchRosserLambdaCR36Atlas

open PNP.CR36UntypedLambdaCore
open PNP.CR36ParallelReductionDiamondCore
open PNP.CR36ChurchRosserAndNormalFormTheorem
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  checkProofBlueprint checkProofBlueprint_eval_nat primrecRel_proof_peano)
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff list_language_regular)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` (`λ`-Consistency, Arithmetic & PA) -/

/-- **Bridge 1 (`bridge_computable_peano_vs_lambda_calculus`):**
Pairs the consistency and Church arithmetic of the untyped `λ`-calculus (`cr36_lambda_consistency`,
`churchAdd_betaStar`, `churchMul_betaStar`, `yComb_fixed_point_conv`, `omega_no_betaNF`) with
primitive-recursive proof verification in Peano Arithmetic (`checkProofPeanoNat_primrec`,
`primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`), highlighting how confluence preserves
equational consistency (`K ≠_β KI`, distinct Church numerals) even in the presence of untyped
fixed-point recursion `Y` and divergence `Ω`. -/
theorem bridge_computable_peano_vs_lambda_calculus :
    (¬ BetaConv churchTrue churchFalse ∧
      (∀ m n : Nat, m ≠ n → ¬ BetaConv (churchNum m) (churchNum n))) ∧
    (∀ m n : Nat,
      BetaStar (.app (.app churchAdd (churchNum m)) (churchNum n)) (churchNum (m + n)) ∧
      BetaStar (.app (.app churchMul (churchNum m)) (churchNum n)) (churchNum (m * n))) ∧
    (∀ f : LTerm, BetaConv (.app YComb f) (.app f (.app YComb f))) ∧
    (¬ ∃ n, BetaStar Omega n ∧ IsBetaNF n) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ d φ : Nat,
      checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ) :=
  ⟨⟨cr36_lambda_consistency.1, cr36_lambda_consistency.2.2.1⟩,
   fun m n => ⟨churchAdd_betaStar m n, churchMul_betaStar m n⟩,
   yComb_fixed_point_conv,
   omega_no_betaNF,
   checkProofPeanoNat_primrec,
   primrecRel_proof_peano,
   checkProofBlueprint_eval_nat⟩

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (Finite-State Decidability vs. Untyped `λ`) -/

/-- Encoding a boolean word `List Bool` into a list of Church booleans `List LTerm` via
`churchBool`. -/
def encodeBoolWord (w : List Bool) : List LTerm :=
  w.map churchBool

/-- `encodeBoolWord` is injective because `churchTrue ≠ churchFalse` (and remains separated
modulo `BetaConv` by Church–Rosser consistency). -/
theorem encodeBoolWord_inj {w₁ w₂ : List Bool}
    (h : encodeBoolWord w₁ = encodeBoolWord w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp [encodeBoolWord] at h
  | cons b₁ t₁ ih =>
    cases w₂ with
    | nil => simp [encodeBoolWord] at h
    | cons b₂ t₂ =>
      simp only [encodeBoolWord, List.map_cons, List.cons.injEq] at h
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exact False.elim (churchTrue_ne_churchFalse h.1.symm)
        · exact False.elim (churchTrue_ne_churchFalse h.1)
        · rfl
      rw [hb, ih h.2]

/-- **Bridge 2 (`bridge_finite_automata_vs_untyped_lambda`):**
Contrasts always-terminating finite-state DFA compilation and word decision
(`FiniteAutomata.compile_accepts`, `decideWord_iff`, `list_language_regular`) against untyped
`λ`-calculus reduction, where Church–Rosser confluence guarantees unique normal forms when they
exist (`cr36_unique_normal_form`) while untyped recursion separates weak from strong
normalization (`weak_vs_strong_normalization_separation`, `omega_no_betaNF`). -/
theorem bridge_finite_automata_vs_untyped_lambda :
    (∀ {w₁ w₂ : List Bool}, encodeBoolWord w₁ = encodeBoolWord w₂ → w₁ = w₂) ∧
    (NormOrderStep constOmega (.var 0) ∧
      IsBetaNF (.var 0) ∧
      RightmostStep constOmega constOmega ∧
      (¬ ∃ n, ReflTrans RightmostStep constOmega n ∧ IsBetaNF n)) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      (compile words).accepts input ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      decideWord words input = true ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)),
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = {w | w ∈ words}) :=
  ⟨encodeBoolWord_inj,
   weak_vs_strong_normalization_separation,
   compile_accepts,
   decideWord_iff,
   list_language_regular⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Normal-Order Evaluation & CKS) -/

/-- **Bridge 3 (`bridge_cks_aptime_pspace_lambda`):**
Pairs deterministic normal-order reduction and the Church–Rosser Second Theorem
(`normOrderStep_deterministic`, `cr36_normal_order_normalization`, `cr36_church_rosser_beta`,
`cr36_church_rosser_beta_eta`) with the Chandra–Kozen–Stockmeyer `APTIME = PSPACE` alternation
hierarchy (`aptime_pspace_simulations`, `qbfATM_eval`). -/
theorem bridge_cks_aptime_pspace_lambda :
    (∀ {t u₁ u₂ : LTerm}, NormOrderStep t u₁ → NormOrderStep t u₂ → u₁ = u₂) ∧
    (∀ {t n : LTerm}, BetaStar t n → IsBetaNF n → NormOrderStar t n) ∧
    (Confluent BetaStep ∧ Confluent BetaEtaStep ∧ Commutes BetaStar EtaStar) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun h1 h2 => normOrderStep_deterministic h1 h2,
   fun h hnf => cr36_normal_order_normalization h hnf,
   ⟨betaStep_confluent, betaEtaStep_confluent, beta_eta_commute⟩,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Local Diamond vs. Local QBF Tests) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_takahashi_triangle`):**
Contrasts two local-to-global soundness certificates:
1. In the untyped `λ`-calculus, one-step `BetaStep` fails the Diamond Property
   (`betaStep_not_diamond`), yet Takahashi's single-step triangle property for `ParBeta` and
   `ParBetaEta` (`parBeta_completeDev`, `parBetaEta_completeDevBetaEta`) certifies global
   Church–Rosser confluence;
2. In `PSPACE`-complete `TQBF` self-reducibility, passing all local downward self-reduction tests
   (`qbfLocalTest`) certifies global evaluation correctness (`passesQBFLocalTests_iff_correct`,
   `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_takahashi_triangle :
    ¬ Diamond BetaStep ∧
    (∀ {t u : LTerm}, ParBeta t u → ParBeta u (completeDev t)) ∧
    (∀ {t u : LTerm}, ParBetaEta t u → ParBetaEta u (completeDevBetaEta t)) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨betaStep_not_diamond,
   fun h => parBeta_completeDev h,
   fun h => parBetaEta_completeDevBetaEta h,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`cr36_grand_atlas_synthesis`):**
Unites every flagship result of the Church–Rosser (1936) untyped `λ`-calculus formalization —
failure of one-step diamond, Takahashi complete-development triangles for `β` and `β-η`,
Hindley–Rosen `β`/`η` commutation, Church–Rosser for `β` and `β-η`, unique normal forms,
consistency (`K ≠_β KI`, pairwise distinct Church numerals), full normal-order normalization,
weak vs. strong normalization separation, `Y` fixed-point conversion, and concrete witnesses —
with the repository's unconditional constructive separation core
(`unconditional_constructive_separations_choice_free`). -/
theorem cr36_grand_atlas_synthesis :
    -- (1) One-Step Diamond Failure & Takahashi Parallel Diamonds (`β`, `β-η`, `β`/`η` Commutation):
    (¬ Diamond BetaStep ∧
      Diamond ParBeta ∧
      Diamond ParBetaEta ∧
      Commutes BetaStar EtaStar) ∧
    -- (2) Flagship Theorem 1 (Church–Rosser & Confluence for `β` and `β-η`):
    ((Confluent BetaStep ∧ ChurchRosser BetaStep) ∧
      (Confluent BetaEtaStep ∧ ChurchRosser BetaEtaStep)) ∧
    -- (3) Flagship Theorem 2 (Unique Normal Forms & Equational Consistency):
    ((∀ {n₁ n₂ : LTerm}, BetaConv n₁ n₂ → IsBetaNF n₁ → IsBetaNF n₂ → n₁ = n₂) ∧
      (∀ {n₁ n₂ : LTerm}, BetaEtaConv n₁ n₂ → IsBetaEtaNF n₁ → IsBetaEtaNF n₂ → n₁ = n₂) ∧
      (¬ BetaConv churchTrue churchFalse ∧
        ¬ BetaEtaConv churchTrue churchFalse ∧
        (∀ m n : Nat, m ≠ n → ¬ BetaConv (churchNum m) (churchNum n)) ∧
        (∀ m n : Nat, m ≠ n → ¬ BetaEtaConv (churchNum m) (churchNum n)))) ∧
    -- (4) Flagship Theorem 3 (Normal-Order Normalization, Weak vs. Strong, `Y`/`Ω`, & Witnesses):
    ((∀ {t n : LTerm}, BetaStar t n → IsBetaNF n → NormOrderStar t n) ∧
      (NormOrderStep constOmega (.var 0) ∧
        IsBetaNF (.var 0) ∧
        RightmostStep constOmega constOmega ∧
        (¬ ∃ n, ReflTrans RightmostStep constOmega n ∧ IsBetaNF n)) ∧
      (∀ f : LTerm, BetaConv (.app YComb f) (.app f (.app YComb f))) ∧
      (¬ ∃ n, BetaStar Omega n ∧ IsBetaNF n) ∧
      BetaStar (.app (.app churchAdd (churchNum 2)) (churchNum 3)) (churchNum 5)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨betaStep_not_diamond, parBeta_diamond, parBetaEta_diamond, beta_eta_commute⟩,
   ⟨cr36_beta_confluence_and_cr, cr36_beta_eta_confluence_and_cr⟩,
   ⟨fun h h1 h2 => cr36_unique_normal_form h h1 h2,
    fun h h1 h2 => cr36_unique_beta_eta_normal_form h h1 h2,
    cr36_lambda_consistency⟩,
   ⟨fun h hnf => cr36_normal_order_normalization h hnf,
    weak_vs_strong_normalization_separation,
    yComb_fixed_point_conv,
    omega_no_betaNF,
    cr36_concrete_witnesses.2.2.2.2.2.2.2.2.2.2.2⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`cr36_four_barrier_bridge`):**
Pairs the Church–Rosser (1936) confluence, consistency, and normal-order normalization theorems
with the repository's consistency-conditional four-barrier complexity synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem cr36_four_barrier_bridge [Entailment.Consistent Peano] :
    ChurchRosser BetaStep ∧
    ChurchRosser BetaEtaStep ∧
    ¬ BetaConv churchTrue churchFalse ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨cr36_beta_confluence_and_cr.2,
   cr36_beta_eta_confluence_and_cr.2,
   cr36_lambda_consistency.1,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.ChurchRosserLambdaCR36Atlas
