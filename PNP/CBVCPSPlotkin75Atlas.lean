/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Plotkin75CBVLambdaCore
import PNP.Plotkin75CPSTranslationCore
import PNP.Plotkin75SimulationIndifferenceTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Plotkin (1975) Call-by-Value Lambda Calculus, CPS Simulation & Evaluation-Order Indifference Atlas

This capstone atlas synthesizes the complete four-module formalization of Gordon D. Plotkin's
foundational paper *"Call-by-name, call-by-value and the `λ`-calculus"*, *Theoretical Computer
Science* **1**(2):125–159 (December 1975), `doi:10.1016/0304-3975(75)90017-1`, together with five
live cross-module bridges connecting `λ_v`, CPS translations, and evaluation-order indifference
directly to this repository's computability, automata, alternating-machine, self-reducibility,
and complexity-barrier infrastructure:

1. **Call-by-Value `λ_v` Core & Church–Rosser Confluence (`PNP.Plotkin75CBVLambdaCore`):**
   - Concrete de Bruijn untyped `λ`-calculus (`Term`) with decidable value predicate `IsVal`
     (variables and abstractions), capture-avoiding `ren`/`subst`/`subst0` algebra, full `λ_β`
     (`BetaStep`/`BetaStar`/`BetaConv`), full `λ_v` (`BetaVStep`/`BetaVStar`/`BetaVConv`),
     deterministic weak left-to-right CBV evaluator (`evalVStep`/`EvalVStep`/`EvalV`), and
     deterministic weak CBN evaluator (`evalNStep`/`EvalNStep`/`EvalN`).
   - **Flagship Theorem 1 (`plotkin75_lambda_v_confluent`, `plotkin75_lambda_v_church_rosser`,
     `plotkin75_lambda_v_unique_nf`, `plotkin75_lambda_v_consistent`):** Parallel `β_v`-reduction
     `ParBetaV`, parallel value-substitution `parBetaV_subst`, Takahashi complete `β_v`-development
     `completeDevV`, `parBetaV_diamond`, confluence and Church–Rosser of `λ_v`, unique
     `β_v`-normal forms, and equational consistency (`¬ BetaVConv trueTerm falseTerm`), alongside
     full `λ_β` confluence (`lambda_beta_confluent`).
2. **Plotkin's CBV & CBN CPS Translations and Colon Invariant (`PNP.Plotkin75CPSTranslationCore`):**
   - Call-by-value CPS translation `cpsV` / `psiV`, call-by-name CPS translation `cpsN` / `psiN`,
     value-substitution commutation (`cpsV_subst`, `cpsV_subst0`) vs. arbitrary-term substitution
     commutation (`cpsN_subst`, `cpsN_subst0`), and the syntactic CPS value-argument invariant
     `AllArgsVal` yielding step-for-step coincidence (`AllArgsVal.evalNStep_iff_evalVStep`,
     `AllArgsVal.evalN_iff_evalV`, `AllArgsVal.betaStep_iff_betaVStep`).
   - Administrative-reduction colon translations `colonV M K` and `colonN M K`, administrative
     bridges (`cpsV_app_to_colonV_evalV`, `cpsV_app_to_colonV_evalN`, `cpsN_app_to_colonN_evalV`,
     `cpsN_app_to_colonN_evalN`), and one-step colon simulation under both weak evaluators and
     full `λ_v` conversion (`colonV_sim_evalVStep_evalV`, `colonV_sim_evalVStep_evalN`,
     `colonN_sim_evalNStep_evalV`, `colonV_and_psiV_sim_betaVStep`).
3. **Simulation, Adequacy, Evaluation-Order Indifference & Sharpness
   (`PNP.Plotkin75SimulationIndifferenceTheorem`):**
   - **Flagship Theorem 2 (`plotkin75_cpsV_simulation_beta`, `plotkin75_cpsV_simulation_eval`,
     `plotkin75_cpsN_simulation_eval`, `plotkin75_cpsV_adequacy`, `plotkin75_cpsN_adequacy`):**
     Equational and operational simulation plus full bidirectional adequacy of both `cpsV` and
     `cpsN` on all closed terms.
   - **Flagship Theorem 3 (`plotkin75_indifference_theorem`, `plotkin75_indifference_general`):**
     For every closed term `M`, `app (cpsV M) idTerm` and `app (cpsN M) idTerm` produce the exact
     same results under weak CBN (`EvalN`) and weak CBV (`EvalV`), and coincide under full
     `BetaStar` and `BetaVStar`.
   - **Sharpness Separations & Concrete Traces (`plotkin75_cbv_cbn_termination_separation`,
     `plotkin75_lambda_v_vs_beta_separation`, `plotkin75_naive_subst_failure_without_cps`,
     `plotkin75_concrete_cps_traces`):** Strict CBV-vs.-CBN termination separation and CPS strategy
     flip on `(λx. λy. y) Ω`, strict `λ_v`-vs.-`λ_β` equational separation, failure of naive
     non-value substitution without CPS, and kernel-checked `decide` traces across `I`, `K I`,
     `((λx. x) (λy. y))`, Church numerals `0`/`1`/`2`, and `cpsN ((λx. λy. y) Ω)`.
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Encodes boolean symbols and words injectively into
     closed Church-boolean values (`encodeBoolTerm`, `encodeBoolWordTerm`), verifies their
     `AllArgsVal` evaluation-order invariance (`encodeBoolTerm_eval_indiff`,
     `encodeBoolTerm_cps_eval`), and connects `PNP.FiniteAutomata` word decision (`compile_accepts`,
     `decideWord_iff`, `list_language_regular`) with CPS-translated Church-boolean branching
     (`churchIfTerm`, `churchIf_eval_indiff`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs Plotkin's deterministic `EvalV`/`EvalN`
     reductions, `λ_v` Church–Rosser consistency (`plotkin75_lambda_v_consistent`), and CPS
     indifference with primitive-recursive Peano proof checking (`checkProofPeanoNat_primrec`,
     `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects eager-vs.-lazy evaluation strategy
     invariance via CPS (`plotkin75_indifference_theorem`, `plotkin75_cbv_cbn_termination_separation`)
     and `AllArgsVal` step-for-step coincidence with Chandra–Kozen–Stockmeyer bounded-space /
     alternating-time simulations (`aptime_pspace_simulations`, `qbfATM_eval`) via Church-boolean
     encoding of `evalQBF` results.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts local single-step colon-simulation
     invariants certifying global bidirectional CPS adequacy (`plotkin75_cpsV_adequacy`,
     `plotkin75_cpsN_adequacy`) and `λ_v`-vs.-`λ_β` equational separation against downward
     local-test certification for `PSPACE`-complete `TQBF` (`passesQBFLocalTests_iff_correct`,
     `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three Plotkin (1975) Flagship Theorems,
     sharpness separations, and concrete traces with the repository's unconditional constructive
     separation core (`plotkin75_grand_atlas_synthesis`) and consistency-conditional four-barrier
     synthesis (`plotkin75_four_barrier_bridge`).

## Prior Art Credit & Honest Scope Notes

- **Prior-Art Credit:** The call-by-value `λ_v`-calculus, its Church–Rosser theorem, the CBV/CBN
  CPS translations, the colon administrative-reduction invariant, and the Simulation and
  Indifference Theorems are due to G. D. Plotkin (*Theoretical Computer Science* **1**(2):125–159,
  December 1975, `doi:10.1016/0304-3975(75)90017-1`), building on continuation-passing
  transformations introduced by M. J. Fischer (1972) and J. C. Reynolds (1972). Subsequent
  refinements of administrative-free CPS and equational correspondences are due to O. Danvy and
  A. Filinski (1992) and A. Sabry and M. Felleisen (1992), and Takahashi's complete-development
  streamlining of Tait–Martin-Löf confluence is due to M. Takahashi (1995). Prior mechanizations
  of `λ_v`, Church–Rosser, and CPS simulation exist in Coq, Agda, Isabelle/HOL, and Lean.
- **Honest Scope Notes:**
  - *Pure untyped `λ_v` / `λ_n` without control operators:* This formalization covers the pure
    untyped `λ`-calculus (`var`, `lam`, `app`), full `λ_β` and `λ_v` reductions, deterministic
    weak CBV and CBN evaluators, and Plotkin's CBV and CBN CPS translations without `call/cc`,
    delimited continuations, or mutable state.
  - *No `η`-rule assumption:* `plotkin75_cpsV_simulation_beta` holds for pure `BetaVConv` without
    adding `η`-conversion; for `cpsN`, variables translate to bare variables (`cpsN (var n) = var n`),
    so exact operational simulation and adequacy (`plotkin75_cpsN_simulation_eval`,
    `plotkin75_cpsN_adequacy`) operate at the weak closed-term evaluation level `EvalN`, matching
    Plotkin (1975 §6).
  - *Administrative-colon simulation & indifference:* Both forward simulation and reverse
    adequacy (reflection) are proved via step-counted deterministic prefix cancellation on Plotkin's
    administrative-reduction colon translations (`colonV`, `colonN`), while evaluation-order
    indifference holds unconditionally for all terms via the syntactic `AllArgsVal` invariant.

## References

- G. D. Plotkin, *"Call-by-name, call-by-value and the `λ`-calculus"*, *Theoretical Computer
  Science* **1**(2):125–159, December 1975, `doi:10.1016/0304-3975(75)90017-1`.
- M. J. Fischer, *"Lambda calculus schemata"*, ACM Conference on Proving Assertions About Programs,
  1972.
- J. C. Reynolds, *"Definitional interpreters for higher-order programming languages"*, ACM Annual
  Conference, 1972.
- O. Danvy and A. Filinski, *"Representing control: a study of the CPS transformation"*,
  *Mathematical Structures in Computer Science* **2**(4):361–391, 1992.
- A. Sabry and M. Felleisen, *"Reasoning about programs in continuation-passing style"*, LFP 1992.
- M. Takahashi, *"Parallel reductions in `λ`-calculus"*, *Information and Computation*
  **118**(1):120–127, 1995.
-/

set_option autoImplicit false

namespace PNP.CBVCPSPlotkin75Atlas

open PNP.Plotkin75CBVLambdaCore
open PNP.Plotkin75CPSTranslationCore
open PNP.Plotkin75SimulationIndifferenceTheorem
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

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Church Booleans, CPS Indifference & DFAs) -/

/-- Encode a Boolean value as a closed Church-boolean `λ`-term (`true ↦ K`, `false ↦ K I`). -/
def encodeBoolTerm (b : Bool) : Term :=
  if b then trueTerm else falseTerm

/-- Encode a Boolean word `List Bool` as a list of closed Church-boolean `λ`-terms. -/
def encodeBoolWordTerm (w : List Bool) : List Term :=
  w.map encodeBoolTerm

/-- Church-boolean conditional application `((b t) e)`. -/
def churchIfTerm (b : Bool) (t e : Term) : Term :=
  .app (.app (encodeBoolTerm b) t) e

/-- Every Church-encoded Boolean is a closed value satisfying `AllArgsVal`. -/
theorem encodeBoolTerm_props (b : Bool) :
    Closed (encodeBoolTerm b) ∧ IsVal (encodeBoolTerm b) ∧ AllArgsVal (encodeBoolTerm b) := by
  cases b
  · exact ⟨closed_falseTerm, isVal_lam _, trivial⟩
  · exact ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 0), isVal_lam _, trivial⟩

/-- `encodeBoolTerm` is injective on `Bool` (and distinct Booleans are not even `λ_v`-convertible). -/
theorem encodeBoolTerm_inj {b₁ b₂ : Bool} (h : encodeBoolTerm b₁ = encodeBoolTerm b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [encodeBoolTerm, trueTerm, falseTerm] at h ⊢

/-- Distinct Church Booleans cannot be equated in `λ_v` (by Flagship Theorem 1 consistency). -/
theorem encodeBoolTerm_betaVConv_iff (b₁ b₂ : Bool) :
    BetaVConv (encodeBoolTerm b₁) (encodeBoolTerm b₂) ↔ b₁ = b₂ := by
  constructor
  · intro h
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (plotkin75_lambda_v_consistent h.symm)
    · exact False.elim (plotkin75_lambda_v_consistent h)
    · rfl
  · rintro rfl
    exact .refl _

/-- `encodeBoolWordTerm` is injective on Boolean words. -/
theorem encodeBoolWordTerm_inj {w₁ w₂ : List Bool}
    (h : encodeBoolWordTerm w₁ = encodeBoolWordTerm w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp [encodeBoolWordTerm] at h
  | cons b₁ t₁ ih =>
    cases w₂ with
    | nil => simp [encodeBoolWordTerm] at h
    | cons b₂ t₂ =>
      simp only [encodeBoolWordTerm, List.map_cons, List.cons.injEq] at h
      rw [encodeBoolTerm_inj h.1, ih h.2]

/-- Under both `cpsV` and `cpsN`, every encoded Boolean evaluates identically under weak CBV and
weak CBN to its translated value `psiV`/`psiN`. -/
theorem encodeBoolTerm_cps_eval (b : Bool) :
    EvalN (.app (cpsV (encodeBoolTerm b)) idTerm) (psiV (encodeBoolTerm b)) ∧
    EvalV (.app (cpsV (encodeBoolTerm b)) idTerm) (psiV (encodeBoolTerm b)) ∧
    EvalV (.app (cpsN (encodeBoolTerm b)) idTerm) (psiN (encodeBoolTerm b)) ∧
    EvalN (.app (cpsN (encodeBoolTerm b)) idTerm) (psiN (encodeBoolTerm b)) := by
  have hprops := encodeBoolTerm_props b
  have hV : EvalV (encodeBoolTerm b) (encodeBoolTerm b) := ⟨.refl _, hprops.2.1⟩
  have hN : EvalN (encodeBoolTerm b) (encodeBoolTerm b) := ⟨.refl _, hprops.2.1⟩
  have h1 := plotkin75_cpsV_simulation_eval hV
  have h2 := plotkin75_cpsN_simulation_eval hprops.1 hN
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Branching on a Church Boolean with two closed value branches evaluates identically under weak
CBV and weak CBN — and its CPS translation produces the selected branch's translated value under
both strategies. -/
theorem churchIf_eval_indiff (b : Bool) {v₁ v₂ : Term}
    (hc₁ : Closed v₁) (hv₁ : IsVal v₁) (hc₂ : Closed v₂) (hv₂ : IsVal v₂) :
    let branch := if b then v₁ else v₂
    EvalV (churchIfTerm b v₁ v₂) branch ∧
    EvalN (churchIfTerm b v₁ v₂) branch ∧
    EvalN (.app (cpsV (churchIfTerm b v₁ v₂)) idTerm) (psiV branch) ∧
    EvalV (.app (cpsN (churchIfTerm b v₁ v₂)) idTerm) (psiN branch) := by
  cases b
  · dsimp only [churchIfTerm, encodeBoolTerm, falseTerm]
    have hstep1V : EvalVStep (.app (.app (.lam (.lam (.var 0))) v₁) v₂)
        (.app (.lam (.var 0)) v₂) :=
      .appL (.betaV (.lam (.var 0)) v₁ hv₁)
    have hstep2V : EvalVStep (.app (.lam (.var 0)) v₂) v₂ :=
      .betaV (.var 0) v₂ hv₂
    have hEvalV : EvalV (.app (.app (.lam (.lam (.var 0))) v₁) v₂) v₂ :=
      ⟨.head hstep1V (.single hstep2V), hv₂⟩
    have hstep1N : EvalNStep (.app (.app (.lam (.lam (.var 0))) v₁) v₂)
        (.app (.lam (.var 0)) v₂) :=
      .appL (.betaN (.lam (.var 0)) v₁)
    have hstep2N : EvalNStep (.app (.lam (.var 0)) v₂) v₂ :=
      .betaN (.var 0) v₂
    have hEvalN : EvalN (.app (.app (.lam (.lam (.var 0))) v₁) v₂) v₂ :=
      ⟨.head hstep1N (.single hstep2N), hv₂⟩
    have hc : Closed (.app (.app (.lam (.lam (.var 0))) v₁) v₂) :=
      ⟨⟨closed_falseTerm, hc₁⟩, hc₂⟩
    exact ⟨hEvalV, hEvalN, (plotkin75_cpsV_simulation_eval hEvalV).1,
      (plotkin75_cpsN_simulation_eval hc hEvalN).1⟩
  · dsimp only [churchIfTerm, encodeBoolTerm, trueTerm]
    have hsub1 : subst0 v₁ (.lam (.var 1)) = .lam (shift1 v₁) := rfl
    have hsub2 : subst0 v₂ (shift1 v₁) = v₁ := subst0_shift1 v₂ v₁
    have hstep1V : EvalVStep (.app (.app (.lam (.lam (.var 1))) v₁) v₂)
        (.app (.lam (shift1 v₁)) v₂) := by
      rw [← hsub1]
      exact .appL (.betaV (.lam (.var 1)) v₁ hv₁)
    have hstep2V : EvalVStep (.app (.lam (shift1 v₁)) v₂) v₁ := by
      simpa [hsub2] using EvalVStep.betaV (shift1 v₁) v₂ hv₂
    have hEvalV : EvalV (.app (.app (.lam (.lam (.var 1))) v₁) v₂) v₁ :=
      ⟨.head hstep1V (.single hstep2V), hv₁⟩
    have hstep1N : EvalNStep (.app (.app (.lam (.lam (.var 1))) v₁) v₂)
        (.app (.lam (shift1 v₁)) v₂) := by
      rw [← hsub1]
      exact .appL (.betaN (.lam (.var 1)) v₁)
    have hstep2N : EvalNStep (.app (.lam (shift1 v₁)) v₂) v₁ := by
      simpa [hsub2] using EvalNStep.betaN (shift1 v₁) v₂
    have hEvalN : EvalN (.app (.app (.lam (.lam (.var 1))) v₁) v₂) v₁ :=
      ⟨.head hstep1N (.single hstep2N), hv₁⟩
    have hc : Closed (.app (.app (.lam (.lam (.var 1))) v₁) v₂) :=
      ⟨⟨Nat.succ_lt_succ (Nat.zero_lt_succ 0), hc₁⟩, hc₂⟩
    exact ⟨hEvalV, hEvalN, (plotkin75_cpsV_simulation_eval hEvalV).1,
      (plotkin75_cpsN_simulation_eval hc hEvalN).1⟩

/-- **Bridge 1 (`bridge_finite_automata_vs_plotkin75_cps`):**
Connects finite-state DFA recognition (`PNP.FiniteAutomata.compile_accepts`, `decideWord_iff`,
`list_language_regular`) with Plotkin's `λ_v` and CPS encodings: Boolean words embed injectively
into closed `AllArgsVal` Church-boolean terms, DFA decision outputs `decideWord words input` drive
evaluation-order-indifferent CPS branching (`churchIf_eval_indiff`), while general untyped
`λ`-terms exhibit strict CBV-vs.-CBN termination separation (`constIdOmega`). -/
theorem bridge_finite_automata_vs_plotkin75_cps :
    (∀ {w₁ w₂ : List Bool}, encodeBoolWordTerm w₁ = encodeBoolWordTerm w₂ → w₁ = w₂) ∧
    (∀ b₁ b₂ : Bool, BetaVConv (encodeBoolTerm b₁) (encodeBoolTerm b₂) ↔ b₁ = b₂) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      let res := encodeBoolTerm (decideWord words input)
      EvalN (.app (cpsV res) idTerm) (psiV res) ∧
      EvalV (.app (cpsN res) idTerm) (psiN res) ∧
      (decideWord words input = true ↔ input ∈ words)) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      (PNP.FiniteAutomata.compile words).accepts input ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)),
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = {w | w ∈ words}) := by
  refine ⟨encodeBoolWordTerm_inj, encodeBoolTerm_betaVConv_iff, ?_, compile_accepts,
    list_language_regular⟩
  intro words input
  have h := encodeBoolTerm_cps_eval (decideWord words input)
  exact ⟨h.1, h.2.2.1, decideWord_iff words input⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (`λ_v` Consistency & Peano Proofs) -/

/-- **Bridge 2 (`bridge_computable_peano_vs_plotkin75_lambda_v`):**
Pairs Plotkin's deterministic weak evaluators (`EvalV.det`, `EvalN.det`), `λ_v` Church–Rosser
confluence and equational consistency (`plotkin75_lambda_v_church_rosser`,
`plotkin75_lambda_v_consistent`), and CPS evaluation-order indifference
(`plotkin75_indifference_theorem`) with primitive-recursive proof checking in Peano Arithmetic
(`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`). -/
theorem bridge_computable_peano_vs_plotkin75_lambda_v :
    ChurchRosser BetaVStep ∧
    (¬ BetaVConv trueTerm falseTerm) ∧
    (∀ {M V₁ V₂ : Term}, EvalV M V₁ → EvalV M V₂ → V₁ = V₂) ∧
    (∀ {M V₁ V₂ : Term}, EvalN M V₁ → EvalN M V₂ → V₁ = V₂) ∧
    (∀ (M : Term), Closed M → ∀ W : Term,
      (EvalN (.app (cpsV M) idTerm) W ↔ EvalV (.app (cpsV M) idTerm) W) ∧
      (EvalN (.app (cpsN M) idTerm) W ↔ EvalV (.app (cpsN M) idTerm) W)) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ d φ : Nat,
      checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ) :=
  ⟨plotkin75_lambda_v_church_rosser,
   plotkin75_lambda_v_consistent,
   fun h₁ h₂ => EvalV.det h₁ h₂,
   fun h₁ h₂ => EvalN.det h₁ h₂,
   fun M hc W =>
     let h := plotkin75_indifference_theorem M hc W
     ⟨h.1, h.2.1⟩,
   checkProofPeanoNat_primrec,
   primrecRel_proof_peano,
   checkProofBlueprint_eval_nat⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (CPS Strategy Invariance & CKS) -/

/-- **Bridge 3 (`bridge_cks_pspace_vs_plotkin75_indifference`):**
Pairs Plotkin's syntactic `AllArgsVal` step-for-step strategy coincidence, full CPS
evaluation-order indifference (`plotkin75_indifference_theorem`), and the strict CBV-vs.-CBN
termination separation with CPS strategy flip (`plotkin75_cbv_cbn_termination_separation`) with
Chandra–Kozen–Stockmeyer bounded-space / alternating-time simulations
(`aptime_pspace_simulations`, `qbfATM_eval`) and Church-encoded `qbfATM` evaluation outputs. -/
theorem bridge_cks_pspace_vs_plotkin75_indifference :
    (∀ {M N : Term}, AllArgsVal M → (EvalNStep M N ↔ EvalVStep M N)) ∧
    (∀ (M : Term), Closed M → ∀ W : Term,
      (EvalN (.app (cpsV M) idTerm) W ↔ EvalV (.app (cpsV M) idTerm) W) ∧
      (EvalN (.app (cpsN M) idTerm) W ↔ EvalV (.app (cpsN M) idTerm) W) ∧
      (BetaStar (.app (cpsV M) idTerm) W ↔ BetaVStar (.app (cpsV M) idTerm) W) ∧
      (BetaStar (.app (cpsN M) idTerm) W ↔ BetaVStar (.app (cpsN M) idTerm) W)) ∧
    (EvalN constIdOmega idTerm ∧
      (¬ ∃ V, EvalV constIdOmega V) ∧
      EvalV (.app (cpsN constIdOmega) idTerm) (psiN idTerm) ∧
      (¬ ∃ W, EvalN (.app (cpsV constIdOmega) idTerm) W)) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      encodeBoolTerm (qbfATM.eval qs.length ⟨qs, f⟩) = encodeBoolTerm (evalQBF qs f) ∧
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun hM => hM.evalNStep_iff_evalVStep,
   plotkin75_indifference_theorem,
   plotkin75_cbv_cbn_termination_separation,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   fun qs f => ⟨congrArg encodeBoolTerm (qbfATM_eval qs f), qbfATM_eval qs f⟩⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Colon Adequacy vs. Local QBF Tests) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_vs_plotkin75_adequacy`):**
Contrasts two local-to-global operational certification theorems:
1. In Plotkin (1975 §6), local one-step administrative colon simulation (`colonV`, `colonN`) and
   deterministic step counting certify global bidirectional CBV and CBN CPS adequacy
   (`plotkin75_cpsV_adequacy`, `plotkin75_cpsN_adequacy`), full `λ_v`-to-`λ_β` equational
   simulation (`plotkin75_cpsV_simulation_beta`), and the strict `λ_v`-vs.-`λ_β` equational
   separation (`plotkin75_lambda_v_vs_beta_separation`);
2. In `PSPACE`-complete `TQBF` self-reducibility, passing all local downward self-reduction tests
   (`qbfLocalTest`) certifies global evaluation correctness (`passesQBFLocalTests_iff_correct`,
   `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_vs_plotkin75_adequacy :
    (∀ {M : Term}, Closed M → ∀ W : Term,
      (EvalN (.app (cpsV M) idTerm) W ↔ ∃ V, EvalV M V ∧ W = psiV V) ∧
      (EvalV (.app (cpsV M) idTerm) W ↔ ∃ V, EvalV M V ∧ W = psiV V)) ∧
    (∀ {M : Term}, Closed M → ∀ W : Term,
      (EvalV (.app (cpsN M) idTerm) W ↔ ∃ V, EvalN M V ∧ W = psiN V) ∧
      (EvalN (.app (cpsN M) idTerm) W ↔ ∃ V, EvalN M V ∧ W = psiN V)) ∧
    (∀ {M N : Term}, BetaVConv M N →
      BetaConv (cpsV M) (cpsV N) ∧ BetaVConv (cpsV M) (cpsV N)) ∧
    (BetaConv constIdOmega idTerm ∧ ¬ BetaVConv constIdOmega idTerm) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun hc W => plotkin75_cpsV_adequacy hc W,
   fun hc W => plotkin75_cpsN_adequacy hc W,
   fun h => plotkin75_cpsV_simulation_beta h,
   plotkin75_lambda_v_vs_beta_separation,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`plotkin75_grand_atlas_synthesis`):**
Unites every flagship theorem of the Plotkin (1975) call-by-value `λ_v` and CPS formalization —
Church–Rosser confluence, unique `β_v`-normal forms, and consistency of `λ_v` (Flagship Theorem 1),
CBV/CBN CPS equational & operational simulation and full closed-term adequacy (Flagship Theorem 2),
evaluation-order indifference (Flagship Theorem 3), all three sharpness separations, and concrete
kernel-checked traces — with the repository's unconditional constructive separation core
(`unconditional_constructive_separations_choice_free`). -/
theorem plotkin75_grand_atlas_synthesis :
    -- (1) Flagship Theorem 1 (Plotkin 1975 Theorem 1 — `λ_v` Church–Rosser & Consistency):
    (Confluent BetaVStep ∧
      ChurchRosser BetaVStep ∧
      (∀ {M N : Term}, BetaVConv M N →
        IsNormalForm BetaVStep M → IsNormalForm BetaVStep N → M = N) ∧
      ¬ BetaVConv trueTerm falseTerm) ∧
    -- (2) Flagship Theorem 2 (Plotkin 1975 §6 — CPS Equational/Operational Simulation & Adequacy):
    ((∀ {M N : Term}, BetaVConv M N →
        BetaConv (cpsV M) (cpsV N) ∧ BetaVConv (cpsV M) (cpsV N)) ∧
      (∀ {M V : Term}, EvalV M V →
        EvalN (.app (cpsV M) idTerm) (psiV V) ∧ EvalV (.app (cpsV M) idTerm) (psiV V)) ∧
      (∀ {M V : Term}, Closed M → EvalN M V →
        EvalV (.app (cpsN M) idTerm) (psiN V) ∧ EvalN (.app (cpsN M) idTerm) (psiN V)) ∧
      (∀ {M : Term}, Closed M → ∀ W : Term,
        (EvalN (.app (cpsV M) idTerm) W ↔ ∃ V, EvalV M V ∧ W = psiV V) ∧
        (EvalV (.app (cpsN M) idTerm) W ↔ ∃ V, EvalN M V ∧ W = psiN V))) ∧
    -- (3) Flagship Theorem 3 (Plotkin 1975 §6 — Evaluation-Order Indifference Theorem):
    (∀ (M : Term), Closed M → ∀ W : Term,
      (EvalN (.app (cpsV M) idTerm) W ↔ EvalV (.app (cpsV M) idTerm) W) ∧
      (EvalN (.app (cpsN M) idTerm) W ↔ EvalV (.app (cpsN M) idTerm) W) ∧
      (BetaStar (.app (cpsV M) idTerm) W ↔ BetaVStar (.app (cpsV M) idTerm) W) ∧
      (BetaStar (.app (cpsN M) idTerm) W ↔ BetaVStar (.app (cpsN M) idTerm) W)) ∧
    -- (4) Sharpness Separations (CBV-vs.-CBN, `λ_v`-vs.-`λ_β`, Naive Substitution Failure):
    ((EvalN constIdOmega idTerm ∧
        (¬ ∃ V, EvalV constIdOmega V) ∧
        EvalV (.app (cpsN constIdOmega) idTerm) (psiN idTerm) ∧
        (¬ ∃ W, EvalN (.app (cpsV constIdOmega) idTerm) W)) ∧
      (BetaConv constIdOmega idTerm ∧ ¬ BetaVConv constIdOmega idTerm) ∧
      (BetaVStep (.app idTerm (.var 0)) (.var 0) ∧
        BetaConv (subst0 omegaTerm (.app idTerm (.var 0))) (subst0 omegaTerm (.var 0)) ∧
        ¬ BetaVConv (subst0 omegaTerm (.app idTerm (.var 0))) (subst0 omegaTerm (.var 0)) ∧
        subst0 (psiV omegaTerm) (cpsV (.var 0)) ≠ cpsV (subst0 omegaTerm (.var 0)) ∧
        subst0 (cpsN omegaTerm) (cpsN (.var 0)) = cpsN (subst0 omegaTerm (.var 0)))) ∧
    -- (5) Kernel-Checked Concrete Traces (`I`, `((λx. x)(λy. y))`, `K I`, Church 0/1/2, `constIdOmega`):
    (evalVFuel 4 (.app (cpsV idTerm) idTerm) = psiV idTerm ∧
      evalNFuel 4 (.app (cpsV idTerm) idTerm) = psiV idTerm ∧
      evalVFuel 16 (.app (cpsV appKI) idTerm) = psiV (.lam idTerm) ∧
      evalNFuel 16 (.app (cpsV appKI) idTerm) = psiV (.lam idTerm) ∧
      evalVFuel 64 (.app (cpsV churchTwoAppIdId) idTerm) = psiV idTerm ∧
      evalNFuel 64 (.app (cpsN churchTwoAppIdId) idTerm) = psiN idTerm ∧
      evalVFuel 16 (.app (cpsN constIdOmega) idTerm) = psiN idTerm ∧
      evalNFuel 16 (.app (cpsN constIdOmega) idTerm) = psiN idTerm) ∧
    -- (6) Bridge to `PNP.GrandBarrierSynthesis` unconditional constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨plotkin75_lambda_v_confluent,
    plotkin75_lambda_v_church_rosser,
    fun h hM hN => plotkin75_lambda_v_unique_nf h hM hN,
    plotkin75_lambda_v_consistent⟩,
   ⟨fun h => plotkin75_cpsV_simulation_beta h,
    fun h => plotkin75_cpsV_simulation_eval h,
    fun hc h => plotkin75_cpsN_simulation_eval hc h,
    fun hc W => ⟨(plotkin75_cpsV_adequacy hc W).1, (plotkin75_cpsN_adequacy hc W).1⟩⟩,
   plotkin75_indifference_theorem,
   ⟨plotkin75_cbv_cbn_termination_separation,
    plotkin75_lambda_v_vs_beta_separation,
    plotkin75_naive_subst_failure_without_cps⟩,
   ⟨plotkin75_concrete_cps_traces.1.1,
    plotkin75_concrete_cps_traces.1.2.1,
    plotkin75_concrete_cps_traces.2.2.1.1,
    plotkin75_concrete_cps_traces.2.2.1.2.1,
    plotkin75_concrete_cps_traces.2.2.2.1.2.2.2.2.2.2.1,
    plotkin75_concrete_cps_traces.2.2.2.1.2.2.2.2.2.2.2.2.2,
    plotkin75_concrete_cps_traces.2.2.2.2.1,
    plotkin75_concrete_cps_traces.2.2.2.2.2⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`plotkin75_four_barrier_bridge`):**
Pairs Plotkin's `λ_v` Church–Rosser theorem, evaluation-order indifference theorem, and
CBV-vs.-CBN termination separation with the repository's consistency-conditional four-barrier
complexity synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem plotkin75_four_barrier_bridge [Entailment.Consistent Peano] :
    ChurchRosser BetaVStep ∧
    (∀ (M : Term), Closed M → ∀ W : Term,
      (EvalN (.app (cpsV M) idTerm) W ↔ EvalV (.app (cpsV M) idTerm) W) ∧
      (EvalN (.app (cpsN M) idTerm) W ↔ EvalV (.app (cpsN M) idTerm) W)) ∧
    (EvalN constIdOmega idTerm ∧ ¬ ∃ V, EvalV constIdOmega V) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨plotkin75_lambda_v_church_rosser,
   fun M hc W =>
     let h := plotkin75_indifference_theorem M hc W
     ⟨h.1, h.2.1⟩,
   ⟨plotkin75_cbv_cbn_termination_separation.1,
    plotkin75_cbv_cbn_termination_separation.2.1⟩,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.CBVCPSPlotkin75Atlas
