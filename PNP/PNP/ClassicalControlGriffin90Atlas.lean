/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Griffin90ClassicalControlCore
import PNP.Griffin90DoubleNegCPSCore
import PNP.Griffin90ControlSoundnessSeparationTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Formulae-as-Types Control Calculus & Five Cross-Module Bridges (Griffin 1990 Atlas)

This capstone atlas synthesizes the four-module Lean 4 formalization of Timothy G. Griffin,
*"A formulae-as-type notion of control"*, *Proceedings of the 17th ACM SIGPLAN-SIGACT
Symposium on Principles of Programming Languages (POPL '90)*, pp. 47–58 (January 1990),
`doi:10.1145/96709.96714`, together with five genuine structural bridges to live public
modules in the repository:

1. **Core Classical Control Calculus (`PNP.Griffin90ClassicalControlCore`):**
   - Simply-typed classical control calculus `λ_C` with `callcc` (Peirce's law), Felleisen's
     `ctrlC` (Double-Negation Elimination), `abort` (*ex falso*), delimited top-level prompt
     `#_R`, continuation-stack evaluation contexts `EvalCtx`, sound and complete computable
     stepper `cstepFn_iff`, determinism `cstep_deterministic`, and concrete combinators for
     Peirce, DNE, LEM, classical De Morgan, and contraposition.
2. **Double-Negation CPS Translation & Consistency (`PNP.Griffin90DoubleNegCPSCore`):**
   - Pure intuitionistic `STLC` (`SExpr`, `SHasType`, `SRed`, `SConv`), Plotkin–Griffin CBV
     double-negation CPS translation (`cpsTy`, `cpsExpr`), type preservation
     (`cpsExpr_type_preservation`), classical-to-intuitionistic operational simulation
     (`cps_simulates_cstep`, `cps_simulates_cstepStar`), and consistency of `λ_C`
     (`griffin90_lambdaC_consistent : ¬ ∃ e, HasType [] e .bot`).
3. **Type Soundness, Kripke Separation & Control Traces
   (`PNP.Griffin90ControlSoundnessSeparationTheorem`):**
   - Progress, preservation, and determinism (`griffin90_type_soundness`), strict
     type-inhabitation separation `STLC ⊊ λ_C` via 2-world and 3-world intuitionistic Kripke
     models (`griffin90_stlc_vs_lambdaC_separation`), and kernel-checked `rfl` traces for
     short-circuiting products, `LEM` backtracking, and `abort`/`topAbort` context discard
     (`griffin90_control_witnesses`).
4. **Five Live Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs unconditional propositional consistency
     of `λ_C` (via CPS into `STLC`) and computable `λ_C` evaluation with primitive-recursive
     classical `Peano` proof checking (`checkProofPeanoNat_iff`, `primrecRel_proof_peano`,
     `quote_falsum_eq_thirteen`, `checkProofPeanoNat_thirteen_iff`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Extracts finite-alphabet execution step-tag traces
     (`ControlStepTag`, `traceTags`) from verified `λ_C` control programs and compiles the
     trace language of short-circuiting, `LEM` backtracking, and `ctrlC`/`abort` discard into
     an explicit finite-state `DFA ControlStepTag` (`FiniteAutomata.compile`,
     `compile_accepts`, `list_language_regular`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Constructs a total, well-typed compiler
     `compileQBF : (qs : List Bool) → Formula qs.length → CExpr` translating every prenex
     `QBF` into a `callcc` short-circuiting `λ_C` control program (short-circuiting `∃` on
     `1` and `∀` on `0`), proves `HasType [] (compileQBF qs f) .nat` and exact operational
     agreement `CStepStar .nat (compileQBF qs f) (.natLit (if qbfATM.eval qs.length ⟨qs, f⟩ then 1 else 0))`
     with Chandra–Kozen–Stockmeyer's alternating machine `qbfATM`, and pairs this with
     `aptime_pspace_simulations`.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE` & `PNP.HeytingKleeneSlash`):** Connects our
     `λ_C` `compileQBF` control evaluator to `SelfReduciblePSPACE`'s Bellman local-test
     equivalence (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`) and directly
     contrasts Heyting Arithmetic's constructive Disjunction Property
     (`heyting_disjunction_property`) and consistency (`heyting_unprovable_falsum`) with
     `λ_C`'s classical `LEM` backtracking (`lemTerm`, `stlc_not_inhabits_lem`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Synthesizes the complete Griffin 1990
     control-type architecture with the repository's constructive core
     (`unconditional_constructive_separations_choice_free`) and four-barrier synthesis
     (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Mechanized Prior Art:** Classical Curry–Howard control calculi (`λ_C`, `λμ`, `call/cc`,
  and double-negation CPS translations) have substantial prior literature and mechanizations
  in Coq, Agda, and Lean (Griffin 1990; Felleisen et al. 1987; Murthy 1991; Harper, Duba &
  MacQueen 1993; Ariola & Herbelin 2003; Sørensen & Urzyczyn 2006).
- **Scope Notes:** `compileQBF` evaluates prenex `QBF` by recursive branching with `callcc`
  short-circuiting; it is an exact functional/operational bridge to `evalQBF` and `qbfATM`
  and does not claim polynomial-time `QBF` evaluation or any complexity-class separation.
-/

namespace PNP.ClassicalControlGriffin90Atlas

open PNP.Griffin90ClassicalControlCore
open PNP.Griffin90DoubleNegCPSCore
open PNP.Griffin90ControlSoundnessSeparationTheorem
open PNP.FiniteSearch (Formula)
open PNP.FiniteAutomata (wordDFA wordDFA_accepts compile compile_accepts list_language_regular)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.StandardRoot (Heyting)
open PNP.HeytingKleeneSlash (heyting_unprovable_falsum heyting_disjunction_property
  heyting_numerical_existence)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_iff
  quote_falsum_eq_thirteen checkProofPeanoNat_thirteen_iff primrecRel_proof_peano
  primrecPred_badCode)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` (Consistency & Proof Verification) -/

/-- **Bridge 1 (`bridge_computable_peano_proof_consistency`):**
Pairs Griffin's unconditional consistency of classical propositional `λ_C` (proved via
double-negation CPS translation into pure intuitionistic `STLC`) and computable `λ_C`
step verification with `ComputablePeanoProof`'s primitive-recursive classical `Peano`
proof recognizer (`checkProofPeanoNat_iff`, `quote_falsum_eq_thirteen`,
`checkProofPeanoNat_thirteen_iff`, `primrecRel_proof_peano`). -/
theorem bridge_computable_peano_proof_consistency :
    (¬ ∃ e : CExpr, HasType [] e .bot) ∧
    (∀ {Γ : Ctx} {e : CExpr} {A : CTy},
      HasType Γ e A → SHasType (cpsCtx Γ) (cpsExpr e) (cpsTy A).dneg) ∧
    (∀ (d φ : Nat), checkProofPeanoNat d φ = true ↔ Proof (V := Nat) Peano d φ) ∧
    ((⌜(⊥ : ArithmeticSentence)⌝ : Nat) = 13) ∧
    (∀ m : Nat, checkProofPeanoNat m 13 = true ↔ PNP.FiniteObstruction.badCode m) ∧
    PrimrecRel (Proof (V := Nat) Peano) :=
  ⟨griffin90_lambdaC_consistent,
   fun h => cpsExpr_type_preservation h,
   checkProofPeanoNat_iff,
   quote_falsum_eq_thirteen,
   checkProofPeanoNat_thirteen_iff,
   primrecRel_proof_peano⟩

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (Finite-State Control Trace Compilation) -/

/-- Finite alphabet of observable `λ_C` reduction-step kinds. -/
inductive ControlStepTag : Type
  | beta : ControlStepTag
  | add : ControlStepTag
  | mul : ControlStepTag
  | ifZero : ControlStepTag
  | proj : ControlStepTag
  | sumCase : ControlStepTag
  | callcc : ControlStepTag
  | ctrlC : ControlStepTag
  | topAbort : ControlStepTag
  deriving DecidableEq, Repr

/-- Classifies the active redex of a `λ_C` term into its `ControlStepTag`, if reducible. -/
def stepTagRedex : CExpr → Option ControlStepTag
  | .app (.lam _ _) v => if isVal v then some .beta else none
  | .add (.natLit _) (.natLit _) => some .add
  | .mul (.natLit _) (.natLit _) => some .mul
  | .ifZero (.natLit _) _ _ => some .ifZero
  | .fst (.pair v₁ v₂) => if isVal v₁ && isVal v₂ then some .proj else none
  | .snd (.pair v₁ v₂) => if isVal v₁ && isVal v₂ then some .proj else none
  | .case (.inl _ v) _ _ => if isVal v then some .sumCase else none
  | .case (.inr _ v) _ _ => if isVal v then some .sumCase else none
  | .callcc _ _ v => if isVal v then some .callcc else none
  | .ctrlC _ v => if isVal v then some .ctrlC else none
  | .topAbort _ _ => some .topAbort
  | _ => none

/-- Extracts the next `ControlStepTag` of `e`, returning `none` if `e` cannot step. -/
def stepTag (e : CExpr) : Option ControlStepTag :=
  match decomposeAux [] e with
  | none => none
  | some (_, r) => stepTagRedex r

/-- Records the list of `ControlStepTag`s taken during `cevalFuel R fuel e`. -/
def traceTags (R : CTy) : Nat → CExpr → List ControlStepTag
  | 0, _ => []
  | fuel + 1, e =>
      match stepTag e, cstepFn R e with
      | some tag, some e' => tag :: traceTags R fuel e'
      | _, _ => []

/-- Verified control step-tag trace of `shortCircuitBypassWitness`. -/
def shortCircuitTrace : List ControlStepTag :=
  traceTags .nat 20 shortCircuitBypassWitness

/-- Verified control step-tag trace of `lemBacktrackWitness`. -/
def lemBacktrackTrace : List ControlStepTag :=
  traceTags .nat 20 lemBacktrackWitness

/-- Verified control step-tag trace of `ctrlCAbortDiscardWitness`. -/
def ctrlCAbortTrace : List ControlStepTag :=
  traceTags .nat 20 ctrlCAbortDiscardWitness

/-- Finite suite of the three verified `λ_C` control traces. -/
def verifiedControlTraceSuite : List (List ControlStepTag) :=
  [shortCircuitTrace, lemBacktrackTrace, ctrlCAbortTrace]

/-- The short-circuit bypass trace invokes both `callcc` and `topAbort` without performing
either `add` or `mul` (proving inner arithmetic frames were never executed). -/
theorem shortCircuitTrace_signature :
    .callcc ∈ shortCircuitTrace ∧ .topAbort ∈ shortCircuitTrace ∧
    .add ∉ shortCircuitTrace ∧ .mul ∉ shortCircuitTrace := by
  decide

/-- The `LEM` backtracking trace invokes `callcc`, `sumCase`, `topAbort`, and finally `add`. -/
theorem lemBacktrackTrace_signature :
    .callcc ∈ lemBacktrackTrace ∧ .sumCase ∈ lemBacktrackTrace ∧
    .topAbort ∈ lemBacktrackTrace ∧ .add ∈ lemBacktrackTrace := by
  decide

/-- The `ctrlC` + `abort` trace invokes `ctrlC` and `topAbort` without performing `add`. -/
theorem ctrlCAbortTrace_signature :
    .ctrlC ∈ ctrlCAbortTrace ∧ .topAbort ∈ ctrlCAbortTrace ∧ .add ∉ ctrlCAbortTrace := by
  decide

/-- **Bridge 2 (`bridge_finite_automata_control_traces`):**
Compiles the three verified `λ_C` control execution traces (`shortCircuitTrace`,
`lemBacktrackTrace`, `ctrlCAbortTrace`) into explicit finite-state automata via
`FiniteAutomata.wordDFA` and `FiniteAutomata.compile`, certifying exact trace recognition
and regularity of the finite control-trace language. -/
theorem bridge_finite_automata_control_traces :
    (∀ w : List ControlStepTag,
      w ∈ (compile verifiedControlTraceSuite).accepts ↔
        w = shortCircuitTrace ∨ w = lemBacktrackTrace ∨ w = ctrlCAbortTrace) ∧
    (∀ w : List ControlStepTag,
      w ∈ (wordDFA lemBacktrackTrace).accepts ↔ w = lemBacktrackTrace) ∧
    (∃ (Q : Type) (_ : Fintype Q) (M : DFA ControlStepTag Q),
      M.accepts = {w | w ∈ verifiedControlTraceSuite}) := by
  refine ⟨fun w => ?_, fun w => wordDFA_accepts lemBacktrackTrace w,
    list_language_regular verifiedControlTraceSuite⟩
  rw [compile_accepts]
  simp [verifiedControlTraceSuite]

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (`callcc` QBF Compiler vs. `qbfATM`) -/

/-- Compiles a closed propositional formula `f : Formula 0` into a `λ_C` term evaluating to
`natLit 1` (`true`) or `natLit 0` (`false`). -/
def compileFormula0 : Formula 0 → CExpr
  | .var i => i.elim0
  | .falsum => .natLit 0
  | .conj f g => .ifZero (compileFormula0 f) (.natLit 0) (compileFormula0 g)
  | .neg f => .ifZero (compileFormula0 f) (.natLit 1) (.natLit 0)

/-- Compiles any prenex quantified Boolean formula `(qs, f)` into a short-circuiting `λ_C`
program using `callcc`:
- `∃` (`true :: qs`) short-circuits via `k 1` as soon as `f.restrict false` evaluates to `1`;
- `∀` (`false :: qs`) short-circuits via `k 0` as soon as `f.restrict false` evaluates to `0`. -/
def compileQBF : (qs : List Bool) → Formula qs.length → CExpr
  | [], f => compileFormula0 f
  | true :: qs, f =>
      .callcc .nat .nat
        (.lam (.arr .nat .nat)
          (.ifZero (compileQBF qs (f.restrict false))
            (compileQBF qs (f.restrict true))
            (.app (.var 0) (.natLit 1))))
  | false :: qs, f =>
      .callcc .nat .nat
        (.lam (.arr .nat .nat)
          (.ifZero (compileQBF qs (f.restrict false))
            (.app (.var 0) (.natLit 0))
            (compileQBF qs (f.restrict true))))

/-- `compileFormula0 f` is invariant under every renaming. -/
theorem rename_compileFormula0 (ρ : Nat → Nat) (f : Formula 0) :
    rename ρ (compileFormula0 f) = compileFormula0 f := by
  induction f with
  | var i => exact i.elim0
  | falsum => rfl
  | conj f g ihf ihg => simp [compileFormula0, rename, ihf, ihg]
  | neg f ih => simp [compileFormula0, rename, ih]

/-- `compileFormula0 f` is invariant under every parallel substitution. -/
theorem psubst_compileFormula0 (σ : Nat → CExpr) (f : Formula 0) :
    psubst σ (compileFormula0 f) = compileFormula0 f := by
  induction f with
  | var i => exact i.elim0
  | falsum => rfl
  | conj f g ihf ihg => simp [compileFormula0, psubst, ihf, ihg]
  | neg f ih => simp [compileFormula0, psubst, ih]

/-- `compileQBF qs f` is closed: invariant under every variable renaming. -/
theorem rename_compileQBF (ρ : Nat → Nat) :
    ∀ (qs : List Bool) (f : Formula qs.length), rename ρ (compileQBF qs f) = compileQBF qs f
  | [], f => rename_compileFormula0 ρ f
  | true :: qs, f => by
      simp [compileQBF, rename, liftRen, rename_compileQBF (liftRen ρ) qs]
  | false :: qs, f => by
      simp [compileQBF, rename, liftRen, rename_compileQBF (liftRen ρ) qs]

/-- `compileQBF qs f` is closed: invariant under every parallel substitution. -/
theorem psubst_compileQBF (σ : Nat → CExpr) :
    ∀ (qs : List Bool) (f : Formula qs.length), psubst σ (compileQBF qs f) = compileQBF qs f
  | [], f => psubst_compileFormula0 σ f
  | true :: qs, f => by
      simp [compileQBF, psubst, liftSub, psubst_compileQBF (liftSub σ) qs]
  | false :: qs, f => by
      simp [compileQBF, psubst, liftSub, psubst_compileQBF (liftSub σ) qs]

/-- `compileFormula0 f` has type `nat` in any typing context `Γ`. -/
theorem hasType_compileFormula0 (Γ : Ctx) (f : Formula 0) :
    HasType Γ (compileFormula0 f) .nat := by
  induction f with
  | var i => exact i.elim0
  | falsum => exact HasType.natLit 0
  | conj f g ihf ihg => exact HasType.ifZero ihf (HasType.natLit 0) ihg
  | neg f ih => exact HasType.ifZero ih (HasType.natLit 1) (HasType.natLit 0)

/-- `compileQBF qs f` has type `nat` in any typing context `Γ`. -/
theorem hasType_compileQBF :
    ∀ (Γ : Ctx) (qs : List Bool) (f : Formula qs.length), HasType Γ (compileQBF qs f) .nat
  | Γ, [], f => hasType_compileFormula0 Γ f
  | _, true :: qs, f =>
      HasType.callcc .nat .nat
        (HasType.lam
          (HasType.ifZero
            (hasType_compileQBF _ qs (f.restrict false))
            (hasType_compileQBF _ qs (f.restrict true))
            (HasType.app (HasType.var rfl) (HasType.natLit 1))))
  | _, false :: qs, f =>
      HasType.callcc .nat .nat
        (HasType.lam
          (HasType.ifZero
            (hasType_compileQBF _ qs (f.restrict false))
            (HasType.app (HasType.var rfl) (HasType.natLit 0))
            (hasType_compileQBF _ qs (f.restrict true))))

/-- Substituting `s` for variable `0` after shifting up by `1` recovers the original term. -/
private theorem psubst_subst0_rename_shift1 (s e : CExpr) :
    psubst (subst0 s) (rename (· + 1) e) = e := by
  suffices h : ∀ (σ : Nat → CExpr) (ρ : Nat → Nat) (e : CExpr),
      (∀ n, σ (ρ n) = .var n) → psubst σ (rename ρ e) = e by
    exact h (subst0 s) (· + 1) e (fun _ => rfl)
  intro σ ρ e
  induction e generalizing σ ρ with
  | var n => intro h; exact h n
  | natLit _ => intro _; rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
      intro h; simp [rename, psubst, ih₁ σ ρ h, ih₂ σ ρ h]
  | ifZero _ _ _ ih₀ ih₁ ih₂ =>
      intro h; simp [rename, psubst, ih₀ σ ρ h, ih₁ σ ρ h, ih₂ σ ρ h]
  | lam _ _ ih =>
      intro h; simp only [rename, psubst]; congr 1
      apply ih; intro n; cases n with
      | zero => rfl
      | succ k => simp [liftRen, liftSub, h k, rename]
  | fst _ ih | snd _ ih | inl _ _ ih | inr _ _ ih
  | abort _ _ ih | ctrlC _ _ ih | callcc _ _ _ ih | topAbort _ _ ih =>
      intro h; simp [rename, psubst, ih σ ρ h]
  | case _ _ _ ih ih₁ ih₂ =>
      intro h; simp only [rename, psubst]; congr 1
      · exact ih σ ρ h
      · apply ih₁; intro n; cases n with
        | zero => rfl
        | succ k => simp [liftRen, liftSub, h k, rename]
      · apply ih₂; intro n; cases n with
        | zero => rfl
        | succ k => simp [liftRen, liftSub, h k, rename]

/-- Substituting `s` for variable `0` into `fill (renameCtx (· + 1) E) (.var 0)` recovers
`fill E s`. -/
private theorem psubst_subst0_fill_renameCtx (s : CExpr) (E : EvalCtx) :
    psubst (subst0 s) (fill (renameCtx (· + 1) E) (.var 0)) = fill E s := by
  suffices h : ∀ (e : CExpr),
      psubst (subst0 s) (fill (renameCtx (· + 1) E) e) = fill E (psubst (subst0 s) e) from
    h (.var 0)
  induction E with
  | nil => intro _; rfl
  | cons f E ih =>
      intro e
      simp only [renameCtx, List.map_cons, fill]
      change psubst (subst0 s) (fill (renameCtx (· + 1) E) (plugFrame (renameFrame (· + 1) f) e)) = _
      rw [ih]
      congr 1
      cases f with
      | addL e₂ | addR e₂ | mulL e₂ | mulR e₂ | appL e₂ | appR e₂ | pairL e₂ | pairR e₂ =>
          simp [renameFrame, plugFrame, psubst, psubst_subst0_rename_shift1]
      | ifZero e₁ e₂ =>
          simp [renameFrame, plugFrame, psubst, psubst_subst0_rename_shift1]
      | fst | snd | inl _ | inr _ | abort _ | ctrlC _ | callcc _ _ =>
          rfl
      | case e₁ e₂ =>
          simp only [renameFrame, plugFrame, psubst]
          have hlift : ∀ t, psubst (liftSub (subst0 s)) (rename (liftRen (· + 1)) t) = t := by
            intro t
            have hgen : ∀ (σ : Nat → CExpr) (ρ : Nat → Nat) (u : CExpr),
                (∀ n, σ (ρ n) = .var n) → psubst σ (rename ρ u) = u := by
              intro σ ρ u
              induction u generalizing σ ρ with
              | var n => intro hg; exact hg n
              | natLit _ => intro _; rfl
              | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
                  intro hg; simp [rename, psubst, ih₁ σ ρ hg, ih₂ σ ρ hg]
              | ifZero _ _ _ ih₀ ih₁ ih₂ =>
                  intro hg; simp [rename, psubst, ih₀ σ ρ hg, ih₁ σ ρ hg, ih₂ σ ρ hg]
              | lam _ _ ihb =>
                  intro hg; simp only [rename, psubst]; congr 1
                  apply ihb; intro n; cases n with
                  | zero => rfl
                  | succ k => simp [liftRen, liftSub, hg k, rename]
              | fst _ ihb | snd _ ihb | inl _ _ ihb | inr _ _ ihb
              | abort _ _ ihb | ctrlC _ _ ihb | callcc _ _ _ ihb | topAbort _ _ ihb =>
                  intro hg; simp [rename, psubst, ihb σ ρ hg]
              | case _ _ _ ihb ih₁ ih₂ =>
                  intro hg; simp only [rename, psubst]; congr 1
                  · exact ihb σ ρ hg
                  · apply ih₁; intro n; cases n with
                    | zero => rfl
                    | succ k => simp [liftRen, liftSub, hg k, rename]
                  · apply ih₂; intro n; cases n with
                    | zero => rfl
                    | succ k => simp [liftRen, liftSub, hg k, rename]
            exact hgen _ _ t (fun n => by cases n <;> rfl)
          rw [hlift e₁, hlift e₂]

/-- Exact operational evaluation of `compileFormula0 f` inside any valid evaluation context `E`. -/
theorem eval_compileFormula0 (f : Formula 0) (E : EvalCtx) (hE : ValidCtx E) :
    CStepStar .nat (fill E (compileFormula0 f))
      (fill E (.natLit (if f.eval Fin.elim0 then 1 else 0))) := by
  induction f generalizing E with
  | var i => exact i.elim0
  | falsum => exact CStepStar.refl _
  | conj f g ihf ihg =>
      have h1 : CStepStar .nat (fill (.ifZero (.natLit 0) (compileFormula0 g) :: E) (compileFormula0 f))
          (fill (.ifZero (.natLit 0) (compileFormula0 g) :: E)
            (.natLit (if f.eval Fin.elim0 then 1 else 0))) :=
        ihf _ (validCtx_cons (f := .ifZero _ _) trivial hE)
      cases hf : f.eval Fin.elim0 with
      | false =>
          rw [hf] at h1
          simp only [Formula.eval, hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact h1.trans (CStepStar.single (CStep.ifZeroZ _ _ hE))
      | true =>
          rw [hf] at h1
          refine h1.trans (CStepStar.step (CStep.ifZeroS 0 _ _ hE) ?_)
          simpa [Formula.eval, hf] using ihg E hE
  | neg f ih =>
      have h1 : CStepStar .nat (fill (.ifZero (.natLit 1) (.natLit 0) :: E) (compileFormula0 f))
          (fill (.ifZero (.natLit 1) (.natLit 0) :: E)
            (.natLit (if f.eval Fin.elim0 then 1 else 0))) :=
        ih _ (validCtx_cons (f := .ifZero _ _) trivial hE)
      cases hf : f.eval Fin.elim0 with
      | false =>
          rw [hf] at h1
          simp only [Formula.eval, hf, Bool.not_false, ↓reduceIte]
          exact h1.trans (CStepStar.single (CStep.ifZeroZ _ _ hE))
      | true =>
          rw [hf] at h1
          simp only [Formula.eval, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact h1.trans (CStepStar.single (CStep.ifZeroS 0 _ _ hE))

/-- Exact operational evaluation of `compileQBF qs f` inside any valid evaluation context `E`,
short-circuiting `∃` on `1` and `∀` on `0` via `callcc` + `topAbort`. -/
theorem eval_compileQBF_in_ctx :
    ∀ (qs : List Bool) (f : Formula qs.length) (E : EvalCtx), ValidCtx E →
      CStepStar .nat (fill E (compileQBF qs f))
        (fill E (.natLit (if evalQBF qs f then 1 else 0)))
  | [], f, E, hE => eval_compileFormula0 f E hE
  | true :: qs, f, E, hE => by
      let kfn := CExpr.lam .nat (.topAbort .nat (fill (renameCtx (· + 1) E) (.var 0)))
      have hkval : IsVal kfn := IsVal.lam _ _
      have s1 : CStep .nat (fill E (compileQBF (true :: qs) f))
          (fill E (.app (.lam (.arr .nat .nat)
            (.ifZero (compileQBF qs (f.restrict false))
              (compileQBF qs (f.restrict true))
              (.app (.var 0) (.natLit 1)))) kfn)) :=
        CStep.callcc hE (IsVal.lam _ _)
      have s2 : CStep .nat
          (fill E (.app (.lam (.arr .nat .nat)
            (.ifZero (compileQBF qs (f.restrict false))
              (compileQBF qs (f.restrict true))
              (.app (.var 0) (.natLit 1)))) kfn))
          (fill E (.ifZero (compileQBF qs (f.restrict false))
            (compileQBF qs (f.restrict true))
            (.app kfn (.natLit 1)))) := by
        have hsub : psubst (subst0 kfn)
            (.ifZero (compileQBF qs (f.restrict false))
              (compileQBF qs (f.restrict true))
              (.app (.var 0) (.natLit 1))) =
            .ifZero (compileQBF qs (f.restrict false))
              (compileQBF qs (f.restrict true))
              (.app kfn (.natLit 1)) := by
          simp [psubst, subst0, psubst_compileQBF]
        rw [← hsub]
        exact CStep.beta hE hkval
      have s3 := eval_compileQBF_in_ctx qs (f.restrict false)
        (.ifZero (compileQBF qs (f.restrict true)) (.app kfn (.natLit 1)) :: E)
        (validCtx_cons (f := .ifZero _ _) trivial hE)
      cases h0 : evalQBF qs (f.restrict false) with
      | false =>
          rw [h0] at s3
          have s4 : CStep .nat
              (fill E (.ifZero (.natLit 0) (compileQBF qs (f.restrict true)) (.app kfn (.natLit 1))))
              (fill E (compileQBF qs (f.restrict true))) :=
            CStep.ifZeroZ _ _ hE
          have s5 := eval_compileQBF_in_ctx qs (f.restrict true) E hE
          have hfin : evalQBF (true :: qs) f = evalQBF qs (f.restrict true) := by
            simp [evalQBF, h0]
          rw [hfin]
          exact CStepStar.step s1 (CStepStar.step s2 (s3.trans (CStepStar.step s4 s5)))
      | true =>
          rw [h0] at s3
          have s4 : CStep .nat
              (fill E (.ifZero (.natLit 1) (compileQBF qs (f.restrict true)) (.app kfn (.natLit 1))))
              (fill E (.app kfn (.natLit 1))) :=
            CStep.ifZeroS 0 _ _ hE
          have s5 : CStep .nat (fill E (.app kfn (.natLit 1)))
              (fill E (.topAbort .nat (fill E (.natLit 1)))) := by
            have hsub : psubst (subst0 (.natLit 1))
                (.topAbort .nat (fill (renameCtx (· + 1) E) (.var 0))) =
                .topAbort .nat (fill E (.natLit 1)) := by
              simp only [psubst, psubst_subst0_fill_renameCtx]
            rw [← hsub]
            exact CStep.beta hE (IsVal.natLit 1)
          have s6 : CStep .nat (fill E (.topAbort .nat (fill E (.natLit 1))))
              (fill E (.natLit 1)) :=
            CStep.topAbort .nat _ hE
          have hfin : evalQBF (true :: qs) f = true := by simp [evalQBF, h0]
          rw [hfin]
          exact CStepStar.step s1
            (CStepStar.step s2
              (s3.trans (CStepStar.step s4 (CStepStar.step s5 (CStepStar.single s6)))))
  | false :: qs, f, E, hE => by
      let kfn := CExpr.lam .nat (.topAbort .nat (fill (renameCtx (· + 1) E) (.var 0)))
      have hkval : IsVal kfn := IsVal.lam _ _
      have s1 : CStep .nat (fill E (compileQBF (false :: qs) f))
          (fill E (.app (.lam (.arr .nat .nat)
            (.ifZero (compileQBF qs (f.restrict false))
              (.app (.var 0) (.natLit 0))
              (compileQBF qs (f.restrict true)))) kfn)) :=
        CStep.callcc hE (IsVal.lam _ _)
      have s2 : CStep .nat
          (fill E (.app (.lam (.arr .nat .nat)
            (.ifZero (compileQBF qs (f.restrict false))
              (.app (.var 0) (.natLit 0))
              (compileQBF qs (f.restrict true)))) kfn))
          (fill E (.ifZero (compileQBF qs (f.restrict false))
            (.app kfn (.natLit 0))
            (compileQBF qs (f.restrict true)))) := by
        have hsub : psubst (subst0 kfn)
            (.ifZero (compileQBF qs (f.restrict false))
              (.app (.var 0) (.natLit 0))
              (compileQBF qs (f.restrict true))) =
            .ifZero (compileQBF qs (f.restrict false))
              (.app kfn (.natLit 0))
              (compileQBF qs (f.restrict true)) := by
          simp [psubst, subst0, psubst_compileQBF]
        rw [← hsub]
        exact CStep.beta hE hkval
      have s3 := eval_compileQBF_in_ctx qs (f.restrict false)
        (.ifZero (.app kfn (.natLit 0)) (compileQBF qs (f.restrict true)) :: E)
        (validCtx_cons (f := .ifZero _ _) trivial hE)
      cases h0 : evalQBF qs (f.restrict false) with
      | false =>
          rw [h0] at s3
          have s4 : CStep .nat
              (fill E (.ifZero (.natLit 0) (.app kfn (.natLit 0)) (compileQBF qs (f.restrict true))))
              (fill E (.app kfn (.natLit 0))) :=
            CStep.ifZeroZ _ _ hE
          have s5 : CStep .nat (fill E (.app kfn (.natLit 0)))
              (fill E (.topAbort .nat (fill E (.natLit 0)))) := by
            have hsub : psubst (subst0 (.natLit 0))
                (.topAbort .nat (fill (renameCtx (· + 1) E) (.var 0))) =
                .topAbort .nat (fill E (.natLit 0)) := by
              simp only [psubst, psubst_subst0_fill_renameCtx]
            rw [← hsub]
            exact CStep.beta hE (IsVal.natLit 0)
          have s6 : CStep .nat (fill E (.topAbort .nat (fill E (.natLit 0))))
              (fill E (.natLit 0)) :=
            CStep.topAbort .nat _ hE
          have hfin : evalQBF (false :: qs) f = false := by simp [evalQBF, h0]
          rw [hfin]
          exact CStepStar.step s1
            (CStepStar.step s2
              (s3.trans (CStepStar.step s4 (CStepStar.step s5 (CStepStar.single s6)))))
      | true =>
          rw [h0] at s3
          have s4 : CStep .nat
              (fill E (.ifZero (.natLit 1) (.app kfn (.natLit 0)) (compileQBF qs (f.restrict true))))
              (fill E (compileQBF qs (f.restrict true))) :=
            CStep.ifZeroS 0 _ _ hE
          have s5 := eval_compileQBF_in_ctx qs (f.restrict true) E hE
          have hfin : evalQBF (false :: qs) f = evalQBF qs (f.restrict true) := by
            simp [evalQBF, h0]
          rw [hfin]
          exact CStepStar.step s1 (CStepStar.step s2 (s3.trans (CStepStar.step s4 s5)))

/-- **Bridge 3 (`bridge_cks_alternation_and_callcc_qbf`):**
Establishes exact operational agreement between our well-typed `λ_C` `callcc` short-circuit
compiler `compileQBF` and Chandra–Kozen–Stockmeyer's alternating machine `qbfATM` (via
`qbfATM_eval`), paired with the `APTIME = PSPACE` simulation theorem
`aptime_pspace_simulations`. -/
theorem bridge_cks_alternation_and_callcc_qbf :
    (∀ (qs : List Bool) (f : Formula qs.length),
      HasType [] (compileQBF qs f) .nat ∧
      CStepStar .nat (compileQBF qs f)
        (.natLit (if qbfATM.eval qs.length ⟨qs, f⟩ then 1 else 0))) ∧
    ((∀ L, PSPACE L → NPSPACE L) ∧ (∀ L, APTIME L → APTIME (fun x => !L x))) := by
  refine ⟨fun qs f => ⟨hasType_compileQBF [] qs f, ?_⟩,
    aptime_pspace_simulations.2⟩
  rw [qbfATM_eval qs f]
  exact eval_compileQBF_in_ctx qs f [] validCtx_nil

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` & `PNP.HeytingKleeneSlash` -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_and_heyting_disjunction`):**
Connects `λ_C`'s short-circuit `compileQBF` control evaluator to `SelfReduciblePSPACE`'s
local Bellman test (`passesQBFLocalTests_iff_correct`) and monotone binary QBF codec
(`decodeQBF_encodeQBF`), while contrasting Heyting Arithmetic's constructive Disjunction
Property (`heyting_disjunction_property`) and consistency (`heyting_unprovable_falsum`) with
`λ_C`'s classical `LEM` inhabitation (`lemTerm`) and `STLC` Kripke refutation
(`stlc_not_inhabits_lem`). -/
theorem bridge_self_reducible_pspace_and_heyting_disjunction :
    (∀ (qs : List Bool) (f : Formula qs.length),
      qbfLocalTest (fun qs' f' => some (evalQBF qs' f')) qs f = true ∧
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩ ∧
      CStepStar .nat (compileQBF qs f) (.natLit (if evalQBF qs f then 1 else 0))) ∧
    (Heyting ⊬ (⊥ : Sentenceᵢ ℒₒᵣ)) ∧
    (∀ A B : Sentenceᵢ ℒₒᵣ, (Heyting ⊢ A ⋎ B) → (Heyting ⊢ A) ∨ (Heyting ⊢ B)) ∧
    ((¬ ∃ t, SHasType [] t (STy.lem (.atom 0))) ∧
      HasType [] (lemTerm (.atom 0)) (CTy.lem (.atom 0))) :=
  ⟨fun qs f =>
    ⟨(passesQBFLocalTests_iff_correct (fun qs' f' => some (evalQBF qs' f'))).mpr
        (fun _ _ => rfl) qs f,
     decodeQBF_encodeQBF qs f,
     eval_compileQBF_in_ctx qs f [] validCtx_nil⟩,
   heyting_unprovable_falsum,
   fun A B h => heyting_disjunction_property A B h,
   ⟨stlc_not_inhabits_lem, hasType_lemTerm [] (.atom 0)⟩⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Synthesis) -/

/-- **Bridge 5 (`griffin90_classical_control_grand_atlas`):**
Grand capstone uniting all four pillars of Griffin (1990) (`λ_C` type soundness,
double-negation CPS translation and consistency, strict `STLC ⊊ λ_C` Kripke separation, and
kernel-checked non-local control witnesses + `callcc` QBF compilation) with the repository's
`Classical.choice`-free constructive separations and four-barrier synthesis. -/
theorem griffin90_classical_control_grand_atlas [Entailment.Consistent Peano] :
    -- (1) `λ_C` type soundness (Progress, Preservation, Determinism):
    (∀ {R : CTy} {e : CExpr}, HasType [] e R →
      ∀ e', CStepStar R e e' →
        RHasType R [] e' R ∧
        (IsVal e' ∨ ∃ e'', CStep R e' e'') ∧
        (∀ e₁ e₂, CStep R e' e₁ → CStep R e' e₂ → e₁ = e₂)) ∧
    -- (2) Double-negation CPS type preservation, simulation & consistency:
    ((∀ {Γ : Ctx} {e : CExpr} {A : CTy},
        HasType Γ e A → SHasType (cpsCtx Γ) (cpsExpr e) (cpsTy A).dneg) ∧
      (∀ {R : CTy} {k_top : SExpr}, ClosedSExpr k_top →
        ∀ {e₁ e₂ : CExpr}, CStep R e₁ e₂ →
          SJoin (.app (cpsExprWith k_top e₁) k_top) (.app (cpsExprWith k_top e₂) k_top)) ∧
      (¬ ∃ e : CExpr, HasType [] e .bot)) ∧
    -- (3) Strict classical vs. intuitionistic separation (`STLC ⊊ λ_C`):
    (((¬ ∃ t, SHasType [] t (STy.peirce (.atom 0) (.atom 1))) ∧
        HasType [] (callccTerm (.atom 0) (.atom 1)) (CTy.peirce (.atom 0) (.atom 1))) ∧
      ((¬ ∃ t, SHasType [] t (STy.dne (.atom 0))) ∧
        HasType [] (dneTerm (.atom 0)) (CTy.dne (.atom 0))) ∧
      ((¬ ∃ t, SHasType [] t (STy.lem (.atom 0))) ∧
        HasType [] (lemTerm (.atom 0)) (CTy.lem (.atom 0)))) ∧
    -- (4) Verified short-circuit, backtracking, abort, and QBF-control traces:
    (CStepStar .nat shortCircuitBypassWitness (.natLit 0) ∧
      CStepStar .nat lemBacktrackWitness (.natLit 142) ∧
      CStepStar .nat ctrlCAbortDiscardWitness (.natLit 42) ∧
      (∀ (qs : List Bool) (f : Formula qs.length),
        CStepStar .nat (compileQBF qs f)
          (.natLit (if qbfATM.eval qs.length ⟨qs, f⟩ then 1 else 0)))) ∧
    -- (5) Live repository constructive core & four-barrier synthesis:
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨fun ht => griffin90_type_soundness ht,
   griffin90_cps_soundness_and_consistency,
   ⟨⟨stlc_not_inhabits_peirce, hasType_callccTerm [] (.atom 0) (.atom 1)⟩,
    ⟨stlc_not_inhabits_dne, hasType_dneTerm [] (.atom 0)⟩,
    ⟨stlc_not_inhabits_lem, hasType_lemTerm [] (.atom 0)⟩⟩,
   ⟨trace_shortCircuitBypassWitness, trace_lemBacktrackWitness, trace_ctrlCAbortDiscardWitness,
    fun qs f => (bridge_cks_alternation_and_callcc_qbf.1 qs f).2⟩,
   ⟨unconditional_constructive_separations_choice_free.2.1,
    unconditional_constructive_separations_choice_free.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

end PNP.ClassicalControlGriffin90Atlas
