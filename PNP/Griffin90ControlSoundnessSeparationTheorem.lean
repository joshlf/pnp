/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Griffin90ClassicalControlCore
import PNP.Griffin90DoubleNegCPSCore

/-!
# Type Soundness, Kripke Separation (`STLC ⊊ λ_C`), and Control Traces (Griffin 1990)

This module proves the three flagship theorems for Timothy G. Griffin's simply-typed
classical control calculus `λ_C` (*"A formulae-as-type notion of control"*, POPL '90,
pp. 47–58, `doi:10.1145/96709.96714`), building directly on `Griffin90ClassicalControlCore`
and `Griffin90DoubleNegCPSCore`:

1. **Flagship Theorem 1 — Type Soundness of `λ_C` (`griffin90_type_soundness`,
   `griffin90_prompt_type_soundness`):**
   - **Canonical Forms (`canonical_bot`, `canonical_nat`, `canonical_arr`, `canonical_prod`,
     `canonical_sum`):** Notably, `canonical_bot` proves no runtime value inhabits `⊥`.
   - **Preservation (`cstep_preservation`, `cstepStar_preservation`):** Every single-step
     reduction `CStep R e e'`—including `β_v`, `callcc` continuation capture, `ctrlC`
     control capture, and `topAbort` context discard—preserves `RHasType R [] _ R`.
   - **Progress (`cstep_progress`):** Every closed well-typed runtime program `RHasType R [] e R`
     is either a value or steps deterministically (`cstep_deterministic`).
2. **Flagship Theorem 2 — Strict Classical vs. Intuitionistic Separation (`STLC ⊊ λ_C`,
   `griffin90_stlc_vs_lambdaC_separation`):**
   - Formalizes general intuitionistic Kripke models (`KripkeModel`, `forces`,
     `forces_mono`) and proves **Kripke Soundness of pure `STLC`** (`stlc_kripke_sound`).
   - Instantiates a 2-world linear Kripke model (`twoWorldModel`) to refute `STLC`
     inhabitation of Peirce's law `((P → Q) → P) → P`, Double-Negation Elimination `¬¬P → P`,
     and Law of Excluded Middle `P + ¬P`.
   - Instantiates a 3-world branching Kripke model (`threeWorldModel`) to refute `STLC`
     inhabitation of classical De Morgan's law `¬(P × Q) → ¬P + ¬Q`.
   - Pairs these negative results with the explicit `λ_C` control inhabitants (`callccTerm`,
     `dneTerm`, `lemTerm`, `deMorganTerm`) and the `STLC ⊆ λ_C` embedding
     (`stlc_embeds_into_lambdaC`), proving strict type-inhabitation separation while both
     calculi remain consistent (`stlc_consistent`, `griffin90_lambdaC_consistent`).
3. **Flagship Theorem 3 — Non-Local Return, Backtracking, and Abort Witnesses
   (`griffin90_control_witnesses`):**
   - **(a) Short-Circuit Product & Frame Bypass (`shortCircuitProdList`,
     `shortCircuitBypassWitness`):** Kernel-checked `rfl` traces showing `callcc` returning
     `0` immediately on encountering `0` in `[3, 5, 0, 7]`, bypassing an enclosing
     `add 100 (mul 3 [·])` without unwinding inner frames (`0 ≠ 100`), while computing `24`
     on `[2, 3, 4]`.
   - **(b) `LEM` Backtracking Witness (`lemBacktrackWitness`):** Kernel-checked `rfl` trace
     showing `lemTerm .nat` first returning the `inr` (`¬nat`) branch and then—upon the
     consumer invoking that refutation on `42`—jumping back through the saved continuation
     into the `inl` branch to compute `42 + 100 = 142`.
   - **(c) Context Discard via `abort` / `topAbort` (`abortDiscardRuntimeWitness`,
     `ctrlCAbortDiscardWitness`):** Kernel-checked `rfl` traces showing both direct runtime
     `topAbort` and pure source `ctrlC` + `abort` discarding surrounding arithmetic and
     application contexts.

## Prior Art & Scope Note

Progress/preservation for control calculi (Wright & Felleisen 1994; Harper, Duba & MacQueen
1993; Griffin 1990) and Kripke-model unprovability of Peirce's law, DNE, and LEM in
intuitionistic propositional logic (Kripke 1965; Sørensen & Urzyczyn 2006) are classic
results with prior Coq, Agda, and Lean mechanizations. Here all proofs are self-contained,
rely solely on standard Lean foundations, and are fully kernel-checked.
-/

namespace PNP.Griffin90ControlSoundnessSeparationTheorem

open PNP.Griffin90ClassicalControlCore
open PNP.Griffin90DoubleNegCPSCore

/-! ## Section 1: Canonical Forms, Preservation, and Progress (Flagship Theorem 1) -/

/-- No runtime call-by-value `λ_C` value has type `⊥`. -/
theorem canonical_bot {R : CTy} {v : CExpr}
    (ht : RHasType R [] v .bot) (hv : IsVal v) : False := by
  cases hv <;> cases ht

/-- Every closed runtime value of type `nat` is a natural-number literal. -/
theorem canonical_nat {R : CTy} {v : CExpr}
    (ht : RHasType R [] v .nat) (hv : IsVal v) : ∃ n, v = .natLit n := by
  cases hv with
  | natLit n => exact ⟨n, rfl⟩
  | lam _ _ | pair _ _ | inl _ _ | inr _ _ => cases ht

/-- Every closed runtime value of arrow type `A → B` is a `λ`-abstraction with domain `A`. -/
theorem canonical_arr {R A B : CTy} {v : CExpr}
    (ht : RHasType R [] v (.arr A B)) (hv : IsVal v) : ∃ body, v = .lam A body := by
  cases hv with
  | lam _ body => cases ht; exact ⟨body, rfl⟩
  | natLit _ | pair _ _ | inl _ _ | inr _ _ => cases ht

/-- Every closed runtime value of product type `A × B` is a pair of values. -/
theorem canonical_prod {R A B : CTy} {v : CExpr}
    (ht : RHasType R [] v (.prod A B)) (hv : IsVal v) :
    ∃ v₁ v₂, IsVal v₁ ∧ IsVal v₂ ∧ v = .pair v₁ v₂ := by
  cases hv with
  | pair h₁ h₂ => exact ⟨_, _, h₁, h₂, rfl⟩
  | natLit _ | lam _ _ | inl _ _ | inr _ _ => cases ht

/-- Every closed runtime value of sum type `A + B` is either `inl B v₁` or `inr A v₂`. -/
theorem canonical_sum {R A B : CTy} {v : CExpr}
    (ht : RHasType R [] v (.sum A B)) (hv : IsVal v) :
    (∃ v₁, IsVal v₁ ∧ v = .inl B v₁) ∨ (∃ v₂, IsVal v₂ ∧ v = .inr A v₂) := by
  cases hv with
  | inl _ h₁ => cases ht; exact Or.inl ⟨_, h₁, rfl⟩
  | inr _ h₂ => cases ht; exact Or.inr ⟨_, h₂, rfl⟩
  | natLit _ | lam _ _ | pair _ _ => cases ht

/-- **Single-Step Type Preservation for `λ_C`:** Every `CStep R` reduction preserves top-level
runtime typing `RHasType R [] _ R`. -/
theorem cstep_preservation {R : CTy} {e e' : CExpr}
    (ht : RHasType R [] e R) (hs : CStep R e e') : RHasType R [] e' R := by
  cases hs with
  | @beta E A body v _ _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred with
      | app hlam hv =>
          cases hlam with
          | lam hbody => exact fill_typing hE (rHasType_subst0 hbody hv)
  | @add E m n _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred
      exact fill_typing hE (RHasType.natLit (m + n))
  | @mul E m n _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred
      exact fill_typing hE (RHasType.natLit (m * n))
  | @ifZeroZ E e₁ e₂ _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred with
      | ifZero _ h₁ _ => exact fill_typing hE h₁
  | @ifZeroS E n e₁ e₂ _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred with
      | ifZero _ _ h₂ => exact fill_typing hE h₂
  | @fst E v₁ v₂ _ _ _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred with
      | fst hp =>
          cases hp with
          | pair h₁ _ => exact fill_typing hE h₁
  | @snd E v₁ v₂ _ _ _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred with
      | snd hp =>
          cases hp with
          | pair _ h₂ => exact fill_typing hE h₂
  | @caseInl E B v e₁ e₂ _ _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred with
      | case hs h₁ _ =>
          cases hs with
          | inl _ hv => exact fill_typing hE (rHasType_subst0 h₁ hv)
  | @caseInr E A v e₁ e₂ _ _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred with
      | case hs _ h₂ =>
          cases hs with
          | inr _ hv => exact fill_typing hE (rHasType_subst0 h₂ hv)
  | @callcc E A B v _ _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred with
      | callcc _ _ hv =>
          have hEw : CtxHasType R [A] (renameCtx (· + 1) E) A R :=
            ctxHasType_rename (ρ := (· + 1)) (fun _ _ hx => by cases hx) hE
          have hbody : RHasType R [A] (fill (renameCtx (· + 1) E) (.var 0)) R :=
            fill_typing hEw (RHasType.var rfl)
          have hcont : RHasType R [] (.lam A (.topAbort B (fill (renameCtx (· + 1) E) (.var 0))))
              (.arr A B) :=
            RHasType.lam (RHasType.topAbort B hbody)
          exact fill_typing hE (RHasType.app hv hcont)
  | @ctrlC E A v _ _ =>
      obtain ⟨T, hred, hE⟩ := fill_typing_inv ht
      cases hred with
      | ctrlC _ hv =>
          have hEw : CtxHasType R [A] (renameCtx (· + 1) E) A R :=
            ctxHasType_rename (ρ := (· + 1)) (fun _ _ hx => by cases hx) hE
          have hbody : RHasType R [A] (fill (renameCtx (· + 1) E) (.var 0)) R :=
            fill_typing hEw (RHasType.var rfl)
          have hcont : RHasType R [] (.lam A (.topAbort .bot (fill (renameCtx (· + 1) E) (.var 0))))
              A.neg :=
            RHasType.lam (RHasType.topAbort .bot hbody)
          exact RHasType.abort R (RHasType.app hv hcont)
  | @topAbort E B _ _ =>
      obtain ⟨T, hred, _⟩ := fill_typing_inv ht
      cases hred with
      | topAbort _ he => exact he

/-- Multi-step runtime type preservation under `CStepStar`. -/
theorem cstepStar_preservation {R : CTy} {e e' : CExpr}
    (ht : RHasType R [] e R) (hs : CStepStar R e e') : RHasType R [] e' R := by
  induction hs with
  | refl _ => exact ht
  | step h _ ih => exact ih (cstep_preservation ht h)

/-- Multi-step preservation starting from a well-typed source program `HasType [] e R`. -/
theorem source_cstepStar_preservation {R : CTy} {e e' : CExpr}
    (ht : HasType [] e R) (hs : CStepStar R e e') : RHasType R [] e' R :=
  cstepStar_preservation ht.toRHasType hs

/-- Auxiliary progress lemma generalized over arbitrary enclosing valid continuation stacks
`E` mapping hole type `A` to prompt answer type `R`. -/
theorem progress_aux {R A : CTy} {e : CExpr} (ht : RHasType R [] e A) :
    IsVal e ∨ ∀ E, ValidCtx E → CtxHasType R [] E A R → ∃ e', CStep R (fill E e) e' := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | var hx => subst hΓ; cases hx
  | natLit n => exact Or.inl (IsVal.natLit n)
  | lam _ => exact Or.inl (IsVal.lam _ _)
  | add h₁ h₂ ih₁ ih₂ =>
      subst hΓ; right; intro E hE hEt
      rcases ih₁ rfl with hv₁ | hs₁
      · rcases ih₂ rfl with hv₂ | hs₂
        · obtain ⟨m, rfl⟩ := canonical_nat h₁ hv₁
          obtain ⟨n, rfl⟩ := canonical_nat h₂ hv₂
          exact ⟨fill E (.natLit (m + n)), CStep.add m n hE⟩
        · exact hs₂ (.addR _ :: E) (validCtx_cons (f := .addR _) hv₁ hE)
            (CtxHasType.cons (FrameHasType.addR h₁) hEt)
      · exact hs₁ (.addL _ :: E) (validCtx_cons (f := .addL _) trivial hE)
          (CtxHasType.cons (FrameHasType.addL h₂) hEt)
  | mul h₁ h₂ ih₁ ih₂ =>
      subst hΓ; right; intro E hE hEt
      rcases ih₁ rfl with hv₁ | hs₁
      · rcases ih₂ rfl with hv₂ | hs₂
        · obtain ⟨m, rfl⟩ := canonical_nat h₁ hv₁
          obtain ⟨n, rfl⟩ := canonical_nat h₂ hv₂
          exact ⟨fill E (.natLit (m * n)), CStep.mul m n hE⟩
        · exact hs₂ (.mulR _ :: E) (validCtx_cons (f := .mulR _) hv₁ hE)
            (CtxHasType.cons (FrameHasType.mulR h₁) hEt)
      · exact hs₁ (.mulL _ :: E) (validCtx_cons (f := .mulL _) trivial hE)
          (CtxHasType.cons (FrameHasType.mulL h₂) hEt)
  | ifZero h₀ h₁ h₂ ih₀ _ _ =>
      subst hΓ; right; intro E hE hEt
      rcases ih₀ rfl with hv₀ | hs₀
      · obtain ⟨n, rfl⟩ := canonical_nat h₀ hv₀
        cases n with
        | zero => exact ⟨_, CStep.ifZeroZ _ _ hE⟩
        | succ m => exact ⟨_, CStep.ifZeroS m _ _ hE⟩
      · exact hs₀ (.ifZero _ _ :: E) (validCtx_cons (f := .ifZero _ _) trivial hE)
          (CtxHasType.cons (FrameHasType.ifZero h₁ h₂) hEt)
  | app h₁ h₂ ih₁ ih₂ =>
      subst hΓ; right; intro E hE hEt
      rcases ih₁ rfl with hv₁ | hs₁
      · rcases ih₂ rfl with hv₂ | hs₂
        · obtain ⟨body, rfl⟩ := canonical_arr h₁ hv₁
          exact ⟨_, CStep.beta hE hv₂⟩
        · exact hs₂ (.appR _ :: E) (validCtx_cons (f := .appR _) hv₁ hE)
            (CtxHasType.cons (FrameHasType.appR h₁) hEt)
      · exact hs₁ (.appL _ :: E) (validCtx_cons (f := .appL _) trivial hE)
          (CtxHasType.cons (FrameHasType.appL h₂) hEt)
  | pair h₁ h₂ ih₁ ih₂ =>
      subst hΓ
      rcases ih₁ rfl with hv₁ | hs₁
      · rcases ih₂ rfl with hv₂ | hs₂
        · exact Or.inl (IsVal.pair hv₁ hv₂)
        · right; intro E hE hEt
          exact hs₂ (.pairR _ :: E) (validCtx_cons (f := .pairR _) hv₁ hE)
            (CtxHasType.cons (FrameHasType.pairR h₁) hEt)
      · right; intro E hE hEt
        exact hs₁ (.pairL _ :: E) (validCtx_cons (f := .pairL _) trivial hE)
          (CtxHasType.cons (FrameHasType.pairL h₂) hEt)
  | fst hp ih =>
      subst hΓ; right; intro E hE hEt
      rcases ih rfl with hv | hs
      · obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ := canonical_prod hp hv
        exact ⟨_, CStep.fst hE hv₁ hv₂⟩
      · exact hs (.fst :: E) (validCtx_cons (f := .fst) trivial hE)
          (CtxHasType.cons FrameHasType.fst hEt)
  | snd hp ih =>
      subst hΓ; right; intro E hE hEt
      rcases ih rfl with hv | hs
      · obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ := canonical_prod hp hv
        exact ⟨_, CStep.snd hE hv₁ hv₂⟩
      · exact hs (.snd :: E) (validCtx_cons (f := .snd) trivial hE)
          (CtxHasType.cons FrameHasType.snd hEt)
  | inl B he ih =>
      subst hΓ
      rcases ih rfl with hv | hs
      · exact Or.inl (IsVal.inl B hv)
      · right; intro E hE hEt
        exact hs (.inl B :: E) (validCtx_cons (f := .inl B) trivial hE)
          (CtxHasType.cons (FrameHasType.inl B) hEt)
  | inr A he ih =>
      subst hΓ
      rcases ih rfl with hv | hs
      · exact Or.inl (IsVal.inr A hv)
      · right; intro E hE hEt
        exact hs (.inr A :: E) (validCtx_cons (f := .inr A) trivial hE)
          (CtxHasType.cons (FrameHasType.inr A) hEt)
  | case hs h₁ h₂ ih _ _ =>
      subst hΓ; right; intro E hE hEt
      rcases ih rfl with hv | hstep
      · rcases canonical_sum hs hv with ⟨v₁, hv₁, rfl⟩ | ⟨v₂, hv₂, rfl⟩
        · exact ⟨_, CStep.caseInl hE hv₁⟩
        · exact ⟨_, CStep.caseInr hE hv₂⟩
      · exact hstep (.case _ _ :: E) (validCtx_cons (f := .case _ _) trivial hE)
          (CtxHasType.cons (FrameHasType.case h₁ h₂) hEt)
  | abort A he ih =>
      subst hΓ; right; intro E hE hEt
      rcases ih rfl with hv | hstep
      · exact False.elim (canonical_bot he hv)
      · exact hstep (.abort A :: E) (validCtx_cons (f := .abort A) trivial hE)
          (CtxHasType.cons (FrameHasType.abort A) hEt)
  | ctrlC A he ih =>
      subst hΓ; right; intro E hE hEt
      rcases ih rfl with hv | hstep
      · exact ⟨_, CStep.ctrlC hE hv⟩
      · exact hstep (.ctrlC A :: E) (validCtx_cons (f := .ctrlC A) trivial hE)
          (CtxHasType.cons (FrameHasType.ctrlC A) hEt)
  | callcc A B he ih =>
      subst hΓ; right; intro E hE hEt
      rcases ih rfl with hv | hstep
      · exact ⟨_, CStep.callcc hE hv⟩
      · exact hstep (.callcc A B :: E) (validCtx_cons (f := .callcc A B) trivial hE)
          (CtxHasType.cons (FrameHasType.callcc A B) hEt)
  | topAbort B _ _ =>
      subst hΓ; right; intro E hE _
      exact ⟨_, CStep.topAbort B _ hE⟩

/-- **Progress for `λ_C`:** Every closed well-typed runtime program `RHasType R [] e R` is
either already a value or can take a `CStep R` reduction. -/
theorem cstep_progress {R : CTy} {e : CExpr} (ht : RHasType R [] e R) :
    IsVal e ∨ ∃ e', CStep R e e' := by
  rcases progress_aux ht with hv | hstep
  · exact Or.inl hv
  · exact Or.inr (hstep [] validCtx_nil (CtxHasType.nil R))

/-- **Flagship Theorem 1 — Type Soundness of `λ_C` (Progress, Preservation & Determinism):**
Every well-typed closed source program `HasType [] e R` preserves runtime type `R` across
arbitrary multi-step `callcc`/`ctrlC`/`abort`/`β_v` reductions, never gets stuck, and steps
deterministically. -/
theorem griffin90_type_soundness {R : CTy} {e : CExpr} (ht : HasType [] e R) :
    ∀ e', CStepStar R e e' →
      RHasType R [] e' R ∧
      (IsVal e' ∨ ∃ e'', CStep R e' e'') ∧
      (∀ e₁ e₂, CStep R e' e₁ → CStep R e' e₂ → e₁ = e₂) := by
  intro e' hstar
  have hte' : RHasType R [] e' R := source_cstepStar_preservation ht hstar
  exact ⟨hte', cstep_progress hte', fun _ _ h₁ h₂ => cstep_deterministic h₁ h₂⟩

/-- Delimited top-level prompt `#_R e` formulation of Flagship Theorem 1. -/
theorem griffin90_prompt_type_soundness {p : PromptProg}
    (ht : HasType [] p.body p.answerTy) :
    ∀ p', PromptStepStar p p' →
      RHasType p'.answerTy [] p'.body p'.answerTy ∧
      (IsVal p'.body ∨ ∃ p'', PromptStep p' p'') := by
  rintro ⟨R', e'⟩ ⟨hR, hstar⟩
  subst hR
  obtain ⟨hte', hprog, _⟩ := griffin90_type_soundness ht e' hstar
  refine ⟨hte', hprog.imp id fun ⟨e'', hs⟩ => ⟨⟨p.answerTy, e''⟩, rfl, hs⟩⟩

/-! ## Section 2: Intuitionistic Kripke Models and `STLC ⊊ λ_C` Separation (Flagship Theorem 2) -/

/-- An intuitionistic Kripke model consisting of a preordered set of worlds `(World, le)`
and a persistent (monotone) valuation `val : Nat → World → Prop` for atomic propositions. -/
structure KripkeModel : Type 1 where
  -- Set of knowledge states (worlds).
  World : Type
  -- Accessibility preorder between worlds.
  le : World → World → Prop
  -- Reflexivity of world accessibility.
  le_refl : ∀ w, le w w
  -- Transitivity of world accessibility.
  le_trans : ∀ {w₁ w₂ w₃}, le w₁ w₂ → le w₂ w₃ → le w₁ w₃
  -- Atomic valuation at each world.
  val : Nat → World → Prop
  -- Persistence (monotonicity) of atomic truth along `le`.
  val_mono : ∀ {a w₁ w₂}, le w₁ w₂ → val a w₁ → val a w₂

/-- Kripke forcing relation `w ⊩ A` interpreting `STLC` types inside a Kripke model `M`. -/
def KripkeModel.forces (M : KripkeModel) : STy → M.World → Prop
  | .bot, _ => False
  | .nat, _ => True
  | .atom a, w => M.val a w
  | .prod A B, w => M.forces A w ∧ M.forces B w
  | .sum A B, w => M.forces A w ∨ M.forces B w
  | .arr A B, w => ∀ w', M.le w w' → M.forces A w' → M.forces B w'

/-- Persistence (monotonicity) of Kripke forcing for every `STLC` type `A`. -/
theorem KripkeModel.forces_mono (M : KripkeModel) (A : STy) {w₁ w₂ : M.World}
    (hle : M.le w₁ w₂) (hf : M.forces A w₁) : M.forces A w₂ := by
  induction A generalizing w₁ w₂ with
  | bot => exact hf
  | nat => trivial
  | atom a => exact M.val_mono hle hf
  | prod A B ih₁ ih₂ => exact ⟨ih₁ hle hf.1, ih₂ hle hf.2⟩
  | sum A B ih₁ ih₂ => exact hf.imp (ih₁ hle) (ih₂ hle)
  | arr A B _ _ =>
      intro w₃ h23 hA
      exact hf w₃ (M.le_trans hle h23) hA

/-- **Kripke Soundness of Pure Intuitionistic `STLC`:**
Every derivable `STLC` typing judgment `Γ ⊢_I e : A` is forced at every world `w` of every
intuitionistic Kripke model `M` whenever all context hypotheses in `Γ` are forced at `w`. -/
theorem stlc_kripke_sound (M : KripkeModel) {Γ : SCtx} {e : SExpr} {A : STy}
    (h : SHasType Γ e A) :
    ∀ w : M.World, (∀ (x : Nat) (T : STy), Γ[x]? = some T → M.forces T w) → M.forces A w := by
  induction h with
  | var hx => intro w hΓ; exact hΓ _ _ hx
  | natLit _ => intro _ _; trivial
  | add _ _ _ _ => intro _ _; trivial
  | mul _ _ _ _ => intro _ _; trivial
  | ifZero _ _ _ _ ih₁ _ => intro w hΓ; exact ih₁ w hΓ
  | lam _ ih =>
      intro w hΓ w' hww' hA
      refine ih w' fun x T hx => ?_
      cases x with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx; exact hA
      | succ n => exact M.forces_mono T hww' (hΓ n T hx)
  | app _ _ ih₁ ih₂ =>
      intro w hΓ
      exact ih₁ w hΓ w (M.le_refl w) (ih₂ w hΓ)
  | pair _ _ ih₁ ih₂ => intro w hΓ; exact ⟨ih₁ w hΓ, ih₂ w hΓ⟩
  | fst _ ih => intro w hΓ; exact (ih w hΓ).1
  | snd _ ih => intro w hΓ; exact (ih w hΓ).2
  | inl _ ih => intro w hΓ; exact Or.inl (ih w hΓ)
  | inr _ ih => intro w hΓ; exact Or.inr (ih w hΓ)
  | case _ _ _ ih ih₁ ih₂ =>
      intro w hΓ
      rcases ih w hΓ with hA | hB
      · refine ih₁ w fun x T hx => ?_
        cases x with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx; exact hA
        | succ n => exact hΓ n T hx
      · refine ih₂ w fun x T hx => ?_
        cases x with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx; exact hB
        | succ n => exact hΓ n T hx

/-- Two-world linear Kripke model `false < true` where `atom 0` (`P`) holds strictly at
`true` and `atom 1` (`Q`) holds nowhere. Refutes Peirce's law, DNE, and LEM in `STLC`. -/
def twoWorldModel : KripkeModel where
  World := Bool
  le w₁ w₂ := w₁ = true → w₂ = true
  le_refl _ h := h
  le_trans h₁₂ h₂₃ h := h₂₃ (h₁₂ h)
  val a w := a = 0 ∧ w = true
  val_mono hle hv := ⟨hv.1, hle hv.2⟩

/-- Peirce's law `((P → Q) → P) → P` is uninhabitable in pure `STLC`. -/
theorem stlc_not_inhabits_peirce :
    ¬ ∃ t : SExpr, SHasType [] t (STy.peirce (.atom 0) (.atom 1)) := by
  rintro ⟨t, ht⟩
  have hf := stlc_kripke_sound twoWorldModel ht false (fun _ _ hx => nomatch hx)
  have hprem : twoWorldModel.forces (.arr (.arr (.atom 0) (.atom 1)) (.atom 0)) false := by
    intro w₁ _ hpq
    have hfalse : False := (hpq true (fun _ => rfl) ⟨rfl, rfl⟩).1 |> Nat.noConfusion
    exact False.elim hfalse
  have hp : twoWorldModel.forces (.atom 0) false := hf false (fun h => h) hprem
  exact Bool.noConfusion hp.2

/-- Double-Negation Elimination `¬¬P → P` is uninhabitable in pure `STLC`. -/
theorem stlc_not_inhabits_dne :
    ¬ ∃ t : SExpr, SHasType [] t (STy.dne (.atom 0)) := by
  rintro ⟨t, ht⟩
  have hf := stlc_kripke_sound twoWorldModel ht false (fun _ _ hx => nomatch hx)
  have hdneg : twoWorldModel.forces (STy.dneg (.atom 0)) false := by
    intro w₁ _ hneg
    exact hneg true (fun _ => rfl) ⟨rfl, rfl⟩
  have hp : twoWorldModel.forces (.atom 0) false := hf false (fun h => h) hdneg
  exact Bool.noConfusion hp.2

/-- Law of Excluded Middle `P + ¬P` is uninhabitable in pure `STLC`. -/
theorem stlc_not_inhabits_lem :
    ¬ ∃ t : SExpr, SHasType [] t (STy.lem (.atom 0)) := by
  rintro ⟨t, ht⟩
  have hf := stlc_kripke_sound twoWorldModel ht false (fun _ _ hx => nomatch hx)
  rcases hf with hp | hnp
  · exact Bool.noConfusion hp.2
  · exact hnp true (fun _ => rfl) ⟨rfl, rfl⟩

/-- Worlds of the three-world branching Kripke tree (`root < left`, `root < right`). -/
inductive ThreeWorld : Type
  | root : ThreeWorld
  | left : ThreeWorld
  | right : ThreeWorld
  deriving DecidableEq, Repr

/-- Three-world branching Kripke tree (`root < left`, `root < right`) where `P = atom 0`
holds only at `left` and `Q = atom 1` holds only at `right`. Refutes classical De Morgan
`¬(P × Q) → ¬P + ¬Q` in `STLC`. -/
def threeWorldModel : KripkeModel where
  World := ThreeWorld
  le w₁ w₂ := w₁ = w₂ ∨ w₁ = .root
  le_refl _ := Or.inl rfl
  le_trans := by
    intro w₁ w₂ w₃ h₁₂ h₂₃
    rcases h₁₂ with rfl | rfl
    · exact h₂₃
    · exact Or.inr rfl
  val a w := (a = 0 ∧ w = .left) ∨ (a = 1 ∧ w = .right)
  val_mono := by
    intro a w₁ w₂ hle hv
    rcases hle with rfl | h0
    · exact hv
    · subst h0
      rcases hv with ⟨_, h1⟩ | ⟨_, h2⟩
      · cases h1
      · cases h2

/-- Classical De Morgan's law `¬(P × Q) → ¬P + ¬Q` is uninhabitable in pure `STLC`. -/
theorem stlc_not_inhabits_deMorgan :
    ¬ ∃ t : SExpr, SHasType [] t (STy.deMorgan (.atom 0) (.atom 1)) := by
  rintro ⟨t, ht⟩
  have hf := stlc_kripke_sound threeWorldModel ht ThreeWorld.root (fun _ _ hx => nomatch hx)
  have hnotPQ : threeWorldModel.forces (STy.prod (.atom 0) (.atom 1)).neg ThreeWorld.root := by
    intro w _ ⟨hp, hq⟩
    rcases hp with ⟨_, h1⟩ | ⟨h01, _⟩
    · rcases hq with ⟨h10, _⟩ | ⟨_, h2⟩
      · exact Nat.noConfusion h10
      · rw [h1] at h2; cases h2
    · exact Nat.noConfusion h01
  have hsum := hf ThreeWorld.root (Or.inl rfl) hnotPQ
  rcases hsum with hnp | hnq
  · exact hnp ThreeWorld.left (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩)
  · exact hnq ThreeWorld.right (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)

/-- **Flagship Theorem 2 — Strict Classical vs. Intuitionistic Type-Inhabitation Separation
(`STLC ⊊ λ_C`):**
1. Every `STLC`-inhabited type is inhabited in `λ_C` (`STLC ⊆ λ_C`);
2. Peirce's law, Double-Negation Elimination, Law of Excluded Middle, and classical De Morgan
   are **strictly uninhabitable** in pure `STLC` (via 2-world and 3-world Kripke models);
3. `λ_C` explicitly inhabits all four via `callccTerm`, `dneTerm`, `lemTerm`, and
   `deMorganTerm`;
4. Both `STLC` and `λ_C` remain logically consistent (`⊥` is uninhabited in both). -/
theorem griffin90_stlc_vs_lambdaC_separation :
    (∀ (Γ : SCtx) (A : STy), (∃ t, SHasType Γ t A) → ∃ e, HasType (Γ.map ofSTy) e (ofSTy A)) ∧
    ((¬ ∃ t, SHasType [] t (STy.peirce (.atom 0) (.atom 1))) ∧
      HasType [] (callccTerm (.atom 0) (.atom 1)) (CTy.peirce (.atom 0) (.atom 1))) ∧
    ((¬ ∃ t, SHasType [] t (STy.dne (.atom 0))) ∧
      HasType [] (dneTerm (.atom 0)) (CTy.dne (.atom 0))) ∧
    ((¬ ∃ t, SHasType [] t (STy.lem (.atom 0))) ∧
      HasType [] (lemTerm (.atom 0)) (CTy.lem (.atom 0))) ∧
    ((¬ ∃ t, SHasType [] t (STy.deMorgan (.atom 0) (.atom 1))) ∧
      HasType [] (deMorganTerm (.atom 0) (.atom 1)) (CTy.deMorgan (.atom 0) (.atom 1))) ∧
    ((¬ ∃ t, SHasType [] t .bot) ∧ (¬ ∃ e, HasType [] e .bot)) :=
  ⟨fun _ _ ⟨_, ht⟩ => stlc_embeds_into_lambdaC ht,
   ⟨stlc_not_inhabits_peirce, hasType_callccTerm [] (.atom 0) (.atom 1)⟩,
   ⟨stlc_not_inhabits_dne, hasType_dneTerm [] (.atom 0)⟩,
   ⟨stlc_not_inhabits_lem, hasType_lemTerm [] (.atom 0)⟩,
   ⟨stlc_not_inhabits_deMorgan, hasType_deMorganTerm [] (.atom 0) (.atom 1)⟩,
   ⟨stlc_consistent, griffin90_lambdaC_consistent⟩⟩

/-! ## Section 3: Non-Local Return, Backtracking & Abort Witnesses (Flagship Theorem 3) -/

/-- Builds a nested product expression under an enclosing continuation variable `k = var 0`
(`nat → nat`) that immediately invokes `k 0` upon encountering any `0` element. -/
def prodListBody : List Nat → CExpr
  | [] => .natLit 1
  | n :: ns =>
      .ifZero (.natLit n) (.app (.var 0) (.natLit 0)) (.mul (.natLit n) (prodListBody ns))

/-- Short-circuiting list product in `λ_C` using `callcc`. -/
def shortCircuitProdList (xs : List Nat) : CExpr :=
  .callcc .nat .nat (.lam (.arr .nat .nat) (prodListBody xs))

/-- `prodListBody xs` has type `nat` under `[nat → nat]` for every list `xs`. -/
theorem hasType_prodListBody (xs : List Nat) :
    HasType [.arr .nat .nat] (prodListBody xs) .nat := by
  induction xs with
  | nil => exact HasType.natLit 1
  | cons n ns ih =>
      exact HasType.ifZero (HasType.natLit n)
        (HasType.app (HasType.var rfl) (HasType.natLit 0))
        (HasType.mul (HasType.natLit n) ih)

/-- `shortCircuitProdList xs` is a well-typed closed `λ_C` program of type `nat`. -/
theorem hasType_shortCircuitProdList (xs : List Nat) :
    HasType [] (shortCircuitProdList xs) .nat :=
  HasType.callcc .nat .nat (HasType.lam (hasType_prodListBody xs))

/-- Explicit inner-frame bypass witness: `callcc (λk. 100 + 3 * (ifZero 0 then k 0 else 7))`.
Returning `0` (rather than `100 = 100 + 3 * 0`) certifies that `k 0` jumps directly out of
both `mul 3 [·]` and `add 100 [·]` without unwinding inner frames. -/
def shortCircuitBypassWitness : CExpr :=
  .callcc .nat .nat
    (.lam (.arr .nat .nat)
      (.add (.natLit 100)
        (.mul (.natLit 3)
          (.ifZero (.natLit 0) (.app (.var 0) (.natLit 0)) (.natLit 7)))))

/-- `shortCircuitBypassWitness` is well-typed of type `nat`. -/
theorem hasType_shortCircuitBypassWitness :
    HasType [] shortCircuitBypassWitness .nat :=
  HasType.callcc .nat .nat
    (HasType.lam
      (HasType.add (HasType.natLit 100)
        (HasType.mul (HasType.natLit 3)
          (HasType.ifZero (HasType.natLit 0)
            (HasType.app (HasType.var rfl) (HasType.natLit 0))
            (HasType.natLit 7)))))

/-- `LEM` backtracking witness: matches `lemTerm .nat : nat + ¬nat`; the `inl` branch adds
`100`, while the `inr` branch calls the refutation `f : ¬nat` on `42` inside `abort .nat`.
Execution enters the `inr` branch first, then backtracks through the continuation to `inl 42`
and returns `142`. -/
def lemBacktrackWitness : CExpr :=
  .case (lemTerm .nat)
    (.add (.var 0) (.natLit 100))
    (.abort .nat (.app (.var 0) (.natLit 42)))

/-- `lemBacktrackWitness` is a well-typed closed `λ_C` program of type `nat`. -/
theorem hasType_lemBacktrackWitness : HasType [] lemBacktrackWitness .nat :=
  HasType.case (hasType_lemTerm [] .nat)
    (HasType.add (HasType.var rfl) (HasType.natLit 100))
    (HasType.abort .nat (HasType.app (HasType.var rfl) (HasType.natLit 42)))

/-- Runtime `topAbort` witness discarding a nested surrounding context `500 + 7 * [·]`. -/
def abortDiscardRuntimeWitness : CExpr :=
  .add (.natLit 500) (.mul (.natLit 7) (.topAbort .nat (.natLit 42)))

/-- `abortDiscardRuntimeWitness` is well-typed at runtime under prompt `#_nat`. -/
theorem rHasType_abortDiscardRuntimeWitness :
    RHasType .nat [] abortDiscardRuntimeWitness .nat :=
  RHasType.add (RHasType.natLit 500)
    (RHasType.mul (RHasType.natLit 7) (RHasType.topAbort .nat (RHasType.natLit 42)))

/-- Pure source `λ_C` `ctrlC` + `abort` witness discarding `100 + [·]` and `(λ_. k 99) [·]`
to return `42` directly to the top-level prompt. -/
def ctrlCAbortDiscardWitness : CExpr :=
  .ctrlC .nat
    (.lam (.arr .nat .bot)
      (.app (.lam .nat (.app (.var 1) (.natLit 99)))
        (.add (.natLit 100) (.abort .nat (.app (.var 0) (.natLit 42))))))

/-- `ctrlCAbortDiscardWitness` is a well-typed closed source `λ_C` program of type `nat`. -/
theorem hasType_ctrlCAbortDiscardWitness : HasType [] ctrlCAbortDiscardWitness .nat :=
  HasType.ctrlC .nat
    (HasType.lam
      (HasType.app
        (HasType.lam (HasType.app (HasType.var rfl) (HasType.natLit 99)))
        (HasType.add (HasType.natLit 100)
          (HasType.abort .nat (HasType.app (HasType.var rfl) (HasType.natLit 42))))))

/-- Kernel-checked (`rfl`) short-circuit execution of `shortCircuitProdList [3, 5, 0, 7]`. -/
theorem trace_shortCircuitProdList_zero :
    CStepStar .nat (shortCircuitProdList [3, 5, 0, 7]) (.natLit 0) :=
  cstepStar_of_cevalFuel (fuel := 20) (by rfl)

/-- Kernel-checked (`rfl`) normal execution of `shortCircuitProdList [2, 3, 4] = 24`. -/
theorem trace_shortCircuitProdList_nonzero :
    CStepStar .nat (shortCircuitProdList [2, 3, 4]) (.natLit 24) :=
  cstepStar_of_cevalFuel (fuel := 20) (by rfl)

/-- Kernel-checked (`rfl`) inner-frame bypass execution: `shortCircuitBypassWitness` returns
`0` (bypassing `add 100 (mul 3 [·])`). -/
theorem trace_shortCircuitBypassWitness :
    CStepStar .nat shortCircuitBypassWitness (.natLit 0) :=
  cstepStar_of_cevalFuel (fuel := 15) (by rfl)

/-- Intermediate snapshot (`fuel = 3`) certifying that `lemBacktrackWitness` enters the
`inr` (`¬nat`) branch and applies the captured refutation to `42` BEFORE backtracking. -/
theorem trace_lemBacktrack_enters_neg_branch :
    ∃ body, cevalFuel .nat 3 lemBacktrackWitness = .abort .nat (.app (.lam .nat body) (.natLit 42)) :=
  ⟨_, rfl⟩

/-- Kernel-checked (`rfl`) full backtracking execution of `lemBacktrackWitness` returning
`142` (`42 + 100`) after re-entering the `case` continuation with `inl 42`. -/
theorem trace_lemBacktrackWitness :
    CStepStar .nat lemBacktrackWitness (.natLit 142) :=
  cstepStar_of_cevalFuel (fuel := 20) (by rfl)

/-- Kernel-checked (`rfl`) single-step context discard of `500 + 7 * topAbort 42 ↦ 42`. -/
theorem trace_abortDiscardRuntimeWitness :
    CStep .nat abortDiscardRuntimeWitness (.natLit 42) :=
  cstepFn_iff.mp (by rfl)

/-- Kernel-checked (`rfl`) pure source `ctrlC` + `abort` context discard returning `42`. -/
theorem trace_ctrlCAbortDiscardWitness :
    CStepStar .nat ctrlCAbortDiscardWitness (.natLit 42) :=
  cstepStar_of_cevalFuel (fuel := 20) (by rfl)

/-- **Flagship Theorem 3 — Verified Non-Local Return, Backtracking & Abort Witnesses:**
Packages the typing derivations and kernel-checked (`rfl`) `λ_C` executions for:
(a) `callcc` short-circuiting a nested product on `0` and bypassing inner arithmetic frames,
(b) `LEM` (`A + ¬A`) entering its `¬A` branch and backtracking to `inl 42` (`↦* 142`), and
(c) both runtime `topAbort` and pure source `ctrlC` + `abort` discarding surrounding contexts. -/
theorem griffin90_control_witnesses :
    (HasType [] (shortCircuitProdList [3, 5, 0, 7]) .nat ∧
      CStepStar .nat (shortCircuitProdList [3, 5, 0, 7]) (.natLit 0) ∧
      CStepStar .nat (shortCircuitProdList [2, 3, 4]) (.natLit 24) ∧
      HasType [] shortCircuitBypassWitness .nat ∧
      CStepStar .nat shortCircuitBypassWitness (.natLit 0)) ∧
    (HasType [] lemBacktrackWitness .nat ∧
      (∃ body, cevalFuel .nat 3 lemBacktrackWitness =
        .abort .nat (.app (.lam .nat body) (.natLit 42))) ∧
      CStepStar .nat lemBacktrackWitness (.natLit 142)) ∧
    (RHasType .nat [] abortDiscardRuntimeWitness .nat ∧
      CStep .nat abortDiscardRuntimeWitness (.natLit 42) ∧
      HasType [] ctrlCAbortDiscardWitness .nat ∧
      CStepStar .nat ctrlCAbortDiscardWitness (.natLit 42)) :=
  ⟨⟨hasType_shortCircuitProdList [3, 5, 0, 7], trace_shortCircuitProdList_zero,
    trace_shortCircuitProdList_nonzero, hasType_shortCircuitBypassWitness,
    trace_shortCircuitBypassWitness⟩,
   ⟨hasType_lemBacktrackWitness, trace_lemBacktrack_enters_neg_branch, trace_lemBacktrackWitness⟩,
   ⟨rHasType_abortDiscardRuntimeWitness, trace_abortDiscardRuntimeWitness,
    hasType_ctrlCAbortDiscardWitness, trace_ctrlCAbortDiscardWitness⟩⟩

end PNP.Griffin90ControlSoundnessSeparationTheorem
