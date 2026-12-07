/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Simply-Typed Classical Control Calculus `λ_C` (Griffin 1990 Core)

This module formalizes the syntax, call-by-value operational semantics, and Curry–Howard
type system of the simply-typed classical control calculus `λ_C`, following Timothy G.
Griffin, *"A formulae-as-type notion of control"*, *Proceedings of the 17th ACM
SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '90)*, pp. 47–58
(January 1990), `doi:10.1145/96709.96714`, together with Felleisen–Friedman–Kohlbecker–Duba
(1987), Murthy (1991), Harper–Duba–MacQueen (1993), and Sørensen & Urzyczyn (2006):

1. **Types (`CTy`):** Bottom (`⊥`), natural numbers (`nat`), atomic type variables (`atom`),
   function arrows (`→`), disjoint sums (`+`), and products (`×`), with derived negation
   `¬A := A → ⊥`, double negation `¬¬A`, Peirce's law `((A → B) → A) → A`, double-negation
   elimination `¬¬A → A`, excluded middle `A + ¬A`, De Morgan's law `¬(A × B) → ¬A + ¬B`,
   and classical contraposition `(¬B → ¬A) → (A → B)`.
2. **Terms (`CExpr`) & De Bruijn Substitution:** First-order De Bruijn syntax with values
   (`IsVal` / `isVal`), parallel renaming (`rename`), and parallel substitution (`psubst`),
   including source control operators `abort` (`⊥ → A`), Felleisen's `ctrlC` (`¬¬A → A`),
   and `callcc` (`((A → B) → A) → A`), plus the runtime prompt-abort constructor `topAbort`
   used to represent captured continuations inside a top-level prompt `#_R`.
3. **Evaluation Contexts (`EvalFrame`, `EvalCtx`) & Deterministic CBV Control Semantics
   (`CStep`, `PromptProg`, `CStepStar`, `cstepFn`):**
   - Evaluation contexts are represented as inside-out continuation stacks (`List EvalFrame`)
     with `ValidFrame`/`ValidCtx` enforcing left-to-right call-by-value order.
   - `CStep R e e'` captures single-step reduction inside a top-level prompt `#_R`: `β_v`,
     arithmetic, product projections, sum `case`, `callcc` continuation capture, `ctrlC`
     control capture, and `topAbort` context discard.
   - `cstepFn` provides a computable one-step stepper proved sound and complete
     (`cstepFn_iff`), yielding immediate determinism (`cstep_deterministic`) and `rfl`-checked
     execution traces via `cevalFuel`.
4. **Source & Runtime Typing (`HasType`, `RHasType`, `CtxHasType`) and Classical Combinators:**
   - Source typing `HasType Γ e A` forbids `topAbort` and types `callcc` by Peirce's law,
     `ctrlC` by double-negation elimination, and `abort` by *ex falso quodlibet*.
   - Runtime typing `RHasType R Γ e A` conservatively extends `HasType` inside prompt `#_R`
     with `topAbort : R → B`, satisfying weakening, substitution, and context decomposition.
   - Concrete well-typed control terms inhabit Peirce's law (`callccTerm`), double-negation
     elimination (`dneTerm`), *ex falso* (`efqTerm`), Law of Excluded Middle (`lemTerm`, plus
     a `ctrlC`-based version `lemFromCtrlC`), classical De Morgan (`deMorganTerm`),
     contraposition (`contraposeTerm`), and mutual definability between `callcc` and `ctrlC`.

## Prior Art & Scope Note

Classical control-as-types and Curry–Howard interpretations of `call/cc` and Felleisen's `𝒞`
have extensive prior literature and mechanizations in Coq, Agda, and Lean (e.g., Griffin
1990; Murthy 1991; Harper–Duba–MacQueen 1993; Ariola–Herbelin 2003; Sørensen & Urzyczyn
2006; and mechanized classical realizability / λμ-calculus developments). This module gives a
self-contained, dependency-light Lean 4 core tailored to the double-negation CPS translation,
type soundness, Kripke separation, and cross-module bridges in the companion files.
-/

namespace PNP.Griffin90ClassicalControlCore

/-! ## Section 1: Types and Classical Formula Abbreviations -/

/-- Simple types of the classical control calculus `λ_C`, including uninhabited falsum `bot`,
base natural numbers `nat`, atomic propositions `atom`, arrows, disjoint sums, and products. -/
inductive CTy : Type
  | bot : CTy
  | nat : CTy
  | atom : Nat → CTy
  | arr : CTy → CTy → CTy
  | sum : CTy → CTy → CTy
  | prod : CTy → CTy → CTy
  deriving DecidableEq, Repr

/-- Logical negation `¬A := A → ⊥`. -/
def CTy.neg (A : CTy) : CTy := .arr A .bot

/-- Double negation `¬¬A := (A → ⊥) → ⊥`. -/
def CTy.dneg (A : CTy) : CTy := A.neg.neg

/-- Peirce's law type `((A → B) → A) → A`. -/
def CTy.peirce (A B : CTy) : CTy := .arr (.arr (.arr A B) A) A

/-- Double-negation elimination type `¬¬A → A`. -/
def CTy.dne (A : CTy) : CTy := .arr A.dneg A

/-- Law of Excluded Middle type `A + ¬A`. -/
def CTy.lem (A : CTy) : CTy := .sum A A.neg

/-- Classical De Morgan type `¬(A × B) → ¬A + ¬B`. -/
def CTy.deMorgan (A B : CTy) : CTy := .arr (CTy.prod A B).neg (.sum A.neg B.neg)

/-- Classical contraposition type `(¬B → ¬A) → (A → B)`. -/
def CTy.contrapose (A B : CTy) : CTy := .arr (.arr B.neg A.neg) (.arr A B)

/-- Typing context represented as a list of types ordered from innermost De Bruijn index `0`. -/
abbrev Ctx := List CTy

/-! ## Section 2: Terms, Values, Renaming, and Parallel Substitution -/

/-- Terms of `λ_C` in De Bruijn representation. Source programs use `abort`, `ctrlC`, and
`callcc`; `topAbort` is a runtime-only prompt-abort form generated when a captured
continuation is invoked inside a top-level prompt `#_R`. -/
inductive CExpr : Type
  | var : Nat → CExpr
  | natLit : Nat → CExpr
  | add : CExpr → CExpr → CExpr
  | mul : CExpr → CExpr → CExpr
  | ifZero : CExpr → CExpr → CExpr → CExpr
  | lam : CTy → CExpr → CExpr
  | app : CExpr → CExpr → CExpr
  | pair : CExpr → CExpr → CExpr
  | fst : CExpr → CExpr
  | snd : CExpr → CExpr
  | inl : CTy → CExpr → CExpr
  | inr : CTy → CExpr → CExpr
  | case : CExpr → CExpr → CExpr → CExpr
  | abort : CTy → CExpr → CExpr
  | ctrlC : CTy → CExpr → CExpr
  | callcc : CTy → CTy → CExpr → CExpr
  | topAbort : CTy → CExpr → CExpr
  deriving DecidableEq, Repr

/-- Top-level delimited program `#_R e`, pairing an observable answer type `answerTy` with a
body term `body`. -/
structure PromptProg : Type where
  -- Expected answer type `R` of the enclosing top-level prompt `#_R`.
  answerTy : CTy
  -- Current term evaluating inside the top-level prompt.
  body : CExpr
  deriving DecidableEq, Repr

/-- Boolean recognizer for call-by-value `λ_C` values: literals, abstractions, pairs of
values, and sum injections of values. -/
def isVal : CExpr → Bool
  | .natLit _ => true
  | .lam _ _ => true
  | .pair e₁ e₂ => isVal e₁ && isVal e₂
  | .inl _ e => isVal e
  | .inr _ e => isVal e
  | _ => false

/-- Propositional value predicate for call-by-value `λ_C`. -/
inductive IsVal : CExpr → Prop
  | natLit (n : Nat) : IsVal (.natLit n)
  | lam (A : CTy) (body : CExpr) : IsVal (.lam A body)
  | pair {v₁ v₂ : CExpr} : IsVal v₁ → IsVal v₂ → IsVal (.pair v₁ v₂)
  | inl (B : CTy) {v : CExpr} : IsVal v → IsVal (.inl B v)
  | inr (A : CTy) {v : CExpr} : IsVal v → IsVal (.inr A v)

/-- Equivalence between the computable value check `isVal` and `IsVal`. -/
theorem isVal_eq_true_iff (e : CExpr) : isVal e = true ↔ IsVal e := by
  induction e with
  | natLit n => simp [isVal]; exact IsVal.natLit n
  | lam A body _ => simp [isVal]; exact IsVal.lam A body
  | pair e₁ e₂ ih₁ ih₂ =>
      simp only [isVal, Bool.and_eq_true, ih₁, ih₂]
      exact ⟨fun ⟨h₁, h₂⟩ => IsVal.pair h₁ h₂, fun h => by cases h with | pair h₁ h₂ => exact ⟨h₁, h₂⟩⟩
  | inl B e ih =>
      simp only [isVal, ih]
      exact ⟨IsVal.inl B, fun h => by cases h with | inl _ h => exact h⟩
  | inr A e ih =>
      simp only [isVal, ih]
      exact ⟨IsVal.inr A, fun h => by cases h with | inr _ h => exact h⟩
  | var _ | add _ _ | mul _ _ | ifZero _ _ _ | app _ _ | fst _ | snd _ | case _ _ _
  | abort _ _ | ctrlC _ _ | callcc _ _ _ | topAbort _ _ =>
      simp only [isVal, Bool.false_eq_true, false_iff]
      intro h; cases h

/-- Boolean characterization of non-values. -/
theorem isVal_eq_false_iff (e : CExpr) : isVal e = false ↔ ¬ IsVal e := by
  rw [← isVal_eq_true_iff]
  cases isVal e <;> simp

/-- Lifts a De Bruijn variable renaming under a single binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Parallel variable renaming on `CExpr`. -/
def rename (ρ : Nat → Nat) : CExpr → CExpr
  | .var n => .var (ρ n)
  | .natLit n => .natLit n
  | .add e₁ e₂ => .add (rename ρ e₁) (rename ρ e₂)
  | .mul e₁ e₂ => .mul (rename ρ e₁) (rename ρ e₂)
  | .ifZero e₀ e₁ e₂ => .ifZero (rename ρ e₀) (rename ρ e₁) (rename ρ e₂)
  | .lam A body => .lam A (rename (liftRen ρ) body)
  | .app e₁ e₂ => .app (rename ρ e₁) (rename ρ e₂)
  | .pair e₁ e₂ => .pair (rename ρ e₁) (rename ρ e₂)
  | .fst e => .fst (rename ρ e)
  | .snd e => .snd (rename ρ e)
  | .inl B e => .inl B (rename ρ e)
  | .inr A e => .inr A (rename ρ e)
  | .case e e₁ e₂ => .case (rename ρ e) (rename (liftRen ρ) e₁) (rename (liftRen ρ) e₂)
  | .abort A e => .abort A (rename ρ e)
  | .ctrlC A e => .ctrlC A (rename ρ e)
  | .callcc A B e => .callcc A B (rename ρ e)
  | .topAbort B e => .topAbort B (rename ρ e)

/-- Lifting the identity renaming is the identity. -/
theorem liftRen_id : liftRen id = id := by
  funext n; cases n <;> rfl

/-- Lifting distributes over composition of renamings. -/
theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) : liftRen (ρ₁ ∘ ρ₂) = liftRen ρ₁ ∘ liftRen ρ₂ := by
  funext n; cases n <;> rfl

/-- Renaming by `id` is the identity on terms. -/
theorem rename_id (e : CExpr) : rename id e = e := by
  induction e with
  | var _ | natLit _ => rfl
  | lam _ _ ih => simp [rename, liftRen_id, ih]
  | case _ _ _ ih ih₁ ih₂ => simp [rename, liftRen_id, ih, ih₁, ih₂]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
      simp [rename, ih₁, ih₂]
  | ifZero _ _ _ ih₀ ih₁ ih₂ => simp [rename, ih₀, ih₁, ih₂]
  | fst _ ih | snd _ ih | inl _ _ ih | inr _ _ ih
  | abort _ _ ih | ctrlC _ _ ih | callcc _ _ _ ih | topAbort _ _ ih =>
      simp [rename, ih]

/-- Renaming composes functorially. -/
theorem rename_comp (ρ₁ ρ₂ : Nat → Nat) (e : CExpr) :
    rename ρ₁ (rename ρ₂ e) = rename (ρ₁ ∘ ρ₂) e := by
  induction e generalizing ρ₁ ρ₂ with
  | var _ | natLit _ => rfl
  | lam _ _ ih => simp [rename, ih, liftRen_comp]
  | case _ _ _ ih ih₁ ih₂ => simp [rename, ih, ih₁, ih₂, liftRen_comp]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
      simp [rename, ih₁, ih₂]
  | ifZero _ _ _ ih₀ ih₁ ih₂ => simp [rename, ih₀, ih₁, ih₂]
  | fst _ ih | snd _ ih | inl _ _ ih | inr _ _ ih
  | abort _ _ ih | ctrlC _ _ ih | callcc _ _ _ ih | topAbort _ _ ih =>
      simp [rename, ih]

/-- Renaming preserves values. -/
theorem isVal_rename (ρ : Nat → Nat) {e : CExpr} (h : IsVal e) : IsVal (rename ρ e) := by
  induction h with
  | natLit n => exact IsVal.natLit n
  | lam A body => exact IsVal.lam A (rename (liftRen ρ) body)
  | pair _ _ ih₁ ih₂ => exact IsVal.pair ih₁ ih₂
  | inl B _ ih => exact IsVal.inl B ih
  | inr A _ ih => exact IsVal.inr A ih

/-- Lifts a parallel substitution under a single binder. -/
def liftSub (σ : Nat → CExpr) : Nat → CExpr
  | 0 => .var 0
  | n + 1 => rename (· + 1) (σ n)

/-- Parallel substitution on `CExpr`. -/
def psubst (σ : Nat → CExpr) : CExpr → CExpr
  | .var n => σ n
  | .natLit n => .natLit n
  | .add e₁ e₂ => .add (psubst σ e₁) (psubst σ e₂)
  | .mul e₁ e₂ => .mul (psubst σ e₁) (psubst σ e₂)
  | .ifZero e₀ e₁ e₂ => .ifZero (psubst σ e₀) (psubst σ e₁) (psubst σ e₂)
  | .lam A body => .lam A (psubst (liftSub σ) body)
  | .app e₁ e₂ => .app (psubst σ e₁) (psubst σ e₂)
  | .pair e₁ e₂ => .pair (psubst σ e₁) (psubst σ e₂)
  | .fst e => .fst (psubst σ e)
  | .snd e => .snd (psubst σ e)
  | .inl B e => .inl B (psubst σ e)
  | .inr A e => .inr A (psubst σ e)
  | .case e e₁ e₂ => .case (psubst σ e) (psubst (liftSub σ) e₁) (psubst (liftSub σ) e₂)
  | .abort A e => .abort A (psubst σ e)
  | .ctrlC A e => .ctrlC A (psubst σ e)
  | .callcc A B e => .callcc A B (psubst σ e)
  | .topAbort B e => .topAbort B (psubst σ e)

/-- Single-variable substitution replacing De Bruijn index `0` with `s` and shifting higher
indices down by `1`. -/
def subst0 (s : CExpr) : Nat → CExpr
  | 0 => s
  | n + 1 => .var n

/-! ## Section 3: Evaluation Contexts and Deterministic CBV Control Semantics -/

/-- Single call-by-value evaluation frame of `λ_C`. -/
inductive EvalFrame : Type
  | addL : CExpr → EvalFrame
  | addR : CExpr → EvalFrame
  | mulL : CExpr → EvalFrame
  | mulR : CExpr → EvalFrame
  | ifZero : CExpr → CExpr → EvalFrame
  | appL : CExpr → EvalFrame
  | appR : CExpr → EvalFrame
  | pairL : CExpr → EvalFrame
  | pairR : CExpr → EvalFrame
  | fst : EvalFrame
  | snd : EvalFrame
  | inl : CTy → EvalFrame
  | inr : CTy → EvalFrame
  | case : CExpr → CExpr → EvalFrame
  | abort : CTy → EvalFrame
  | ctrlC : CTy → EvalFrame
  | callcc : CTy → CTy → EvalFrame
  deriving DecidableEq, Repr

/-- Inside-out evaluation context (continuation stack), with the innermost frame at the head. -/
abbrev EvalCtx := List EvalFrame

/-- Plugs an expression into a single evaluation frame. -/
def plugFrame (f : EvalFrame) (e : CExpr) : CExpr :=
  match f with
  | .addL e₂ => .add e e₂
  | .addR v₁ => .add v₁ e
  | .mulL e₂ => .mul e e₂
  | .mulR v₁ => .mul v₁ e
  | .ifZero e₁ e₂ => .ifZero e e₁ e₂
  | .appL e₂ => .app e e₂
  | .appR v₁ => .app v₁ e
  | .pairL e₂ => .pair e e₂
  | .pairR v₁ => .pair v₁ e
  | .fst => .fst e
  | .snd => .snd e
  | .inl B => .inl B e
  | .inr A => .inr A e
  | .case e₁ e₂ => .case e e₁ e₂
  | .abort A => .abort A e
  | .ctrlC A => .ctrlC A e
  | .callcc A B => .callcc A B e

/-- Plugs an expression into a continuation stack from innermost frame to outermost frame. -/
def fill : EvalCtx → CExpr → CExpr
  | [], e => e
  | f :: E, e => fill E (plugFrame f e)

/-- Filling an appended stack factors through filling the inner stack first. -/
theorem fill_append (E₁ E₂ : EvalCtx) (e : CExpr) :
    fill (E₁ ++ E₂) e = fill E₂ (fill E₁ e) := by
  induction E₁ generalizing e with
  | nil => rfl
  | cons f E₁ ih => exact ih (plugFrame f e)

/-- Applies a variable renaming across a single evaluation frame. -/
def renameFrame (ρ : Nat → Nat) : EvalFrame → EvalFrame
  | .addL e₂ => .addL (rename ρ e₂)
  | .addR v₁ => .addR (rename ρ v₁)
  | .mulL e₂ => .mulL (rename ρ e₂)
  | .mulR v₁ => .mulR (rename ρ v₁)
  | .ifZero e₁ e₂ => .ifZero (rename ρ e₁) (rename ρ e₂)
  | .appL e₂ => .appL (rename ρ e₂)
  | .appR v₁ => .appR (rename ρ v₁)
  | .pairL e₂ => .pairL (rename ρ e₂)
  | .pairR v₁ => .pairR (rename ρ v₁)
  | .fst => .fst
  | .snd => .snd
  | .inl B => .inl B
  | .inr A => .inr A
  | .case e₁ e₂ => .case (rename (liftRen ρ) e₁) (rename (liftRen ρ) e₂)
  | .abort A => .abort A
  | .ctrlC A => .ctrlC A
  | .callcc A B => .callcc A B

/-- Applies a variable renaming to every frame in an evaluation context. -/
def renameCtx (ρ : Nat → Nat) (E : EvalCtx) : EvalCtx :=
  E.map (renameFrame ρ)

/-- Renaming commutes with `plugFrame`. -/
theorem rename_plugFrame (ρ : Nat → Nat) (f : EvalFrame) (e : CExpr) :
    rename ρ (plugFrame f e) = plugFrame (renameFrame ρ f) (rename ρ e) := by
  cases f <;> rfl

/-- Renaming commutes with `fill`. -/
theorem rename_fill (ρ : Nat → Nat) (E : EvalCtx) (e : CExpr) :
    rename ρ (fill E e) = fill (renameCtx ρ E) (rename ρ e) := by
  induction E generalizing e with
  | nil => rfl
  | cons f E ih =>
      simp only [fill, renameCtx, List.map_cons]
      rw [ih (plugFrame f e), rename_plugFrame]
      rfl

/-- Left-to-right call-by-value validity of a single frame: any already-evaluated left
subterm must be a value. -/
def ValidFrame : EvalFrame → Prop
  | .addR v₁ => IsVal v₁
  | .mulR v₁ => IsVal v₁
  | .appR v₁ => IsVal v₁
  | .pairR v₁ => IsVal v₁
  | _ => True

/-- Left-to-right call-by-value validity of an entire evaluation context. -/
def ValidCtx (E : EvalCtx) : Prop :=
  ∀ f ∈ E, ValidFrame f

/-- The empty evaluation context is valid. -/
theorem validCtx_nil : ValidCtx [] := fun _ h => nomatch h

/-- Prepending a valid frame preserves `ValidCtx`. -/
theorem validCtx_cons {f : EvalFrame} {E : EvalCtx} (hf : ValidFrame f) (hE : ValidCtx E) :
    ValidCtx (f :: E) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact hf
  · exact hE g hg

/-- Renaming preserves frame validity. -/
theorem validFrame_rename (ρ : Nat → Nat) {f : EvalFrame} (h : ValidFrame f) :
    ValidFrame (renameFrame ρ f) := by
  cases f with
  | addR _ | mulR _ | appR _ | pairR _ => exact isVal_rename ρ h
  | _ => trivial

/-- Renaming preserves context validity. -/
theorem validCtx_rename (ρ : Nat → Nat) {E : EvalCtx} (h : ValidCtx E) :
    ValidCtx (renameCtx ρ E) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
  exact validFrame_rename ρ (h f hf)

/-- Plugging a non-value into any frame yields a non-value. -/
theorem not_isVal_plugFrame (f : EvalFrame) {e : CExpr} (hne : ¬ IsVal e) :
    ¬ IsVal (plugFrame f e) := by
  cases f with
  | pairL _ => intro hv; cases hv with | pair h₁ _ => exact hne h₁
  | pairR _ => intro hv; cases hv with | pair _ h₂ => exact hne h₂
  | inl _ => intro hv; cases hv with | inl _ h => exact hne h
  | inr _ => intro hv; cases hv with | inr _ h => exact hne h
  | _ => intro hv; cases hv

/-- Single-step deterministic call-by-value operational semantics of `λ_C` inside a top-level
prompt `#_R`. Notice how `callcc` captures `E` as `λx:A. topAbort B (E[x])`, `ctrlC` captures
`E` as `λx:A. topAbort ⊥ (E[x])` and wraps the body in `abort R`, and `topAbort` discards the
enclosing context `E`. -/
inductive CStep (R : CTy) : CExpr → CExpr → Prop
  | beta {E : EvalCtx} {A : CTy} {body v : CExpr} :
      ValidCtx E → IsVal v →
      CStep R (fill E (.app (.lam A body) v)) (fill E (psubst (subst0 v) body))
  | add {E : EvalCtx} (m n : Nat) :
      ValidCtx E →
      CStep R (fill E (.add (.natLit m) (.natLit n))) (fill E (.natLit (m + n)))
  | mul {E : EvalCtx} (m n : Nat) :
      ValidCtx E →
      CStep R (fill E (.mul (.natLit m) (.natLit n))) (fill E (.natLit (m * n)))
  | ifZeroZ {E : EvalCtx} (e₁ e₂ : CExpr) :
      ValidCtx E →
      CStep R (fill E (.ifZero (.natLit 0) e₁ e₂)) (fill E e₁)
  | ifZeroS {E : EvalCtx} (n : Nat) (e₁ e₂ : CExpr) :
      ValidCtx E →
      CStep R (fill E (.ifZero (.natLit (n + 1)) e₁ e₂)) (fill E e₂)
  | fst {E : EvalCtx} {v₁ v₂ : CExpr} :
      ValidCtx E → IsVal v₁ → IsVal v₂ →
      CStep R (fill E (.fst (.pair v₁ v₂))) (fill E v₁)
  | snd {E : EvalCtx} {v₁ v₂ : CExpr} :
      ValidCtx E → IsVal v₁ → IsVal v₂ →
      CStep R (fill E (.snd (.pair v₁ v₂))) (fill E v₂)
  | caseInl {E : EvalCtx} {B : CTy} {v e₁ e₂ : CExpr} :
      ValidCtx E → IsVal v →
      CStep R (fill E (.case (.inl B v) e₁ e₂)) (fill E (psubst (subst0 v) e₁))
  | caseInr {E : EvalCtx} {A : CTy} {v e₁ e₂ : CExpr} :
      ValidCtx E → IsVal v →
      CStep R (fill E (.case (.inr A v) e₁ e₂)) (fill E (psubst (subst0 v) e₂))
  | callcc {E : EvalCtx} {A B : CTy} {v : CExpr} :
      ValidCtx E → IsVal v →
      CStep R (fill E (.callcc A B v))
        (fill E (.app v (.lam A (.topAbort B (fill (renameCtx (· + 1) E) (.var 0))))))
  | ctrlC {E : EvalCtx} {A : CTy} {v : CExpr} :
      ValidCtx E → IsVal v →
      CStep R (fill E (.ctrlC A v))
        (.abort R (.app v (.lam A (.topAbort .bot (fill (renameCtx (· + 1) E) (.var 0))))))
  | topAbort {E : EvalCtx} (B : CTy) (e : CExpr) :
      ValidCtx E →
      CStep R (fill E (.topAbort B e)) e

/-- Reflexive-transitive closure of `CStep R`. -/
inductive CStepStar (R : CTy) : CExpr → CExpr → Prop
  | refl (e : CExpr) : CStepStar R e e
  | step {e₁ e₂ e₃ : CExpr} : CStep R e₁ e₂ → CStepStar R e₂ e₃ → CStepStar R e₁ e₃

/-- Single-step reduction on top-level delimited programs `#_R e`. -/
def PromptStep (p₁ p₂ : PromptProg) : Prop :=
  p₁.answerTy = p₂.answerTy ∧ CStep p₁.answerTy p₁.body p₂.body

/-- Multi-step reduction on top-level delimited programs `#_R e`. -/
def PromptStepStar (p₁ p₂ : PromptProg) : Prop :=
  p₁.answerTy = p₂.answerTy ∧ CStepStar p₁.answerTy p₁.body p₂.body

/-- Transitivity of `CStepStar`. -/
theorem CStepStar.trans {R : CTy} {e₁ e₂ e₃ : CExpr}
    (h₁ : CStepStar R e₁ e₂) (h₂ : CStepStar R e₂ e₃) : CStepStar R e₁ e₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact CStepStar.step hs (ih h₂)

/-- Lifts a single step into `CStepStar`. -/
theorem CStepStar.single {R : CTy} {e₁ e₂ : CExpr} (h : CStep R e₁ e₂) : CStepStar R e₁ e₂ :=
  CStepStar.step h (CStepStar.refl e₂)

/-! ## Section 4: Computable Decomposition, Executable Stepper, and Determinism -/

/-- Left-to-right call-by-value decomposition into `(E, r)` where `r` is the unique active
non-value subterm (redex or stuck head), returning `none` iff `e` is already a value. -/
def decomposeAux (acc : EvalCtx) : CExpr → Option (EvalCtx × CExpr)
  | .var n => some (acc, .var n)
  | .natLit _ => none
  | .lam _ _ => none
  | .add e₁ e₂ =>
      if isVal e₁ then
        if isVal e₂ then some (acc, .add e₁ e₂)
        else decomposeAux (.addR e₁ :: acc) e₂
      else decomposeAux (.addL e₂ :: acc) e₁
  | .mul e₁ e₂ =>
      if isVal e₁ then
        if isVal e₂ then some (acc, .mul e₁ e₂)
        else decomposeAux (.mulR e₁ :: acc) e₂
      else decomposeAux (.mulL e₂ :: acc) e₁
  | .ifZero e₀ e₁ e₂ =>
      if isVal e₀ then some (acc, .ifZero e₀ e₁ e₂)
      else decomposeAux (.ifZero e₁ e₂ :: acc) e₀
  | .app e₁ e₂ =>
      if isVal e₁ then
        if isVal e₂ then some (acc, .app e₁ e₂)
        else decomposeAux (.appR e₁ :: acc) e₂
      else decomposeAux (.appL e₂ :: acc) e₁
  | .pair e₁ e₂ =>
      if isVal e₁ then
        if isVal e₂ then none
        else decomposeAux (.pairR e₁ :: acc) e₂
      else decomposeAux (.pairL e₂ :: acc) e₁
  | .fst e =>
      if isVal e then some (acc, .fst e)
      else decomposeAux (.fst :: acc) e
  | .snd e =>
      if isVal e then some (acc, .snd e)
      else decomposeAux (.snd :: acc) e
  | .inl B e =>
      if isVal e then none
      else decomposeAux (.inl B :: acc) e
  | .inr A e =>
      if isVal e then none
      else decomposeAux (.inr A :: acc) e
  | .case e e₁ e₂ =>
      if isVal e then some (acc, .case e e₁ e₂)
      else decomposeAux (.case e₁ e₂ :: acc) e
  | .abort A e =>
      if isVal e then some (acc, .abort A e)
      else decomposeAux (.abort A :: acc) e
  | .ctrlC A e =>
      if isVal e then some (acc, .ctrlC A e)
      else decomposeAux (.ctrlC A :: acc) e
  | .callcc A B e =>
      if isVal e then some (acc, .callcc A B e)
      else decomposeAux (.callcc A B :: acc) e
  | .topAbort B e => some (acc, .topAbort B e)

/-- Contracts a single active redex `r` inside evaluation context `E` under prompt `#_R`. -/
def stepRedex (R : CTy) (E : EvalCtx) : CExpr → Option CExpr
  | .app (.lam _ body) v => if isVal v then some (fill E (psubst (subst0 v) body)) else none
  | .add (.natLit m) (.natLit n) => some (fill E (.natLit (m + n)))
  | .mul (.natLit m) (.natLit n) => some (fill E (.natLit (m * n)))
  | .ifZero (.natLit 0) e₁ _ => some (fill E e₁)
  | .ifZero (.natLit (_ + 1)) _ e₂ => some (fill E e₂)
  | .fst (.pair v₁ v₂) => if isVal v₁ && isVal v₂ then some (fill E v₁) else none
  | .snd (.pair v₁ v₂) => if isVal v₁ && isVal v₂ then some (fill E v₂) else none
  | .case (.inl _ v) e₁ _ => if isVal v then some (fill E (psubst (subst0 v) e₁)) else none
  | .case (.inr _ v) _ e₂ => if isVal v then some (fill E (psubst (subst0 v) e₂)) else none
  | .callcc A B v =>
      if isVal v then
        some (fill E (.app v (.lam A (.topAbort B (fill (renameCtx (· + 1) E) (.var 0))))))
      else none
  | .ctrlC A v =>
      if isVal v then
        some (.abort R (.app v (.lam A (.topAbort .bot (fill (renameCtx (· + 1) E) (.var 0))))))
      else none
  | .topAbort _ e => some e
  | _ => none

/-- Computable deterministic one-step evaluator for `λ_C` inside prompt `#_R`. -/
def cstepFn (R : CTy) (e : CExpr) : Option CExpr :=
  match decomposeAux [] e with
  | none => none
  | some (E, r) => stepRedex R E r

/-- Fuel-bounded multi-step evaluator returning the final term reached within `fuel` steps. -/
def cevalFuel (R : CTy) : Nat → CExpr → CExpr
  | 0, e => e
  | fuel + 1, e =>
      match cstepFn R e with
      | none => e
      | some e' => cevalFuel R fuel e'

/-- Soundness of `decomposeAux`: whenever it yields `(E, r)`, `E` is valid and `fill E r`
reconstructs `fill acc e`. -/
theorem decomposeAux_sound {acc E : EvalCtx} {e r : CExpr}
    (hacc : ValidCtx acc) (h : decomposeAux acc e = some (E, r)) :
    ValidCtx E ∧ fill E r = fill acc e := by
  induction e generalizing acc with
  | var n =>
      simp only [decomposeAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
  | natLit _ | lam _ _ => simp [decomposeAux] at h
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [decomposeAux] at h
      split at h
      · next hv₁ =>
        split at h
        · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
        · exact ih₂ (validCtx_cons (f := .addR e₁) ((isVal_eq_true_iff _).mp hv₁) hacc) h
      · exact ih₁ (validCtx_cons (f := .addL e₂) trivial hacc) h
  | mul e₁ e₂ ih₁ ih₂ =>
      simp only [decomposeAux] at h
      split at h
      · next hv₁ =>
        split at h
        · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
        · exact ih₂ (validCtx_cons (f := .mulR e₁) ((isVal_eq_true_iff _).mp hv₁) hacc) h
      · exact ih₁ (validCtx_cons (f := .mulL e₂) trivial hacc) h
  | ifZero e₀ e₁ e₂ ih₀ _ _ =>
      simp only [decomposeAux] at h
      split at h
      · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
      · exact ih₀ (validCtx_cons (f := .ifZero e₁ e₂) trivial hacc) h
  | app e₁ e₂ ih₁ ih₂ =>
      simp only [decomposeAux] at h
      split at h
      · next hv₁ =>
        split at h
        · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
        · exact ih₂ (validCtx_cons (f := .appR e₁) ((isVal_eq_true_iff _).mp hv₁) hacc) h
      · exact ih₁ (validCtx_cons (f := .appL e₂) trivial hacc) h
  | pair e₁ e₂ ih₁ ih₂ =>
      simp only [decomposeAux] at h
      split at h
      · next hv₁ =>
        split at h
        · cases h
        · exact ih₂ (validCtx_cons (f := .pairR e₁) ((isVal_eq_true_iff _).mp hv₁) hacc) h
      · exact ih₁ (validCtx_cons (f := .pairL e₂) trivial hacc) h
  | fst e ih =>
      simp only [decomposeAux] at h
      split at h
      · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
      · exact ih (validCtx_cons (f := .fst) trivial hacc) h
  | snd e ih =>
      simp only [decomposeAux] at h
      split at h
      · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
      · exact ih (validCtx_cons (f := .snd) trivial hacc) h
  | inl B e ih =>
      simp only [decomposeAux] at h
      split at h
      · cases h
      · exact ih (validCtx_cons (f := .inl B) trivial hacc) h
  | inr A e ih =>
      simp only [decomposeAux] at h
      split at h
      · cases h
      · exact ih (validCtx_cons (f := .inr A) trivial hacc) h
  | case e e₁ e₂ ih _ _ =>
      simp only [decomposeAux] at h
      split at h
      · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
      · exact ih (validCtx_cons (f := .case e₁ e₂) trivial hacc) h
  | abort A e ih =>
      simp only [decomposeAux] at h
      split at h
      · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
      · exact ih (validCtx_cons (f := .abort A) trivial hacc) h
  | ctrlC A e ih =>
      simp only [decomposeAux] at h
      split at h
      · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
      · exact ih (validCtx_cons (f := .ctrlC A) trivial hacc) h
  | callcc A B e ih =>
      simp only [decomposeAux] at h
      split at h
      · rcases Option.some.inj h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩
      · exact ih (validCtx_cons (f := .callcc A B) trivial hacc) h
  | topAbort B e _ =>
      simp only [decomposeAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨hacc, rfl⟩

/-- Single-frame inverse property of `decomposeAux` on non-values. -/
theorem decomposeAux_plugFrame (acc : EvalCtx) {f : EvalFrame} {e : CExpr}
    (hf : ValidFrame f) (hne : ¬ IsVal e) :
    decomposeAux acc (plugFrame f e) = decomposeAux (f :: acc) e := by
  have hfe : isVal e = false := (isVal_eq_false_iff e).mpr hne
  cases f with
  | addL e₂ => simp [plugFrame, decomposeAux, hfe]
  | addR v₁ =>
      have hv₁ : isVal v₁ = true := (isVal_eq_true_iff v₁).mpr hf
      simp [plugFrame, decomposeAux, hv₁, hfe]
  | mulL e₂ => simp [plugFrame, decomposeAux, hfe]
  | mulR v₁ =>
      have hv₁ : isVal v₁ = true := (isVal_eq_true_iff v₁).mpr hf
      simp [plugFrame, decomposeAux, hv₁, hfe]
  | ifZero e₁ e₂ => simp [plugFrame, decomposeAux, hfe]
  | appL e₂ => simp [plugFrame, decomposeAux, hfe]
  | appR v₁ =>
      have hv₁ : isVal v₁ = true := (isVal_eq_true_iff v₁).mpr hf
      simp [plugFrame, decomposeAux, hv₁, hfe]
  | pairL e₂ => simp [plugFrame, decomposeAux, hfe]
  | pairR v₁ =>
      have hv₁ : isVal v₁ = true := (isVal_eq_true_iff v₁).mpr hf
      simp [plugFrame, decomposeAux, hv₁, hfe]
  | fst | snd | inl _ | inr _ | case _ _ | abort _ | ctrlC _ | callcc _ _ =>
      simp [plugFrame, decomposeAux, hfe]

/-- Multi-frame inverse property of `decomposeAux` on any valid context and non-value focus. -/
theorem decomposeAux_fill (acc E : EvalCtx) {e : CExpr} (hE : ValidCtx E) (hne : ¬ IsVal e) :
    decomposeAux acc (fill E e) = decomposeAux (E ++ acc) e := by
  induction E generalizing acc e with
  | nil => rfl
  | cons f E ih =>
      have hf : ValidFrame f := hE f (List.mem_cons_self ..)
      have hE' : ValidCtx E := fun g hg => hE g (List.mem_cons_of_mem f hg)
      have hne' : ¬ IsVal (plugFrame f e) := not_isVal_plugFrame f hne
      calc decomposeAux acc (fill (f :: E) e)
          = decomposeAux acc (fill E (plugFrame f e)) := rfl
        _ = decomposeAux (E ++ acc) (plugFrame f e) := ih acc hE' hne'
        _ = decomposeAux (f :: (E ++ acc)) e := decomposeAux_plugFrame (E ++ acc) hf hne
        _ = decomposeAux ((f :: E) ++ acc) e := rfl

/-- Soundness of `stepRedex`: every returned term corresponds to a `CStep R` reduction. -/
theorem stepRedex_sound {R : CTy} {E : EvalCtx} {r e' : CExpr}
    (hE : ValidCtx E) (h : stepRedex R E r = some e') : CStep R (fill E r) e' := by
  cases r with
  | app e₁ e₂ =>
      cases e₁ with
      | lam A body =>
          simp only [stepRedex] at h
          split at h
          · next hv =>
            rcases Option.some.inj h with rfl
            exact CStep.beta hE ((isVal_eq_true_iff _).mp hv)
          · cases h
      | _ => simp [stepRedex] at h
  | add e₁ e₂ =>
      cases e₁ with
      | natLit m =>
          cases e₂ with
          | natLit n =>
              simp only [stepRedex, Option.some.injEq] at h
              subst h; exact CStep.add m n hE
          | _ => simp [stepRedex] at h
      | _ => simp [stepRedex] at h
  | mul e₁ e₂ =>
      cases e₁ with
      | natLit m =>
          cases e₂ with
          | natLit n =>
              simp only [stepRedex, Option.some.injEq] at h
              subst h; exact CStep.mul m n hE
          | _ => simp [stepRedex] at h
      | _ => simp [stepRedex] at h
  | ifZero e₀ e₁ e₂ =>
      cases e₀ with
      | natLit n =>
          cases n with
          | zero =>
              simp only [stepRedex, Option.some.injEq] at h
              subst h; exact CStep.ifZeroZ e₁ e₂ hE
          | succ m =>
              simp only [stepRedex, Option.some.injEq] at h
              subst h; exact CStep.ifZeroS m e₁ e₂ hE
      | _ => simp [stepRedex] at h
  | fst e =>
      cases e with
      | pair v₁ v₂ =>
          simp only [stepRedex] at h
          split at h
          · next hv =>
            rcases Bool.and_eq_true_iff.mp hv with ⟨hv₁, hv₂⟩
            rcases Option.some.inj h with rfl
            exact CStep.fst hE ((isVal_eq_true_iff _).mp hv₁) ((isVal_eq_true_iff _).mp hv₂)
          · cases h
      | _ => simp [stepRedex] at h
  | snd e =>
      cases e with
      | pair v₁ v₂ =>
          simp only [stepRedex] at h
          split at h
          · next hv =>
            rcases Bool.and_eq_true_iff.mp hv with ⟨hv₁, hv₂⟩
            rcases Option.some.inj h with rfl
            exact CStep.snd hE ((isVal_eq_true_iff _).mp hv₁) ((isVal_eq_true_iff _).mp hv₂)
          · cases h
      | _ => simp [stepRedex] at h
  | case e e₁ e₂ =>
      cases e with
      | inl B v =>
          simp only [stepRedex] at h
          split at h
          · next hv =>
            rcases Option.some.inj h with rfl
            exact CStep.caseInl hE ((isVal_eq_true_iff _).mp hv)
          · cases h
      | inr A v =>
          simp only [stepRedex] at h
          split at h
          · next hv =>
            rcases Option.some.inj h with rfl
            exact CStep.caseInr hE ((isVal_eq_true_iff _).mp hv)
          · cases h
      | _ => simp [stepRedex] at h
  | callcc A B v =>
      simp only [stepRedex] at h
      split at h
      · next hv =>
        rcases Option.some.inj h with rfl
        exact CStep.callcc hE ((isVal_eq_true_iff _).mp hv)
      · cases h
  | ctrlC A v =>
      simp only [stepRedex] at h
      split at h
      · next hv =>
        rcases Option.some.inj h with rfl
        exact CStep.ctrlC hE ((isVal_eq_true_iff _).mp hv)
      · cases h
  | topAbort B e =>
      simp only [stepRedex, Option.some.injEq] at h
      subst h; exact CStep.topAbort B e hE
  | var _ | natLit _ | lam _ _ | pair _ _ | inl _ _ | inr _ _ | abort _ _ =>
      simp [stepRedex] at h

/-- Exact soundness and completeness of the computable stepper `cstepFn` with respect to
`CStep`. -/
theorem cstepFn_iff {R : CTy} {e e' : CExpr} :
    cstepFn R e = some e' ↔ CStep R e e' := by
  constructor
  · intro h
    unfold cstepFn at h
    cases hd : decomposeAux [] e with
    | none => rw [hd] at h; cases h
    | some p =>
        rcases p with ⟨E, r⟩
        rw [hd] at h
        have ⟨hE, hfill⟩ := decomposeAux_sound validCtx_nil hd
        change fill E r = e at hfill
        rw [← hfill]
        exact stepRedex_sound hE h
  · intro h
    unfold cstepFn
    cases h with
    | @beta E A body v hE hv =>
        have hne : ¬ IsVal (.app (.lam A body) v) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        have hvb : isVal v = true := (isVal_eq_true_iff v).mpr hv
        simp [decomposeAux, isVal, hvb, stepRedex]
    | @add E m n hE =>
        have hne : ¬ IsVal (.add (.natLit m) (.natLit n)) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        simp [decomposeAux, isVal, stepRedex]
    | @mul E m n hE =>
        have hne : ¬ IsVal (.mul (.natLit m) (.natLit n)) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        simp [decomposeAux, isVal, stepRedex]
    | @ifZeroZ E e₁ e₂ hE =>
        have hne : ¬ IsVal (.ifZero (.natLit 0) e₁ e₂) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        simp [decomposeAux, isVal, stepRedex]
    | @ifZeroS E n e₁ e₂ hE =>
        have hne : ¬ IsVal (.ifZero (.natLit (n + 1)) e₁ e₂) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        simp [decomposeAux, isVal, stepRedex]
    | @fst E v₁ v₂ hE hv₁ hv₂ =>
        have hne : ¬ IsVal (.fst (.pair v₁ v₂)) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        have h1 : isVal v₁ = true := (isVal_eq_true_iff v₁).mpr hv₁
        have h2 : isVal v₂ = true := (isVal_eq_true_iff v₂).mpr hv₂
        simp [decomposeAux, isVal, h1, h2, stepRedex]
    | @snd E v₁ v₂ hE hv₁ hv₂ =>
        have hne : ¬ IsVal (.snd (.pair v₁ v₂)) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        have h1 : isVal v₁ = true := (isVal_eq_true_iff v₁).mpr hv₁
        have h2 : isVal v₂ = true := (isVal_eq_true_iff v₂).mpr hv₂
        simp [decomposeAux, isVal, h1, h2, stepRedex]
    | @caseInl E B v e₁ e₂ hE hv =>
        have hne : ¬ IsVal (.case (.inl B v) e₁ e₂) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        have hvb : isVal v = true := (isVal_eq_true_iff v).mpr hv
        simp [decomposeAux, isVal, hvb, stepRedex]
    | @caseInr E A v e₁ e₂ hE hv =>
        have hne : ¬ IsVal (.case (.inr A v) e₁ e₂) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        have hvb : isVal v = true := (isVal_eq_true_iff v).mpr hv
        simp [decomposeAux, isVal, hvb, stepRedex]
    | @callcc E A B v hE hv =>
        have hne : ¬ IsVal (.callcc A B v) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        have hvb : isVal v = true := (isVal_eq_true_iff v).mpr hv
        simp [decomposeAux, hvb, stepRedex]
    | @ctrlC E A v hE hv =>
        have hne : ¬ IsVal (.ctrlC A v) := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        have hvb : isVal v = true := (isVal_eq_true_iff v).mpr hv
        simp [decomposeAux, hvb, stepRedex]
    | @topAbort E B _ hE =>
        have hne : ¬ IsVal (.topAbort B e') := fun h => nomatch h
        rw [decomposeAux_fill [] E hE hne, List.append_nil]
        simp [decomposeAux, stepRedex]

/-- Call-by-value `λ_C` reduction inside `#_R` is strictly deterministic. -/
theorem cstep_deterministic {R : CTy} {e e₁ e₂ : CExpr}
    (h₁ : CStep R e e₁) (h₂ : CStep R e e₂) : e₁ = e₂ := by
  have h1 := cstepFn_iff.mpr h₁
  have h2 := cstepFn_iff.mpr h₂
  rw [h1] at h2
  exact Option.some.inj h2

/-- Every fuel-bounded evaluation `cevalFuel R fuel e` is a valid multi-step `CStepStar`
derivation. -/
theorem cstepStar_cevalFuel (R : CTy) (fuel : Nat) (e : CExpr) :
    CStepStar R e (cevalFuel R fuel e) := by
  induction fuel generalizing e with
  | zero => exact CStepStar.refl e
  | succ fuel ih =>
      simp only [cevalFuel]
      cases hs : cstepFn R e with
      | none => exact CStepStar.refl e
      | some e' => exact CStepStar.step (cstepFn_iff.mp hs) (ih e')

/-- Convenience corollary: if `cevalFuel R fuel e = v`, then `CStepStar R e v`. -/
theorem cstepStar_of_cevalFuel {R : CTy} {fuel : Nat} {e v : CExpr}
    (h : cevalFuel R fuel e = v) : CStepStar R e v := by
  rw [← h]; exact cstepStar_cevalFuel R fuel e

/-- Values never take a step under `CStep`. -/
theorem no_cstep_of_isVal {R : CTy} {v e' : CExpr} (hv : IsVal v) (hs : CStep R v e') : False := by
  have hfn := cstepFn_iff.mpr hs
  unfold cstepFn at hfn
  have hnone : ∀ acc, decomposeAux acc v = none := by
    induction hv with
    | natLit _ => intro _; rfl
    | lam _ _ => intro _; rfl
    | pair h₁ h₂ _ _ =>
        intro _
        simp [decomposeAux, (isVal_eq_true_iff _).mpr h₁, (isVal_eq_true_iff _).mpr h₂]
    | inl _ h _ => intro _; simp [decomposeAux, (isVal_eq_true_iff _).mpr h]
    | inr _ h _ => intro _; simp [decomposeAux, (isVal_eq_true_iff _).mpr h]
  rw [hnone []] at hfn
  cases hfn

/-! ## Section 5: Source Typing (`HasType`) and Runtime Prompt Typing (`RHasType`) -/

/-- Static source typing judgment `Γ ⊢ e : A` for `λ_C`. Notice that `topAbort` has NO
source typing rule: source programs only use `abort` (`⊥ → A`), `ctrlC` (`¬¬A → A`), and
`callcc` (`((A → B) → A) → A`), ensuring consistency (`¬ ∃ e, HasType [] e .bot`). -/
inductive HasType : Ctx → CExpr → CTy → Prop
  | var {Γ : Ctx} {x : Nat} {A : CTy} :
      Γ[x]? = some A → HasType Γ (.var x) A
  | natLit {Γ : Ctx} (n : Nat) :
      HasType Γ (.natLit n) .nat
  | add {Γ : Ctx} {e₁ e₂ : CExpr} :
      HasType Γ e₁ .nat → HasType Γ e₂ .nat → HasType Γ (.add e₁ e₂) .nat
  | mul {Γ : Ctx} {e₁ e₂ : CExpr} :
      HasType Γ e₁ .nat → HasType Γ e₂ .nat → HasType Γ (.mul e₁ e₂) .nat
  | ifZero {Γ : Ctx} {e₀ e₁ e₂ : CExpr} {A : CTy} :
      HasType Γ e₀ .nat → HasType Γ e₁ A → HasType Γ e₂ A → HasType Γ (.ifZero e₀ e₁ e₂) A
  | lam {Γ : Ctx} {A B : CTy} {body : CExpr} :
      HasType (A :: Γ) body B → HasType Γ (.lam A body) (.arr A B)
  | app {Γ : Ctx} {A B : CTy} {e₁ e₂ : CExpr} :
      HasType Γ e₁ (.arr A B) → HasType Γ e₂ A → HasType Γ (.app e₁ e₂) B
  | pair {Γ : Ctx} {A B : CTy} {e₁ e₂ : CExpr} :
      HasType Γ e₁ A → HasType Γ e₂ B → HasType Γ (.pair e₁ e₂) (.prod A B)
  | fst {Γ : Ctx} {A B : CTy} {e : CExpr} :
      HasType Γ e (.prod A B) → HasType Γ (.fst e) A
  | snd {Γ : Ctx} {A B : CTy} {e : CExpr} :
      HasType Γ e (.prod A B) → HasType Γ (.snd e) B
  | inl {Γ : Ctx} {A : CTy} (B : CTy) {e : CExpr} :
      HasType Γ e A → HasType Γ (.inl B e) (.sum A B)
  | inr {Γ : Ctx} (A : CTy) {B : CTy} {e : CExpr} :
      HasType Γ e B → HasType Γ (.inr A e) (.sum A B)
  | case {Γ : Ctx} {A B C : CTy} {e e₁ e₂ : CExpr} :
      HasType Γ e (.sum A B) → HasType (A :: Γ) e₁ C → HasType (B :: Γ) e₂ C →
      HasType Γ (.case e e₁ e₂) C
  | abort {Γ : Ctx} (A : CTy) {e : CExpr} :
      HasType Γ e .bot → HasType Γ (.abort A e) A
  | ctrlC {Γ : Ctx} (A : CTy) {e : CExpr} :
      HasType Γ e A.dneg → HasType Γ (.ctrlC A e) A
  | callcc {Γ : Ctx} (A B : CTy) {e : CExpr} :
      HasType Γ e (.arr (.arr A B) A) → HasType Γ (.callcc A B e) A

/-- Runtime typing judgment `Γ ⊢_R e : A` inside a top-level prompt `#_R` of answer type `R`.
Extends `HasType` with the single runtime rule `topAbort : R → B` for jumping back to the
enclosing prompt `#_R`. -/
inductive RHasType (R : CTy) : Ctx → CExpr → CTy → Prop
  | var {Γ : Ctx} {x : Nat} {A : CTy} :
      Γ[x]? = some A → RHasType R Γ (.var x) A
  | natLit {Γ : Ctx} (n : Nat) :
      RHasType R Γ (.natLit n) .nat
  | add {Γ : Ctx} {e₁ e₂ : CExpr} :
      RHasType R Γ e₁ .nat → RHasType R Γ e₂ .nat → RHasType R Γ (.add e₁ e₂) .nat
  | mul {Γ : Ctx} {e₁ e₂ : CExpr} :
      RHasType R Γ e₁ .nat → RHasType R Γ e₂ .nat → RHasType R Γ (.mul e₁ e₂) .nat
  | ifZero {Γ : Ctx} {e₀ e₁ e₂ : CExpr} {A : CTy} :
      RHasType R Γ e₀ .nat → RHasType R Γ e₁ A → RHasType R Γ e₂ A →
      RHasType R Γ (.ifZero e₀ e₁ e₂) A
  | lam {Γ : Ctx} {A B : CTy} {body : CExpr} :
      RHasType R (A :: Γ) body B → RHasType R Γ (.lam A body) (.arr A B)
  | app {Γ : Ctx} {A B : CTy} {e₁ e₂ : CExpr} :
      RHasType R Γ e₁ (.arr A B) → RHasType R Γ e₂ A → RHasType R Γ (.app e₁ e₂) B
  | pair {Γ : Ctx} {A B : CTy} {e₁ e₂ : CExpr} :
      RHasType R Γ e₁ A → RHasType R Γ e₂ B → RHasType R Γ (.pair e₁ e₂) (.prod A B)
  | fst {Γ : Ctx} {A B : CTy} {e : CExpr} :
      RHasType R Γ e (.prod A B) → RHasType R Γ (.fst e) A
  | snd {Γ : Ctx} {A B : CTy} {e : CExpr} :
      RHasType R Γ e (.prod A B) → RHasType R Γ (.snd e) B
  | inl {Γ : Ctx} {A : CTy} (B : CTy) {e : CExpr} :
      RHasType R Γ e A → RHasType R Γ (.inl B e) (.sum A B)
  | inr {Γ : Ctx} (A : CTy) {B : CTy} {e : CExpr} :
      RHasType R Γ e B → RHasType R Γ (.inr A e) (.sum A B)
  | case {Γ : Ctx} {A B C : CTy} {e e₁ e₂ : CExpr} :
      RHasType R Γ e (.sum A B) → RHasType R (A :: Γ) e₁ C → RHasType R (B :: Γ) e₂ C →
      RHasType R Γ (.case e e₁ e₂) C
  | abort {Γ : Ctx} (A : CTy) {e : CExpr} :
      RHasType R Γ e .bot → RHasType R Γ (.abort A e) A
  | ctrlC {Γ : Ctx} (A : CTy) {e : CExpr} :
      RHasType R Γ e A.dneg → RHasType R Γ (.ctrlC A e) A
  | callcc {Γ : Ctx} (A B : CTy) {e : CExpr} :
      RHasType R Γ e (.arr (.arr A B) A) → RHasType R Γ (.callcc A B e) A
  | topAbort {Γ : Ctx} (B : CTy) {e : CExpr} :
      RHasType R Γ e R → RHasType R Γ (.topAbort B e) B

/-- Every well-typed source `λ_C` term is well-typed at runtime under any prompt type `R`. -/
theorem HasType.toRHasType {R : CTy} {Γ : Ctx} {e : CExpr} {A : CTy}
    (h : HasType Γ e A) : RHasType R Γ e A := by
  induction h with
  | var hx => exact RHasType.var hx
  | natLit n => exact RHasType.natLit n
  | add _ _ ih₁ ih₂ => exact RHasType.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact RHasType.mul ih₁ ih₂
  | ifZero _ _ _ ih₀ ih₁ ih₂ => exact RHasType.ifZero ih₀ ih₁ ih₂
  | lam _ ih => exact RHasType.lam ih
  | app _ _ ih₁ ih₂ => exact RHasType.app ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact RHasType.pair ih₁ ih₂
  | fst _ ih => exact RHasType.fst ih
  | snd _ ih => exact RHasType.snd ih
  | inl B _ ih => exact RHasType.inl B ih
  | inr A _ ih => exact RHasType.inr A ih
  | case _ _ _ ih ih₁ ih₂ => exact RHasType.case ih ih₁ ih₂
  | abort A _ ih => exact RHasType.abort A ih
  | ctrlC A _ ih => exact RHasType.ctrlC A ih
  | callcc A B _ ih => exact RHasType.callcc A B ih

/-- Lifting a context-preserving renaming under one binder preserves context lookups. -/
theorem liftRen_ctx_ok {Γ Δ : Ctx} {ρ : Nat → Nat} {T : CTy}
    (hρ : ∀ x A, Γ[x]? = some A → Δ[ρ x]? = some A) :
    ∀ x A, (T :: Γ)[x]? = some A → (T :: Δ)[liftRen ρ x]? = some A := by
  intro x A hx
  cases x with
  | zero => simpa [liftRen] using hx
  | succ n => simpa [liftRen] using hρ n A hx

/-- Runtime typing is preserved under any context-preserving variable renaming. -/
theorem rHasType_rename {R : CTy} {Γ Δ : Ctx} {ρ : Nat → Nat} {e : CExpr} {A : CTy}
    (hρ : ∀ x T, Γ[x]? = some T → Δ[ρ x]? = some T) (h : RHasType R Γ e A) :
    RHasType R Δ (rename ρ e) A := by
  induction h generalizing Δ ρ with
  | var hx => exact RHasType.var (hρ _ _ hx)
  | natLit n => exact RHasType.natLit n
  | add _ _ ih₁ ih₂ => exact RHasType.add (ih₁ hρ) (ih₂ hρ)
  | mul _ _ ih₁ ih₂ => exact RHasType.mul (ih₁ hρ) (ih₂ hρ)
  | ifZero _ _ _ ih₀ ih₁ ih₂ => exact RHasType.ifZero (ih₀ hρ) (ih₁ hρ) (ih₂ hρ)
  | lam _ ih => exact RHasType.lam (ih (liftRen_ctx_ok hρ))
  | app _ _ ih₁ ih₂ => exact RHasType.app (ih₁ hρ) (ih₂ hρ)
  | pair _ _ ih₁ ih₂ => exact RHasType.pair (ih₁ hρ) (ih₂ hρ)
  | fst _ ih => exact RHasType.fst (ih hρ)
  | snd _ ih => exact RHasType.snd (ih hρ)
  | inl B _ ih => exact RHasType.inl B (ih hρ)
  | inr A _ ih => exact RHasType.inr A (ih hρ)
  | case _ _ _ ih ih₁ ih₂ =>
      exact RHasType.case (ih hρ) (ih₁ (liftRen_ctx_ok hρ)) (ih₂ (liftRen_ctx_ok hρ))
  | abort A _ ih => exact RHasType.abort A (ih hρ)
  | ctrlC A _ ih => exact RHasType.ctrlC A (ih hρ)
  | callcc A B _ ih => exact RHasType.callcc A B (ih hρ)
  | topAbort B _ ih => exact RHasType.topAbort B (ih hρ)

/-- Weakening runtime typing by prepending one type onto the context. -/
theorem rHasType_weaken {R : CTy} {Γ : Ctx} {e : CExpr} {A T : CTy}
    (h : RHasType R Γ e A) : RHasType R (T :: Γ) (rename (· + 1) e) A :=
  rHasType_rename (ρ := (· + 1)) (fun _ _ hx => hx) h

/-- Lifting a well-typed substitution under one binder preserves substitution typing. -/
theorem liftSub_ctx_ok {R : CTy} {Γ Δ : Ctx} {σ : Nat → CExpr} {T : CTy}
    (hσ : ∀ x A, Γ[x]? = some A → RHasType R Δ (σ x) A) :
    ∀ x A, (T :: Γ)[x]? = some A → RHasType R (T :: Δ) (liftSub σ x) A := by
  intro x A hx
  cases x with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx; exact RHasType.var rfl
  | succ n =>
      exact rHasType_weaken (hσ n A hx)

/-- Runtime typing is preserved under parallel substitution. -/
theorem rHasType_psubst {R : CTy} {Γ Δ : Ctx} {σ : Nat → CExpr} {e : CExpr} {A : CTy}
    (hσ : ∀ x T, Γ[x]? = some T → RHasType R Δ (σ x) T) (h : RHasType R Γ e A) :
    RHasType R Δ (psubst σ e) A := by
  induction h generalizing Δ σ with
  | var hx => exact hσ _ _ hx
  | natLit n => exact RHasType.natLit n
  | add _ _ ih₁ ih₂ => exact RHasType.add (ih₁ hσ) (ih₂ hσ)
  | mul _ _ ih₁ ih₂ => exact RHasType.mul (ih₁ hσ) (ih₂ hσ)
  | ifZero _ _ _ ih₀ ih₁ ih₂ => exact RHasType.ifZero (ih₀ hσ) (ih₁ hσ) (ih₂ hσ)
  | lam _ ih => exact RHasType.lam (ih (liftSub_ctx_ok hσ))
  | app _ _ ih₁ ih₂ => exact RHasType.app (ih₁ hσ) (ih₂ hσ)
  | pair _ _ ih₁ ih₂ => exact RHasType.pair (ih₁ hσ) (ih₂ hσ)
  | fst _ ih => exact RHasType.fst (ih hσ)
  | snd _ ih => exact RHasType.snd (ih hσ)
  | inl B _ ih => exact RHasType.inl B (ih hσ)
  | inr A _ ih => exact RHasType.inr A (ih hσ)
  | case _ _ _ ih ih₁ ih₂ =>
      exact RHasType.case (ih hσ) (ih₁ (liftSub_ctx_ok hσ)) (ih₂ (liftSub_ctx_ok hσ))
  | abort A _ ih => exact RHasType.abort A (ih hσ)
  | ctrlC A _ ih => exact RHasType.ctrlC A (ih hσ)
  | callcc A B _ ih => exact RHasType.callcc A B (ih hσ)
  | topAbort B _ ih => exact RHasType.topAbort B (ih hσ)

/-- Single-variable runtime substitution lemma (`β_v` and `case`). -/
theorem rHasType_subst0 {R : CTy} {Γ : Ctx} {body s : CExpr} {A B : CTy}
    (hbody : RHasType R (A :: Γ) body B) (hs : RHasType R Γ s A) :
    RHasType R Γ (psubst (subst0 s) body) B := by
  refine rHasType_psubst (σ := subst0 s) ?_ hbody
  intro x T hx
  cases x with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx; exact hs
  | succ n => exact RHasType.var hx

/-- Source typing is preserved under context-preserving renaming. -/
theorem hasType_rename {Γ Δ : Ctx} {ρ : Nat → Nat} {e : CExpr} {A : CTy}
    (hρ : ∀ x T, Γ[x]? = some T → Δ[ρ x]? = some T) (h : HasType Γ e A) :
    HasType Δ (rename ρ e) A := by
  induction h generalizing Δ ρ with
  | var hx => exact HasType.var (hρ _ _ hx)
  | natLit n => exact HasType.natLit n
  | add _ _ ih₁ ih₂ => exact HasType.add (ih₁ hρ) (ih₂ hρ)
  | mul _ _ ih₁ ih₂ => exact HasType.mul (ih₁ hρ) (ih₂ hρ)
  | ifZero _ _ _ ih₀ ih₁ ih₂ => exact HasType.ifZero (ih₀ hρ) (ih₁ hρ) (ih₂ hρ)
  | lam _ ih => exact HasType.lam (ih (liftRen_ctx_ok hρ))
  | app _ _ ih₁ ih₂ => exact HasType.app (ih₁ hρ) (ih₂ hρ)
  | pair _ _ ih₁ ih₂ => exact HasType.pair (ih₁ hρ) (ih₂ hρ)
  | fst _ ih => exact HasType.fst (ih hρ)
  | snd _ ih => exact HasType.snd (ih hρ)
  | inl B _ ih => exact HasType.inl B (ih hρ)
  | inr A _ ih => exact HasType.inr A (ih hρ)
  | case _ _ _ ih ih₁ ih₂ =>
      exact HasType.case (ih hρ) (ih₁ (liftRen_ctx_ok hρ)) (ih₂ (liftRen_ctx_ok hρ))
  | abort A _ ih => exact HasType.abort A (ih hρ)
  | ctrlC A _ ih => exact HasType.ctrlC A (ih hρ)
  | callcc A B _ ih => exact HasType.callcc A B (ih hρ)

/-- Typing judgment for a single evaluation frame `f` taking hole type `A` to result type `B`
inside prompt `#_R`. -/
inductive FrameHasType (R : CTy) (Γ : Ctx) : EvalFrame → CTy → CTy → Prop
  | addL {e₂ : CExpr} : RHasType R Γ e₂ .nat → FrameHasType R Γ (.addL e₂) .nat .nat
  | addR {v₁ : CExpr} : RHasType R Γ v₁ .nat → FrameHasType R Γ (.addR v₁) .nat .nat
  | mulL {e₂ : CExpr} : RHasType R Γ e₂ .nat → FrameHasType R Γ (.mulL e₂) .nat .nat
  | mulR {v₁ : CExpr} : RHasType R Γ v₁ .nat → FrameHasType R Γ (.mulR v₁) .nat .nat
  | ifZero {e₁ e₂ : CExpr} {A : CTy} :
      RHasType R Γ e₁ A → RHasType R Γ e₂ A → FrameHasType R Γ (.ifZero e₁ e₂) .nat A
  | appL {e₂ : CExpr} {A B : CTy} :
      RHasType R Γ e₂ A → FrameHasType R Γ (.appL e₂) (.arr A B) B
  | appR {v₁ : CExpr} {A B : CTy} :
      RHasType R Γ v₁ (.arr A B) → FrameHasType R Γ (.appR v₁) A B
  | pairL {e₂ : CExpr} {A B : CTy} :
      RHasType R Γ e₂ B → FrameHasType R Γ (.pairL e₂) A (.prod A B)
  | pairR {v₁ : CExpr} {A B : CTy} :
      RHasType R Γ v₁ A → FrameHasType R Γ (.pairR v₁) B (.prod A B)
  | fst {A B : CTy} : FrameHasType R Γ .fst (.prod A B) A
  | snd {A B : CTy} : FrameHasType R Γ .snd (.prod A B) B
  | inl {A : CTy} (B : CTy) : FrameHasType R Γ (.inl B) A (.sum A B)
  | inr (A : CTy) {B : CTy} : FrameHasType R Γ (.inr A) B (.sum A B)
  | case {A B C : CTy} {e₁ e₂ : CExpr} :
      RHasType R (A :: Γ) e₁ C → RHasType R (B :: Γ) e₂ C →
      FrameHasType R Γ (.case e₁ e₂) (.sum A B) C
  | abort (A : CTy) : FrameHasType R Γ (.abort A) .bot A
  | ctrlC (A : CTy) : FrameHasType R Γ (.ctrlC A) A.dneg A
  | callcc (A B : CTy) : FrameHasType R Γ (.callcc A B) (.arr (.arr A B) A) A

/-- Typing judgment for a continuation stack `E` mapping hole type `A` to outer type `C`. -/
inductive CtxHasType (R : CTy) (Γ : Ctx) : EvalCtx → CTy → CTy → Prop
  | nil (A : CTy) : CtxHasType R Γ [] A A
  | cons {f : EvalFrame} {E : EvalCtx} {A B C : CTy} :
      FrameHasType R Γ f A B → CtxHasType R Γ E B C → CtxHasType R Γ (f :: E) A C

/-- Plugging a well-typed term into a well-typed frame yields a well-typed term. -/
theorem plugFrame_typing {R : CTy} {Γ : Ctx} {f : EvalFrame} {e : CExpr} {A B : CTy}
    (hf : FrameHasType R Γ f A B) (he : RHasType R Γ e A) :
    RHasType R Γ (plugFrame f e) B := by
  cases hf with
  | addL h₂ => exact RHasType.add he h₂
  | addR h₁ => exact RHasType.add h₁ he
  | mulL h₂ => exact RHasType.mul he h₂
  | mulR h₁ => exact RHasType.mul h₁ he
  | ifZero h₁ h₂ => exact RHasType.ifZero he h₁ h₂
  | appL h₂ => exact RHasType.app he h₂
  | appR h₁ => exact RHasType.app h₁ he
  | pairL h₂ => exact RHasType.pair he h₂
  | pairR h₁ => exact RHasType.pair h₁ he
  | fst => exact RHasType.fst he
  | snd => exact RHasType.snd he
  | inl B => exact RHasType.inl B he
  | inr A => exact RHasType.inr A he
  | case h₁ h₂ => exact RHasType.case he h₁ h₂
  | abort => exact RHasType.abort _ he
  | ctrlC => exact RHasType.ctrlC _ he
  | callcc => exact RHasType.callcc _ _ he

/-- Inverting the typing of `plugFrame f e` extracts the hole type `A`. -/
theorem plugFrame_typing_inv {R : CTy} {Γ : Ctx} {f : EvalFrame} {e : CExpr} {B : CTy}
    (h : RHasType R Γ (plugFrame f e) B) :
    ∃ A, RHasType R Γ e A ∧ FrameHasType R Γ f A B := by
  cases f with
  | addL e₂ => cases h with | add h₁ h₂ => exact ⟨.nat, h₁, FrameHasType.addL h₂⟩
  | addR v₁ => cases h with | add h₁ h₂ => exact ⟨.nat, h₂, FrameHasType.addR h₁⟩
  | mulL e₂ => cases h with | mul h₁ h₂ => exact ⟨.nat, h₁, FrameHasType.mulL h₂⟩
  | mulR v₁ => cases h with | mul h₁ h₂ => exact ⟨.nat, h₂, FrameHasType.mulR h₁⟩
  | ifZero e₁ e₂ => cases h with | ifZero h₀ h₁ h₂ => exact ⟨.nat, h₀, FrameHasType.ifZero h₁ h₂⟩
  | appL e₂ => cases h with | app h₁ h₂ => exact ⟨_, h₁, FrameHasType.appL h₂⟩
  | appR v₁ => cases h with | app h₁ h₂ => exact ⟨_, h₂, FrameHasType.appR h₁⟩
  | pairL e₂ => cases h with | pair h₁ h₂ => exact ⟨_, h₁, FrameHasType.pairL h₂⟩
  | pairR v₁ => cases h with | pair h₁ h₂ => exact ⟨_, h₂, FrameHasType.pairR h₁⟩
  | fst => cases h with | fst he => exact ⟨_, he, FrameHasType.fst⟩
  | snd => cases h with | snd he => exact ⟨_, he, FrameHasType.snd⟩
  | inl B => cases h with | inl _ he => exact ⟨_, he, FrameHasType.inl B⟩
  | inr A => cases h with | inr _ he => exact ⟨_, he, FrameHasType.inr A⟩
  | case e₁ e₂ => cases h with | case he h₁ h₂ => exact ⟨_, he, FrameHasType.case h₁ h₂⟩
  | abort _ => cases h; exact ⟨.bot, ‹_›, FrameHasType.abort _⟩
  | ctrlC _ => cases h; exact ⟨B.dneg, ‹_›, FrameHasType.ctrlC _⟩
  | callcc _ B' => cases h; exact ⟨_, ‹_›, FrameHasType.callcc _ B'⟩

/-- Plugging a well-typed term into a well-typed continuation stack yields a well-typed term. -/
theorem fill_typing {R : CTy} {Γ : Ctx} {E : EvalCtx} {e : CExpr} {A C : CTy}
    (hE : CtxHasType R Γ E A C) (he : RHasType R Γ e A) :
    RHasType R Γ (fill E e) C := by
  induction hE generalizing e with
  | nil _ => exact he
  | cons hf _ ih => exact ih (plugFrame_typing hf he)

/-- Decomposing the typing of `fill E e` yields the hole type `A`, a typing of `e`, and a
typing of the continuation stack `E`. -/
theorem fill_typing_inv {R : CTy} {Γ : Ctx} {E : EvalCtx} {e : CExpr} {C : CTy}
    (h : RHasType R Γ (fill E e) C) :
    ∃ A, RHasType R Γ e A ∧ CtxHasType R Γ E A C := by
  induction E generalizing e with
  | nil => exact ⟨C, h, CtxHasType.nil C⟩
  | cons f E ih =>
      obtain ⟨B, hfe, hE⟩ := ih h
      obtain ⟨A, he, hf⟩ := plugFrame_typing_inv hfe
      exact ⟨A, he, CtxHasType.cons hf hE⟩

/-- Frame typing is preserved by context-preserving renaming. -/
theorem frameHasType_rename {R : CTy} {Γ Δ : Ctx} {ρ : Nat → Nat} {f : EvalFrame} {A B : CTy}
    (hρ : ∀ x T, Γ[x]? = some T → Δ[ρ x]? = some T) (h : FrameHasType R Γ f A B) :
    FrameHasType R Δ (renameFrame ρ f) A B := by
  cases h with
  | addL h₂ => exact FrameHasType.addL (rHasType_rename hρ h₂)
  | addR h₁ => exact FrameHasType.addR (rHasType_rename hρ h₁)
  | mulL h₂ => exact FrameHasType.mulL (rHasType_rename hρ h₂)
  | mulR h₁ => exact FrameHasType.mulR (rHasType_rename hρ h₁)
  | ifZero h₁ h₂ => exact FrameHasType.ifZero (rHasType_rename hρ h₁) (rHasType_rename hρ h₂)
  | appL h₂ => exact FrameHasType.appL (rHasType_rename hρ h₂)
  | appR h₁ => exact FrameHasType.appR (rHasType_rename hρ h₁)
  | pairL h₂ => exact FrameHasType.pairL (rHasType_rename hρ h₂)
  | pairR h₁ => exact FrameHasType.pairR (rHasType_rename hρ h₁)
  | fst => exact FrameHasType.fst
  | snd => exact FrameHasType.snd
  | inl B => exact FrameHasType.inl B
  | inr A => exact FrameHasType.inr A
  | case h₁ h₂ =>
      exact FrameHasType.case
        (rHasType_rename (liftRen_ctx_ok hρ) h₁)
        (rHasType_rename (liftRen_ctx_ok hρ) h₂)
  | abort => exact FrameHasType.abort _
  | ctrlC => exact FrameHasType.ctrlC _
  | callcc => exact FrameHasType.callcc _ _

/-- Stack typing is preserved by context-preserving renaming. -/
theorem ctxHasType_rename {R : CTy} {Γ Δ : Ctx} {ρ : Nat → Nat} {E : EvalCtx} {A C : CTy}
    (hρ : ∀ x T, Γ[x]? = some T → Δ[ρ x]? = some T) (h : CtxHasType R Γ E A C) :
    CtxHasType R Δ (renameCtx ρ E) A C := by
  induction h with
  | nil A => exact CtxHasType.nil A
  | cons hf _ ih => exact CtxHasType.cons (frameHasType_rename hρ hf) ih

/-! ## Section 6: Classical Logic Combinators as Concrete Control Programs -/

/-- `call/cc` as a closed combinator inhabiting Peirce's law `((A → B) → A) → A`. -/
def callccTerm (A B : CTy) : CExpr :=
  .lam (.arr (.arr A B) A) (.callcc A B (.var 0))

/-- Felleisen's `𝒞` as a closed combinator inhabiting Double-Negation Elimination `¬¬A → A`. -/
def dneTerm (A : CTy) : CExpr :=
  .lam A.dneg (.ctrlC A (.var 0))

/-- `abort` as a closed combinator inhabiting *ex falso quodlibet* `⊥ → A`. -/
def efqTerm (A : CTy) : CExpr :=
  .lam .bot (.abort A (.var 0))

/-- Law of Excluded Middle `A + ¬A` realized directly via `callcc`: initially returns the
`inr` refutation `λa:A. k (inl a)` which, if ever called with an `a : A`, backtracks to the
captured continuation `k` with `inl a`. -/
def lemTerm (A : CTy) : CExpr :=
  .callcc A.lem .bot
    (.lam (.arr A.lem .bot)
      (.inr A (.lam A (.app (.var 1) (.inl A.neg (.var 0))))))

/-- Law of Excluded Middle `A + ¬A` realized directly via Felleisen's `ctrlC`. -/
def lemFromCtrlC (A : CTy) : CExpr :=
  .ctrlC A.lem
    (.lam A.lem.neg
      (.app (.var 0) (.inr A (.lam A (.app (.var 1) (.inl A.neg (.var 0)))))))

/-- Classical De Morgan's law `¬(A × B) → ¬A + ¬B` constructed from `lemTerm`. -/
def deMorganTerm (A B : CTy) : CExpr :=
  .lam (CTy.prod A B).neg
    (.case (lemTerm A)
      (.inr A.neg (.lam B (.app (.var 2) (.pair (.var 1) (.var 0)))))
      (.inl B.neg (.var 0)))

/-- Classical contraposition `(¬B → ¬A) → (A → B)` realized via `ctrlC`. -/
def contraposeTerm (A B : CTy) : CExpr :=
  .lam (.arr B.neg A.neg)
    (.lam A
      (.ctrlC B (.lam B.neg (.app (.app (.var 2) (.var 0)) (.var 1)))))

/-- Derives Peirce's law (`callcc`) from Felleisen's `ctrlC` and `abort`. -/
def callccFromCtrlC (A B : CTy) : CExpr :=
  .lam (.arr (.arr A B) A)
    (.ctrlC A
      (.lam A.neg
        (.app (.var 0)
          (.app (.var 1) (.lam A (.abort B (.app (.var 1) (.var 0))))))))

/-- Derives Double-Negation Elimination (`ctrlC`) from `callcc` and `abort`. -/
def ctrlCFromCallcc (A : CTy) : CExpr :=
  .lam A.dneg
    (.callcc A .bot
      (.lam A.neg (.abort A (.app (.var 1) (.var 0)))))

/-- `callccTerm A B` inhabits Peirce's law `((A → B) → A) → A` in `λ_C`. -/
theorem hasType_callccTerm (Γ : Ctx) (A B : CTy) :
    HasType Γ (callccTerm A B) (CTy.peirce A B) :=
  HasType.lam (HasType.callcc A B (HasType.var rfl))

/-- `dneTerm A` inhabits Double-Negation Elimination `¬¬A → A` in `λ_C`. -/
theorem hasType_dneTerm (Γ : Ctx) (A : CTy) :
    HasType Γ (dneTerm A) (CTy.dne A) :=
  HasType.lam (HasType.ctrlC A (HasType.var rfl))

/-- `efqTerm A` inhabits *ex falso quodlibet* `⊥ → A` in `λ_C`. -/
theorem hasType_efqTerm (Γ : Ctx) (A : CTy) :
    HasType Γ (efqTerm A) (.arr .bot A) :=
  HasType.lam (HasType.abort A (HasType.var rfl))

/-- `lemTerm A` inhabits the Law of Excluded Middle `A + ¬A` in `λ_C`. -/
theorem hasType_lemTerm (Γ : Ctx) (A : CTy) :
    HasType Γ (lemTerm A) (CTy.lem A) :=
  HasType.callcc A.lem .bot
    (HasType.lam
      (HasType.inr A
        (HasType.lam
          (HasType.app (HasType.var rfl) (HasType.inl A.neg (HasType.var rfl))))))

/-- `lemFromCtrlC A` inhabits `A + ¬A` using only `ctrlC`. -/
theorem hasType_lemFromCtrlC (Γ : Ctx) (A : CTy) :
    HasType Γ (lemFromCtrlC A) (CTy.lem A) :=
  HasType.ctrlC A.lem
    (HasType.lam
      (HasType.app (HasType.var rfl)
        (HasType.inr A
          (HasType.lam
            (HasType.app (HasType.var rfl) (HasType.inl A.neg (HasType.var rfl)))))))

/-- `deMorganTerm A B` inhabits classical De Morgan's law `¬(A × B) → ¬A + ¬B` in `λ_C`. -/
theorem hasType_deMorganTerm (Γ : Ctx) (A B : CTy) :
    HasType Γ (deMorganTerm A B) (CTy.deMorgan A B) :=
  HasType.lam
    (HasType.case (hasType_lemTerm _ A)
      (HasType.inr A.neg
        (HasType.lam
          (HasType.app (HasType.var rfl)
            (HasType.pair (HasType.var rfl) (HasType.var rfl)))))
      (HasType.inl B.neg (HasType.var rfl)))

/-- `contraposeTerm A B` inhabits classical contraposition `(¬B → ¬A) → (A → B)` in `λ_C`. -/
theorem hasType_contraposeTerm (Γ : Ctx) (A B : CTy) :
    HasType Γ (contraposeTerm A B) (CTy.contrapose A B) :=
  HasType.lam
    (HasType.lam
      (HasType.ctrlC B
        (HasType.lam
          (HasType.app (HasType.app (HasType.var rfl) (HasType.var rfl)) (HasType.var rfl)))))

/-- `callccFromCtrlC A B` inhabits Peirce's law using only `ctrlC` and `abort`. -/
theorem hasType_callccFromCtrlC (Γ : Ctx) (A B : CTy) :
    HasType Γ (callccFromCtrlC A B) (CTy.peirce A B) :=
  HasType.lam
    (HasType.ctrlC A
      (HasType.lam
        (HasType.app (HasType.var rfl)
          (HasType.app (HasType.var rfl)
            (HasType.lam (HasType.abort B (HasType.app (HasType.var rfl) (HasType.var rfl))))))))

/-- `ctrlCFromCallcc A` inhabits Double-Negation Elimination using only `callcc` and `abort`. -/
theorem hasType_ctrlCFromCallcc (Γ : Ctx) (A : CTy) :
    HasType Γ (ctrlCFromCallcc A) (CTy.dne A) :=
  HasType.lam
    (HasType.callcc A .bot
      (HasType.lam (HasType.abort A (HasType.app (HasType.var rfl) (HasType.var rfl)))))

/-- Summary theorem: `λ_C` simultaneously inhabits Peirce's law, Double-Negation Elimination,
Law of Excluded Middle, classical De Morgan's law, and classical contraposition for all
types `A, B`. -/
theorem griffin90_classical_laws_inhabited (A B : CTy) :
    HasType [] (callccTerm A B) (CTy.peirce A B) ∧
    HasType [] (dneTerm A) (CTy.dne A) ∧
    HasType [] (lemTerm A) (CTy.lem A) ∧
    HasType [] (deMorganTerm A B) (CTy.deMorgan A B) ∧
    HasType [] (contraposeTerm A B) (CTy.contrapose A B) :=
  ⟨hasType_callccTerm [] A B, hasType_dneTerm [] A, hasType_lemTerm [] A,
   hasType_deMorganTerm [] A B, hasType_contraposeTerm [] A B⟩

end PNP.Griffin90ClassicalControlCore
