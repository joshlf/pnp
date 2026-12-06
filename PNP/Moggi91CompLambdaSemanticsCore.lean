/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Moggi91StrongMonadKleisliCore

/-!
# Moggi's Monadic Metalanguage (`λ_ml`): Soundness, Completeness, and CBV/CBN Translations

This module formalizes the intrinsically-typed monadic metalanguage (`λ_ml` / computational
`λ_c`-calculus) of Eugenio Moggi's *"Notions of computation and monads"* (*Information and
Computation* **93**(1):55–92, July 1991, `doi:10.1016/0890-5401(91)90052-4`), establishing:

1. **Intrinsically-Typed Syntax and Autosubst Calculus (`Ty`, `Var`, `Term`, `rename`, `subst`):**
   Base types (`base n`), unit `1`, products `A × B`, function types `A → B`, and computation
   types `T A`, with capture-avoiding renaming and simultaneous substitution laws.
2. **Full Moggi Equational Theory (`MLCEq`):**
   Equivalence, full structural congruences, `η` for unit, `β`/`η` for products and functions,
   and the three monadic laws `let.β`, `let.η`, and `let.assoc`, together with full renaming and
   simultaneous substitution congruence metatheory.
3. **Direct `Type`-Level Strong Monad Semantics (`denoteType`):**
   Interprets `λ_ml` into any concrete `StrongMonad` on `Type` (using `M.eta` for `[e]` and
   `M.mu`/`M.map`/`M.strength` for `let x ⇐ e₁ in e₂`), with renaming/substitution lemmas,
   soundness (`moggi91_type_soundness`), and exact correspondence between monad commutativity
   `IsCommutative M` and validity of the syntactic `let`-commutation pair `commLR` vs. `commRL`.
4. **Categorical Strong Monad Models (`CCCModel`), Soundness & Quotient Term-Model Completeness
   (Flagship Theorem 2):**
   - `CCCModel.{u, v}` formalizes a Cartesian closed category equipped with a strong monad
     `(T, tmap, η, μ, strength)` satisfying all category, CCC, functor, monad, and Moggi's four
     strength coherence laws (Moggi 1991, Definition 3.2).
   - `typeCCCModel` embeds every `Type`-level `StrongMonad` into `CCCModel.{1, 0}` with exact
     semantic agreement (`denoteCCC_typeCCCModel`).
   - `moggi91_soundness`: every `MLCEq`-derivable equation holds in every `CCCModel.{u, v}`.
   - `termCCCModel : CCCModel.{0, 0}` constructs the syntactic Lindenbaum–Tarski quotient term
     model (`Term [A] B` modulo `MLCEq`), proving `denoteCCC_termCCCModel`.
   - `moggi91_completeness` and `moggi91_soundness_and_completeness`: an equation `e₁ = e₂` holds
     in all small strong-monad CCC models **if and only if** `MLCEq e₁ e₂` is derivable.
5. **Call-by-Value (`cbvTrans`) and Call-by-Name (`cbnTrans`) Translations from STLC:**
   Formalizes the simply-typed `λ`-calculus (`STy`, `STerm`, `IsValue`), proves CBV value-`β_v`
   and value-`η_v` soundness (`cbv_beta_v`, `cbv_eta_v`) and unrestricted CBN `β_n` soundness
   (`cbn_beta_n`) in every strong monad.

## Prior-Art Credit

Prior mechanizations in Coq, Agda, and Isabelle/HOL have treated aspects of Moggi's `λ_c`-calculus
and monadic metalanguage, and Mathlib provides general categorical monads. Here we provide a
self-contained Lean 4 mechanization uniting `Type`-level strong monads, universe-polymorphic
CCC models, Lindenbaum–Tarski quotient completeness, and CBV/CBN translations.
-/

namespace PNP.Moggi91

universe u v

/-- Two-argument congruence helper (universe-polymorphic, zero Mathlib dependencies). -/
private theorem congrArg2.{u₁, u₂, u₃} {α : Sort u₁} {β : Sort u₂} {γ : Sort u₃}
    (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ := by
  cases ha; cases hb; rfl

/-! ## Section 1: Intrinsically-Typed Moggi Monadic Metalanguage (`λ_ml`) -/

/-- Types of Moggi's monadic metalanguage `λ_ml`: indexed base types (`base n`), terminal unit
`unit`, binary products `prod A B`, function arrows `arr A B`, and computation types `comp A`. -/
inductive Ty : Type where
  -- Indexed base type `base n`.
  | base : Nat → Ty
  -- Terminal unit type `1`.
  | unit : Ty
  -- Binary product type `A × B`.
  | prod : Ty → Ty → Ty
  -- Function / exponential type `A → B`.
  | arr : Ty → Ty → Ty
  -- Computation type `T A`.
  | comp : Ty → Ty
  deriving DecidableEq, Repr

/-- Typing contexts as de Bruijn lists of types (head = most recently bound variable). -/
abbrev Ctx : Type := List Ty

/-- Intrinsically-typed de Bruijn variable indices in context `Γ` (`vz` = index 0, `vs` = shift). -/
inductive Var : Ctx → Ty → Type where
  -- Most recently bound variable (de Bruijn index 0).
  | vz : {Γ : Ctx} → {A : Ty} → Var (A :: Γ) A
  -- Shift a variable index past an outer binder.
  | vs : {Γ : Ctx} → {A B : Ty} → Var Γ A → Var (B :: Γ) A

/-- Intrinsically-typed terms of Moggi's monadic metalanguage `λ_ml`: variables, unit, pairs and
projections, lambda abstraction and application, monadic return `val`, and sequencing `letM`. -/
inductive Term : Ctx → Ty → Type where
  -- Variable reference.
  | var : {Γ : Ctx} → {A : Ty} → Var Γ A → Term Γ A
  -- Canonical inhabitant of the unit type `1`.
  | unitVal : {Γ : Ctx} → Term Γ .unit
  -- Product pairing `(e₁, e₂)`.
  | pair : {Γ : Ctx} → {A B : Ty} → Term Γ A → Term Γ B → Term Γ (.prod A B)
  -- First product projection `π₁ e`.
  | fst : {Γ : Ctx} → {A B : Ty} → Term Γ (.prod A B) → Term Γ A
  -- Second product projection `π₂ e`.
  | snd : {Γ : Ctx} → {A B : Ty} → Term Γ (.prod A B) → Term Γ B
  -- Lambda abstraction `λx. e`.
  | lam : {Γ : Ctx} → {A B : Ty} → Term (A :: Γ) B → Term Γ (.arr A B)
  -- Function application `e₁ e₂`.
  | app : {Γ : Ctx} → {A B : Ty} → Term Γ (.arr A B) → Term Γ A → Term Γ B
  -- Monadic value injection `[e]` (`η`).
  | val : {Γ : Ctx} → {A : Ty} → Term Γ A → Term Γ (.comp A)
  -- Monadic sequencing `let x ⇐ e₁ in e₂`.
  | letM : {Γ : Ctx} → {A B : Ty} → Term Γ (.comp A) → Term (A :: Γ) (.comp B) → Term Γ (.comp B)

/-! ## Section 2: Capture-Avoiding Renaming and Simultaneous Substitution -/

/-- A type-preserving variable renaming from context `Γ` to context `Δ`. -/
abbrev Ren (Γ Δ : Ctx) : Type :=
  ∀ {A : Ty}, Var Γ A → Var Δ A

/-- Identity renaming `id : Ren Γ Γ`. -/
def renId {Γ : Ctx} : Ren Γ Γ :=
  fun x => x

/-- Composition of renamings `ρ₂ ∘ ρ₁`. -/
def renComp {Γ Δ Ξ : Ctx} (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) : Ren Γ Ξ :=
  fun x => ρ₂ (ρ₁ x)

/-- Single-variable weakening renaming `Γ → A :: Γ`. -/
def renWk {Γ : Ctx} {A : Ty} : Ren Γ (A :: Γ) :=
  fun x => .vs x

/-- Lift a renaming `ρ : Ren Γ Δ` under a bound variable of type `A`. -/
def renLift {Γ Δ : Ctx} (ρ : Ren Γ Δ) {A : Ty} : Ren (A :: Γ) (A :: Δ)
  | _, .vz => .vz
  | _, .vs x => .vs (ρ x)

/-- Weakening under one binder (`B :: Γ → B :: A :: Γ`), used in `let.assoc`. -/
def renSwapSkip {Γ : Ctx} {A B : Ty} : Ren (B :: Γ) (B :: A :: Γ)
  | _, .vz => .vz
  | _, .vs x => .vs (.vs x)

/-- Capture-avoiding renaming of a `Term`. -/
def rename {Γ Δ : Ctx} (ρ : Ren Γ Δ) : {A : Ty} → Term Γ A → Term Δ A
  | _, .var x => .var (ρ x)
  | _, .unitVal => .unitVal
  | _, .pair e₁ e₂ => .pair (rename ρ e₁) (rename ρ e₂)
  | _, .fst e => .fst (rename ρ e)
  | _, .snd e => .snd (rename ρ e)
  | _, .lam e => .lam (rename (renLift ρ) e)
  | _, .app e₁ e₂ => .app (rename ρ e₁) (rename ρ e₂)
  | _, .val e => .val (rename ρ e)
  | _, .letM e₁ e₂ => .letM (rename ρ e₁) (rename (renLift ρ) e₂)

/-- Single-variable weakening of a term (`Term Γ A → Term (B :: Γ) A`). -/
def wk {Γ : Ctx} {A B : Ty} (e : Term Γ A) : Term (B :: Γ) A :=
  rename renWk e

/-- Lifting the identity renaming yields the identity renaming. -/
theorem renLift_id {Γ : Ctx} {A B : Ty} (x : Var (A :: Γ) B) :
    renLift (renId (Γ := Γ)) x = x := by
  cases x <;> rfl

/-- Lifting distributes over renaming composition. -/
theorem renLift_comp {Γ Δ Ξ : Ctx} {A B : Ty}
    (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) (x : Var (A :: Γ) B) :
    renLift (renComp ρ₂ ρ₁) x = renComp (renLift ρ₂) (renLift ρ₁) x := by
  cases x <;> rfl

/-- Extensionality for `rename`: pointwise-equal renamings act identically. -/
theorem rename_ext {Γ Δ : Ctx} {A : Ty} {ρ₁ ρ₂ : Ren Γ Δ}
    (h : ∀ {B : Ty} (x : Var Γ B), ρ₁ x = ρ₂ x) (e : Term Γ A) :
    rename ρ₁ e = rename ρ₂ e := by
  induction e generalizing Δ with
  | var x => exact congrArg Term.var (h x)
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ => exact congrArg2 Term.pair (ih₁ h) (ih₂ h)
  | fst _ ih => exact congrArg Term.fst (ih h)
  | snd _ ih => exact congrArg Term.snd (ih h)
  | lam _ ih =>
    apply congrArg Term.lam
    apply ih
    intro B x
    cases x with
    | vz => rfl
    | vs y => exact congrArg Var.vs (h y)
  | app _ _ ih₁ ih₂ => exact congrArg2 Term.app (ih₁ h) (ih₂ h)
  | val _ ih => exact congrArg Term.val (ih h)
  | letM _ _ ih₁ ih₂ =>
    apply congrArg2 Term.letM (ih₁ h)
    apply ih₂
    intro B x
    cases x with
    | vz => rfl
    | vs y => exact congrArg Var.vs (h y)

/-- Identity renaming acts as the identity on terms. -/
theorem rename_id {Γ : Ctx} {A : Ty} (e : Term Γ A) : rename renId e = e := by
  induction e with
  | var _ => rfl
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ => simp only [rename, ih₁, ih₂]
  | fst _ ih => simp only [rename, ih]
  | snd _ ih => simp only [rename, ih]
  | lam e ih =>
    simp only [rename]
    rw [rename_ext (ρ₂ := renId) (fun x => renLift_id x) e, ih]
  | app _ _ ih₁ ih₂ => simp only [rename, ih₁, ih₂]
  | val _ ih => simp only [rename, ih]
  | letM _ e₂ ih₁ ih₂ =>
    simp only [rename, ih₁]
    rw [rename_ext (ρ₂ := renId) (fun x => renLift_id x) e₂, ih₂]

/-- Renaming composition law: `rename ρ₂ (rename ρ₁ e) = rename (ρ₂ ∘ ρ₁) e`. -/
theorem rename_comp {Γ Δ Ξ : Ctx} {A : Ty}
    (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) (e : Term Γ A) :
    rename ρ₂ (rename ρ₁ e) = rename (renComp ρ₂ ρ₁) e := by
  induction e generalizing Δ Ξ with
  | var _ => rfl
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ => simp only [rename, ih₁, ih₂]
  | fst _ ih => simp only [rename, ih]
  | snd _ ih => simp only [rename, ih]
  | lam e ih =>
    simp only [rename]
    rw [ih]
    exact congrArg Term.lam (rename_ext (fun x => (renLift_comp ρ₂ ρ₁ x).symm) e)
  | app _ _ ih₁ ih₂ => simp only [rename, ih₁, ih₂]
  | val _ ih => simp only [rename, ih]
  | letM _ e₂ ih₁ ih₂ =>
    simp only [rename, ih₁]
    rw [ih₂]
    exact congrArg (Term.letM _) (rename_ext (fun x => (renLift_comp ρ₂ ρ₁ x).symm) e₂)

/-- A simultaneous type-preserving substitution from context `Γ` to context `Δ`. -/
abbrev Subst (Γ Δ : Ctx) : Type :=
  ∀ {A : Ty}, Var Γ A → Term Δ A

/-- Identity substitution sending every variable to itself. -/
def substId {Γ : Ctx} : Subst Γ Γ :=
  fun x => .var x

/-- Lift a substitution `σ : Subst Γ Δ` under a bound variable of type `A`. -/
def substLift {Γ Δ : Ctx} (σ : Subst Γ Δ) {A : Ty} : Subst (A :: Γ) (A :: Δ)
  | _, .vz => .var .vz
  | _, .vs x => wk (σ x)

/-- Extend a substitution `σ : Subst Γ Δ` with a term `e : Term Δ A` for index 0. -/
def substCons {Γ Δ : Ctx} {A : Ty} (e : Term Δ A) (σ : Subst Γ Δ) : Subst (A :: Γ) Δ
  | _, .vz => e
  | _, .vs x => σ x

/-- Substitution out of a singleton context `[A]` into `Δ`. -/
def substSingleton {Δ : Ctx} {A : Ty} (e : Term Δ A) : Subst [A] Δ
  | _, .vz => e

/-- Capture-avoiding simultaneous substitution on `Term`. -/
def subst {Γ Δ : Ctx} (σ : Subst Γ Δ) : {A : Ty} → Term Γ A → Term Δ A
  | _, .var x => σ x
  | _, .unitVal => .unitVal
  | _, .pair e₁ e₂ => .pair (subst σ e₁) (subst σ e₂)
  | _, .fst e => .fst (subst σ e)
  | _, .snd e => .snd (subst σ e)
  | _, .lam e => .lam (subst (substLift σ) e)
  | _, .app e₁ e₂ => .app (subst σ e₁) (subst σ e₂)
  | _, .val e => .val (subst σ e)
  | _, .letM e₁ e₂ => .letM (subst σ e₁) (subst (substLift σ) e₂)

/-- Single-variable substitution `e₁[e₂/x]` replacing index 0 in `e₁`. -/
def subst0 {Γ : Ctx} {A B : Ty} (e₁ : Term (A :: Γ) B) (e₂ : Term Γ A) : Term Γ B :=
  subst (substCons e₂ substId) e₁

/-- Substitute the sole free variable of a singleton-context term `f : Term [A] B` with `g : Term Δ A`. -/
def subst1 {Δ : Ctx} {A B : Ty} (f : Term [A] B) (g : Term Δ A) : Term Δ B :=
  subst (substSingleton g) f

/-- Composition of simultaneous substitutions `(σ₂ ∘ σ₁) x = subst σ₂ (σ₁ x)`. -/
def substComp {Γ Δ Ξ : Ctx} (σ₂ : Subst Δ Ξ) (σ₁ : Subst Γ Δ) : Subst Γ Ξ :=
  fun x => subst σ₂ (σ₁ x)

/-- Extensionality for `subst`: pointwise-equal substitutions act identically. -/
theorem subst_ext {Γ Δ : Ctx} {A : Ty} {σ₁ σ₂ : Subst Γ Δ}
    (h : ∀ {B : Ty} (x : Var Γ B), σ₁ x = σ₂ x) (e : Term Γ A) :
    subst σ₁ e = subst σ₂ e := by
  induction e generalizing Δ with
  | var x => exact h x
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ => exact congrArg2 Term.pair (ih₁ h) (ih₂ h)
  | fst _ ih => exact congrArg Term.fst (ih h)
  | snd _ ih => exact congrArg Term.snd (ih h)
  | lam _ ih =>
    apply congrArg Term.lam
    apply ih
    intro B x
    cases x with
    | vz => rfl
    | vs y => exact congrArg wk (h y)
  | app _ _ ih₁ ih₂ => exact congrArg2 Term.app (ih₁ h) (ih₂ h)
  | val _ ih => exact congrArg Term.val (ih h)
  | letM _ _ ih₁ ih₂ =>
    apply congrArg2 Term.letM (ih₁ h)
    apply ih₂
    intro B x
    cases x with
    | vz => rfl
    | vs y => exact congrArg wk (h y)

/-- Lifting the identity substitution yields the identity substitution. -/
theorem substLift_id {Γ : Ctx} {A B : Ty} (x : Var (A :: Γ) B) :
    substLift (substId (Γ := Γ)) x = substId x := by
  cases x <;> rfl

/-- Identity substitution acts as the identity on terms. -/
theorem subst_id {Γ : Ctx} {A : Ty} (e : Term Γ A) : subst substId e = e := by
  induction e with
  | var _ => rfl
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ => simp only [subst, ih₁, ih₂]
  | fst _ ih => simp only [subst, ih]
  | snd _ ih => simp only [subst, ih]
  | lam e ih =>
    simp only [subst]
    rw [subst_ext (fun x => substLift_id x) e, ih]
  | app _ _ ih₁ ih₂ => simp only [subst, ih₁, ih₂]
  | val _ ih => simp only [subst, ih]
  | letM _ e₂ ih₁ ih₂ =>
    simp only [subst, ih₁]
    rw [subst_ext (fun x => substLift_id x) e₂, ih₂]

/-- Renaming followed by substitution collapses into a single substitution. -/
theorem subst_rename {Γ Δ Ξ : Ctx} {A : Ty}
    (σ : Subst Δ Ξ) (ρ : Ren Γ Δ) (e : Term Γ A) :
    subst σ (rename ρ e) = subst (fun x => σ (ρ x)) e := by
  induction e generalizing Δ Ξ with
  | var _ => rfl
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ => simp only [rename, subst, ih₁, ih₂]
  | fst _ ih => simp only [rename, subst, ih]
  | snd _ ih => simp only [rename, subst, ih]
  | lam e ih =>
    simp only [rename, subst]
    rw [ih]
    apply congrArg Term.lam
    apply subst_ext
    intro B x
    cases x <;> rfl
  | app _ _ ih₁ ih₂ => simp only [rename, subst, ih₁, ih₂]
  | val _ ih => simp only [rename, subst, ih]
  | letM _ e₂ ih₁ ih₂ =>
    simp only [rename, subst, ih₁]
    rw [ih₂]
    apply congrArg (Term.letM _)
    apply subst_ext
    intro B x
    cases x <;> rfl

/-- Substitution followed by renaming collapses into a single substitution. -/
theorem rename_subst {Γ Δ Ξ : Ctx} {A : Ty}
    (ρ : Ren Δ Ξ) (σ : Subst Γ Δ) (e : Term Γ A) :
    rename ρ (subst σ e) = subst (fun x => rename ρ (σ x)) e := by
  induction e generalizing Δ Ξ with
  | var _ => rfl
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ => simp only [rename, subst, ih₁, ih₂]
  | fst _ ih => simp only [rename, subst, ih]
  | snd _ ih => simp only [rename, subst, ih]
  | lam e ih =>
    simp only [rename, subst]
    rw [ih]
    apply congrArg Term.lam
    apply subst_ext
    intro B x
    cases x with
    | vz => rfl
    | vs y =>
      simp only [substLift, wk, rename_comp]
      rfl
  | app _ _ ih₁ ih₂ => simp only [rename, subst, ih₁, ih₂]
  | val _ ih => simp only [rename, subst, ih]
  | letM _ e₂ ih₁ ih₂ =>
    simp only [rename, subst, ih₁]
    rw [ih₂]
    apply congrArg (Term.letM _)
    apply subst_ext
    intro B x
    cases x with
    | vz => rfl
    | vs y =>
      simp only [substLift, wk, rename_comp]
      rfl

/-- Substitution composition law: `subst σ₂ (subst σ₁ e) = subst (substComp σ₂ σ₁) e`. -/
theorem subst_comp {Γ Δ Ξ : Ctx} {A : Ty}
    (σ₂ : Subst Δ Ξ) (σ₁ : Subst Γ Δ) (e : Term Γ A) :
    subst σ₂ (subst σ₁ e) = subst (substComp σ₂ σ₁) e := by
  induction e generalizing Δ Ξ with
  | var _ => rfl
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ => simp only [subst, ih₁, ih₂]
  | fst _ ih => simp only [subst, ih]
  | snd _ ih => simp only [subst, ih]
  | lam e ih =>
    simp only [subst]
    rw [ih]
    apply congrArg Term.lam
    apply subst_ext
    intro B x
    cases x with
    | vz => rfl
    | vs y =>
      simp only [substComp, substLift, wk, subst_rename, rename_subst]
      rfl
  | app _ _ ih₁ ih₂ => simp only [subst, ih₁, ih₂]
  | val _ ih => simp only [subst, ih]
  | letM _ e₂ ih₁ ih₂ =>
    simp only [subst, ih₁]
    rw [ih₂]
    apply congrArg (Term.letM _)
    apply subst_ext
    intro B x
    cases x with
    | vz => rfl
    | vs y =>
      simp only [substComp, substLift, wk, subst_rename, rename_subst]
      rfl

/-- Substituting into a weakened term cancels the weakening: `subst0 (wk e₁) e₂ = e₁`. -/
theorem subst0_wk {Γ : Ctx} {A B : Ty} (e₁ : Term Γ B) (e₂ : Term Γ A) :
    subst0 (wk e₁) e₂ = e₁ := by
  unfold subst0 wk
  rw [subst_rename]
  exact subst_id e₁

/-- Renaming commutes with `subst0`. -/
theorem rename_subst0 {Γ Δ : Ctx} {A B : Ty}
    (ρ : Ren Γ Δ) (e₁ : Term (A :: Γ) B) (e₂ : Term Γ A) :
    rename ρ (subst0 e₁ e₂) = subst0 (rename (renLift ρ) e₁) (rename ρ e₂) := by
  unfold subst0
  rw [rename_subst, subst_rename]
  apply subst_ext
  intro C x
  cases x <;> rfl

/-- Simultaneous substitution commutes with `subst0`. -/
theorem subst_subst0 {Γ Δ : Ctx} {A B : Ty}
    (σ : Subst Γ Δ) (e₁ : Term (A :: Γ) B) (e₂ : Term Γ A) :
    subst σ (subst0 e₁ e₂) = subst0 (subst (substLift σ) e₁) (subst σ e₂) := by
  unfold subst0
  rw [subst_comp, subst_comp]
  apply subst_ext
  intro C x
  cases x with
  | vz => rfl
  | vs y =>
    simp only [substComp, substCons, substLift, substId, wk, subst_rename]
    exact (subst_id (σ y)).symm

/-- Substituting `var vz` into a singleton-context term is the identity. -/
theorem subst1_var_vz {A B : Ty} (f : Term [A] B) :
    subst1 f (.var .vz) = f := by
  unfold subst1
  have h : ∀ {C : Ty} (x : Var [A] C), substSingleton (.var .vz) x = substId x := by
    intro C x
    cases x with
    | vz => rfl
    | vs y => cases y
  rw [subst_ext h, subst_id]

/-- Composition law for singleton-context substitution `subst1`. -/
theorem subst1_comp {Δ : Ctx} {A B C : Ty}
    (h : Term [B] C) (g : Term [A] B) (f : Term Δ A) :
    subst1 (subst1 h g) f = subst1 h (subst1 g f) := by
  unfold subst1
  rw [subst_comp]
  apply subst_ext
  intro D x
  cases x with
  | vz => rfl
  | vs y => cases y

/-- Simultaneous substitution into a `subst1` term distributes into the argument. -/
theorem subst_subst1 {Γ Δ : Ctx} {A B : Ty}
    (σ : Subst Γ Δ) (f : Term [A] B) (g : Term Γ A) :
    subst σ (subst1 f g) = subst1 f (subst σ g) := by
  unfold subst1
  rw [subst_comp]
  apply subst_ext
  intro C x
  cases x with
  | vz => rfl
  | vs y => cases y

/-- Renaming a `subst1` term distributes into the argument. -/
theorem rename_subst1 {Γ Δ : Ctx} {A B : Ty}
    (ρ : Ren Γ Δ) (f : Term [A] B) (g : Term Γ A) :
    rename ρ (subst1 f g) = subst1 f (rename ρ g) := by
  unfold subst1
  rw [rename_subst]
  apply subst_ext
  intro C x
  cases x with
  | vz => rfl
  | vs y => cases y

/-- `subst0` on a `subst1` term distributes into the argument. -/
theorem subst0_subst1 {Γ : Ctx} {A B C : Ty}
    (f : Term [B] C) (g : Term (A :: Γ) B) (a : Term Γ A) :
    subst0 (subst1 f g) a = subst1 f (subst0 g a) :=
  subst_subst1 (substCons a substId) f g

/-! ## Section 3: Moggi's Full Equational Theory (`MLCEq`) -/

/-- Moggi's equational theory `MLCEq` for the monadic metalanguage `λ_ml` (Moggi 1991, Section 3):
equivalence, structural congruences, `η` for unit, `β`/`η` for products and functions, and the
three monadic axioms `let.β`, `let.η`, and `let.assoc`. -/
inductive MLCEq : {Γ : Ctx} → {A : Ty} → Term Γ A → Term Γ A → Prop where
  -- Reflexivity.
  | refl : {Γ : Ctx} → {A : Ty} → (e : Term Γ A) → MLCEq e e
  -- Symmetry.
  | symm : {Γ : Ctx} → {A : Ty} → {e₁ e₂ : Term Γ A} → MLCEq e₁ e₂ → MLCEq e₂ e₁
  -- Transitivity.
  | trans : {Γ : Ctx} → {A : Ty} → {e₁ e₂ e₃ : Term Γ A} →
      MLCEq e₁ e₂ → MLCEq e₂ e₃ → MLCEq e₁ e₃
  -- Congruence for pairing.
  | pair_congr : {Γ : Ctx} → {A B : Ty} → {a₁ a₂ : Term Γ A} → {b₁ b₂ : Term Γ B} →
      MLCEq a₁ a₂ → MLCEq b₁ b₂ → MLCEq (.pair a₁ b₁) (.pair a₂ b₂)
  -- Congruence for first projection.
  | fst_congr : {Γ : Ctx} → {A B : Ty} → {e₁ e₂ : Term Γ (.prod A B)} →
      MLCEq e₁ e₂ → MLCEq (.fst e₁) (.fst e₂)
  -- Congruence for second projection.
  | snd_congr : {Γ : Ctx} → {A B : Ty} → {e₁ e₂ : Term Γ (.prod A B)} →
      MLCEq e₁ e₂ → MLCEq (.snd e₁) (.snd e₂)
  -- Congruence under `λ`-abstraction (`ξ`-rule).
  | lam_congr : {Γ : Ctx} → {A B : Ty} → {e₁ e₂ : Term (A :: Γ) B} →
      MLCEq e₁ e₂ → MLCEq (.lam e₁) (.lam e₂)
  -- Congruence for application.
  | app_congr : {Γ : Ctx} → {A B : Ty} → {f₁ f₂ : Term Γ (.arr A B)} → {a₁ a₂ : Term Γ A} →
      MLCEq f₁ f₂ → MLCEq a₁ a₂ → MLCEq (.app f₁ a₁) (.app f₂ a₂)
  -- Congruence for monadic value injection `[e]`.
  | val_congr : {Γ : Ctx} → {A : Ty} → {e₁ e₂ : Term Γ A} →
      MLCEq e₁ e₂ → MLCEq (.val e₁) (.val e₂)
  -- Congruence for monadic sequencing `let x ⇐ e₁ in e₂`.
  | letM_congr : {Γ : Ctx} → {A B : Ty} → {a₁ a₂ : Term Γ (.comp A)} →
      {b₁ b₂ : Term (A :: Γ) (.comp B)} →
      MLCEq a₁ a₂ → MLCEq b₁ b₂ → MLCEq (.letM a₁ b₁) (.letM a₂ b₂)
  -- Unit `η` law: every term of unit type equals `unitVal`.
  | unit_eta : {Γ : Ctx} → (e : Term Γ .unit) → MLCEq e .unitVal
  -- Product `β₁` law: `fst (e₁, e₂) = e₁`.
  | prod_beta1 : {Γ : Ctx} → {A B : Ty} → (e₁ : Term Γ A) → (e₂ : Term Γ B) →
      MLCEq (.fst (.pair e₁ e₂)) e₁
  -- Product `β₂` law: `snd (e₁, e₂) = e₂`.
  | prod_beta2 : {Γ : Ctx} → {A B : Ty} → (e₁ : Term Γ A) → (e₂ : Term Γ B) →
      MLCEq (.snd (.pair e₁ e₂)) e₂
  -- Product `η` law: `(fst e, snd e) = e`.
  | prod_eta : {Γ : Ctx} → {A B : Ty} → (e : Term Γ (.prod A B)) →
      MLCEq (.pair (.fst e) (.snd e)) e
  -- Function `β` law: `(λx. e₁) e₂ = e₁[e₂/x]`.
  | arr_beta : {Γ : Ctx} → {A B : Ty} → (e₁ : Term (A :: Γ) B) → (e₂ : Term Γ A) →
      MLCEq (.app (.lam e₁) e₂) (subst0 e₁ e₂)
  -- Function `η` law: `λx. (wk e) x = e`.
  | arr_eta : {Γ : Ctx} → {A B : Ty} → (e : Term Γ (.arr A B)) →
      MLCEq (.lam (.app (wk e) (.var .vz))) e
  -- Monadic `let.β` (left unit) law: `let x ⇐ [e₁] in e₂ = e₂[e₁/x]`.
  | let_beta : {Γ : Ctx} → {A B : Ty} → (e₁ : Term Γ A) → (e₂ : Term (A :: Γ) (.comp B)) →
      MLCEq (.letM (.val e₁) e₂) (subst0 e₂ e₁)
  -- Monadic `let.η` (right unit) law: `let x ⇐ e in [x] = e`.
  | let_eta : {Γ : Ctx} → {A : Ty} → (e : Term Γ (.comp A)) →
      MLCEq (.letM e (.val (.var .vz))) e
  -- Monadic `let.assoc` (associativity) law.
  | let_assoc : {Γ : Ctx} → {A B C : Ty} →
      (e₁ : Term Γ (.comp A)) → (e₂ : Term (A :: Γ) (.comp B)) → (e₃ : Term (B :: Γ) (.comp C)) →
      MLCEq (.letM (.letM e₁ e₂) e₃) (.letM e₁ (.letM e₂ (rename renSwapSkip e₃)))

/-- `MLCEq` is preserved under arbitrary capture-avoiding renamings. -/
theorem MLCEq.rename_closed {Γ Δ : Ctx} {A : Ty} {e₁ e₂ : Term Γ A}
    (h : MLCEq e₁ e₂) (ρ : Ren Γ Δ) :
    MLCEq (rename ρ e₁) (rename ρ e₂) := by
  induction h generalizing Δ with
  | refl e => exact .refl (rename ρ e)
  | symm _ ih => exact .symm (ih ρ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ ρ) (ih₂ ρ)
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr (ih₁ ρ) (ih₂ ρ)
  | fst_congr _ ih => exact .fst_congr (ih ρ)
  | snd_congr _ ih => exact .snd_congr (ih ρ)
  | lam_congr _ ih => exact .lam_congr (ih (renLift ρ))
  | app_congr _ _ ih₁ ih₂ => exact .app_congr (ih₁ ρ) (ih₂ ρ)
  | val_congr _ ih => exact .val_congr (ih ρ)
  | letM_congr _ _ ih₁ ih₂ => exact .letM_congr (ih₁ ρ) (ih₂ (renLift ρ))
  | unit_eta e => exact .unit_eta (rename ρ e)
  | prod_beta1 e₁ e₂ => exact .prod_beta1 (rename ρ e₁) (rename ρ e₂)
  | prod_beta2 e₁ e₂ => exact .prod_beta2 (rename ρ e₁) (rename ρ e₂)
  | prod_eta e => exact .prod_eta (rename ρ e)
  | arr_beta e₁ e₂ =>
    simp only [rename]
    rw [rename_subst0]
    exact .arr_beta (rename (renLift ρ) e₁) (rename ρ e₂)
  | @arr_eta _ A' _ e =>
    simp only [rename, wk, rename_comp]
    have hwk : rename (renComp (renLift ρ (A := A')) (renWk (A := A'))) e = wk (B := A') (rename ρ e) := by
      unfold wk
      rw [rename_comp]
      rfl
    rw [hwk]
    exact .arr_eta (rename ρ e)
  | let_beta e₁ e₂ =>
    simp only [rename]
    rw [rename_subst0]
    exact .let_beta (rename ρ e₁) (rename (renLift ρ) e₂)
  | let_eta e => exact .let_eta (rename ρ e)
  | @let_assoc _ A' B' _ e₁ e₂ e₃ =>
    simp only [rename]
    have hsw : rename (renLift (renLift ρ (A := A')) (A := B')) (rename (renSwapSkip (A := A') (B := B')) e₃) =
        rename (renSwapSkip (A := A') (B := B')) (rename (renLift ρ (A := B')) e₃) := by
      rw [rename_comp, rename_comp]
      apply rename_ext
      intro D x
      cases x <;> rfl
    rw [hsw]
    exact .let_assoc (rename ρ e₁) (rename (renLift ρ) e₂) (rename (renLift ρ) e₃)

/-- `MLCEq` is preserved under applying any simultaneous substitution `σ` to both sides. -/
theorem MLCEq.subst_left {Γ Δ : Ctx} {A : Ty} {e₁ e₂ : Term Γ A}
    (h : MLCEq e₁ e₂) (σ : Subst Γ Δ) :
    MLCEq (subst σ e₁) (subst σ e₂) := by
  induction h generalizing Δ with
  | refl e => exact .refl (subst σ e)
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ σ) (ih₂ σ)
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr (ih₁ σ) (ih₂ σ)
  | fst_congr _ ih => exact .fst_congr (ih σ)
  | snd_congr _ ih => exact .snd_congr (ih σ)
  | lam_congr _ ih => exact .lam_congr (ih (substLift σ))
  | app_congr _ _ ih₁ ih₂ => exact .app_congr (ih₁ σ) (ih₂ σ)
  | val_congr _ ih => exact .val_congr (ih σ)
  | letM_congr _ _ ih₁ ih₂ => exact .letM_congr (ih₁ σ) (ih₂ (substLift σ))
  | unit_eta e => exact .unit_eta (subst σ e)
  | prod_beta1 e₁ e₂ => exact .prod_beta1 (subst σ e₁) (subst σ e₂)
  | prod_beta2 e₁ e₂ => exact .prod_beta2 (subst σ e₁) (subst σ e₂)
  | prod_eta e => exact .prod_eta (subst σ e)
  | arr_beta e₁ e₂ =>
    simp only [subst]
    rw [subst_subst0]
    exact .arr_beta (subst (substLift σ) e₁) (subst σ e₂)
  | @arr_eta _ A' _ e =>
    simp only [subst, wk, subst_rename]
    have hwk : subst (fun x => substLift σ (A := A') (renWk (A := A') x)) e = wk (B := A') (subst σ e) := by
      unfold wk
      rw [rename_subst]
      rfl
    rw [hwk]
    exact .arr_eta (subst σ e)
  | let_beta e₁ e₂ =>
    simp only [subst]
    rw [subst_subst0]
    exact .let_beta (subst σ e₁) (subst (substLift σ) e₂)
  | let_eta e => exact .let_eta (subst σ e)
  | @let_assoc _ A' B' _ e₁ e₂ e₃ =>
    simp only [subst]
    have hsw : subst (substLift (substLift σ (A := A')) (A := B')) (rename (renSwapSkip (A := A') (B := B')) e₃) =
        rename (renSwapSkip (A := A') (B := B')) (subst (substLift σ (A := B')) e₃) := by
      rw [subst_rename, rename_subst]
      apply subst_ext
      intro D x
      cases x with
      | vz => rfl
      | vs y =>
        simp only [renSwapSkip, substLift, wk, rename_comp]
        rfl
    rw [hsw]
    exact .let_assoc (subst σ e₁) (subst (substLift σ) e₂) (subst (substLift σ) e₃)

/-- Pointwise `MLCEq`-equivalent substitutions yield `MLCEq`-equivalent terms. -/
theorem MLCEq.subst_right {Γ Δ : Ctx} {A : Ty} {σ₁ σ₂ : Subst Γ Δ}
    (hσ : ∀ {B : Ty} (x : Var Γ B), MLCEq (σ₁ x) (σ₂ x)) (e : Term Γ A) :
    MLCEq (subst σ₁ e) (subst σ₂ e) := by
  induction e generalizing Δ with
  | var x => exact hσ x
  | unitVal => exact .refl .unitVal
  | pair _ _ ih₁ ih₂ => exact .pair_congr (ih₁ hσ) (ih₂ hσ)
  | fst _ ih => exact .fst_congr (ih hσ)
  | snd _ ih => exact .snd_congr (ih hσ)
  | lam _ ih =>
    apply MLCEq.lam_congr
    apply ih
    intro B x
    cases x with
    | vz => exact .refl (.var .vz)
    | vs y => exact (hσ y).rename_closed renWk
  | app _ _ ih₁ ih₂ => exact .app_congr (ih₁ hσ) (ih₂ hσ)
  | val _ ih => exact .val_congr (ih hσ)
  | letM _ _ ih₁ ih₂ =>
    apply MLCEq.letM_congr (ih₁ hσ)
    apply ih₂
    intro B x
    cases x with
    | vz => exact .refl (.var .vz)
    | vs y => exact (hσ y).rename_closed renWk

/-- Full simultaneous substitution congruence for `MLCEq`. -/
theorem MLCEq.subst_congr {Γ Δ : Ctx} {A : Ty} {e₁ e₂ : Term Γ A} {σ₁ σ₂ : Subst Γ Δ}
    (he : MLCEq e₁ e₂) (hσ : ∀ {B : Ty} (x : Var Γ B), MLCEq (σ₁ x) (σ₂ x)) :
    MLCEq (subst σ₁ e₁) (subst σ₂ e₂) :=
  .trans (he.subst_left σ₁) (MLCEq.subst_right hσ e₂)

/-- Congruence for single-variable substitution `subst0`. -/
theorem MLCEq.subst0_congr {Γ : Ctx} {A B : Ty} {e₁ e₁' : Term (A :: Γ) B} {e₂ e₂' : Term Γ A}
    (h₁ : MLCEq e₁ e₁') (h₂ : MLCEq e₂ e₂') :
    MLCEq (subst0 e₁ e₂) (subst0 e₁' e₂') := by
  apply MLCEq.subst_congr h₁
  intro C x
  cases x with
  | vz => exact h₂
  | vs y => exact .refl (.var y)

/-- Congruence for singleton-context substitution `subst1`. -/
theorem MLCEq.subst1_congr {Δ : Ctx} {A B : Ty} {f₁ f₂ : Term [A] B} {g₁ g₂ : Term Δ A}
    (hf : MLCEq f₁ f₂) (hg : MLCEq g₁ g₂) :
    MLCEq (subst1 f₁ g₁) (subst1 f₂ g₂) := by
  apply MLCEq.subst_congr hf
  intro C x
  cases x with
  | vz => exact hg
  | vs y => cases y

/-! ## Section 4: Direct `Type`-Level Denotational Semantics (`denoteType`) -/

/-- Interpretation of `λ_ml` types into `Type` given a `StrongMonad` `M` and base-type
interpretation `I : Nat → Type`. -/
@[reducible]
def tyDenote (M : StrongMonad) (I : Nat → Type) : Ty → Type
  | .base n => I n
  | .unit => Unit
  | .prod A B => tyDenote M I A × tyDenote M I B
  | .arr A B => tyDenote M I A → tyDenote M I B
  | .comp A => M.T (tyDenote M I A)

/-- Typed evaluation environments for `denoteType` (`nil` = empty, `cons` = extend at index 0). -/
inductive Env (M : StrongMonad) (I : Nat → Type) : Ctx → Type where
  -- Empty environment.
  | nil : Env M I []
  -- Extend environment `ρ` with a value `v` for the newest binder.
  | cons : {Γ : Ctx} → {A : Ty} → tyDenote M I A → Env M I Γ → Env M I (A :: Γ)

/-- Variable lookup in a typed environment. -/
def lookupEnv {M : StrongMonad} {I : Nat → Type} : {Γ : Ctx} → {A : Ty} →
    Env M I Γ → Var Γ A → tyDenote M I A
  | _, _, .cons v _, .vz => v
  | _, _, .cons _ ρ, .vs x => lookupEnv ρ x

/-- Direct `Type`-level denotational semantics of `λ_ml` parameterized by any `StrongMonad` `M`
and base-type interpretation `I`, interpreting `[e]` via `M.eta` and `let x ⇐ e₁ in e₂` via
`M.mu`, `M.map`, and tensorial strength `M.strength` over the environment `ρ`. -/
def denoteType (M : StrongMonad) (I : Nat → Type) : {Γ : Ctx} → {A : Ty} →
    Env M I Γ → Term Γ A → tyDenote M I A
  | _, _, ρ, .var x => lookupEnv ρ x
  | _, _, _, .unitVal => ()
  | _, _, ρ, .pair e₁ e₂ => (denoteType M I ρ e₁, denoteType M I ρ e₂)
  | _, _, ρ, .fst e => (denoteType M I ρ e).1
  | _, _, ρ, .snd e => (denoteType M I ρ e).2
  | _, _, ρ, .lam e => fun v => denoteType M I (.cons v ρ) e
  | _, _, ρ, .app e₁ e₂ => denoteType M I ρ e₁ (denoteType M I ρ e₂)
  | _, _, ρ, .val e => M.eta (denoteType M I ρ e)
  | _, _, ρ, .letM e₁ e₂ =>
    M.mu (M.map (fun p => denoteType M I (.cons p.2 p.1) e₂) (M.strength (ρ, denoteType M I ρ e₁)))

/-- Unfolded bind form of `denoteType` on `letM`. -/
theorem denoteType_letM (M : StrongMonad) (I : Nat → Type) {Γ : Ctx} {A B : Ty}
    (ρ : Env M I Γ) (e₁ : Term Γ (.comp A)) (e₂ : Term (A :: Γ) (.comp B)) :
    denoteType M I ρ (.letM e₁ e₂) =
      M.bind (denoteType M I ρ e₁) (fun a => denoteType M I (.cons a ρ) e₂) := by
  dsimp [denoteType]
  have hm : M.strength (ρ, (denoteType M I ρ e₁ : M.T (tyDenote M I A))) =
      M.map (fun b => (ρ, b)) (denoteType M I ρ e₁) :=
    M.strength_unique ρ (denoteType M I ρ e₁)
  rw [hm]
  have hc := (M.map_comp (fun p : Env M I Γ × tyDenote M I A => denoteType M I (.cons p.2 p.1) e₂)
    (fun b : tyDenote M I A => (ρ, b)) (denoteType M I ρ e₁)).symm
  exact congrArg M.mu hc

/-- Pull back an environment along a renaming `r : Ren Γ Δ`. -/
def envOfRen {M : StrongMonad} {I : Nat → Type} : {Γ Δ : Ctx} →
    Ren Γ Δ → Env M I Δ → Env M I Γ
  | [], _, _, _ => .nil
  | _ :: _, _, r, ρ => .cons (lookupEnv ρ (r .vz)) (envOfRen (fun x => r (.vs x)) ρ)

/-- Lookup in a renamed environment matches looking up the renamed variable. -/
theorem lookupEnv_envOfRen {M : StrongMonad} {I : Nat → Type} {Γ Δ : Ctx} {A : Ty}
    (r : Ren Γ Δ) (ρ : Env M I Δ) (x : Var Γ A) :
    lookupEnv (envOfRen r ρ) x = lookupEnv ρ (r x) := by
  induction x with
  | vz => rfl
  | vs y ih => exact ih (fun z => r (.vs z))

/-- Dropping one outer environment entry via `Var.vs` cancels `Env.cons`. -/
private theorem envOfRen_vs {M : StrongMonad} {I : Nat → Type} {Γ Δ : Ctx} {B : Ty}
    (r : Ren Γ Δ) (v : tyDenote M I B) (ρ : Env M I Δ) :
    envOfRen (fun {A} (x : Var Γ A) => Var.vs (B := B) (r x)) (.cons v ρ) = envOfRen r ρ := by
  induction Γ with
  | nil => rfl
  | cons C Γ' ih =>
    change Env.cons (lookupEnv ρ (r .vz)) _ = Env.cons (lookupEnv ρ (r .vz)) _
    congr 1
    exact ih (fun z => r (.vs z))

/-- `envOfRen` on the identity renaming returns the original environment. -/
theorem envOfRen_id {M : StrongMonad} {I : Nat → Type} {Γ : Ctx} (ρ : Env M I Γ) :
    envOfRen renId ρ = ρ := by
  induction ρ with
  | nil => rfl
  | cons v ρ' ih =>
    change Env.cons v (envOfRen (fun x => Var.vs (renId x)) (.cons v ρ')) = Env.cons v ρ'
    rw [envOfRen_vs renId v ρ', ih]

/-- Semantic renaming lemma for `denoteType`:
`denoteType M I ρ (rename r e) = denoteType M I (envOfRen r ρ) e`. -/
theorem denoteType_rename (M : StrongMonad) (I : Nat → Type) {Γ Δ : Ctx} {A : Ty}
    (r : Ren Γ Δ) (ρ : Env M I Δ) (e : Term Γ A) :
    denoteType M I ρ (rename r e) = denoteType M I (envOfRen r ρ) e := by
  induction e generalizing Δ with
  | var x => exact (lookupEnv_envOfRen r ρ x).symm
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ =>
    dsimp [rename, denoteType]
    rw [ih₁ r ρ, ih₂ r ρ]
  | fst _ ih =>
    dsimp [rename, denoteType]
    rw [ih r ρ]
  | snd _ ih =>
    dsimp [rename, denoteType]
    rw [ih r ρ]
  | lam _ ih =>
    funext v
    change denoteType M I (.cons v ρ) (rename (renLift r) _) = _
    rw [ih]
    congr 1
    change Env.cons v (envOfRen (fun x => .vs (r x)) (.cons v ρ)) = Env.cons v (envOfRen r ρ)
    rw [envOfRen_vs]
  | app _ _ ih₁ ih₂ =>
    dsimp [rename, denoteType]
    rw [ih₁ r ρ, ih₂ r ρ]
  | val _ ih =>
    dsimp [rename, denoteType]
    rw [ih r ρ]
  | letM _ _ ih₁ ih₂ =>
    rw [rename, denoteType_letM, denoteType_letM, ih₁]
    congr 1
    funext a
    rw [ih₂]
    congr 1
    change Env.cons a (envOfRen (fun x => .vs (r x)) (.cons a ρ)) = Env.cons a (envOfRen r ρ)
    rw [envOfRen_vs]

/-- Evaluating a weakened term ignores the newly bound variable. -/
theorem denoteType_wk (M : StrongMonad) (I : Nat → Type) {Γ : Ctx} {A B : Ty}
    (v : tyDenote M I B) (ρ : Env M I Γ) (e : Term Γ A) :
    denoteType M I (.cons v ρ) (wk e) = denoteType M I ρ e := by
  unfold wk
  rw [denoteType_rename]
  change denoteType M I (envOfRen (fun x => Var.vs (renId x)) (.cons v ρ)) e = _
  rw [envOfRen_vs renId v ρ, envOfRen_id]

/-- Evaluate a simultaneous substitution `σ : Subst Γ Δ` into an environment for `Γ`. -/
def envOfSubst {M : StrongMonad} {I : Nat → Type} : {Γ Δ : Ctx} →
    Subst Γ Δ → Env M I Δ → Env M I Γ
  | [], _, _, _ => .nil
  | _ :: _, _, σ, ρ => .cons (denoteType M I ρ (σ .vz)) (envOfSubst (fun x => σ (.vs x)) ρ)

/-- Lookup in a substituted environment evaluates the substituted term. -/
theorem lookupEnv_envOfSubst {M : StrongMonad} {I : Nat → Type} {Γ Δ : Ctx} {A : Ty}
    (σ : Subst Γ Δ) (ρ : Env M I Δ) (x : Var Γ A) :
    lookupEnv (envOfSubst σ ρ) x = denoteType M I ρ (σ x) := by
  induction x with
  | vz => rfl
  | vs y ih => exact ih (fun z => σ (.vs z))

/-- Weakening every image of a substitution cancels `Env.cons`. -/
private theorem envOfSubst_wk {M : StrongMonad} {I : Nat → Type} {Γ Δ : Ctx} {B : Ty}
    (σ : Subst Γ Δ) (v : tyDenote M I B) (ρ : Env M I Δ) :
    envOfSubst (fun {A} (x : Var Γ A) => wk (B := B) (σ x)) (.cons v ρ) = envOfSubst σ ρ := by
  induction Γ with
  | nil => rfl
  | cons C Γ' ih =>
    change Env.cons (denoteType M I (.cons v ρ) (wk (σ .vz))) _ =
      Env.cons (denoteType M I ρ (σ .vz)) _
    rw [denoteType_wk]
    congr 1
    exact ih (fun z => σ (.vs z))

/-- `envOfSubst` on a lifted substitution preserves the head value. -/
theorem envOfSubst_substLift {M : StrongMonad} {I : Nat → Type} {Γ Δ : Ctx} {A : Ty}
    (σ : Subst Γ Δ) (v : tyDenote M I A) (ρ : Env M I Δ) :
    envOfSubst (substLift σ) (.cons v ρ) = .cons v (envOfSubst σ ρ) := by
  change Env.cons v (envOfSubst (fun x => wk (σ x)) (.cons v ρ)) = Env.cons v (envOfSubst σ ρ)
  rw [envOfSubst_wk]

/-- Semantic substitution lemma for `denoteType`:
`denoteType M I ρ (subst σ e) = denoteType M I (envOfSubst σ ρ) e`. -/
theorem denoteType_subst (M : StrongMonad) (I : Nat → Type) {Γ Δ : Ctx} {A : Ty}
    (σ : Subst Γ Δ) (ρ : Env M I Δ) (e : Term Γ A) :
    denoteType M I ρ (subst σ e) = denoteType M I (envOfSubst σ ρ) e := by
  induction e generalizing Δ with
  | var x => exact (lookupEnv_envOfSubst σ ρ x).symm
  | unitVal => rfl
  | pair _ _ ih₁ ih₂ =>
    dsimp [subst, denoteType]
    rw [ih₁ σ ρ, ih₂ σ ρ]
  | fst _ ih =>
    dsimp [subst, denoteType]
    rw [ih σ ρ]
  | snd _ ih =>
    dsimp [subst, denoteType]
    rw [ih σ ρ]
  | lam _ ih =>
    funext v
    change denoteType M I (.cons v ρ) (subst (substLift σ) _) = _
    rw [ih (substLift σ) (.cons v ρ), envOfSubst_substLift]
    rfl
  | app _ _ ih₁ ih₂ =>
    dsimp [subst, denoteType]
    rw [ih₁ σ ρ, ih₂ σ ρ]
  | val _ ih =>
    dsimp [subst, denoteType]
    rw [ih σ ρ]
  | letM _ _ ih₁ ih₂ =>
    rw [subst, denoteType_letM, denoteType_letM, ih₁]
    congr 1
    funext a
    rw [ih₂, envOfSubst_substLift]

/-- `envOfSubst` on the identity substitution returns the original environment. -/
theorem envOfSubst_id {M : StrongMonad} {I : Nat → Type} {Γ : Ctx} (ρ : Env M I Γ) :
    envOfSubst substId ρ = ρ := by
  induction ρ with
  | nil => rfl
  | cons v ρ' ih =>
    change Env.cons v (envOfSubst (fun x => wk (substId x)) (.cons v ρ')) = Env.cons v ρ'
    rw [envOfSubst_wk substId v ρ', ih]

/-- Semantic single-variable substitution lemma for `denoteType`. -/
theorem denoteType_subst0 (M : StrongMonad) (I : Nat → Type) {Γ : Ctx} {A B : Ty}
    (ρ : Env M I Γ) (e₁ : Term (A :: Γ) B) (e₂ : Term Γ A) :
    denoteType M I ρ (subst0 e₁ e₂) = denoteType M I (.cons (denoteType M I ρ e₂) ρ) e₁ := by
  unfold subst0
  rw [denoteType_subst]
  change denoteType M I (.cons (denoteType M I ρ e₂) (envOfSubst substId ρ)) e₁ = _
  rw [envOfSubst_id]

/-- Soundness of Moggi's equational theory `MLCEq` for every `Type`-level `StrongMonad` `M`. -/
theorem moggi91_type_soundness (M : StrongMonad) (I : Nat → Type) {Γ : Ctx} {A : Ty}
    {e₁ e₂ : Term Γ A} (h : MLCEq e₁ e₂) (ρ : Env M I Γ) :
    denoteType M I ρ e₁ = denoteType M I ρ e₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | pair_congr _ _ ih₁ ih₂ =>
    dsimp [denoteType]
    rw [ih₁ ρ, ih₂ ρ]
  | fst_congr _ ih =>
    dsimp [denoteType]
    rw [ih ρ]
  | snd_congr _ ih =>
    dsimp [denoteType]
    rw [ih ρ]
  | lam_congr _ ih =>
    funext v
    exact ih (.cons v ρ)
  | app_congr _ _ ih₁ ih₂ =>
    dsimp [denoteType]
    rw [ih₁ ρ, ih₂ ρ]
  | val_congr _ ih =>
    dsimp [denoteType]
    rw [ih ρ]
  | letM_congr _ _ ih₁ ih₂ =>
    rw [denoteType_letM, denoteType_letM, ih₁ ρ]
    congr 1
    funext a
    exact ih₂ (.cons a ρ)
  | unit_eta _ => rfl
  | prod_beta1 _ _ => rfl
  | prod_beta2 _ _ => rfl
  | prod_eta _ => rfl
  | arr_beta e₁ e₂ =>
    exact (denoteType_subst0 M I ρ e₁ e₂).symm
  | arr_eta e =>
    funext v
    change denoteType M I (.cons v ρ) (wk e) v = denoteType M I ρ e v
    rw [denoteType_wk]
  | let_beta e₁ e₂ =>
    rw [denoteType_letM]
    have hb : M.bind (M.eta (denoteType M I ρ e₁)) (fun a => denoteType M I (.cons a ρ) e₂) =
        denoteType M I (.cons (denoteType M I ρ e₁) ρ) e₂ :=
      M.bind_eta (denoteType M I ρ e₁) (fun a => denoteType M I (.cons a ρ) e₂)
    exact hb.trans (denoteType_subst0 M I ρ e₂ e₁).symm
  | let_eta e =>
    rw [denoteType_letM]
    exact M.eta_bind (denoteType M I ρ e)
  | let_assoc e₁ e₂ e₃ =>
    rw [denoteType_letM, denoteType_letM, denoteType_letM]
    have hassoc :
        M.bind (M.bind (denoteType M I ρ e₁) (fun a => denoteType M I (.cons a ρ) e₂))
          (fun b => denoteType M I (.cons b ρ) e₃) =
        M.bind (denoteType M I ρ e₁) (fun a =>
          M.bind (denoteType M I (.cons a ρ) e₂) (fun b => denoteType M I (.cons b ρ) e₃)) :=
      M.bind_assoc (denoteType M I ρ e₁)
        (fun a => denoteType M I (.cons a ρ) e₂)
        (fun b => denoteType M I (.cons b ρ) e₃)
    rw [hassoc]
    congr 1
    funext a
    rw [denoteType_letM]
    congr 1
    funext b
    rw [denoteType_rename]
    change denoteType M I (.cons b ρ) e₃ =
      denoteType M I (.cons b (envOfRen (fun x => Var.vs (Var.vs (renId x))) (.cons b (.cons a ρ)))) e₃
    rw [envOfRen_vs (fun x => Var.vs (renId x)) b (.cons a ρ), envOfRen_vs renId a ρ, envOfRen_id]

/-- Left-to-right `let`-sequencing term `let a ⇐ x in let b ⇐ y in [(a, b)]` in context `[T B, T A]`. -/
def commLR (A B : Ty) : Term [.comp B, .comp A] (.comp (.prod A B)) :=
  .letM (.var (.vs .vz)) (.letM (.var (.vs .vz)) (.val (.pair (.var (.vs .vz)) (.var .vz))))

/-- Right-to-left `let`-sequencing term `let b ⇐ y in let a ⇐ x in [(a, b)]` in context `[T B, T A]`. -/
def commRL (A B : Ty) : Term [.comp B, .comp A] (.comp (.prod A B)) :=
  .letM (.var .vz) (.letM (.var (.vs (.vs .vz))) (.val (.pair (.var .vz) (.var (.vs .vz)))))

/-- Denotation of `commLR` equals the left double strength `dstL M (m₁, m₂)`. -/
theorem denoteType_commLR (M : StrongMonad) (I : Nat → Type) (A B : Ty)
    (m₁ : M.T (tyDenote M I A)) (m₂ : M.T (tyDenote M I B)) :
    denoteType M I (.cons (A := .comp B) m₂ (.cons (A := .comp A) m₁ .nil)) (commLR A B) =
      M.dstL (m₁, m₂) := by
  unfold commLR
  rw [denoteType_letM, M.dstL_eq_bind]
  congr 1
  funext a
  rw [denoteType_letM]
  rfl

/-- Denotation of `commRL` equals the right double strength `dstR M (m₁, m₂)`. -/
theorem denoteType_commRL (M : StrongMonad) (I : Nat → Type) (A B : Ty)
    (m₁ : M.T (tyDenote M I A)) (m₂ : M.T (tyDenote M I B)) :
    denoteType M I (.cons (A := .comp B) m₂ (.cons (A := .comp A) m₁ .nil)) (commRL A B) =
      M.dstR (m₁, m₂) := by
  unfold commRL
  rw [denoteType_letM, M.dstR_eq_bind]
  congr 1
  funext b
  rw [denoteType_letM]
  rfl

/-- A strong monad `M` is commutative iff `commLR` and `commRL` have identical `denoteType`
denotations for all base-type interpretations and environments. -/
theorem isCommutative_iff_denoteType_comm (M : StrongMonad) :
    IsCommutative M ↔
      ∀ (I : Nat → Type) (A B : Ty) (ρ : Env M I [.comp B, .comp A]),
        denoteType M I ρ (commLR A B) = denoteType M I ρ (commRL A B) := by
  constructor
  · intro hcomm I A B ρ
    cases ρ with
    | cons m₂ ρ₁ =>
      cases ρ₁ with
      | cons m₁ ρ₀ =>
        cases ρ₀
        exact (denoteType_commLR M I A B m₁ m₂).trans
          ((hcomm m₁ m₂).trans (denoteType_commRL M I A B m₁ m₂).symm)
  · intro h A B m₁ m₂
    let I : Nat → Type := fun n => match n with | 0 => A | _ => B
    have heq := h I (.base 0) (.base 1)
      (.cons (A := .comp (.base 1)) m₂ (.cons (A := .comp (.base 0)) m₁ .nil))
    exact (denoteType_commLR M I (.base 0) (.base 1) m₁ m₂).symm.trans
      (heq.trans (denoteType_commRL M I (.base 0) (.base 1) m₁ m₂))

/-! ## Section 5: Categorical Models (`CCCModel`), Soundness, and Quotient Term-Model Completeness -/

/-- A categorical model of Moggi's monadic metalanguage `λ_ml` (Moggi 1991, Definition 3.2):
a Cartesian closed category equipped with a strong monad `(T, tmap, η, μ, strength)` satisfying
all category, terminal, product, exponential, functor, monad, and Moggi's four strength coherence
laws, together with an interpretation `baseObj` of base types. -/
structure CCCModel where
  -- Objects of the Cartesian closed category.
  Obj : Type u
  -- Morphisms between objects.
  Hom : Obj → Obj → Type v
  -- Identity morphism.
  id : {X : Obj} → Hom X X
  -- Morphism composition `g ∘ f`.
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  -- Left identity law `id ∘ f = f`.
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp id f = f
  -- Right identity law `f ∘ id = f`.
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f id = f
  -- Associativity of composition.
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  -- Terminal object `1`.
  unitObj : Obj
  -- Unique morphism `X → 1`.
  toUnit : {X : Obj} → Hom X unitObj
  -- Uniqueness of morphisms into `1`.
  toUnit_unique : ∀ {X : Obj} (f : Hom X unitObj), f = toUnit
  -- Binary product object `X × Y`.
  prodObj : Obj → Obj → Obj
  -- First projection `X × Y → X`.
  fst : {X Y : Obj} → Hom (prodObj X Y) X
  -- Second projection `X × Y → Y`.
  snd : {X Y : Obj} → Hom (prodObj X Y) Y
  -- Pairing `⟨f, g⟩ : X → Y × Z`.
  pair : {X Y Z : Obj} → Hom X Y → Hom X Z → Hom X (prodObj Y Z)
  -- First product β law: `fst ∘ ⟨f, g⟩ = f`.
  fst_pair : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom X Z), comp fst (pair f g) = f
  -- Second product β law: `snd ∘ ⟨f, g⟩ = g`.
  snd_pair : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom X Z), comp snd (pair f g) = g
  -- Product η law: `⟨fst ∘ h, snd ∘ h⟩ = h`.
  pair_eta : ∀ {X Y Z : Obj} (h : Hom X (prodObj Y Z)),
    pair (comp fst h) (comp snd h) = h
  -- Exponential object `A ⇒ B`.
  arrObj : Obj → Obj → Obj
  -- Evaluation morphism `(A ⇒ B) × A → B`.
  eval : {A B : Obj} → Hom (prodObj (arrObj A B) A) B
  -- Currying `Hom (C × A) B → Hom C (A ⇒ B)`.
  curry : {C A B : Obj} → Hom (prodObj C A) B → Hom C (arrObj A B)
  -- Exponential β law: `eval ∘ (curry f × id) = f`.
  arr_beta : ∀ {C A B : Obj} (f : Hom (prodObj C A) B),
    comp eval (pair (comp (curry f) fst) snd) = f
  -- Exponential η law: `curry (eval ∘ (g × id)) = g`.
  arr_eta : ∀ {C A B : Obj} (g : Hom C (arrObj A B)),
    curry (comp eval (pair (comp g fst) snd)) = g
  -- Endofunctor object map `T`.
  T : Obj → Obj
  -- Endofunctor morphism map `T f`.
  tmap : {A B : Obj} → Hom A B → Hom (T A) (T B)
  -- Monad unit `η_A : A → T A`.
  eta : {A : Obj} → Hom A (T A)
  -- Monad multiplication `μ_A : T (T A) → T A`.
  mu : {A : Obj} → Hom (T (T A)) (T A)
  -- Tensorial strength `t_{A,B} : A × T B → T (A × B)`.
  strength : {A B : Obj} → Hom (prodObj A (T B)) (T (prodObj A B))
  -- Functor identity law `T id = id`.
  tmap_id : ∀ {A : Obj}, tmap (id (X := A)) = id
  -- Functor composition law `T (g ∘ f) = T g ∘ T f`.
  tmap_comp : ∀ {A B C : Obj} (g : Hom B C) (f : Hom A B),
    tmap (comp g f) = comp (tmap g) (tmap f)
  -- Naturality of `η`.
  eta_nat : ∀ {A B : Obj} (f : Hom A B), comp (tmap f) eta = comp eta f
  -- Naturality of `μ`.
  mu_nat : ∀ {A B : Obj} (f : Hom A B), comp (tmap f) mu = comp mu (tmap (tmap f))
  -- Monad left unit law `μ ∘ η_{T A} = id`.
  mu_eta : ∀ {A : Obj}, comp (mu (A := A)) eta = id
  -- Monad right unit law `μ ∘ T η_A = id`.
  mu_tmap_eta : ∀ {A : Obj}, comp (mu (A := A)) (tmap eta) = id
  -- Monad associativity law `μ ∘ μ_{T A} = μ ∘ T μ`.
  mu_assoc : ∀ {A : Obj}, comp (mu (A := A)) mu = comp mu (tmap mu)
  -- Naturality of tensorial strength `t_{A,B}` in both arguments.
  strength_nat : ∀ {A A' B B' : Obj} (f : Hom A A') (g : Hom B B'),
    comp (tmap (pair (comp f fst) (comp g snd))) strength =
      comp strength (pair (comp f fst) (comp (tmap g) snd))
  -- Strength law 1 (unit object): `T snd ∘ t_{1,B} = snd`.
  strength_unit : ∀ {B : Obj},
    comp (tmap (snd (X := unitObj) (Y := B))) strength = snd
  -- Strength law 2 (associativity): `T α⁻¹ ∘ t_{A,B×C} ∘ (id × t_{B,C}) = t_{A×B,C} ∘ α⁻¹`.
  strength_assoc : ∀ {A B C : Obj},
    comp (tmap (pair (pair fst (comp fst snd)) (comp snd snd)))
      (comp (strength (A := A) (B := prodObj B C)) (pair fst (comp strength snd))) =
      comp (strength (A := prodObj A B) (B := C))
        (pair (pair fst (comp fst snd)) (comp snd snd))
  -- Strength law 3 (unit compatibility): `t_{A,B} ∘ (id × η_B) = η_{A×B}`.
  strength_eta : ∀ {A B : Obj},
    comp (strength (A := A) (B := B)) (pair fst (comp eta snd)) = eta
  -- Strength law 4 (multiplication compatibility).
  strength_mu : ∀ {A B : Obj},
    comp (strength (A := A) (B := B)) (pair fst (comp mu snd)) =
      comp mu (comp (tmap strength) strength)
  -- Interpretation of base types `base n`.
  baseObj : Nat → Obj

namespace CCCModel

/-- Precomposition distributes into `pair`: `⟨f, g⟩ ∘ h = ⟨f ∘ h, g ∘ h⟩`. -/
theorem pair_comp (M : CCCModel.{u, v}) {W X Y Z : M.Obj}
    (f : M.Hom X Y) (g : M.Hom X Z) (h : M.Hom W X) :
    M.comp (M.pair f g) h = M.pair (M.comp f h) (M.comp g h) := by
  rw [← M.pair_eta (M.comp (M.pair f g) h)]
  rw [← M.comp_assoc, M.fst_pair, ← M.comp_assoc, M.snd_pair]

/-- Identity product pairing `⟨fst, snd⟩ = id`. -/
theorem pair_fst_snd (M : CCCModel.{u, v}) {X Y : M.Obj} :
    M.pair (M.fst (X := X) (Y := Y)) M.snd = M.id := by
  have h := M.pair_eta (M.id (X := M.prodObj X Y))
  rw [M.comp_id, M.comp_id] at h
  exact h

/-- Naturality of `curry`: `curry f ∘ h = curry (f ∘ (h × id))`. -/
theorem curry_comp (M : CCCModel.{u, v}) {C' C A B : M.Obj}
    (f : M.Hom (M.prodObj C A) B) (h : M.Hom C' C) :
    M.comp (M.curry f) h = M.curry (M.comp f (M.pair (M.comp h M.fst) M.snd)) := by
  rw [← M.arr_eta (M.comp (M.curry f) h)]
  apply congrArg M.curry
  have hp : M.pair (M.comp (M.comp (M.curry f) h) (M.fst (X := C') (Y := A))) (M.snd (X := C') (Y := A)) =
      M.comp (M.pair (M.comp (M.curry f) (M.fst (X := C) (Y := A))) (M.snd (X := C) (Y := A)))
        (M.pair (M.comp h (M.fst (X := C') (Y := A))) (M.snd (X := C') (Y := A))) := by
    rw [M.pair_comp, M.comp_assoc (M.curry f) M.fst, M.fst_pair, M.snd_pair, M.comp_assoc]
  rw [hp, ← M.comp_assoc, M.arr_beta]

/-- General projection law `T snd ∘ t_{A,B} = snd` for any object `A` in a `CCCModel`. -/
theorem strength_snd (M : CCCModel.{u, v}) {A B : M.Obj} :
    M.comp (M.tmap (M.snd (X := A) (Y := B))) M.strength = M.snd := by
  have h1 : (M.snd (X := A) (Y := B)) =
      M.comp (M.snd (X := M.unitObj) (Y := B))
        (M.pair (M.comp M.toUnit M.fst) (M.comp M.id M.snd)) := by
    rw [M.snd_pair, M.id_comp]
  rw [h1, M.tmap_comp, M.comp_assoc, M.strength_nat, ← M.comp_assoc,
    M.strength_unit, M.snd_pair, M.tmap_id, M.id_comp]

/-- Interpret a `λ_ml` type as an object of `M`. -/
@[reducible]
def tyObj (M : CCCModel.{u, v}) : Ty → M.Obj
  | .base n => M.baseObj n
  | .unit => M.unitObj
  | .prod A B => M.prodObj (M.tyObj A) (M.tyObj B)
  | .arr A B => M.arrObj (M.tyObj A) (M.tyObj B)
  | .comp A => M.T (M.tyObj A)

/-- Interpret a context `Γ` in snoc-product order (`[] ↦ 1`, `A :: Γ ↦ ⟦Γ⟧ × ⟦A⟧`),
aligning directly with `curry : (Γ × A → B) → (Γ → A ⇒ B)` and `strength : Γ × T A → T (Γ × A)`. -/
@[reducible]
def ctxObj (M : CCCModel.{u, v}) : Ctx → M.Obj
  | [] => M.unitObj
  | A :: Γ => M.prodObj (M.ctxObj Γ) (M.tyObj A)

/-- Categorical denotation of a variable index `Var Γ A` as a projection `⟦Γ⟧ → ⟦A⟧`. -/
def denoteVar (M : CCCModel.{u, v}) : {Γ : Ctx} → {A : Ty} →
    Var Γ A → M.Hom (M.ctxObj Γ) (M.tyObj A)
  | _, _, .vz => M.snd
  | _, _, .vs x => M.comp (M.denoteVar x) M.fst

/-- Categorical denotation of a `λ_ml` term `Term Γ A` as a morphism `⟦Γ⟧ → ⟦A⟧` in `M`
(Moggi 1991, Section 3). -/
def denote (M : CCCModel.{u, v}) : {Γ : Ctx} → {A : Ty} →
    Term Γ A → M.Hom (M.ctxObj Γ) (M.tyObj A)
  | _, _, .var x => M.denoteVar x
  | _, _, .unitVal => M.toUnit
  | _, _, .pair e₁ e₂ => M.pair (M.denote e₁) (M.denote e₂)
  | _, _, .fst e => M.comp M.fst (M.denote e)
  | _, _, .snd e => M.comp M.snd (M.denote e)
  | _, _, .lam e => M.curry (M.denote e)
  | _, _, .app e₁ e₂ => M.comp M.eval (M.pair (M.denote e₁) (M.denote e₂))
  | _, _, .val e => M.comp M.eta (M.denote e)
  | _, _, .letM e₁ e₂ =>
    M.comp M.mu (M.comp (M.tmap (M.denote e₂))
      (M.comp M.strength (M.pair M.id (M.denote e₁))))

/-- Categorical interpretation of a renaming `r : Ren Γ Δ` as a morphism `⟦Δ⟧ → ⟦Γ⟧`. -/
def denoteRen (M : CCCModel.{u, v}) : {Γ Δ : Ctx} →
    Ren Γ Δ → M.Hom (M.ctxObj Δ) (M.ctxObj Γ)
  | [], _, _ => M.toUnit
  | _ :: _, _, r => M.pair (M.denoteRen (fun x => r (.vs x))) (M.denoteVar (r .vz))

/-- Projection of `denoteRen` recovers `denoteVar` of the renamed variable. -/
theorem denoteVar_comp_denoteRen (M : CCCModel.{u, v}) {Γ Δ : Ctx} {A : Ty}
    (r : Ren Γ Δ) (x : Var Γ A) :
    M.comp (M.denoteVar x) (M.denoteRen r) = M.denoteVar (r x) := by
  induction x with
  | vz => exact M.snd_pair _ _
  | vs y ih =>
    dsimp [denoteVar, denoteRen]
    rw [M.comp_assoc, M.fst_pair]
    exact ih (fun z => r (.vs z))

/-- Shifting a renaming via `Var.vs` postcomposes `denoteRen` with `fst`. -/
private theorem denoteRen_vs (M : CCCModel.{u, v}) {Γ Δ : Ctx} {A : Ty} (r : Ren Γ Δ) :
    M.denoteRen (fun {B} (x : Var Γ B) => Var.vs (B := A) (r x)) =
      M.comp (M.denoteRen r) M.fst := by
  induction Γ with
  | nil => exact (M.toUnit_unique _).symm
  | cons C Γ' ih =>
    dsimp [denoteRen, denoteVar]
    rw [ih (fun z => r (.vs z)), M.pair_comp]

/-- `denoteRen` on the identity renaming is `id`. -/
theorem denoteRen_id (M : CCCModel.{u, v}) {Γ : Ctx} :
    M.denoteRen (renId (Γ := Γ)) = M.id := by
  induction Γ with
  | nil => exact (M.toUnit_unique M.id).symm
  | cons C Γ' ih =>
    change M.pair (M.denoteRen (fun x => Var.vs (renId x))) M.snd = M.id
    rw [M.denoteRen_vs renId, ih, M.id_comp, M.pair_fst_snd]

/-- `denoteRen` on `renWk` is `fst`. -/
theorem denoteRen_renWk (M : CCCModel.{u, v}) {Γ : Ctx} {A : Ty} :
    M.denoteRen (renWk (Γ := Γ) (A := A)) = M.fst := by
  change M.denoteRen (fun x => Var.vs (renId x)) = M.fst
  rw [M.denoteRen_vs renId, M.denoteRen_id, M.id_comp]

/-- `denoteRen` on a lifted renaming is `denoteRen r × id`. -/
theorem denoteRen_renLift (M : CCCModel.{u, v}) {Γ Δ : Ctx} {A : Ty} (r : Ren Γ Δ) :
    M.denoteRen (renLift r (A := A)) = M.pair (M.comp (M.denoteRen r) M.fst) M.snd := by
  change M.pair (M.denoteRen (fun x => Var.vs (r x))) M.snd = _
  rw [M.denoteRen_vs r]

/-- `denoteRen` on `renSwapSkip` drops the middle variable `A`. -/
theorem denoteRen_renSwapSkip (M : CCCModel.{u, v}) {Γ : Ctx} {A B : Ty} :
    M.denoteRen (renSwapSkip (Γ := Γ) (A := A) (B := B)) =
      M.pair (M.comp M.fst M.fst) M.snd := by
  change M.pair (M.denoteRen (fun x => Var.vs (Var.vs (renId x)))) M.snd = _
  rw [M.denoteRen_vs (fun x => Var.vs (renId x)), M.denoteRen_vs renId, M.denoteRen_id, M.id_comp]

/-- Helper commuting a monadic `letM` denotation with an arbitrary context morphism `h : C' → C`. -/
theorem letM_denote_comp (M : CCCModel.{u, v}) {C' C A B : M.Obj}
    (f₁ : M.Hom C (M.T A)) (f₂ : M.Hom (M.prodObj C A) (M.T B)) (h : M.Hom C' C) :
    M.comp M.mu (M.comp (M.tmap (M.comp f₂ (M.pair (M.comp h M.fst) M.snd)))
      (M.comp M.strength (M.pair M.id (M.comp f₁ h)))) =
    M.comp (M.comp M.mu (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁)))) h := by
  have hid : M.pair (M.comp h (M.fst (X := C') (Y := A))) (M.snd (X := C') (Y := A)) =
      M.pair (M.comp h (M.fst (X := C') (Y := A))) (M.comp (M.id (X := A)) (M.snd (X := C') (Y := A))) := by
    rw [M.id_comp]
  rw [hid, M.tmap_comp, M.comp_assoc (M.tmap f₂), ← M.comp_assoc (M.tmap _) M.strength,
    M.strength_nat h M.id, M.tmap_id, M.id_comp]
  rw [M.comp_assoc M.strength, M.pair_comp, M.comp_assoc, M.fst_pair, M.comp_id, M.snd_pair]
  have hp : M.pair h (M.comp f₁ h) = M.comp (M.pair M.id f₁) h := by
    rw [M.pair_comp, M.id_comp]
  rw [hp, ← M.comp_assoc, ← M.comp_assoc, ← M.comp_assoc, M.comp_assoc M.mu,
    M.comp_assoc M.mu, M.comp_assoc (M.tmap f₂)]

/-- Categorical renaming lemma: `⟦rename r e⟧ = ⟦e⟧ ∘ ⟦r⟧`. -/
theorem denote_rename (M : CCCModel.{u, v}) {Γ Δ : Ctx} {A : Ty}
    (r : Ren Γ Δ) (e : Term Γ A) :
    M.denote (rename r e) = M.comp (M.denote e) (M.denoteRen r) := by
  induction e generalizing Δ with
  | var x => exact (M.denoteVar_comp_denoteRen r x).symm
  | unitVal => exact (M.toUnit_unique _).symm
  | pair _ _ ih₁ ih₂ =>
    dsimp [rename, denote]
    rw [ih₁, ih₂, M.pair_comp]
  | fst _ ih =>
    dsimp [rename, denote]
    rw [ih, M.comp_assoc]
  | snd _ ih =>
    dsimp [rename, denote]
    rw [ih, M.comp_assoc]
  | lam _ ih =>
    dsimp [rename, denote]
    rw [ih, M.denoteRen_renLift, M.curry_comp]
  | app _ _ ih₁ ih₂ =>
    dsimp [rename, denote]
    rw [ih₁, ih₂, ← M.pair_comp, M.comp_assoc]
  | val _ ih =>
    dsimp [rename, denote]
    rw [ih, M.comp_assoc]
  | letM e₁ e₂ ih₁ ih₂ =>
    dsimp [rename, denote]
    rw [ih₁, ih₂, M.denoteRen_renLift]
    exact M.letM_denote_comp (M.denote e₁) (M.denote e₂) (M.denoteRen r)

/-- Categorical interpretation of a simultaneous substitution `σ : Subst Γ Δ` as `⟦Δ⟧ → ⟦Γ⟧`. -/
def denoteSubst (M : CCCModel.{u, v}) : {Γ Δ : Ctx} →
    Subst Γ Δ → M.Hom (M.ctxObj Δ) (M.ctxObj Γ)
  | [], _, _ => M.toUnit
  | _ :: _, _, σ => M.pair (M.denoteSubst (fun x => σ (.vs x))) (M.denote (σ .vz))

/-- Projection of `denoteSubst` recovers `denote` of the substituted term. -/
theorem denoteVar_comp_denoteSubst (M : CCCModel.{u, v}) {Γ Δ : Ctx} {A : Ty}
    (σ : Subst Γ Δ) (x : Var Γ A) :
    M.comp (M.denoteVar x) (M.denoteSubst σ) = M.denote (σ x) := by
  induction x with
  | vz => exact M.snd_pair _ _
  | vs y ih =>
    dsimp [denoteVar, denoteSubst]
    rw [M.comp_assoc, M.fst_pair]
    exact ih (fun z => σ (.vs z))

/-- Weakening every image of a substitution postcomposes `denoteSubst` with `fst`. -/
private theorem denoteSubst_wk (M : CCCModel.{u, v}) {Γ Δ : Ctx} {A : Ty} (σ : Subst Γ Δ) :
    M.denoteSubst (fun {B} (x : Var Γ B) => wk (B := A) (σ x)) =
      M.comp (M.denoteSubst σ) M.fst := by
  induction Γ with
  | nil => exact (M.toUnit_unique _).symm
  | cons C Γ' ih =>
    change M.pair (M.denoteSubst (fun x => wk (B := A) (σ (.vs x))))
        (M.denote (rename renWk (σ .vz))) =
      M.comp (M.pair (M.denoteSubst (fun x => σ (.vs x))) (M.denote (σ .vz))) M.fst
    rw [ih (fun z => σ (.vs z)), M.denote_rename, M.denoteRen_renWk, M.pair_comp]

/-- `denoteSubst` on the identity substitution is `id`. -/
theorem denoteSubst_id (M : CCCModel.{u, v}) {Γ : Ctx} :
    M.denoteSubst (substId (Γ := Γ)) = M.id := by
  induction Γ with
  | nil => exact (M.toUnit_unique M.id).symm
  | cons C Γ' ih =>
    change M.pair (M.denoteSubst (fun x => wk (substId x))) M.snd = M.id
    rw [M.denoteSubst_wk substId, ih, M.id_comp, M.pair_fst_snd]

/-- `denoteSubst` on a lifted substitution is `denoteSubst σ × id`. -/
theorem denoteSubst_substLift (M : CCCModel.{u, v}) {Γ Δ : Ctx} {A : Ty} (σ : Subst Γ Δ) :
    M.denoteSubst (substLift σ (A := A)) = M.pair (M.comp (M.denoteSubst σ) M.fst) M.snd := by
  change M.pair (M.denoteSubst (fun x => wk (σ x))) M.snd = _
  rw [M.denoteSubst_wk σ]

/-- Categorical substitution lemma: `⟦subst σ e⟧ = ⟦e⟧ ∘ ⟦σ⟧`. -/
theorem denote_subst (M : CCCModel.{u, v}) {Γ Δ : Ctx} {A : Ty}
    (σ : Subst Γ Δ) (e : Term Γ A) :
    M.denote (subst σ e) = M.comp (M.denote e) (M.denoteSubst σ) := by
  induction e generalizing Δ with
  | var x => exact (M.denoteVar_comp_denoteSubst σ x).symm
  | unitVal => exact (M.toUnit_unique _).symm
  | pair _ _ ih₁ ih₂ =>
    dsimp [subst, denote]
    rw [ih₁, ih₂, M.pair_comp]
  | fst _ ih =>
    dsimp [subst, denote]
    rw [ih, M.comp_assoc]
  | snd _ ih =>
    dsimp [subst, denote]
    rw [ih, M.comp_assoc]
  | lam _ ih =>
    dsimp [subst, denote]
    rw [ih, M.denoteSubst_substLift, M.curry_comp]
  | app _ _ ih₁ ih₂ =>
    dsimp [subst, denote]
    rw [ih₁, ih₂, ← M.pair_comp, M.comp_assoc]
  | val _ ih =>
    dsimp [subst, denote]
    rw [ih, M.comp_assoc]
  | letM e₁ e₂ ih₁ ih₂ =>
    dsimp [subst, denote]
    rw [ih₁, ih₂, M.denoteSubst_substLift]
    exact M.letM_denote_comp (M.denote e₁) (M.denote e₂) (M.denoteSubst σ)

/-- Categorical single-variable substitution lemma: `⟦subst0 e₁ e₂⟧ = ⟦e₁⟧ ∘ ⟨id, ⟦e₂⟧⟩`. -/
theorem denote_subst0 (M : CCCModel.{u, v}) {Γ : Ctx} {A B : Ty}
    (e₁ : Term (A :: Γ) B) (e₂ : Term Γ A) :
    M.denote (subst0 e₁ e₂) = M.comp (M.denote e₁) (M.pair M.id (M.denote e₂)) := by
  unfold subst0
  rw [M.denote_subst]
  change M.comp (M.denote e₁) (M.pair (M.denoteSubst substId) (M.denote e₂)) = _
  rw [M.denoteSubst_id]

/-- Categorical soundness of the `let.assoc` axiom in any `CCCModel`. -/
theorem denote_let_assoc (M : CCCModel.{u, v}) {C A B D : M.Obj}
    (f₁ : M.Hom C (M.T A)) (f₂ : M.Hom (M.prodObj C A) (M.T B))
    (f₃ : M.Hom (M.prodObj C B) (M.T D)) :
    M.comp M.mu (M.comp (M.tmap f₃) (M.comp M.strength
      (M.pair M.id (M.comp M.mu (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁))))))) =
    M.comp M.mu (M.comp (M.tmap (M.comp M.mu (M.comp (M.tmap (M.comp f₃ (M.pair (M.comp M.fst M.fst) M.snd)))
      (M.comp M.strength (M.pair M.id f₂))))) (M.comp M.strength (M.pair M.id f₁))) := by
  -- Step 1: Factor `(id × mu)` out on LHS and apply `strength_mu` + `mu_nat` + `mu_assoc`.
  have hstep1 :
      M.comp M.strength (M.pair M.id (M.comp M.mu (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁))))) =
      M.comp M.mu (M.comp (M.tmap M.strength)
        (M.comp M.strength (M.pair M.id (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁)))))) := by
    have hp : M.pair M.id (M.comp M.mu (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁)))) =
        M.comp (M.pair M.fst (M.comp M.mu M.snd))
          (M.pair M.id (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁)))) := by
      rw [M.pair_comp, M.fst_pair, M.comp_assoc, M.snd_pair]
    rw [hp, ← M.comp_assoc, M.strength_mu, M.comp_assoc, M.comp_assoc]
  rw [hstep1]
  have hpush :
      M.comp M.mu (M.comp (M.tmap f₃) (M.comp M.mu (M.comp (M.tmap M.strength)
        (M.comp M.strength (M.pair M.id (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁)))))))) =
      M.comp M.mu (M.comp (M.tmap (M.comp M.mu (M.comp (M.tmap f₃) M.strength)))
        (M.comp M.strength (M.pair M.id (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁)))))) := by
    rw [← M.comp_assoc (M.tmap f₃) M.mu, M.mu_nat, M.comp_assoc M.mu,
      ← M.comp_assoc M.mu M.mu, M.mu_assoc, M.comp_assoc M.mu,
      ← M.comp_assoc (M.tmap M.mu), ← M.tmap_comp, ← M.comp_assoc (M.tmap _), ← M.tmap_comp,
      M.comp_assoc M.mu (M.tmap f₃)]
  rw [hpush]
  -- Step 2: Factor `(id × tmap f₂)` and apply `strength_nat id f₂`.
  have hstep2 :
      M.comp M.strength (M.pair M.id (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁)))) =
      M.comp (M.tmap (M.pair (M.comp M.id M.fst) (M.comp f₂ M.snd)))
        (M.comp M.strength (M.pair M.id (M.comp M.strength (M.pair M.id f₁)))) := by
    have hp : M.pair M.id (M.comp (M.tmap f₂) (M.comp M.strength (M.pair M.id f₁))) =
        M.comp (M.pair (M.comp M.id M.fst) (M.comp (M.tmap f₂) M.snd))
          (M.pair M.id (M.comp M.strength (M.pair M.id f₁))) := by
      rw [M.pair_comp, M.comp_assoc, M.fst_pair, M.id_comp, M.comp_assoc, M.snd_pair]
    rw [hp, ← M.comp_assoc, ← M.strength_nat M.id f₂, M.comp_assoc]
  rw [hstep2, ← M.comp_assoc (M.tmap _), ← M.tmap_comp]
  -- Step 3: Insert `assocR ∘ assocL = id` and apply `strength_assoc` + `strength_nat diag id`.
  let assocL : M.Hom (M.prodObj C (M.prodObj C A)) (M.prodObj (M.prodObj C C) A) :=
    M.pair (M.pair M.fst (M.comp M.fst M.snd)) (M.comp M.snd M.snd)
  let assocR : M.Hom (M.prodObj (M.prodObj C C) A) (M.prodObj C (M.prodObj C A)) :=
    M.pair (M.comp M.fst M.fst) (M.pair (M.comp M.snd M.fst) M.snd)
  have hrl : M.comp assocR assocL = M.id := by
    dsimp only [assocR, assocL]
    rw [M.pair_comp, M.comp_assoc, M.fst_pair, M.fst_pair,
      M.pair_comp, M.comp_assoc, M.fst_pair, M.snd_pair, M.snd_pair,
      M.pair_eta, M.pair_fst_snd]
  have hstep3 :
      M.comp M.strength (M.pair M.id (M.comp M.strength (M.pair M.id f₁))) =
      M.comp (M.tmap assocR) (M.comp (M.tmap (M.pair (M.comp (M.pair M.id M.id) M.fst) (M.comp M.id M.snd)))
        (M.comp M.strength (M.pair M.id f₁))) := by
    have h1 : M.comp M.strength (M.pair M.id (M.comp M.strength (M.pair M.id f₁))) =
        M.comp M.id (M.comp M.strength (M.pair M.id (M.comp M.strength (M.pair M.id f₁)))) :=
      (M.id_comp _).symm
    rw [h1, ← M.tmap_id, ← hrl, M.tmap_comp, M.comp_assoc]
    congr 1
    have hp : M.pair M.id (M.comp M.strength (M.pair M.id f₁)) =
        M.comp (M.pair M.fst (M.comp M.strength M.snd)) (M.pair M.id (M.pair M.id f₁)) := by
      rw [M.pair_comp, M.fst_pair, M.comp_assoc, M.snd_pair]
    rw [hp, ← M.comp_assoc M.strength, ← M.comp_assoc (M.tmap assocL), M.strength_assoc,
      M.comp_assoc M.strength]
    have hdiag : M.comp (M.pair (M.pair M.fst (M.comp M.fst M.snd)) (M.comp M.snd M.snd))
        (M.pair M.id (M.pair M.id f₁)) =
        M.comp (M.pair (M.comp (M.pair M.id M.id) M.fst) (M.comp (M.tmap M.id) M.snd))
          (M.pair M.id f₁) := by
      rw [M.pair_comp, M.pair_comp, M.fst_pair, M.comp_assoc, M.snd_pair, M.fst_pair,
        M.comp_assoc, M.snd_pair, M.snd_pair,
        M.pair_comp, M.comp_assoc, M.fst_pair, M.comp_id, M.comp_assoc, M.snd_pair,
        M.tmap_id, M.id_comp]
    rw [hdiag, ← M.comp_assoc M.strength, ← M.strength_nat (M.pair M.id M.id) M.id, M.comp_assoc]
  rw [hstep3, ← M.comp_assoc (M.tmap _), ← M.tmap_comp, ← M.comp_assoc (M.tmap _), ← M.tmap_comp]
  -- Step 4: Both sides now share outer `mu ∘ tmap (...) ∘ strength ∘ ⟨id, f₁⟩`; equate the inner map!
  congr 2
  have h_r_diag :
      M.comp assocR (M.pair (M.comp (M.pair M.id M.id) M.fst) (M.comp M.id M.snd)) =
        M.pair M.fst M.id := by
    dsimp only [assocR]
    rw [M.pair_comp, M.comp_assoc M.fst M.fst, M.fst_pair, ← M.comp_assoc M.fst, M.fst_pair, M.id_comp,
      M.pair_comp, M.comp_assoc M.snd M.fst, M.fst_pair, ← M.comp_assoc M.snd, M.snd_pair, M.id_comp,
      M.snd_pair, M.id_comp, M.pair_fst_snd]
  have hinner_lhs :
      M.comp (M.pair (M.comp M.id M.fst) (M.comp f₂ M.snd))
        (M.comp assocR (M.pair (M.comp (M.pair M.id M.id) M.fst) (M.comp M.id M.snd))) =
      M.pair M.fst f₂ := by
    rw [h_r_diag, M.pair_comp, M.comp_assoc, M.fst_pair, M.id_comp, M.comp_assoc, M.snd_pair,
      M.comp_id]
  have h_inner_eq :
      M.comp (M.comp (M.comp M.mu (M.comp (M.tmap f₃) M.strength))
          (M.pair (M.comp M.id M.fst) (M.comp f₂ M.snd)))
        (M.comp assocR (M.pair (M.comp (M.pair M.id M.id) M.fst) (M.comp M.id M.snd))) =
      M.comp M.mu (M.comp (M.tmap (M.comp f₃ (M.pair (M.comp M.fst M.fst) M.snd)))
        (M.comp M.strength (M.pair M.id f₂))) := by
    rw [M.comp_assoc (M.comp M.mu _), hinner_lhs, M.comp_assoc M.mu, M.comp_assoc (M.tmap f₃)]
    have hinner_rhs :
        M.comp (M.tmap (M.comp f₃ (M.pair (M.comp M.fst M.fst) M.snd)))
          (M.comp M.strength (M.pair M.id f₂)) =
        M.comp (M.tmap f₃) (M.comp M.strength (M.pair M.fst f₂)) := by
      have h1 : M.pair (M.comp (M.fst (X := C) (Y := A)) (M.fst (X := M.prodObj C A) (Y := B)))
            (M.snd (X := M.prodObj C A) (Y := B)) =
          M.pair (M.comp (M.fst (X := C) (Y := A)) (M.fst (X := M.prodObj C A) (Y := B)))
            (M.comp (M.id (X := B)) (M.snd (X := M.prodObj C A) (Y := B))) := by
        rw [M.id_comp]
      rw [h1, M.tmap_comp, M.comp_assoc (M.tmap f₃), ← M.comp_assoc (M.tmap _) M.strength,
        M.strength_nat M.fst M.id, M.tmap_id, M.id_comp, M.comp_assoc M.strength, M.pair_comp,
        M.comp_assoc, M.fst_pair, M.comp_id, M.snd_pair]
    rw [hinner_rhs]
  rw [M.comp_assoc (M.comp (M.comp M.mu _) _), h_inner_eq]

end CCCModel

/-- **Soundness Theorem (Moggi 1991, Theorem 3.4 / Proposition 3.5):**
Every equation derivable in `MLCEq` holds identically in EVERY Cartesian closed strong-monad
model `M : CCCModel.{u, v}` across all universe levels. -/
theorem moggi91_soundness {Γ : Ctx} {A : Ty} {e₁ e₂ : Term Γ A}
    (h : MLCEq e₁ e₂) (M : CCCModel.{u, v}) :
    M.denote e₁ = M.denote e₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pair_congr _ _ ih₁ ih₂ => dsimp [CCCModel.denote]; rw [ih₁, ih₂]
  | fst_congr _ ih => dsimp [CCCModel.denote]; rw [ih]
  | snd_congr _ ih => dsimp [CCCModel.denote]; rw [ih]
  | lam_congr _ ih => dsimp [CCCModel.denote]; rw [ih]
  | app_congr _ _ ih₁ ih₂ => dsimp [CCCModel.denote]; rw [ih₁, ih₂]
  | val_congr _ ih => dsimp [CCCModel.denote]; rw [ih]
  | letM_congr _ _ ih₁ ih₂ => dsimp [CCCModel.denote]; rw [ih₁, ih₂]
  | unit_eta e => exact M.toUnit_unique (M.denote e)
  | prod_beta1 e₁ e₂ => exact M.fst_pair (M.denote e₁) (M.denote e₂)
  | prod_beta2 e₁ e₂ => exact M.snd_pair (M.denote e₁) (M.denote e₂)
  | prod_eta e => exact M.pair_eta (M.denote e)
  | arr_beta e₁ e₂ =>
    dsimp [CCCModel.denote]
    rw [M.denote_subst0]
    have hp : M.pair (M.curry (M.denote e₁)) (M.denote e₂) =
        M.comp (M.pair (M.comp (M.curry (M.denote e₁)) M.fst) M.snd)
          (M.pair M.id (M.denote e₂)) := by
      rw [M.pair_comp, M.comp_assoc, M.fst_pair, M.comp_id, M.snd_pair]
    rw [hp, ← M.comp_assoc, M.arr_beta]
  | arr_eta e =>
    dsimp [CCCModel.denote, wk]
    rw [M.denote_rename, M.denoteRen_renWk]
    exact M.arr_eta (M.denote e)
  | let_beta e₁ e₂ =>
    dsimp [CCCModel.denote]
    rw [M.denote_subst0]
    have hp : M.pair M.id (M.comp M.eta (M.denote e₁)) =
        M.comp (M.pair M.fst (M.comp M.eta M.snd)) (M.pair M.id (M.denote e₁)) := by
      rw [M.pair_comp, M.fst_pair, M.comp_assoc, M.snd_pair]
    rw [hp, ← M.comp_assoc M.strength, M.strength_eta, ← M.comp_assoc (M.tmap _),
      M.eta_nat, M.comp_assoc M.eta, ← M.comp_assoc M.mu, M.mu_eta, M.id_comp]
  | let_eta e =>
    dsimp [CCCModel.denote, CCCModel.denoteVar]
    rw [M.tmap_comp, M.comp_assoc (M.tmap M.eta), ← M.comp_assoc (M.tmap M.snd) M.strength,
      M.strength_snd, ← M.comp_assoc M.mu (M.tmap M.eta), M.mu_tmap_eta, M.id_comp, M.snd_pair]
  | let_assoc e₁ e₂ e₃ =>
    dsimp [CCCModel.denote]
    rw [M.denote_rename, M.denoteRen_renSwapSkip]
    exact M.denote_let_assoc (M.denote e₁) (M.denote e₂) (M.denote e₃)

/-- Embed any concrete `Type`-level `StrongMonad` `M` with base-type interpretation `I` as a
categorical `CCCModel.{1, 0}` (whose objects are `Type` and morphisms are Lean functions). -/
def typeCCCModel (M : StrongMonad) (I : Nat → Type) : CCCModel.{1, 0} where
  Obj := Type
  Hom A B := A → B
  id x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  unitObj := Unit
  toUnit _ := ()
  toUnit_unique f := by funext _; rfl
  prodObj A B := A × B
  fst p := p.1
  snd p := p.2
  pair f g x := (f x, g x)
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  pair_eta _ := rfl
  arrObj A B := A → B
  eval p := p.1 p.2
  curry f c a := f (c, a)
  arr_beta _ := rfl
  arr_eta _ := rfl
  T := M.T
  tmap := M.map
  eta := M.eta
  mu := M.mu
  strength := M.strength
  tmap_id := by intro A; funext m; exact M.map_id m
  tmap_comp g f := by funext m; exact M.map_comp g f m
  eta_nat f := by funext a; exact M.eta_nat f a
  mu_nat f := by funext mm; exact M.mu_nat f mm
  mu_eta := by intro A; funext m; exact M.mu_eta m
  mu_tmap_eta := by intro A; funext m; exact M.mu_map_eta m
  mu_assoc := by intro A; funext mmm; exact M.mu_assoc mmm
  strength_nat f g := by funext p; cases p with | mk a m => exact M.strength_nat f g a m
  strength_unit := by intro B; funext p; cases p with | mk u m => cases u; exact M.strength_unit m
  strength_assoc := by
    intro A B C
    funext p
    cases p with
    | mk a q =>
      cases q with
      | mk b m => exact M.strength_assoc a b m
  strength_eta := by intro A B; funext p; cases p with | mk a b => exact M.strength_eta a b
  strength_mu := by intro A B; funext p; cases p with | mk a mm => exact M.strength_mu a mm
  baseObj := I

/-- `typeCCCModel M I` interprets every `λ_ml` type identically to `tyDenote M I`. -/
theorem typeCCCModel_tyObj (M : StrongMonad) (I : Nat → Type) (A : Ty) :
    (typeCCCModel M I).tyObj A = tyDenote M I A := by
  induction A with
  | base _ => rfl
  | unit => rfl
  | prod A₁ A₂ ih₁ ih₂ =>
    change ((typeCCCModel M I).tyObj A₁ × (typeCCCModel M I).tyObj A₂) =
      (tyDenote M I A₁ × tyDenote M I A₂)
    rw [ih₁, ih₂]
  | arr A₁ A₂ ih₁ ih₂ =>
    change ((typeCCCModel M I).tyObj A₁ → (typeCCCModel M I).tyObj A₂) =
      (tyDenote M I A₁ → tyDenote M I A₂)
    rw [ih₁, ih₂]
  | comp A₁ ih =>
    change M.T ((typeCCCModel M I).tyObj A₁) = M.T (tyDenote M I A₁)
    rw [ih]

/-- Pack a `Type`-level `Env M I Γ` into the snoc-product object `(typeCCCModel M I).ctxObj Γ`. -/
def packEnv (M : StrongMonad) (I : Nat → Type) : {Γ : Ctx} →
    Env M I Γ → (typeCCCModel M I).ctxObj Γ
  | [], .nil => ()
  | _ :: _, .cons v ρ => (packEnv M I ρ, (typeCCCModel_tyObj M I _).symm.mp v)

/-- Unpack a snoc-product tuple in `(typeCCCModel M I).ctxObj Γ` back into `Env M I Γ`. -/
def unpackEnv (M : StrongMonad) (I : Nat → Type) : {Γ : Ctx} →
    (typeCCCModel M I).ctxObj Γ → Env M I Γ
  | [], _ => .nil
  | _ :: _, p => .cons ((typeCCCModel_tyObj M I _).mp p.2) (unpackEnv M I p.1)

/-- Packing then unpacking an environment is the identity. -/
theorem unpackEnv_packEnv (M : StrongMonad) (I : Nat → Type) {Γ : Ctx} (ρ : Env M I Γ) :
    unpackEnv M I (packEnv M I ρ) = ρ := by
  induction ρ with
  | nil => rfl
  | cons v ρ' ih =>
    change Env.cons ((typeCCCModel_tyObj M I _).mp ((typeCCCModel_tyObj M I _).symm.mp v))
      (unpackEnv M I (packEnv M I ρ')) = Env.cons v ρ'
    rw [ih]
    congr 1
    exact cast_cast _ _ v

/-- Exact semantic agreement between `typeCCCModel`'s categorical `CCCModel.denote` and the
direct `Type`-level `denoteType` interpreter. -/
theorem denoteCCC_typeCCCModel (M : StrongMonad) (I : Nat → Type) {Γ : Ctx} {A : Ty}
    (e : Term Γ A) (ρ : Env M I Γ) :
    (typeCCCModel_tyObj M I A).mp ((typeCCCModel M I).denote e (packEnv M I ρ)) =
      denoteType M I ρ e := by
  induction e with
  | var x =>
    induction x with
    | vz =>
      cases ρ with
      | cons v ρ' =>
        change (typeCCCModel_tyObj M I _).mp ((typeCCCModel_tyObj M I _).symm.mp v) = v
        exact cast_cast _ _ v
    | vs y ih =>
      cases ρ with
      | cons _ ρ' =>
        exact ih ρ'
  | unitVal => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ρ
    have h₂ := ih₂ ρ
    have hcast : ∀ {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂) (a : α₁) (b : β₁),
        (congrArg2 Prod hα hβ).mp (a, b) = (hα.mp a, hβ.mp b) := by
      intro α₁ α₂ β₁ β₂ hα hβ a b; cases hα; cases hβ; rfl
    have heq := hcast (typeCCCModel_tyObj M I _) (typeCCCModel_tyObj M I _)
      ((typeCCCModel M I).denote e₁ (packEnv M I ρ))
      ((typeCCCModel M I).denote e₂ (packEnv M I ρ))
    exact heq.trans (Prod.ext h₁ h₂)
  | fst e ih =>
    have h := ih ρ
    have hcast : ∀ {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂) (p : α₁ × β₁),
        hα.mp p.1 = ((congrArg2 Prod hα hβ).mp p).1 := by
      intro α₁ α₂ β₁ β₂ hα hβ p; cases hα; cases hβ; rfl
    exact (hcast (typeCCCModel_tyObj M I _) (typeCCCModel_tyObj M I _) _).trans (congrArg Prod.fst h)
  | snd e ih =>
    have h := ih ρ
    have hcast : ∀ {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂) (p : α₁ × β₁),
        hβ.mp p.2 = ((congrArg2 Prod hα hβ).mp p).2 := by
      intro α₁ α₂ β₁ β₂ hα hβ p; cases hα; cases hβ; rfl
    exact (hcast (typeCCCModel_tyObj M I _) (typeCCCModel_tyObj M I _) _).trans (congrArg Prod.snd h)
  | lam e ih =>
    have hcast : ∀ {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂) (f : α₁ → β₁) (x : α₂),
        (congrArg2 (fun X Y => X → Y) hα hβ).mp f x = hβ.mp (f (hα.symm.mp x)) := by
      intro α₁ α₂ β₁ β₂ hα hβ f x; cases hα; cases hβ; rfl
    funext v
    exact (hcast (typeCCCModel_tyObj M I _) (typeCCCModel_tyObj M I _) _ v).trans (ih (.cons v ρ))
  | app e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ρ
    have h₂ := ih₂ ρ
    have hcast : ∀ {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂) (f : α₁ → β₁) (x : α₁),
        hβ.mp (f x) = (congrArg2 (fun X Y => X → Y) hα hβ).mp f (hα.mp x) := by
      intro α₁ α₂ β₁ β₂ hα hβ f x; cases hα; cases hβ; rfl
    exact (hcast (typeCCCModel_tyObj M I _) (typeCCCModel_tyObj M I _) _ _).trans
      ((congrFun h₁ _).trans (congrArg _ h₂))
  | val e ih =>
    have h := ih ρ
    have hcast : ∀ {α₁ α₂ : Type} (hα : α₁ = α₂) (a : α₁),
        (congrArg M.T hα).mp (M.eta a) = M.eta (hα.mp a) := by
      intro α₁ α₂ hα a; cases hα; rfl
    exact (hcast (typeCCCModel_tyObj M I _) _).trans (congrArg M.eta h)
  | letM e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ρ
    rw [denoteType_letM]
    have hcast : ∀ {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
        {E : Type} (env : E) (m : M.T α₁) (k : E × α₁ → M.T β₁),
        (congrArg M.T hβ).mp (M.mu (M.map k (M.strength (env, m)))) =
          M.bind ((congrArg M.T hα).mp m) (fun a => (congrArg M.T hβ).mp (k (env, hα.symm.mp a))) := by
      intro α₁ α₂ β₁ β₂ hα hβ E env m k
      cases hα; cases hβ
      rw [M.strength_unique, ← M.map_comp]
      rfl
    refine (hcast (typeCCCModel_tyObj M I _) (typeCCCModel_tyObj M I _) (packEnv M I ρ) _ _).trans ?_
    exact congrArg2 M.bind h₁ (funext fun a => ih₂ (.cons a ρ))

/-! ### Syntactic Lindenbaum–Tarski Quotient Term Model (`termCCCModel`) -/

/-- Setoid of `λ_ml` terms in context `Γ` of type `A` modulo Moggi's equational theory `MLCEq`. -/
def mlcSetoid (Γ : Ctx) (A : Ty) : Setoid (Term Γ A) where
  r := MLCEq
  iseqv :=
    { refl := MLCEq.refl
      symm := MLCEq.symm
      trans := MLCEq.trans }

/-- Morphisms `A → B` in the syntactic quotient term model: `MLCEq`-equivalence classes of
single-variable terms `Term [A] B`. -/
abbrev TermHom (A B : Ty) : Type :=
  Quotient (mlcSetoid [A] B)

/-- Quotient projection helper for `TermHom`. -/
def mkTermHom {A B : Ty} (f : Term [A] B) : TermHom A B :=
  Quotient.mk (mlcSetoid [A] B) f

/-- Composition in the quotient term model: `⟦f⟧ ∘ ⟦g⟧ = ⟦subst1 f g⟧`. -/
def termComp {A B C : Ty} (f : TermHom B C) (g : TermHom A B) : TermHom A C :=
  Quotient.lift₂ (fun f' g' => mkTermHom (subst1 f' g'))
    (fun _ _ _ _ hf hg => Quotient.sound (MLCEq.subst1_congr hf hg)) f g

/-- Pairing in the quotient term model: `⟨⟦f⟧, ⟦g⟧⟩ = ⟦.pair f g⟧`. -/
def termPair {X Y Z : Ty} (f : TermHom X Y) (g : TermHom X Z) : TermHom X (.prod Y Z) :=
  Quotient.lift₂ (fun f' g' => mkTermHom (.pair f' g'))
    (fun _ _ _ _ hf hg => Quotient.sound (.pair_congr hf hg)) f g

/-- Currying in the quotient term model. -/
def termCurry {C A B : Ty} (f : TermHom (.prod C A) B) : TermHom C (.arr A B) :=
  Quotient.lift
    (fun f' => mkTermHom (.lam (subst1 f' (.pair (.var (.vs .vz)) (.var .vz)))))
    (fun _ _ hf => Quotient.sound (.lam_congr (MLCEq.subst1_congr hf (.refl _)))) f

/-- Functorial action `T f` in the quotient term model:
`⟦.letM (.var .vz) (.val (subst1 f (.var .vz)))⟧`. -/
def termTmap {A B : Ty} (f : TermHom A B) : TermHom (.comp A) (.comp B) :=
  Quotient.lift
    (fun f' => mkTermHom (.letM (.var .vz) (.val (subst1 f' (.var .vz)))))
    (fun _ _ hf => Quotient.sound (.letM_congr (.refl _) (.val_congr (MLCEq.subst1_congr hf (.refl _)))))
    f

/-- Syntactic term representing tensorial strength `A × T B → T (A × B)`. -/
def strengthTerm (A B : Ty) : Term [.prod A (.comp B)] (.comp (.prod A B)) :=
  .letM (.snd (.var .vz)) (.val (.pair (.fst (.var (.vs .vz))) (.var .vz)))

/-- Helper: `subst1` distributes into `strengthTerm` on a pair term. -/
private theorem subst1_strength_pair {Δ : Ctx} {A B : Ty}
    (a : Term Δ A) (m : Term Δ (.comp B)) :
    MLCEq (subst1 (strengthTerm A B) (.pair a m))
      (.letM m (.val (.pair (wk a) (.var .vz)))) := by
  change MLCEq (.letM (.snd (.pair a m)) (.val (.pair (.fst (wk (.pair a m))) (.var .vz)))) _
  apply MLCEq.letM_congr (.prod_beta2 a m)
  apply MLCEq.val_congr
  apply MLCEq.pair_congr _ (.refl _)
  change MLCEq (.fst (.pair (wk a) (wk m))) (wk a)
  exact .prod_beta1 (wk a) (wk m)

/-- Helper: `subst1` distributes into the `termTmap` body term. -/
private theorem subst1_tmap_body {Δ : Ctx} {A B : Ty} (f : Term [A] B) (m : Term Δ (.comp A)) :
    subst1 (.letM (.var .vz) (.val (subst1 f (.var .vz)))) m =
      .letM m (.val (subst1 f (.var .vz))) := by
  change Term.letM m (.val (subst (substLift (substSingleton m)) (subst1 f (.var .vz)))) = _
  rw [subst_subst1]
  rfl

/-- Helper: `tmap g` applied to `letM m (.val body)` collapses via `let.assoc` + `let.β`. -/
private theorem tmap_let_val {Δ : Ctx} {A B C : Ty}
    (g : Term [B] C) (m : Term Δ (.comp A)) (body : Term (A :: Δ) B) :
    MLCEq (subst1 (.letM (.var .vz) (.val (subst1 g (.var .vz)))) (.letM m (.val body)))
      (.letM m (.val (subst1 g body))) := by
  rw [subst1_tmap_body]
  apply MLCEq.trans (.let_assoc m (.val body) (.val (subst1 g (.var .vz))))
  apply MLCEq.letM_congr (.refl m)
  apply MLCEq.trans (.let_beta body _)
  have hr : rename (renSwapSkip (Γ := Δ) (A := A) (B := B))
      (Term.val (subst1 g (.var .vz))) =
      .val (subst1 g (.var .vz)) := by
    simp only [rename, rename_subst1]
    rfl
  rw [hr]
  have hs : subst0 (Term.val (subst1 g (.var (Γ := B :: A :: Δ) .vz))) body = .val (subst1 g body) := by
    change Term.val (subst0 (subst1 g (.var .vz)) body) = _
    rw [subst0_subst1]
    rfl
  rw [hs]
  exact .refl _

/-- Helper: `mu` (`letM vz vz`) applied to `letM m (.val body)` collapses via `let.assoc` + `let.β`. -/
private theorem mu_let_val {Δ : Ctx} {A B : Ty}
    (m : Term Δ (.comp A)) (body : Term (A :: Δ) (.comp B)) :
    MLCEq (subst1 (.letM (.var .vz) (.var .vz)) (.letM m (.val body)))
      (.letM m body) := by
  change MLCEq (.letM (.letM m (.val body)) (.var .vz)) (.letM m body)
  apply MLCEq.trans (.let_assoc m (.val body) (.var .vz))
  apply MLCEq.letM_congr (.refl m)
  exact .let_beta body (.var .vz)

/-- Helper: `strength` applied to `(a, letM m (.val body))` collapses via `let.assoc` + `let.β`. -/
private theorem strength_pair_let_val {Δ : Ctx} {A B C : Ty}
    (a : Term Δ A) (m : Term Δ (.comp B)) (body : Term (B :: Δ) C) :
    MLCEq (subst1 (strengthTerm A C) (.pair a (.letM m (.val body))))
      (.letM m (.val (.pair (wk a) body))) := by
  apply MLCEq.trans (subst1_strength_pair a (.letM m (.val body)))
  apply MLCEq.trans (.let_assoc m (.val body) (.val (.pair (wk a) (.var .vz))))
  apply MLCEq.letM_congr (.refl m)
  apply MLCEq.trans (.let_beta body _)
  have h1 : rename (renSwapSkip (A := B) (B := C)) (Term.val (Term.pair (wk (B := C) a) (.var .vz))) =
      .val (.pair (wk (B := C) (wk (B := B) a)) (.var .vz)) := by
    simp only [rename, wk, rename_comp]
    rfl
  rw [h1]
  have h2 : subst0 (Term.val (Term.pair (wk (B := C) (wk (B := B) a)) (.var .vz))) body =
      .val (.pair (wk (B := B) a) body) := by
    change Term.val (.pair (subst0 (wk (B := C) (wk (B := B) a)) body) body) = _
    rw [subst0_wk]
  rw [h2]
  exact .refl _

/-- The syntactic **Lindenbaum–Tarski / Quotient Term Model (`termCCCModel : CCCModel.{0, 0}`)**:
a small Cartesian closed category whose objects are `λ_ml` types, whose morphisms are
`MLCEq`-equivalence classes of terms `Term [A] B`, and whose strong monad is `Ty.comp` with
`val`, `letM`, and `strengthTerm`. -/
def termCCCModel : CCCModel.{0, 0} where
  Obj := Ty
  Hom := TermHom
  id := mkTermHom (.var .vz)
  comp := termComp
  id_comp f := Quotient.inductionOn f fun _ => rfl
  comp_id f := Quotient.inductionOn f fun f' => congrArg mkTermHom (subst1_var_vz f')
  comp_assoc h g f := Quotient.inductionOn₃ h g f fun h' g' f' =>
    congrArg mkTermHom (subst1_comp h' g' f')
  unitObj := .unit
  toUnit := mkTermHom .unitVal
  toUnit_unique f := Quotient.inductionOn f fun f' => Quotient.sound (.unit_eta f')
  prodObj := .prod
  fst := mkTermHom (.fst (.var .vz))
  snd := mkTermHom (.snd (.var .vz))
  pair := termPair
  fst_pair f g := Quotient.inductionOn₂ f g fun f' g' => Quotient.sound (.prod_beta1 f' g')
  snd_pair f g := Quotient.inductionOn₂ f g fun f' g' => Quotient.sound (.prod_beta2 f' g')
  pair_eta h := Quotient.inductionOn h fun h' => Quotient.sound (.prod_eta h')
  arrObj := .arr
  eval := mkTermHom (.app (.fst (.var .vz)) (.snd (.var .vz)))
  curry := termCurry
  arr_beta {C A B} f := Quotient.inductionOn f fun f' => by
    apply Quotient.sound
    change MLCEq
      (.app (.fst (.pair (subst1 (.lam (subst1 f' (.pair (.var (.vs .vz)) (.var .vz)))) (.fst (.var .vz)))
        (.snd (.var .vz))))
        (.snd (.pair (subst1 (.lam (subst1 f' (.pair (.var (.vs .vz)) (.var .vz)))) (.fst (.var .vz)))
          (.snd (.var .vz))))) f'
    apply MLCEq.trans (MLCEq.app_congr
      (.prod_beta1 (subst1 (.lam (subst1 f' (.pair (.var (.vs .vz)) (.var .vz)))) (.fst (.var .vz)))
        (.snd (.var .vz)))
      (.prod_beta2 (subst1 (.lam (subst1 f' (.pair (.var (.vs .vz)) (.var .vz)))) (.fst (.var .vz)))
        (.snd (.var .vz))))
    change MLCEq (.app (.lam (subst (substLift (substSingleton (.fst (.var .vz))))
      (subst1 f' (.pair (.var (.vs .vz)) (.var .vz))))) (.snd (.var .vz))) f'
    rw [subst_subst1]
    apply MLCEq.trans (.arr_beta _ (.snd (.var .vz)))
    rw [subst0_subst1]
    have hpair : subst0 (subst (substLift (substSingleton (.fst (.var (Γ := [.prod C A]) .vz))))
        (.pair (.var (Γ := [A, C]) (.vs .vz)) (.var .vz))) (.snd (.var (Γ := [.prod C A]) .vz)) =
        .pair (.fst (.var (Γ := [.prod C A]) .vz)) (.snd (.var (Γ := [.prod C A]) .vz)) := by
      change Term.pair (subst0 (wk (.fst (.var .vz))) (.snd (.var .vz))) (.snd (.var .vz)) = _
      rw [subst0_wk]
    rw [hpair]
    apply MLCEq.trans (MLCEq.subst1_congr (.refl f') (.prod_eta (.var .vz)))
    rw [subst1_var_vz]
    exact .refl f'
  arr_eta {C A B} g := Quotient.inductionOn g fun g' => by
    apply Quotient.sound
    change MLCEq (.lam (subst1 (.app (.fst (.var .vz)) (.snd (.var .vz)))
      (subst1 (.pair (subst1 g' (.fst (.var .vz))) (.snd (.var .vz)))
        (.pair (.var (.vs .vz)) (.var .vz))))) g'
    apply MLCEq.trans _ (.arr_eta g')
    apply MLCEq.lam_congr
    change MLCEq
      (.app (.fst (.pair (subst1 (subst1 g' (.fst (.var .vz))) (.pair (.var (.vs .vz)) (.var .vz)))
          (.snd (.pair (.var (.vs .vz)) (.var .vz)))))
        (.snd (.pair (subst1 (subst1 g' (.fst (.var .vz))) (.pair (.var (.vs .vz)) (.var .vz)))
          (.snd (.pair (.var (.vs .vz)) (.var .vz))))))
      (.app (wk g') (.var .vz))
    have hsc : subst1 (subst1 g' (.fst (.var (Γ := [.prod C A]) .vz)))
        (.pair (.var (Γ := [A, C]) (.vs .vz)) (.var .vz)) =
        subst1 g' (.fst (.pair (.var (Γ := [A, C]) (.vs .vz)) (.var .vz))) := by
      rw [subst1_comp]
      rfl
    rw [hsc]
    apply MLCEq.app_congr
    · apply MLCEq.trans (.prod_beta1 _ _)
      have hwk : wk (B := A) g' = subst1 g' (.var (Γ := [A, C]) (.vs .vz)) := by
        unfold wk subst1
        have h : rename (renWk (A := A)) g' = subst (fun x => .var (renWk (A := A) x)) g' := by
          rw [← subst_rename]
          exact (subst_id (rename (renWk (A := A)) g')).symm
        rw [h]
        apply subst_ext
        intro D x
        cases x with
        | vz => rfl
        | vs y => cases y
      rw [hwk]
      exact MLCEq.subst1_congr (.refl g') (.prod_beta1 (.var (.vs .vz)) (.var .vz))
    · apply MLCEq.trans (.prod_beta2 _ _)
      exact .prod_beta2 (.var (.vs .vz)) (.var .vz)
  T := .comp
  tmap := termTmap
  eta := mkTermHom (.val (.var .vz))
  mu := mkTermHom (.letM (.var .vz) (.var .vz))
  strength := mkTermHom (strengthTerm _ _)
  tmap_id := by
    intro A
    apply Quotient.sound
    change MLCEq (.letM (.var .vz) (.val (.var .vz))) (.var .vz)
    exact .let_eta (.var .vz)
  tmap_comp g f := Quotient.inductionOn₂ g f fun g' f' => by
    apply Quotient.sound
    change MLCEq (.letM (.var .vz) (.val (subst1 (subst1 g' f') (.var .vz))))
      (subst1 (.letM (.var .vz) (.val (subst1 g' (.var .vz))))
        (.letM (.var .vz) (.val (subst1 f' (.var .vz)))))
    rw [subst1_comp]
    exact .symm (tmap_let_val g' (.var .vz) (subst1 f' (.var .vz)))
  eta_nat f := Quotient.inductionOn f fun f' => by
    apply Quotient.sound
    change MLCEq (subst1 (.letM (.var .vz) (.val (subst1 f' (.var .vz)))) (.val (.var .vz)))
      (.val f')
    rw [subst1_tmap_body]
    apply MLCEq.trans (.let_beta (.var .vz) (.val (subst1 f' (.var .vz))))
    change MLCEq (.val (subst0 (subst1 f' (.var .vz)) (.var .vz))) (.val f')
    rw [subst0_subst1]
    change MLCEq (.val (subst1 f' (.var .vz))) (.val f')
    rw [subst1_var_vz]
    exact .refl _
  mu_nat {A B} f := Quotient.inductionOn f fun f' => by
    apply Quotient.sound
    change MLCEq (subst1 (.letM (.var .vz) (.val (subst1 f' (.var .vz)))) (.letM (.var .vz) (.var .vz)))
      (subst1 (.letM (.var .vz) (.var .vz))
        (.letM (.var .vz) (.val (subst1 (.letM (.var .vz) (.val (subst1 f' (.var .vz)))) (.var .vz)))))
    rw [subst1_tmap_body, subst1_tmap_body]
    apply MLCEq.trans (.let_assoc (.var .vz) (.var .vz) (.val (subst1 f' (.var .vz))))
    have hr : rename (renSwapSkip (Γ := [.comp (.comp A)]) (A := .comp A) (B := A))
        (Term.val (subst1 f' (.var (Γ := [A, .comp (.comp A)]) .vz))) =
        .val (subst1 f' (.var (Γ := [A, .comp A, .comp (.comp A)]) .vz)) := by
      simp only [rename, rename_subst1]
      rfl
    rw [hr]
    apply MLCEq.symm
    exact mu_let_val (.var .vz) (.letM (.var .vz) (.val (subst1 f' (.var .vz))))
  mu_eta := by
    intro A
    apply Quotient.sound
    change MLCEq (.letM (.val (.var .vz)) (.var .vz)) (.var .vz)
    exact .let_beta (.var .vz) (.var .vz)
  mu_tmap_eta := by
    intro A
    apply Quotient.sound
    change MLCEq (subst1 (.letM (.var .vz) (.var .vz))
      (.letM (.var .vz) (.val (.val (.var .vz))))) (.var .vz)
    apply MLCEq.trans (mu_let_val (.var .vz) (.val (.var .vz)))
    exact .let_eta (.var .vz)
  mu_assoc := by
    intro A
    apply Quotient.sound
    change MLCEq (subst1 (.letM (.var .vz) (.var .vz)) (.letM (.var .vz) (.var .vz)))
      (subst1 (.letM (.var .vz) (.var .vz))
        (.letM (.var .vz) (.val (subst1 (.letM (.var .vz) (.var .vz)) (.var .vz)))))
    have h1 : subst1 (.letM (.var .vz) (.var .vz)) (.var (Γ := [.comp (.comp A), .comp (.comp (.comp A))]) .vz) =
        .letM (.var .vz) (.var .vz) := rfl
    rw [h1]
    change MLCEq (.letM (.letM (.var .vz) (.var .vz)) (.var .vz)) _
    apply MLCEq.trans (.let_assoc (.var .vz) (.var .vz) (.var .vz))
    exact .symm (mu_let_val (.var .vz) (.letM (.var .vz) (.var .vz)))
  strength_nat {A A' B B'} f g := Quotient.inductionOn₂ f g fun f' g' => by
    apply Quotient.sound
    let pairFG : Term [.prod A B] (.prod A' B') :=
      .pair (subst1 f' (.fst (.var .vz))) (subst1 g' (.snd (.var .vz)))
    change MLCEq
      (subst1 (.letM (.var .vz) (.val (subst1 pairFG (.var .vz)))) (strengthTerm A B))
      (subst1 (strengthTerm A' B')
        (.pair (subst1 f' (.fst (.var .vz)))
          (subst1 (.letM (.var .vz) (.val (subst1 g' (.var .vz)))) (.snd (.var .vz)))))
    rw [subst1_tmap_body, subst1_tmap_body]
    have hlhs : MLCEq
        (.letM (strengthTerm A B) (.val (subst1 pairFG (.var .vz))))
        (.letM (.snd (.var .vz)) (.val (.pair (subst1 f' (.fst (.var (.vs .vz)))) (subst1 g' (.var .vz))))) := by
      have h1 := tmap_let_val (Δ := [.prod A (.comp B)]) pairFG
        (.snd (.var .vz)) (.pair (.fst (.var (.vs .vz))) (.var .vz))
      rw [subst1_tmap_body] at h1
      apply MLCEq.trans h1
      apply MLCEq.letM_congr (.refl _)
      apply MLCEq.val_congr
      dsimp only [pairFG]
      change MLCEq (.pair (subst1 (subst1 f' (.fst (.var .vz))) (.pair (.fst (.var (.vs .vz))) (.var .vz)))
          (subst1 (subst1 g' (.snd (.var .vz))) (.pair (.fst (.var (.vs .vz))) (.var .vz)))) _
      rw [subst1_comp, subst1_comp]
      exact .pair_congr
        (MLCEq.subst1_congr (.refl f') (.prod_beta1 _ _))
        (MLCEq.subst1_congr (.refl g') (.prod_beta2 _ _))
    apply MLCEq.trans hlhs
    apply MLCEq.symm
    apply MLCEq.trans (strength_pair_let_val (subst1 f' (.fst (.var .vz))) (.snd (.var .vz)) (subst1 g' (.var .vz)))
    apply MLCEq.letM_congr (.refl _)
    apply MLCEq.val_congr
    apply MLCEq.pair_congr _ (.refl _)
    change MLCEq (rename renWk (subst1 f' (.fst (.var .vz)))) _
    rw [rename_subst1]
    exact .refl _
  strength_unit := by
    intro B
    apply Quotient.sound
    change MLCEq (subst1 (.letM (.var .vz) (.val (.snd (.var .vz)))) (strengthTerm .unit B))
      (.snd (.var .vz))
    apply MLCEq.trans (tmap_let_val (.snd (.var .vz)) (.snd (.var .vz)) (.pair (.fst (.var (.vs .vz))) (.var .vz)))
    apply MLCEq.trans
      (.letM_congr (.refl _) (.val_congr (.prod_beta2 (.fst (.var (.vs .vz))) (.var .vz))))
    exact .let_eta (.snd (.var .vz))
  strength_assoc := by
    intro A B C
    apply Quotient.sound
    let assocTerm : Term [.prod A (.prod B C)] (.prod (.prod A B) C) :=
      .pair (.pair (.fst (.var .vz)) (.fst (.snd (.var .vz)))) (.snd (.snd (.var .vz)))
    let target : Term [.prod A (.prod B (.comp C))] (.comp (.prod (.prod A B) C)) :=
      .letM (.snd (.snd (.var .vz)))
        (.val (.pair (.pair (.fst (.var (.vs .vz))) (.fst (.snd (.var (.vs .vz))))) (.var .vz)))
    have hlhs : MLCEq
        (subst1 (.letM (.var .vz) (.val (subst1 assocTerm (.var .vz))))
          (subst1 (strengthTerm A (.prod B C)) (.pair (.fst (.var .vz)) (subst1 (strengthTerm B C) (.snd (.var .vz))))))
        target := by
      have hmid : MLCEq (Γ := [.prod A (.prod B (.comp C))])
          (subst1 (strengthTerm A (.prod B C)) (.pair (.fst (.var .vz)) (subst1 (strengthTerm B C) (.snd (.var .vz)))))
          (.letM (.snd (.snd (.var .vz)))
            (.val (.pair (.fst (.var (.vs .vz))) (.pair (.fst (.snd (.var (.vs .vz)))) (.var .vz))))) := by
        change MLCEq (subst1 (strengthTerm A (.prod B C)) (.pair (.fst (.var .vz))
          (.letM (.snd (.snd (.var .vz))) (.val (.pair (.fst (wk (.snd (.var .vz)))) (.var .vz)))))) _
        exact strength_pair_let_val (.fst (.var .vz)) (.snd (.snd (.var .vz)))
          (.pair (.fst (.snd (.var (.vs .vz)))) (.var .vz))
      apply MLCEq.trans (MLCEq.subst1_congr (.refl _) hmid)
      apply MLCEq.trans (tmap_let_val assocTerm
        (.snd (.snd (.var .vz)))
        (.pair (.fst (.var (.vs .vz))) (.pair (.fst (.snd (.var (.vs .vz)))) (.var .vz))))
      apply MLCEq.letM_congr (.refl _)
      apply MLCEq.val_congr
      change MLCEq
        (.pair
          (.pair
            (.fst (.pair (.fst (.var (.vs .vz))) (.pair (.fst (.snd (.var (.vs .vz)))) (.var .vz))))
            (.fst (.snd (.pair (.fst (.var (.vs .vz))) (.pair (.fst (.snd (.var (.vs .vz)))) (.var .vz))))))
          (.snd (.snd (.pair (.fst (.var (.vs .vz))) (.pair (.fst (.snd (.var (.vs .vz)))) (.var .vz))))))
        (.pair (.pair (.fst (.var (.vs .vz))) (.fst (.snd (.var (.vs .vz))))) (.var .vz))
      refine .pair_congr (.pair_congr (.prod_beta1 _ _) ?_) ?_
      · exact .trans (.fst_congr (.prod_beta2 _ _)) (.prod_beta1 _ _)
      · exact .trans (.snd_congr (.prod_beta2 _ _)) (.prod_beta2 _ _)
    have hrhs : MLCEq
        (subst1 (strengthTerm (.prod A B) C)
          (.pair (.pair (.fst (.var .vz)) (.fst (.snd (.var .vz)))) (.snd (.snd (.var .vz)))))
        target := by
      exact subst1_strength_pair (.pair (.fst (.var .vz)) (.fst (.snd (.var .vz)))) (.snd (.snd (.var .vz)))
    exact .trans hlhs (.symm hrhs)
  strength_eta := by
    intro A B
    apply Quotient.sound
    change MLCEq (subst1 (strengthTerm A B) (.pair (.fst (.var .vz)) (.val (.snd (.var .vz)))))
      (.val (.var .vz))
    apply MLCEq.trans (subst1_strength_pair (.fst (.var .vz)) (.val (.snd (.var .vz))))
    apply MLCEq.trans (.let_beta (.snd (.var .vz)) (.val (.pair (.fst (.var (.vs .vz))) (.var .vz))))
    apply MLCEq.val_congr
    exact .prod_eta (.var .vz)
  strength_mu := by
    intro A B
    apply Quotient.sound
    change MLCEq (subst1 (strengthTerm A B) (.pair (.fst (.var .vz)) (.letM (.snd (.var .vz)) (.var .vz))))
      (subst1 (.letM (.var .vz) (.var .vz))
        (subst1 (.letM (.var .vz) (.val (subst1 (strengthTerm A B) (.var .vz)))) (strengthTerm A (.comp B))))
    let target : Term [.prod A (.comp (.comp B))] (.comp (.prod A B)) :=
      .letM (.snd (.var .vz)) (.letM (.var .vz) (.val (.pair (.fst (.var (.vs (.vs .vz)))) (.var .vz))))
    have hlhs : MLCEq
        (subst1 (strengthTerm A B) (.pair (.fst (.var .vz)) (.letM (.snd (.var .vz)) (.var .vz))))
        target := by
      apply MLCEq.trans (subst1_strength_pair (.fst (.var .vz)) (.letM (.snd (.var .vz)) (.var .vz)))
      apply MLCEq.trans (.let_assoc (.snd (.var .vz)) (.var .vz) (.val (.pair (.fst (.var (.vs .vz))) (.var .vz))))
      exact .refl _
    have hrhs : MLCEq
        (subst1 (.letM (.var .vz) (.var .vz))
          (subst1 (.letM (.var .vz) (.val (subst1 (strengthTerm A B) (.var .vz)))) (strengthTerm A (.comp B))))
        target := by
      apply MLCEq.trans
        (MLCEq.subst1_congr (.refl _)
          (tmap_let_val (strengthTerm A B) (.snd (.var .vz)) (.pair (.fst (.var (.vs .vz))) (.var .vz))))
      apply MLCEq.trans (mu_let_val (.snd (.var .vz))
        (subst1 (strengthTerm A B) (.pair (.fst (.var (.vs .vz))) (.var .vz))))
      apply MLCEq.letM_congr (.refl _)
      exact subst1_strength_pair (.fst (.var (.vs .vz))) (.var .vz)
    exact .trans hlhs (.symm hrhs)
  baseObj := Ty.base

/-- `termCCCModel` interprets every `λ_ml` type identically as itself. -/
theorem termCCCModel_tyObj (A : Ty) : termCCCModel.tyObj A = A := by
  induction A with
  | base _ => rfl
  | unit => rfl
  | prod _ _ ih₁ ih₂ => change Ty.prod _ _ = _; rw [ih₁, ih₂]
  | arr _ _ ih₁ ih₂ => change Ty.arr _ _ = _; rw [ih₁, ih₂]
  | comp _ ih => change Ty.comp _ = _; rw [ih]

/-- Context product type `ctxTy Γ` in snoc order (`[] ↦ unit`, `A :: Γ ↦ prod (ctxTy Γ) A`). -/
@[reducible]
def ctxTy : Ctx → Ty
  | [] => .unit
  | A :: Γ => .prod (ctxTy Γ) A

/-- `termCCCModel.ctxObj Γ` equals `ctxTy Γ`. -/
theorem termCCCModel_ctxObj (Γ : Ctx) : termCCCModel.ctxObj Γ = ctxTy Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ' ih =>
    change Ty.prod (termCCCModel.ctxObj Γ') (termCCCModel.tyObj A) = Ty.prod (ctxTy Γ') A
    rw [ih, termCCCModel_tyObj]

/-- Projection term `projVar x : Term [ctxTy Γ] A` extracting variable `x` from a packed context. -/
def projVar : {Γ : Ctx} → {A : Ty} → Var Γ A → Term [ctxTy Γ] A
  | _, _, .vz => .snd (.var .vz)
  | _, _, .vs x => subst1 (projVar x) (.fst (.var .vz))

/-- Pack a multi-variable term `Term Γ A` into a singleton-context term `Term [ctxTy Γ] A`. -/
def packTerm {Γ : Ctx} {A : Ty} (e : Term Γ A) : Term [ctxTy Γ] A :=
  subst projVar e

/-- Build the canonical tuple of all variables in context `Γ` as a term of type `ctxTy Γ`. -/
def envTuple : (Γ : Ctx) → Term Γ (ctxTy Γ)
  | [] => .unitVal
  | _ :: Γ => .pair (wk (envTuple Γ)) (.var .vz)

/-- Unpack a singleton-context term `Term [ctxTy Γ] A` back into `Term Γ A`. -/
def unpackTerm {Γ : Ctx} {A : Ty} (t : Term [ctxTy Γ] A) : Term Γ A :=
  subst1 t (envTuple Γ)

/-- Unpacking `projVar x` recovers `.var x` up to `MLCEq`. -/
theorem unpack_projVar {Γ : Ctx} {A : Ty} (x : Var Γ A) :
    MLCEq (subst1 (projVar x) (envTuple Γ)) (.var x) := by
  induction x with
  | vz =>
    dsimp [projVar, envTuple]
    exact .prod_beta2 (wk (envTuple _)) (.var .vz)
  | @vs Γ' A' B' y ih =>
    change MLCEq (subst1 (subst1 (projVar y) (.fst (.var .vz))) (.pair (wk (envTuple Γ')) (.var .vz)))
      (.var (.vs y))
    rw [subst1_comp (projVar y) (.fst (.var .vz)) (.pair (wk (envTuple Γ')) (.var .vz))]
    apply MLCEq.trans
      (MLCEq.subst1_congr (.refl (projVar y)) (.prod_beta1 (wk (envTuple Γ')) (.var .vz)))
    have hwk : subst1 (projVar y) (wk (B := B') (envTuple Γ')) =
        wk (B := B') (subst1 (projVar y) (envTuple Γ')) := by
      unfold wk
      exact (rename_subst1 (renWk (A := B')) (projVar y) (envTuple Γ')).symm
    rw [hwk]
    exact ih.rename_closed renWk

/-- Packing then unpacking any term `e : Term Γ A` yields an `MLCEq`-equivalent term. -/
theorem unpack_packTerm {Γ : Ctx} {A : Ty} (e : Term Γ A) :
    MLCEq (unpackTerm (packTerm e)) e := by
  unfold unpackTerm packTerm subst1
  rw [subst_comp]
  apply MLCEq.trans (MLCEq.subst_right (fun x => unpack_projVar x) e)
  change MLCEq (subst substId e) e
  rw [subst_id]
  exact .refl e

/-- `MLCEq` version of `packTerm` under a binder: `subst (substLift projVar) e ≡ subst1 (packTerm e) (v1, v0)`. -/
private theorem packTerm_binder_eq {Γ : Ctx} {A B : Ty} (e : Term (A :: Γ) B) :
    MLCEq (subst (substLift (projVar (Γ := Γ))) e)
      (subst1 (packTerm e) (.pair (.var (.vs .vz)) (.var .vz))) := by
  unfold packTerm subst1
  rw [subst_comp]
  apply MLCEq.subst_right
  intro C x
  cases x with
  | vz =>
    dsimp [substComp, projVar, substLift]
    exact .symm (.prod_beta2 (.var (.vs .vz)) (.var .vz))
  | vs y =>
    change MLCEq (wk (B := A) (projVar y))
      (subst (substSingleton (.pair (.var (.vs .vz)) (.var .vz))) (subst1 (projVar y) (.fst (.var .vz))))
    rw [subst_subst1]
    have hwk : wk (B := A) (projVar y) = subst1 (projVar y) (.var (Γ := [A, ctxTy Γ]) (.vs .vz)) := by
      unfold wk subst1
      have h : rename (renWk (A := A)) (projVar y) =
          subst (fun z => .var (renWk (A := A) z)) (projVar y) := by
        rw [← subst_rename]
        exact (subst_id (rename (renWk (A := A)) (projVar y))).symm
      rw [h]
      apply subst_ext
      intro D z
      cases z with
      | vz => rfl
      | vs w => cases w
    rw [hwk]
    exact MLCEq.subst1_congr (.refl _) (.symm (.prod_beta1 (.var (.vs .vz)) (.var .vz)))

/-- Transport helper for `TermHom`: `termComp` commutes with `congrArg2 TermHom` casts. -/
private theorem termComp_cast {A₁ A₂ B₁ B₂ C₁ C₂ : Ty}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
    (f : TermHom B₁ C₁) (g : TermHom A₁ B₁) :
    (congrArg2 TermHom hA hC).mp (termComp f g) =
      termComp ((congrArg2 TermHom hB hC).mp f) ((congrArg2 TermHom hA hB).mp g) := by
  cases hA; cases hB; cases hC; rfl

/-- Transport helper for `TermHom`: `termPair` commutes with `congrArg2 TermHom` casts. -/
private theorem termPair_cast {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Ty}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (f : TermHom X₁ Y₁) (g : TermHom X₁ Z₁) :
    (congrArg2 TermHom hX (congrArg2 Ty.prod hY hZ)).mp (termPair f g) =
      termPair ((congrArg2 TermHom hX hY).mp f) ((congrArg2 TermHom hX hZ).mp g) := by
  cases hX; cases hY; cases hZ; rfl

/-- Transport helper for `TermHom`: `termCurry` commutes with `congrArg2 TermHom` casts. -/
private theorem termCurry_cast {C₁ C₂ A₁ A₂ B₁ B₂ : Ty}
    (hC : C₁ = C₂) (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f : TermHom (.prod C₁ A₁) B₁) :
    (congrArg2 TermHom hC (congrArg2 Ty.arr hA hB)).mp (termCurry f) =
      termCurry ((congrArg2 TermHom (congrArg2 Ty.prod hC hA) hB).mp f) := by
  cases hC; cases hA; cases hB; rfl

/-- Transport helper for `TermHom`: `termTmap` commutes with `congrArg2 TermHom` casts. -/
private theorem termTmap_cast {A₁ A₂ B₁ B₂ : Ty}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (f : TermHom A₁ B₁) :
    (congrArg2 TermHom (congrArg Ty.comp hA) (congrArg Ty.comp hB)).mp (termTmap f) =
      termTmap ((congrArg2 TermHom hA hB).mp f) := by
  cases hA; cases hB; rfl

/-- Fundamental Evaluation Theorem for `termCCCModel`: the categorical denotation of `e : Term Γ A`
in `termCCCModel` equals the `MLCEq`-equivalence class of `packTerm e` (transported along
`termCCCModel_ctxObj` and `termCCCModel_tyObj`). -/
theorem denoteCCC_termCCCModel {Γ : Ctx} {A : Ty} (e : Term Γ A) :
    (congrArg2 TermHom (termCCCModel_ctxObj Γ) (termCCCModel_tyObj A)).mp (termCCCModel.denote e) =
      mkTermHom (packTerm e) := by
  induction e with
  | var x =>
    induction x with
    | vz =>
      have hc : ∀ {G₁ G₂ A₁ A₂ : Ty} (hG : G₁ = G₂) (hA : A₁ = A₂),
          (congrArg2 TermHom (congrArg2 Ty.prod hG hA) hA).mp (mkTermHom (.snd (.var .vz))) =
            mkTermHom (.snd (.var .vz)) := by
        intro G₁ G₂ A₁ A₂ hG hA; cases hG; cases hA; rfl
      exact hc (termCCCModel_ctxObj _) (termCCCModel_tyObj _)
    | vs y ih =>
      have hfst : ∀ {G₁ G₂ B₁ B₂ : Ty} (hG : G₁ = G₂) (hB : B₁ = B₂),
          (congrArg2 TermHom (congrArg2 Ty.prod hG hB) hG).mp (mkTermHom (.fst (.var .vz))) =
            mkTermHom (.fst (.var .vz)) := by
        intro G₁ G₂ B₁ B₂ hG hB; cases hG; cases hB; rfl
      refine (termComp_cast (congrArg2 Ty.prod (termCCCModel_ctxObj _) (termCCCModel_tyObj _))
        (termCCCModel_ctxObj _) (termCCCModel_tyObj _) (termCCCModel.denote (.var y))
        (mkTermHom (.fst (.var .vz)))).trans ?_
      rw [ih, hfst (termCCCModel_ctxObj _) (termCCCModel_tyObj _)]
      rfl
  | unitVal =>
    have hc : ∀ {G₁ G₂ : Ty} (hG : G₁ = G₂),
        (congrArg2 TermHom hG rfl).mp (mkTermHom (.unitVal (Γ := [G₁]))) =
          mkTermHom (.unitVal (Γ := [G₂])) := by
      intro G₁ G₂ hG; cases hG; rfl
    exact hc (termCCCModel_ctxObj _)
  | pair e₁ e₂ ih₁ ih₂ =>
    refine (termPair_cast (termCCCModel_ctxObj _) (termCCCModel_tyObj _) (termCCCModel_tyObj _) _ _).trans ?_
    rw [ih₁, ih₂]
    rfl
  | fst e ih =>
    have hfst : ∀ {A₁ A₂ B₁ B₂ : Ty} (hA : A₁ = A₂) (hB : B₁ = B₂),
        (congrArg2 TermHom (congrArg2 Ty.prod hA hB) hA).mp (mkTermHom (.fst (.var .vz))) =
          mkTermHom (.fst (.var .vz)) := by
      intro A₁ A₂ B₁ B₂ hA hB; cases hA; cases hB; rfl
    refine (termComp_cast (termCCCModel_ctxObj _)
      (congrArg2 Ty.prod (termCCCModel_tyObj _) (termCCCModel_tyObj _)) (termCCCModel_tyObj _)
      (mkTermHom (.fst (.var .vz))) (termCCCModel.denote e)).trans ?_
    rw [hfst (termCCCModel_tyObj _) (termCCCModel_tyObj _)]
    exact congrArg (termComp (mkTermHom (.fst (.var .vz)))) ih
  | snd e ih =>
    have hsnd : ∀ {A₁ A₂ B₁ B₂ : Ty} (hA : A₁ = A₂) (hB : B₁ = B₂),
        (congrArg2 TermHom (congrArg2 Ty.prod hA hB) hB).mp (mkTermHom (.snd (.var .vz))) =
          mkTermHom (.snd (.var .vz)) := by
      intro A₁ A₂ B₁ B₂ hA hB; cases hA; cases hB; rfl
    refine (termComp_cast (termCCCModel_ctxObj _)
      (congrArg2 Ty.prod (termCCCModel_tyObj _) (termCCCModel_tyObj _)) (termCCCModel_tyObj _)
      (mkTermHom (.snd (.var .vz))) (termCCCModel.denote e)).trans ?_
    rw [hsnd (termCCCModel_tyObj _) (termCCCModel_tyObj _)]
    exact congrArg (termComp (mkTermHom (.snd (.var .vz)))) ih
  | lam e ih =>
    refine (termCurry_cast (termCCCModel_ctxObj _) (termCCCModel_tyObj _) (termCCCModel_tyObj _)
      (termCCCModel.denote e)).trans ?_
    change termCurry ((congrArg2 TermHom (termCCCModel_ctxObj _) (termCCCModel_tyObj _)).mp
      (termCCCModel.denote e)) = _
    rw [ih]
    exact Quotient.sound (.lam_congr (.symm (packTerm_binder_eq e)))
  | app e₁ e₂ ih₁ ih₂ =>
    have heval : ∀ {A₁ A₂ B₁ B₂ : Ty} (hA : A₁ = A₂) (hB : B₁ = B₂),
        (congrArg2 TermHom (congrArg2 Ty.prod (congrArg2 Ty.arr hA hB) hA) hB).mp
          (mkTermHom (.app (.fst (.var .vz)) (.snd (.var .vz)))) =
          mkTermHom (.app (.fst (.var .vz)) (.snd (.var .vz))) := by
      intro A₁ A₂ B₁ B₂ hA hB; cases hA; cases hB; rfl
    refine (termComp_cast (termCCCModel_ctxObj _)
      (congrArg2 Ty.prod (congrArg2 Ty.arr (termCCCModel_tyObj _) (termCCCModel_tyObj _))
        (termCCCModel_tyObj _)) (termCCCModel_tyObj _)
      (mkTermHom (.app (.fst (.var .vz)) (.snd (.var .vz))))
      (termPair (termCCCModel.denote e₁) (termCCCModel.denote e₂))).trans ?_
    rw [heval (termCCCModel_tyObj _) (termCCCModel_tyObj _),
      termPair_cast (termCCCModel_ctxObj _)
        (congrArg2 Ty.arr (termCCCModel_tyObj _) (termCCCModel_tyObj _)) (termCCCModel_tyObj _)
        (termCCCModel.denote e₁) (termCCCModel.denote e₂),
      show (congrArg2 TermHom (termCCCModel_ctxObj _)
        (congrArg2 Ty.arr (termCCCModel_tyObj _) (termCCCModel_tyObj _))).mp (termCCCModel.denote e₁) =
        mkTermHom (packTerm e₁) from ih₁, ih₂]
    apply Quotient.sound
    exact .app_congr (.prod_beta1 _ _) (.prod_beta2 _ _)
  | val e ih =>
    have heta : ∀ {A₁ A₂ : Ty} (hA : A₁ = A₂),
        (congrArg2 TermHom hA (congrArg Ty.comp hA)).mp (mkTermHom (.val (.var .vz))) =
          mkTermHom (.val (.var .vz)) := by
      intro A₁ A₂ hA; cases hA; rfl
    refine (termComp_cast (termCCCModel_ctxObj _) (termCCCModel_tyObj _)
      (congrArg Ty.comp (termCCCModel_tyObj _))
      (mkTermHom (.val (.var .vz))) (termCCCModel.denote e)).trans ?_
    rw [ih, heta (termCCCModel_tyObj _)]
    rfl
  | letM e₁ e₂ ih₁ ih₂ =>
    have hletM : ∀ {G₁ G₂ A₁ A₂ B₁ B₂ : Ty} (hG : G₁ = G₂) (hA : A₁ = A₂) (hB : B₁ = B₂)
        (d₁ : TermHom G₁ (.comp A₁)) (d₂ : TermHom (.prod G₁ A₁) (.comp B₁)),
        (congrArg2 TermHom hG (congrArg Ty.comp hB)).mp
          (termComp (mkTermHom (.letM (.var .vz) (.var .vz)))
            (termComp (termTmap d₂)
              (termComp (mkTermHom (strengthTerm G₁ A₁))
                (termPair (mkTermHom (.var .vz)) d₁)))) =
        termComp (mkTermHom (.letM (.var .vz) (.var .vz)))
          (termComp (termTmap ((congrArg2 TermHom (congrArg2 Ty.prod hG hA) (congrArg Ty.comp hB)).mp d₂))
            (termComp (mkTermHom (strengthTerm G₂ A₂))
              (termPair (mkTermHom (.var .vz))
                ((congrArg2 TermHom hG (congrArg Ty.comp hA)).mp d₁)))) := by
      intro G₁ G₂ A₁ A₂ B₁ B₂ hG hA hB d₁ d₂
      cases hG; cases hA; cases hB; rfl
    refine (hletM (termCCCModel_ctxObj _) (termCCCModel_tyObj _) (termCCCModel_tyObj _)
      (termCCCModel.denote e₁) (termCCCModel.denote e₂)).trans ?_
    have hd₁ : (congrArg2 TermHom (termCCCModel_ctxObj _) (congrArg Ty.comp (termCCCModel_tyObj _))).mp
        (termCCCModel.denote e₁) = mkTermHom (packTerm e₁) := ih₁
    have hd₂ : (congrArg2 TermHom (congrArg2 Ty.prod (termCCCModel_ctxObj _) (termCCCModel_tyObj _))
        (congrArg Ty.comp (termCCCModel_tyObj _))).mp
        (termCCCModel.denote e₂) = mkTermHom (packTerm e₂) := ih₂
    rw [hd₁, hd₂]
    apply Quotient.sound
    apply MLCEq.trans
      (MLCEq.subst1_congr (.refl _)
        (MLCEq.subst1_congr (.refl _) (subst1_strength_pair (.var .vz) (packTerm e₁))))
    apply MLCEq.trans
      (MLCEq.subst1_congr (.refl _)
        (tmap_let_val (packTerm e₂) (packTerm e₁) (.pair (.var (.vs .vz)) (.var .vz))))
    apply MLCEq.trans
      (mu_let_val (packTerm e₁) (subst1 (packTerm e₂) (.pair (.var (.vs .vz)) (.var .vz))))
    exact .letM_congr (.refl _) (.symm (packTerm_binder_eq e₂))

/-- **Completeness Theorem (Moggi 1991, Theorem 3.4 / Proposition 3.5):**
If two `λ_ml` terms have identical denotation in every small Cartesian closed strong-monad model
`M : CCCModel.{0, 0}`, then `MLCEq e₁ e₂` is derivable (witnessed by `termCCCModel`). -/
theorem moggi91_completeness {Γ : Ctx} {A : Ty} {e₁ e₂ : Term Γ A}
    (h : ∀ M : CCCModel.{0, 0}, M.denote e₁ = M.denote e₂) :
    MLCEq e₁ e₂ := by
  have ht := congrArg (congrArg2 TermHom (termCCCModel_ctxObj Γ) (termCCCModel_tyObj A)).mp
    (h termCCCModel)
  rw [denoteCCC_termCCCModel e₁, denoteCCC_termCCCModel e₂] at ht
  have hpack : MLCEq (packTerm e₁) (packTerm e₂) := Quotient.exact ht
  have hunpack : MLCEq (unpackTerm (packTerm e₁)) (unpackTerm (packTerm e₂)) :=
    MLCEq.subst1_congr hpack (.refl (envTuple Γ))
  exact .trans (.symm (unpack_packTerm e₁)) (.trans hunpack (unpack_packTerm e₂))

/-- **Flagship Theorem 2 (Soundness & Quotient Term-Model Completeness of Moggi's `λ_ml`):**
An equation `e₁ = e₂` holds in every small strong-monad CCC model **if and only if** `MLCEq e₁ e₂`
is derivable in Moggi's equational calculus (and any derivable equation also holds in every
`Type`-level `StrongMonad`). -/
theorem moggi91_soundness_and_completeness {Γ : Ctx} {A : Ty} (e₁ e₂ : Term Γ A) :
    (∀ M : CCCModel.{0, 0}, M.denote e₁ = M.denote e₂) ↔ MLCEq e₁ e₂ :=
  ⟨moggi91_completeness, fun h M => moggi91_soundness h M⟩

/-! ## Section 6: Call-by-Value (`cbvTrans`) and Call-by-Name (`cbnTrans`) Translations -/

/-- Types of the simply-typed `λ`-calculus (`STLC`) with base types, unit, products, and arrows. -/
inductive STy : Type where
  -- Base type `base n`.
  | base : Nat → STy
  -- Unit type `1`.
  | unit : STy
  -- Binary product type `A × B`.
  | prod : STy → STy → STy
  -- Function arrow `A → B`.
  | arr : STy → STy → STy
  deriving DecidableEq, Repr

/-- Typing contexts for `STLC`. -/
abbrev SCtx : Type := List STy

/-- Intrinsically-typed de Bruijn variables for `STLC`. -/
inductive SVar : SCtx → STy → Type where
  -- Index 0 variable.
  | vz : {Γ : SCtx} → {A : STy} → SVar (A :: Γ) A
  -- Shifted variable.
  | vs : {Γ : SCtx} → {A B : STy} → SVar Γ A → SVar (B :: Γ) A

/-- Intrinsically-typed terms of the simply-typed `λ`-calculus (`STLC`). -/
inductive STerm : SCtx → STy → Type where
  -- Variable reference.
  | var : {Γ : SCtx} → {A : STy} → SVar Γ A → STerm Γ A
  -- Unit constant.
  | unitVal : {Γ : SCtx} → STerm Γ .unit
  -- Pair `(e₁, e₂)`.
  | pair : {Γ : SCtx} → {A B : STy} → STerm Γ A → STerm Γ B → STerm Γ (.prod A B)
  -- First projection.
  | fst : {Γ : SCtx} → {A B : STy} → STerm Γ (.prod A B) → STerm Γ A
  -- Second projection.
  | snd : {Γ : SCtx} → {A B : STy} → STerm Γ (.prod A B) → STerm Γ B
  -- Lambda abstraction.
  | lam : {Γ : SCtx} → {A B : STy} → STerm (A :: Γ) B → STerm Γ (.arr A B)
  -- Application.
  | app : {Γ : SCtx} → {A B : STy} → STerm Γ (.arr A B) → STerm Γ A → STerm Γ B

/-- Syntactic value predicate `IsValue` for call-by-value `STLC` (variables, unit, pairs of
values, and lambda abstractions). -/
inductive IsValue : {Γ : SCtx} → {A : STy} → STerm Γ A → Prop where
  -- Variables are values.
  | var : {Γ : SCtx} → {A : STy} → (x : SVar Γ A) → IsValue (.var x)
  -- Unit is a value.
  | unitVal : {Γ : SCtx} → IsValue (.unitVal (Γ := Γ))
  -- A pair of values is a value.
  | pair : {Γ : SCtx} → {A B : STy} → {v₁ : STerm Γ A} → {v₂ : STerm Γ B} →
      IsValue v₁ → IsValue v₂ → IsValue (.pair v₁ v₂)
  -- Lambda abstractions are values.
  | lam : {Γ : SCtx} → {A B : STy} → (e : STerm (A :: Γ) B) → IsValue (.lam e)

/-- Renaming for `STLC`. -/
abbrev SRen (Γ Δ : SCtx) : Type :=
  ∀ {A : STy}, SVar Γ A → SVar Δ A

/-- Lift an `STLC` renaming under a binder. -/
def srenLift {Γ Δ : SCtx} (ρ : SRen Γ Δ) {A : STy} : SRen (A :: Γ) (A :: Δ)
  | _, .vz => .vz
  | _, .vs x => .vs (ρ x)

/-- Capture-avoiding renaming on `STerm`. -/
def srename {Γ Δ : SCtx} (ρ : SRen Γ Δ) : {A : STy} → STerm Γ A → STerm Δ A
  | _, .var x => .var (ρ x)
  | _, .unitVal => .unitVal
  | _, .pair e₁ e₂ => .pair (srename ρ e₁) (srename ρ e₂)
  | _, .fst e => .fst (srename ρ e)
  | _, .snd e => .snd (srename ρ e)
  | _, .lam e => .lam (srename (srenLift ρ) e)
  | _, .app e₁ e₂ => .app (srename ρ e₁) (srename ρ e₂)

/-- Weakening an `STLC` term by one variable. -/
def swk {Γ : SCtx} {A B : STy} (e : STerm Γ A) : STerm (B :: Γ) A :=
  srename (fun x => .vs x) e

/-- Simultaneous substitution for `STLC`. -/
abbrev SSubst (Γ Δ : SCtx) : Type :=
  ∀ {A : STy}, SVar Γ A → STerm Δ A

/-- Identity substitution for `STLC`. -/
def ssubstId {Γ : SCtx} : SSubst Γ Γ :=
  fun x => .var x

/-- Lift an `STLC` substitution under a binder. -/
def ssubstLift {Γ Δ : SCtx} (σ : SSubst Γ Δ) {A : STy} : SSubst (A :: Γ) (A :: Δ)
  | _, .vz => .var .vz
  | _, .vs x => swk (σ x)

/-- Extend an `STLC` substitution at index 0. -/
def ssubstCons {Γ Δ : SCtx} {A : STy} (e : STerm Δ A) (σ : SSubst Γ Δ) : SSubst (A :: Γ) Δ
  | _, .vz => e
  | _, .vs x => σ x

/-- Capture-avoiding simultaneous substitution on `STerm`. -/
def ssubst {Γ Δ : SCtx} (σ : SSubst Γ Δ) : {A : STy} → STerm Γ A → STerm Δ A
  | _, .var x => σ x
  | _, .unitVal => .unitVal
  | _, .pair e₁ e₂ => .pair (ssubst σ e₁) (ssubst σ e₂)
  | _, .fst e => .fst (ssubst σ e)
  | _, .snd e => .snd (ssubst σ e)
  | _, .lam e => .lam (ssubst (ssubstLift σ) e)
  | _, .app e₁ e₂ => .app (ssubst σ e₁) (ssubst σ e₂)

/-- Single-variable `STLC` substitution `e₁[e₂/x]`. -/
def ssubst0 {Γ : SCtx} {A B : STy} (e₁ : STerm (A :: Γ) B) (e₂ : STerm Γ A) : STerm Γ B :=
  ssubst (ssubstCons e₂ ssubstId) e₁

/-- Renaming preserves `IsValue`. -/
theorem isValue_srename {Γ Δ : SCtx} {A : STy} {e : STerm Γ A}
    (hv : IsValue e) (ρ : SRen Γ Δ) : IsValue (srename ρ e) := by
  induction hv with
  | var x => exact .var (ρ x)
  | unitVal => exact .unitVal
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | lam e => exact .lam (srename (srenLift ρ) e)

/-! ### Call-by-Value (CBV) Translation into `λ_ml` (Moggi 1991, Sections 2 & 5) -/

/-- Call-by-value type translation: `⟦A → B⟧_v = ⟦A⟧_v → T ⟦B⟧_v`. -/
def cbvTy : STy → Ty
  | .base n => .base n
  | .unit => .unit
  | .prod A B => .prod (cbvTy A) (cbvTy B)
  | .arr A B => .arr (cbvTy A) (.comp (cbvTy B))

/-- Call-by-value context translation. -/
def cbvCtx (Γ : SCtx) : Ctx :=
  Γ.map cbvTy

/-- Translate an `STLC` variable index under `cbvCtx`. -/
def cbvVar : {Γ : SCtx} → {A : STy} → SVar Γ A → Var (cbvCtx Γ) (cbvTy A)
  | _ :: _, _, .vz => .vz
  | _ :: _, _, .vs x => .vs (cbvVar x)

/-- Map a renaming `SRen Γ Δ` to a `λ_ml` renaming `Ren (cbvCtx Γ) (cbvCtx Δ)`. -/
def cbvRen : {Γ Δ : SCtx} → SRen Γ Δ → {A : Ty} → Var (cbvCtx Γ) A → Var (cbvCtx Δ) A
  | _ :: _, _, ρ, _, .vz => cbvVar (ρ .vz)
  | _ :: _, _, ρ, _, .vs x => cbvRen (fun y => ρ (.vs y)) x

/-- `cbvRen` acts on `cbvVar x` as `cbvVar (ρ x)`. -/
theorem cbvRen_cbvVar {Γ Δ : SCtx} {A : STy} (ρ : SRen Γ Δ) (x : SVar Γ A) :
    cbvRen ρ (cbvVar x) = cbvVar (ρ x) := by
  induction x with
  | vz => rfl
  | vs y ih => exact ih (fun z => ρ (.vs z))

/-- `cbvRen` commutes with lifting under a binder. -/
theorem cbvRen_srenLift {Γ Δ : SCtx} {A : STy} {B : Ty} (ρ : SRen Γ Δ)
    (x : Var (cbvTy A :: cbvCtx Γ) B) :
    cbvRen (srenLift ρ (A := A)) x = renLift (cbvRen ρ) x := by
  cases x with
  | vz => rfl
  | vs y =>
    induction Γ with
    | nil => cases y
    | cons C Γ' ih =>
      cases y with
      | vz => rfl
      | vs z => exact ih (fun w => ρ (.vs w)) z

/-- Shifting a renaming via `SVar.vs` shifts the translated `cbvRen` via `Var.vs`. -/
theorem cbvRen_vs {Γ Δ : SCtx} {A : STy} {B : Ty} (ρ : SRen Γ Δ) (x : Var (cbvCtx Γ) B) :
    cbvRen (fun {C} (y : SVar Γ C) => SVar.vs (B := A) (ρ y)) x = .vs (cbvRen ρ x) := by
  induction Γ with
  | nil => cases x
  | cons C Γ' ih =>
    cases x with
    | vz => rfl
    | vs y => exact ih (fun w => ρ (.vs w)) y

/-- `cbvRen` on the identity renaming is the identity. -/
theorem cbvRen_id {Γ : SCtx} {B : Ty} (x : Var (cbvCtx Γ) B) :
    cbvRen (fun {C} (y : SVar Γ C) => y) x = x := by
  induction Γ with
  | nil => cases x
  | cons C Γ' ih =>
    cases x with
    | vz => rfl
    | vs y =>
      change cbvRen (fun {D} (w : SVar Γ' D) => SVar.vs (B := C) w) y = .vs y
      rw [cbvRen_vs (fun w => w) y, ih y]

/-- `cbvRen` on weakening (`SVar.vs`) equals `Var.vs`. -/
theorem cbvRen_wk {Γ : SCtx} {A : STy} {B : Ty} (x : Var (cbvCtx Γ) B) :
    cbvRen (fun {C} (y : SVar Γ C) => SVar.vs (B := A) y) x = .vs x := by
  rw [cbvRen_vs (fun y => y) x, cbvRen_id x]

/-- Call-by-value translation of `STLC` terms into `λ_ml` computations (Moggi 1991, Section 5). -/
def cbvTrans : {Γ : SCtx} → {A : STy} → STerm Γ A → Term (cbvCtx Γ) (.comp (cbvTy A))
  | _, _, .var x => .val (.var (cbvVar x))
  | _, _, .unitVal => .val .unitVal
  | _, _, .pair e₁ e₂ =>
    .letM (cbvTrans e₁) (.letM (wk (cbvTrans e₂)) (.val (.pair (.var (.vs .vz)) (.var .vz))))
  | _, _, .fst e => .letM (cbvTrans e) (.val (.fst (.var .vz)))
  | _, _, .snd e => .letM (cbvTrans e) (.val (.snd (.var .vz)))
  | _, _, .lam e => .val (.lam (cbvTrans e))
  | _, _, .app e₁ e₂ =>
    .letM (cbvTrans e₁) (.letM (wk (cbvTrans e₂)) (.app (.var (.vs .vz)) (.var .vz)))

/-- Pure value translation of an `STLC` value `v` (`IsValue v`) into a pure `λ_ml` term. -/
def cbvVal : {Γ : SCtx} → {A : STy} → (v : STerm Γ A) → IsValue v → Term (cbvCtx Γ) (cbvTy A)
  | _, _, .var x, _ => .var (cbvVar x)
  | _, _, .unitVal, _ => .unitVal
  | _, _, .pair v₁ v₂, hv =>
    .pair (cbvVal v₁ (by cases hv; assumption)) (cbvVal v₂ (by cases hv; assumption))
  | _, _, .lam e, _ => .lam (cbvTrans e)
  | _, _, .fst _, hv => nomatch hv
  | _, _, .snd _, hv => nomatch hv
  | _, _, .app _ _, hv => nomatch hv

/-- `cbvTrans` commutes with capture-avoiding renaming. -/
theorem cbvTrans_srename {Γ Δ : SCtx} {A : STy} (ρ : SRen Γ Δ) (e : STerm Γ A) :
    cbvTrans (srename ρ e) = rename (cbvRen ρ) (cbvTrans e) := by
  induction e generalizing Δ with
  | var x => exact congrArg (Term.val ∘ Term.var) (cbvRen_cbvVar ρ x).symm
  | unitVal => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    dsimp [srename, cbvTrans, rename]
    rw [ih₁ ρ, ih₂ ρ]
    congr 1
    simp only [wk, rename_comp]
    rfl
  | fst e ih =>
    dsimp [srename, cbvTrans, rename]
    rw [ih ρ]
    rfl
  | snd e ih =>
    dsimp [srename, cbvTrans, rename]
    rw [ih ρ]
    rfl
  | lam e ih =>
    dsimp [srename, cbvTrans, rename]
    rw [ih (srenLift ρ)]
    exact congrArg (Term.val ∘ Term.lam) (rename_ext (fun x => cbvRen_srenLift ρ x) (cbvTrans e))
  | app e₁ e₂ ih₁ ih₂ =>
    dsimp [srename, cbvTrans, rename]
    rw [ih₁ ρ, ih₂ ρ]
    congr 1
    simp only [wk, rename_comp]
    rfl

/-- `cbvVal` commutes with capture-avoiding renaming on values. -/
theorem cbvVal_srename {Γ Δ : SCtx} {A : STy} (ρ : SRen Γ Δ)
    (v : STerm Γ A) (hv : IsValue v) :
    cbvVal (srename ρ v) (isValue_srename hv ρ) = rename (cbvRen ρ) (cbvVal v hv) := by
  induction hv with
  | var x => exact congrArg Term.var (cbvRen_cbvVar ρ x).symm
  | unitVal => rfl
  | pair h₁ h₂ ih₁ ih₂ =>
    dsimp [srename, cbvVal, rename]
    rw [ih₁, ih₂]
  | lam e =>
    dsimp [srename, cbvVal, rename]
    rw [cbvTrans_srename]
    exact congrArg Term.lam (rename_ext (fun x => cbvRen_srenLift ρ x) (cbvTrans e))

/-- Every `STLC` value translates under `cbvTrans` to a `MLCEq`-pure computation `[cbvVal v]`. -/
theorem cbvTrans_of_isValue {Γ : SCtx} {A : STy} (v : STerm Γ A) (hv : IsValue v) :
    MLCEq (cbvTrans v) (.val (cbvVal v hv)) := by
  induction hv with
  | var _ => exact .refl _
  | unitVal => exact .refl _
  | pair h₁ h₂ ih₁ ih₂ =>
    dsimp [cbvTrans, cbvVal]
    apply MLCEq.trans (.letM_congr ih₁ (.refl _))
    apply MLCEq.trans (.let_beta (cbvVal _ h₁) _)
    change MLCEq (.letM (subst0 (wk (cbvTrans _)) (cbvVal _ h₁))
      (.val (.pair (wk (cbvVal _ h₁)) (.var .vz)))) _
    rw [subst0_wk]
    apply MLCEq.trans (.letM_congr ih₂ (.refl _))
    apply MLCEq.trans (.let_beta (cbvVal _ h₂) _)
    change MLCEq (.val (.pair (subst0 (wk (cbvVal _ h₁)) (cbvVal _ h₂)) (cbvVal _ h₂))) _
    rw [subst0_wk]
    exact .refl _
  | lam _ => exact .refl _

/-- Build a `λ_ml` substitution from a value-valued `STLC` substitution `σ`. -/
def cbvSubstOfVal : {Γ Δ : SCtx} → (σ : SSubst Γ Δ) →
    (∀ {A : STy} (x : SVar Γ A), IsValue (σ x)) → {B : Ty} →
    Var (cbvCtx Γ) B → Term (cbvCtx Δ) B
  | _ :: _, _, σ, hσ, _, .vz => cbvVal (σ .vz) (hσ .vz)
  | _ :: _, _, σ, hσ, _, .vs x => cbvSubstOfVal (fun y => σ (.vs y)) (fun y => hσ (.vs y)) x

/-- `cbvSubstOfVal` maps `cbvVar x` to `cbvVal (σ x)`. -/
theorem cbvSubstOfVal_cbvVar {Γ Δ : SCtx} {A : STy} (σ : SSubst Γ Δ)
    (hσ : ∀ {B : STy} (x : SVar Γ B), IsValue (σ x)) (x : SVar Γ A) :
    cbvSubstOfVal σ hσ (cbvVar x) = cbvVal (σ x) (hσ x) := by
  induction x with
  | vz => rfl
  | vs y ih => exact ih (fun z => σ (.vs z)) (fun z => hσ (.vs z))

/-- `cbvSubstOfVal` on a pure variable renaming recovers `.var (cbvRen r x)`. -/
theorem cbvSubstOfVal_var {Γ Δ : SCtx} {B : Ty} (r : SRen Γ Δ) (x : Var (cbvCtx Γ) B) :
    cbvSubstOfVal (fun {_} y => .var (r y)) (fun y => .var (r y)) x = .var (cbvRen r x) := by
  induction Γ with
  | nil => cases x
  | cons C Γ' ih =>
    cases x with
    | vz => rfl
    | vs y => exact ih (fun w => r (.vs w)) y

/-- Lifting a value substitution preserves value-ness. -/
private theorem isValue_ssubstLift {Γ Δ : SCtx} {A : STy} (σ : SSubst Γ Δ)
    (hσ : ∀ {B : STy} (x : SVar Γ B), IsValue (σ x)) {C : STy} (x : SVar (A :: Γ) C) :
    IsValue (ssubstLift σ x) := by
  cases x with
  | vz => exact .var .vz
  | vs y => exact isValue_srename (hσ y) (fun z => .vs z)

/-- `cbvSubstOfVal` commutes with lifting under a binder. -/
theorem cbvSubstOfVal_ssubstLift {Γ Δ : SCtx} {A : STy} {B : Ty} (σ : SSubst Γ Δ)
    (hσ : ∀ {C : STy} (x : SVar Γ C), IsValue (σ x))
    (x : Var (cbvTy A :: cbvCtx Γ) B) :
    cbvSubstOfVal (ssubstLift σ (A := A)) (isValue_ssubstLift σ hσ) x =
      substLift (cbvSubstOfVal σ hσ) x := by
  cases x with
  | vz => rfl
  | vs y =>
    induction Γ with
    | nil => cases y
    | cons C Γ' ih =>
      cases y with
      | vz =>
        change cbvVal (srename (fun z => .vs z) (σ .vz)) (isValue_srename (hσ .vz) (fun z => .vs z)) =
          wk (cbvVal (σ .vz) (hσ .vz))
        rw [cbvVal_srename]
        unfold wk
        exact rename_ext (fun z => cbvRen_wk z) (cbvVal (σ .vz) (hσ .vz))
      | vs z => exact ih (fun w => σ (.vs w)) (fun w => hσ (.vs w)) z

/-- Value-substitution theorem for `cbvTrans`: substituting values into an `STLC` term commutes
with `cbvTrans` up to `MLCEq`. -/
theorem cbvTrans_ssubst_values {Γ Δ : SCtx} {A : STy} (σ : SSubst Γ Δ)
    (hσ : ∀ {B : STy} (x : SVar Γ B), IsValue (σ x)) (e : STerm Γ A) :
    MLCEq (cbvTrans (ssubst σ e)) (subst (cbvSubstOfVal σ hσ) (cbvTrans e)) := by
  induction e generalizing Δ with
  | var x =>
    dsimp [ssubst, cbvTrans, subst]
    rw [cbvSubstOfVal_cbvVar]
    exact cbvTrans_of_isValue (σ x) (hσ x)
  | unitVal => exact .refl _
  | @pair _ A' _ e₁ e₂ ih₁ ih₂ =>
    dsimp [ssubst, cbvTrans, subst]
    apply MLCEq.letM_congr (ih₁ σ hσ)
    have hwk : subst (substLift (cbvSubstOfVal σ hσ) (A := cbvTy A')) (wk (B := cbvTy A') (cbvTrans e₂)) =
        wk (B := cbvTy A') (subst (cbvSubstOfVal σ hσ) (cbvTrans e₂)) := by
      unfold wk
      rw [subst_rename, rename_subst]
      rfl
    rw [hwk]
    exact .letM_congr ((ih₂ σ hσ).rename_closed renWk) (.refl _)
  | fst e ih =>
    dsimp [ssubst, cbvTrans, subst]
    exact .letM_congr (ih σ hσ) (.refl _)
  | snd e ih =>
    dsimp [ssubst, cbvTrans, subst]
    exact .letM_congr (ih σ hσ) (.refl _)
  | lam e ih =>
    dsimp [ssubst, cbvTrans, subst]
    apply MLCEq.val_congr
    apply MLCEq.lam_congr
    have h := ih (ssubstLift σ) (isValue_ssubstLift σ hσ)
    have hsub : subst (cbvSubstOfVal (ssubstLift σ) (isValue_ssubstLift σ hσ)) (cbvTrans e) =
        subst (substLift (cbvSubstOfVal σ hσ)) (cbvTrans e) :=
      subst_ext (fun x => cbvSubstOfVal_ssubstLift σ hσ x) (cbvTrans e)
    exact hsub ▸ h
  | @app _ A' B' e₁ e₂ ih₁ ih₂ =>
    dsimp [ssubst, cbvTrans, subst]
    apply MLCEq.letM_congr (ih₁ σ hσ)
    have hwk : subst (substLift (cbvSubstOfVal σ hσ) (A := cbvTy (.arr A' B')))
          (wk (B := cbvTy (.arr A' B')) (cbvTrans e₂)) =
        wk (B := cbvTy (.arr A' B')) (subst (cbvSubstOfVal σ hσ) (cbvTrans e₂)) := by
      unfold wk
      rw [subst_rename, rename_subst]
      rfl
    rw [hwk]
    exact .letM_congr ((ih₂ σ hσ).rename_closed renWk) (.refl _)

/-- **CBV `β_v` Soundness (Moggi 1991, Section 2 & Section 5):**
For EVERY `STLC` value `v` (`hv : IsValue v`), `(λx. e) v` and `e[v/x]` have `MLCEq`-equivalent
CBV translations, and hence equal denotations in EVERY strong monad. -/
theorem cbv_beta_v {Γ : SCtx} {A B : STy} (e : STerm (A :: Γ) B) (v : STerm Γ A) (hv : IsValue v) :
    MLCEq (cbvTrans (.app (.lam e) v)) (cbvTrans (ssubst0 e v)) := by
  dsimp [cbvTrans]
  apply MLCEq.trans (.let_beta (.lam (cbvTrans e)) _)
  change MLCEq (.letM (subst0 (wk (cbvTrans v)) (.lam (cbvTrans e)))
    (.app (wk (.lam (cbvTrans e))) (.var .vz))) _
  rw [subst0_wk]
  apply MLCEq.trans (.letM_congr (cbvTrans_of_isValue v hv) (.refl _))
  apply MLCEq.trans (.let_beta (cbvVal v hv) _)
  change MLCEq (.app (subst0 (wk (B := cbvTy A) (.lam (cbvTrans e))) (cbvVal v hv)) (cbvVal v hv)) _
  rw [subst0_wk (.lam (cbvTrans e)) (cbvVal v hv)]
  apply MLCEq.trans (.arr_beta (cbvTrans e) (cbvVal v hv))
  have hσ : ∀ {C : STy} (x : SVar (A :: Γ) C), IsValue (ssubstCons v ssubstId x) := by
    intro C x
    cases x with
    | vz => exact hv
    | vs y => exact .var y
  apply MLCEq.symm
  have hsub := cbvTrans_ssubst_values (ssubstCons v ssubstId) hσ e
  have heq : subst (cbvSubstOfVal (ssubstCons v ssubstId) hσ) (cbvTrans e) =
      subst0 (cbvTrans e) (cbvVal v hv) := by
    unfold subst0
    apply subst_ext
    intro C x
    cases x with
    | vz => rfl
    | vs y =>
      change cbvSubstOfVal (fun z => .var z) (fun z => .var z) y = .var y
      rw [cbvSubstOfVal_var (fun z => z) y, cbvRen_id y]
  rw [heq] at hsub
  exact hsub

/-- **CBV `η_v` Soundness (Moggi 1991, Section 2 & Section 5):**
For EVERY `STLC` function value `v : STerm Γ (.arr A B)` (`hv : IsValue v`),
`λx. (wk v) x` and `v` have `MLCEq`-equivalent CBV translations, and hence equal denotations in
EVERY strong monad. -/
theorem cbv_eta_v {Γ : SCtx} {A B : STy} (v : STerm Γ (.arr A B)) (hv : IsValue v) :
    MLCEq (cbvTrans (.lam (.app (swk v) (.var .vz)))) (cbvTrans v) := by
  dsimp [cbvTrans]
  apply MLCEq.trans _ (.symm (cbvTrans_of_isValue v hv))
  apply MLCEq.val_congr
  have hwk_val : MLCEq (cbvTrans (swk (B := A) v)) (.val (wk (B := cbvTy A) (cbvVal v hv))) := by
    have h1 := cbvTrans_of_isValue (srename (fun x => SVar.vs (B := A) x) v)
      (isValue_srename hv (fun x => SVar.vs (B := A) x))
    rw [cbvVal_srename (fun x => SVar.vs (B := A) x) v hv] at h1
    have hren : rename (cbvRen (fun {C} (x : SVar Γ C) => SVar.vs (B := A) x)) (cbvVal v hv) =
        wk (B := cbvTy A) (cbvVal v hv) := by
      unfold wk
      exact rename_ext (fun x => cbvRen_wk x) (cbvVal v hv)
    rw [hren] at h1
    exact h1
  apply MLCEq.trans (.lam_congr (.letM_congr hwk_val (.refl _)))
  apply MLCEq.trans (.lam_congr (.let_beta (wk (B := cbvTy A) (cbvVal v hv)) _))
  change MLCEq (.lam (.letM (.val (.var .vz)) (.app (wk (wk (cbvVal v hv))) (.var .vz)))) _
  apply MLCEq.trans (.lam_congr (.let_beta (.var .vz) _))
  change MLCEq (.lam (.app (subst0 (wk (wk (cbvVal v hv))) (.var .vz)) (.var .vz))) _
  rw [subst0_wk]
  exact .arr_eta (cbvVal v hv)

/-! ### Call-by-Name (CBN) Translation into `λ_ml` (Moggi 1991, Section 5) -/

/-- Call-by-name type translation: `⟦A → B⟧_n = T ⟦A⟧_n → T ⟦B⟧_n`, `⟦A × B⟧_n = T ⟦A⟧_n × T ⟦B⟧_n`. -/
def cbnTy : STy → Ty
  | .base n => .base n
  | .unit => .unit
  | .prod A B => .prod (.comp (cbnTy A)) (.comp (cbnTy B))
  | .arr A B => .arr (.comp (cbnTy A)) (.comp (cbnTy B))

/-- Call-by-name context translation: every variable has computation type `T ⟦A⟧_n`. -/
@[reducible]
def cbnCtx (Γ : SCtx) : Ctx :=
  Γ.map (fun A => .comp (cbnTy A))

/-- Translate an `STLC` variable index under `cbnCtx`. -/
def cbnVar : {Γ : SCtx} → {A : STy} → SVar Γ A → Var (cbnCtx Γ) (.comp (cbnTy A))
  | _ :: _, _, .vz => .vz
  | _ :: _, _, .vs x => .vs (cbnVar x)

/-- Map an `STLC` renaming to a `λ_ml` renaming under `cbnCtx`. -/
def cbnRen : {Γ Δ : SCtx} → SRen Γ Δ → {A : Ty} → Var (cbnCtx Γ) A → Var (cbnCtx Δ) A
  | _ :: _, _, ρ, _, .vz => cbnVar (ρ .vz)
  | _ :: _, _, ρ, _, .vs x => cbnRen (fun y => ρ (.vs y)) x

/-- `cbnRen` acts on `cbnVar x` as `cbnVar (ρ x)`. -/
theorem cbnRen_cbnVar {Γ Δ : SCtx} {A : STy} (ρ : SRen Γ Δ) (x : SVar Γ A) :
    cbnRen ρ (cbnVar x) = cbnVar (ρ x) := by
  induction x with
  | vz => rfl
  | vs y ih => exact ih (fun z => ρ (.vs z))

/-- `cbnRen` commutes with lifting under a binder. -/
theorem cbnRen_srenLift {Γ Δ : SCtx} {A : STy} {B : Ty} (ρ : SRen Γ Δ)
    (x : Var (.comp (cbnTy A) :: cbnCtx Γ) B) :
    cbnRen (srenLift ρ (A := A)) x = renLift (cbnRen ρ) x := by
  cases x with
  | vz => rfl
  | vs y =>
    induction Γ with
    | nil => cases y
    | cons C Γ' ih =>
      cases y with
      | vz => rfl
      | vs z => exact ih (fun w => ρ (.vs w)) z

/-- Shifting a renaming via `SVar.vs` shifts `cbnRen` via `Var.vs`. -/
theorem cbnRen_vs {Γ Δ : SCtx} {A : STy} {B : Ty} (ρ : SRen Γ Δ) (x : Var (cbnCtx Γ) B) :
    cbnRen (fun {C} (y : SVar Γ C) => SVar.vs (B := A) (ρ y)) x = .vs (cbnRen ρ x) := by
  induction Γ with
  | nil => cases x
  | cons C Γ' ih =>
    cases x with
    | vz => rfl
    | vs y => exact ih (fun w => ρ (.vs w)) y

/-- `cbnRen` on the identity renaming is the identity. -/
theorem cbnRen_id {Γ : SCtx} {B : Ty} (x : Var (cbnCtx Γ) B) :
    cbnRen (fun {C} (y : SVar Γ C) => y) x = x := by
  induction Γ with
  | nil => cases x
  | cons C Γ' ih =>
    cases x with
    | vz => rfl
    | vs y =>
      change cbnRen (fun {D} (w : SVar Γ' D) => SVar.vs (B := C) w) y = .vs y
      rw [cbnRen_vs (fun w => w) y, ih y]

/-- `cbnRen` on weakening (`SVar.vs`) equals `Var.vs`. -/
theorem cbnRen_wk {Γ : SCtx} {A : STy} {B : Ty} (x : Var (cbnCtx Γ) B) :
    cbnRen (fun {C} (y : SVar Γ C) => SVar.vs (B := A) y) x = .vs x := by
  rw [cbnRen_vs (fun y => y) x, cbnRen_id x]

/-- Call-by-name translation of `STLC` terms into `λ_ml` computations (Moggi 1991, Section 5). -/
def cbnTrans : {Γ : SCtx} → {A : STy} → STerm Γ A → Term (cbnCtx Γ) (.comp (cbnTy A))
  | _, _, .var x => .var (cbnVar x)
  | _, _, .unitVal => .val .unitVal
  | _, _, .pair e₁ e₂ => .val (.pair (cbnTrans e₁) (cbnTrans e₂))
  | _, _, .fst e => .letM (cbnTrans e) (.fst (.var .vz))
  | _, _, .snd e => .letM (cbnTrans e) (.snd (.var .vz))
  | _, _, .lam e => .val (.lam (cbnTrans e))
  | _, _, .app e₁ e₂ => .letM (cbnTrans e₁) (.app (.var .vz) (wk (cbnTrans e₂)))

/-- `cbnTrans` commutes with capture-avoiding renaming. -/
theorem cbnTrans_srename {Γ Δ : SCtx} {A : STy} (ρ : SRen Γ Δ) (e : STerm Γ A) :
    cbnTrans (srename ρ e) = rename (cbnRen ρ) (cbnTrans e) := by
  induction e generalizing Δ with
  | var x => exact congrArg Term.var (cbnRen_cbnVar ρ x).symm
  | unitVal => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    dsimp [srename, cbnTrans, rename]
    rw [ih₁ ρ, ih₂ ρ]
  | fst e ih =>
    dsimp [srename, cbnTrans, rename]
    rw [ih ρ]
    rfl
  | snd e ih =>
    dsimp [srename, cbnTrans, rename]
    rw [ih ρ]
    rfl
  | lam e ih =>
    dsimp [srename, cbnTrans, rename]
    rw [ih (srenLift ρ)]
    exact congrArg (Term.val ∘ Term.lam) (rename_ext (fun x => cbnRen_srenLift ρ x) (cbnTrans e))
  | app e₁ e₂ ih₁ ih₂ =>
    dsimp [srename, cbnTrans, rename]
    rw [ih₁ ρ, ih₂ ρ]
    congr 1
    simp only [wk, rename_comp]
    rfl

/-- Map any `STLC` substitution `σ` (arbitrary terms, not just values) to a `λ_ml` substitution
under `cbnCtx`. -/
def cbnSubst : {Γ Δ : SCtx} → SSubst Γ Δ → {B : Ty} → Var (cbnCtx Γ) B → Term (cbnCtx Δ) B
  | _ :: _, _, σ, _, .vz => cbnTrans (σ .vz)
  | _ :: _, _, σ, _, .vs x => cbnSubst (fun y => σ (.vs y)) x

/-- `cbnSubst` maps `cbnVar x` to `cbnTrans (σ x)`. -/
theorem cbnSubst_cbnVar {Γ Δ : SCtx} {A : STy} (σ : SSubst Γ Δ) (x : SVar Γ A) :
    cbnSubst σ (cbnVar x) = cbnTrans (σ x) := by
  induction x with
  | vz => rfl
  | vs y ih => exact ih (fun z => σ (.vs z))

/-- `cbnSubst` on a pure variable renaming recovers `.var (cbnRen r x)`. -/
theorem cbnSubst_var {Γ Δ : SCtx} {B : Ty} (r : SRen Γ Δ) (x : Var (cbnCtx Γ) B) :
    cbnSubst (fun {_} y => .var (r y)) x = .var (cbnRen r x) := by
  induction Γ with
  | nil => cases x
  | cons C Γ' ih =>
    cases x with
    | vz => rfl
    | vs y => exact ih (fun w => r (.vs w)) y

/-- `cbnSubst` commutes with lifting under a binder. -/
theorem cbnSubst_ssubstLift {Γ Δ : SCtx} {A : STy} {B : Ty} (σ : SSubst Γ Δ)
    (x : Var (.comp (cbnTy A) :: cbnCtx Γ) B) :
    cbnSubst (ssubstLift σ (A := A)) x = substLift (cbnSubst σ) x := by
  cases x with
  | vz => rfl
  | vs y =>
    induction Γ with
    | nil => cases y
    | cons C Γ' ih =>
      cases y with
      | vz =>
        change cbnTrans (swk (σ .vz)) = wk (cbnTrans (σ .vz))
        rw [swk, cbnTrans_srename]
        unfold wk
        exact rename_ext (fun z => cbnRen_wk z) (cbnTrans (σ .vz))
      | vs z => exact ih (fun w => σ (.vs w)) z

/-- Unrestricted substitution lemma for `cbnTrans`: holds definitionally (exact equality)
for ALL `STLC` substitutions, not just values. -/
theorem cbnTrans_ssubst {Γ Δ : SCtx} {A : STy} (σ : SSubst Γ Δ) (e : STerm Γ A) :
    cbnTrans (ssubst σ e) = subst (cbnSubst σ) (cbnTrans e) := by
  induction e generalizing Δ with
  | var x => exact (cbnSubst_cbnVar σ x).symm
  | unitVal => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    dsimp [ssubst, cbnTrans, subst]
    rw [ih₁ σ, ih₂ σ]
  | fst e ih =>
    dsimp [ssubst, cbnTrans, subst]
    rw [ih σ]
    rfl
  | snd e ih =>
    dsimp [ssubst, cbnTrans, subst]
    rw [ih σ]
    rfl
  | lam e ih =>
    dsimp [ssubst, cbnTrans, subst]
    rw [ih (ssubstLift σ)]
    exact congrArg (Term.val ∘ Term.lam) (subst_ext (fun x => cbnSubst_ssubstLift σ x) (cbnTrans e))
  | @app _ A' B' e₁ e₂ ih₁ ih₂ =>
    dsimp [ssubst, cbnTrans, subst]
    rw [ih₁ σ, ih₂ σ]
    have hwk : wk (B := cbnTy (.arr A' B')) (subst (cbnSubst σ) (cbnTrans e₂)) =
        subst (substLift (cbnSubst σ) (A := cbnTy (.arr A' B')))
          (wk (B := cbnTy (.arr A' B')) (cbnTrans e₂)) := by
      unfold wk
      rw [subst_rename, rename_subst]
      rfl
    exact congrArg (Term.letM _) (congrArg (Term.app (.var .vz)) hwk)

/-- **Unrestricted CBN `β_n` Soundness (Moggi 1991, Section 5):**
For EVERY `STLC` argument `e₂` (including arbitrary effectful or non-value computations),
`(λx. e₁) e₂` and `e₁[e₂/x]` have `MLCEq`-equivalent CBN translations, and hence equal
denotations in EVERY strong monad. -/
theorem cbn_beta_n {Γ : SCtx} {A B : STy} (e₁ : STerm (A :: Γ) B) (e₂ : STerm Γ A) :
    MLCEq (cbnTrans (.app (.lam e₁) e₂)) (cbnTrans (ssubst0 e₁ e₂)) := by
  dsimp [cbnTrans]
  apply MLCEq.trans (.let_beta (.lam (cbnTrans e₁)) _)
  have hwk : subst0 (wk (B := .arr (.comp (cbnTy A)) (.comp (cbnTy B))) (cbnTrans e₂))
      (.lam (cbnTrans e₁)) = cbnTrans e₂ :=
    subst0_wk (cbnTrans e₂) (.lam (cbnTrans e₁))
  change MLCEq (.app (.lam (cbnTrans e₁))
    (subst0 (wk (B := .arr (.comp (cbnTy A)) (.comp (cbnTy B))) (cbnTrans e₂)) (.lam (cbnTrans e₁)))) _
  rw [hwk]
  apply MLCEq.trans (.arr_beta (cbnTrans e₁) (cbnTrans e₂))
  rw [ssubst0, cbnTrans_ssubst]
  have heq : subst0 (cbnTrans e₁) (cbnTrans e₂) =
      subst (cbnSubst (ssubstCons e₂ ssubstId)) (cbnTrans e₁) := by
    unfold subst0
    apply subst_ext
    intro C x
    cases x with
    | vz => rfl
    | vs y =>
      change Term.var y = cbnSubst (fun z => .var z) y
      rw [cbnSubst_var (fun z => z) y, cbnRen_id y]
  rw [heq]
  exact .refl _

end PNP.Moggi91
