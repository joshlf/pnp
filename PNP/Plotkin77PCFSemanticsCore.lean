/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# PCF Syntax, Call-by-Name Operational Semantics, and Scott `ω`-CPO Denotational Semantics (Plotkin 1977)

This module formalizes the foundational syntax, small-step call-by-name operational semantics,
pointed `ω`-CPO denotational semantics, and denotational soundness theorem for PCF (*Programming
Computable Functions*) from G. D. Plotkin, *"LCF considered as a programming language"*,
*Theoretical Computer Science* **5**(3):223–255 (1977), `doi:10.1016/0304-3975(77)90044-5`.

## Main Components

1. **Intrinsically-Typed PCF Syntax (`PCFType`, `PCFVar`, `PCFTerm`, `PCFContext`):**
   - Ground types `.nat` and `.bool` and simple function types `σ ⇒ τ`, with de Bruijn indexed
     well-typed terms (`var`, `lam`, `app`, `zero`, `succ`, `pred`, `isZero`, `tt`, `ff`,
     `ifThenElse`, `fix`) and multi-hole typed syntactic contexts `PCFContext`.
   - Capture-avoiding renaming (`rename`) and parallel/single substitution (`subst`, `subst1`),
     together with functoriality and substitution-fusion identities (`rename_comp`, `subst_rename`,
     `rename_subst`, `subst_comp`, `subst1_subst_lift`).
2. **Call-by-Name Small-Step Operational Semantics (`IsValue`, `PCFStep`, `PCFRedStar`):**
   - Deterministic single-step reduction (`pcfStep_det`), value irreducibility
     (`isValue_not_step`), canonical forms (`nat_value_eq_numeral`, `bool_value_cases`,
     `arr_value_cases`), and progress (`pcf_progress`) for every closed PCF term.
   - Contextual equivalence (`ContextEquiv`) over all ground-type (`.nat` and `.bool`) contexts.
3. **Scott `ω`-CPO Denotational Semantics (`OmegaCPO`, `ContFun`, `kleeneFix`, `denote`):**
   - Pointed `ω`-complete partial orders (`OmegaCPO`), flat domains on `Option α`, continuous
     function spaces `ContFun α β`, and the Scott-continuous Kleene least fixed-point operator
     `kleeneFix` (`kleeneFix_unfold`, `kleeneFix_least`, `kleeneFixFun`).
   - Compositional continuous interpretation `denote : PCFTerm Γ τ → ContFun (SemEnv Γ) (Sem τ)`,
     semantic renaming/substitution lemmas (`denote_rename`, `denote_subst`, `denote_subst1`),
     context congruence and monotonicity (`denote_plug_congr`, `denote_plug_mono`), and
     **Denotational Soundness (`plotkin77_soundness`)**: `PCFRedStar e e' → denoteClosed e =
     denoteClosed e'`.
-/

namespace PNP.Plotkin77PCFSemanticsCore

/-! ## Section 1: Intrinsically-Typed PCF Syntax, Renaming, and Substitution -/

/-- Simple types of Plotkin's PCF: ground natural numbers, ground booleans, and function arrows. -/
inductive PCFType : Type
  -- Ground type of natural numbers.
  | nat : PCFType
  -- Ground type of booleans.
  | bool : PCFType
  -- Function arrow type `σ ⇒ τ`.
  | arr : PCFType → PCFType → PCFType
  deriving DecidableEq, Repr

-- Right-associative arrow notation for PCF function types.
scoped infixr:60 " ⇒ " => PCFType.arr

/-- Intrinsically-typed de Bruijn variables `PCFVar Γ τ` indexing an entry `τ` in context `Γ`. -/
inductive PCFVar : List PCFType → PCFType → Type
  -- The innermost bound variable (index `0`).
  | here {Γ : List PCFType} {τ : PCFType} : PCFVar (τ :: Γ) τ
  -- Shifting a variable under one additional binder.
  | there {Γ : List PCFType} {σ τ : PCFType} : PCFVar Γ τ → PCFVar (σ :: Γ) τ
  deriving DecidableEq, Repr

/-- Intrinsically-typed PCF terms `PCFTerm Γ τ` in typing context `Γ` with type `τ`. -/
inductive PCFTerm : List PCFType → PCFType → Type
  -- De Bruijn variable reference.
  | var {Γ : List PCFType} {τ : PCFType} : PCFVar Γ τ → PCFTerm Γ τ
  -- Lambda abstraction binding a variable of type `σ`.
  | lam {Γ : List PCFType} {σ τ : PCFType} : PCFTerm (σ :: Γ) τ → PCFTerm Γ (σ ⇒ τ)
  -- Function application.
  | app {Γ : List PCFType} {σ τ : PCFType} :
      PCFTerm Γ (σ ⇒ τ) → PCFTerm Γ σ → PCFTerm Γ τ
  -- Natural-number constant `0`.
  | zero {Γ : List PCFType} : PCFTerm Γ .nat
  -- Strict successor operation.
  | succ {Γ : List PCFType} : PCFTerm Γ .nat → PCFTerm Γ .nat
  -- Strict predecessor operation (with `pred 0 ⟶ 0`).
  | pred {Γ : List PCFType} : PCFTerm Γ .nat → PCFTerm Γ .nat
  -- Zero-test predicate returning a PCF boolean.
  | isZero {Γ : List PCFType} : PCFTerm Γ .nat → PCFTerm Γ .bool
  -- Boolean constant `true`.
  | tt {Γ : List PCFType} : PCFTerm Γ .bool
  -- Boolean constant `false`.
  | ff {Γ : List PCFType} : PCFTerm Γ .bool
  -- Strict conditional branching at any PCF type `τ`.
  | ifThenElse {Γ : List PCFType} {τ : PCFType} :
      PCFTerm Γ .bool → PCFTerm Γ τ → PCFTerm Γ τ → PCFTerm Γ τ
  -- Plotkin's fixed-point combinator `Y_τ` applied to a self-map `τ ⇒ τ`.
  | fix {Γ : List PCFType} {τ : PCFType} : PCFTerm Γ (τ ⇒ τ) → PCFTerm Γ τ
  deriving DecidableEq, Repr

/-- The PCF numeral representing a natural number `n : Nat` in context `Γ`. -/
def numeral {Γ : List PCFType} : Nat → PCFTerm Γ .nat
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- The PCF boolean literal representing `b : Bool` in context `Γ`. -/
def boolTerm {Γ : List PCFType} : Bool → PCFTerm Γ .bool
  | true => .tt
  | false => .ff

/-- The canonical divergent closed term `Ω_τ := fix (λ x. x)` at any PCF type `τ`. -/
def omegaTerm (Γ : List PCFType) (τ : PCFType) : PCFTerm Γ τ :=
  .fix (.lam (.var .here))

/-- Type-preserving variable renaming from context `Γ` to context `Δ`. -/
abbrev Rename (Γ Δ : List PCFType) : Type :=
  ∀ ⦃τ : PCFType⦄, PCFVar Γ τ → PCFVar Δ τ

/-- Identity renaming. -/
def idRen {Γ : List PCFType} : Rename Γ Γ := fun _ v => v

/-- Composition of renamings (`(r₂ ∘ r₁) v = r₂ (r₁ v)`). -/
def compRen {Γ Δ Ξ : List PCFType} (r₂ : Rename Δ Ξ) (r₁ : Rename Γ Δ) : Rename Γ Ξ :=
  fun _ v => r₂ (r₁ v)

/-- Lifting a renaming underneath a binder of type `σ`. -/
def liftRen {Γ Δ : List PCFType} {σ : PCFType} (r : Rename Γ Δ) : Rename (σ :: Γ) (σ :: Δ)
  | _, .here => .here
  | _, .there v => .there (r v)

/-- Capture-avoiding renaming of variables in a PCF term. -/
def rename {Γ Δ : List PCFType} {τ : PCFType} (r : Rename Γ Δ) : PCFTerm Γ τ → PCFTerm Δ τ
  | .var v => .var (r v)
  | .lam body => .lam (rename (liftRen r) body)
  | .app f a => .app (rename r f) (rename r a)
  | .zero => .zero
  | .succ e => .succ (rename r e)
  | .pred e => .pred (rename r e)
  | .isZero e => .isZero (rename r e)
  | .tt => .tt
  | .ff => .ff
  | .ifThenElse c t e => .ifThenElse (rename r c) (rename r t) (rename r e)
  | .fix f => .fix (rename r f)

/-- Weakening a term by inserting one unused variable of type `σ` at index `0`. -/
def weaken {Γ : List PCFType} {σ τ : PCFType} (e : PCFTerm Γ τ) : PCFTerm (σ :: Γ) τ :=
  rename (fun _ v => .there v) e

/-- Pointwise extensionality for `rename`. -/
theorem rename_congr {Γ Δ : List PCFType} {τ : PCFType} {r₁ r₂ : Rename Γ Δ}
    (h : ∀ ⦃σ⦄ (v : PCFVar Γ σ), r₁ v = r₂ v) :
    ∀ (e : PCFTerm Γ τ), rename r₁ e = rename r₂ e
  | .var v => congrArg PCFTerm.var (h v)
  | .lam body =>
      congrArg PCFTerm.lam <| rename_congr
        (fun _ v => by cases v with
          | here => rfl
          | there v => exact congrArg PCFVar.there (h v))
        body
  | .app f a => by simp only [rename]; rw [rename_congr h f, rename_congr h a]
  | .zero => rfl
  | .succ e => congrArg PCFTerm.succ (rename_congr h e)
  | .pred e => congrArg PCFTerm.pred (rename_congr h e)
  | .isZero e => congrArg PCFTerm.isZero (rename_congr h e)
  | .tt => rfl
  | .ff => rfl
  | .ifThenElse c t e => by
      simp only [rename]; rw [rename_congr h c, rename_congr h t, rename_congr h e]
  | .fix f => congrArg PCFTerm.fix (rename_congr h f)

/-- Lifting the identity renaming is pointwise equal to the identity renaming. -/
theorem liftRen_id {Γ : List PCFType} {σ : PCFType} :
    ∀ ⦃τ⦄ (v : PCFVar (σ :: Γ) τ), liftRen (idRen (Γ := Γ)) v = idRen v
  | _, .here => rfl
  | _, .there _ => rfl

/-- Renaming by the identity renaming leaves a term unchanged. -/
theorem rename_id {Γ : List PCFType} {τ : PCFType} :
    ∀ (e : PCFTerm Γ τ), rename idRen e = e
  | .var _ => rfl
  | .lam body => by
      change PCFTerm.lam (rename (liftRen idRen) body) = PCFTerm.lam body
      rw [rename_congr liftRen_id, rename_id]
  | .app f a => by simp [rename, rename_id]
  | .zero => rfl
  | .succ e => by simp [rename, rename_id]
  | .pred e => by simp [rename, rename_id]
  | .isZero e => by simp [rename, rename_id]
  | .tt => rfl
  | .ff => rfl
  | .ifThenElse c t e => by simp [rename, rename_id]
  | .fix f => by simp [rename, rename_id]

/-- Lifting commutes with renaming composition. -/
theorem liftRen_comp {Γ Δ Ξ : List PCFType} {σ : PCFType}
    (r₂ : Rename Δ Ξ) (r₁ : Rename Γ Δ) :
    ∀ ⦃τ⦄ (v : PCFVar (σ :: Γ) τ),
      liftRen (compRen r₂ r₁) v = compRen (liftRen r₂) (liftRen r₁) v
  | _, .here => rfl
  | _, .there _ => rfl

/-- Functoriality of `rename`: consecutive renamings fuse into `compRen`. -/
theorem rename_comp {Γ Δ Ξ : List PCFType} {τ : PCFType}
    (r₂ : Rename Δ Ξ) (r₁ : Rename Γ Δ) :
    ∀ (e : PCFTerm Γ τ), rename r₂ (rename r₁ e) = rename (compRen r₂ r₁) e
  | .var _ => rfl
  | .lam body => by
      change PCFTerm.lam (rename (liftRen r₂) (rename (liftRen r₁) body)) =
        PCFTerm.lam (rename (liftRen (compRen r₂ r₁)) body)
      rw [rename_comp, rename_congr (fun _ v => (liftRen_comp r₂ r₁ v).symm)]
  | .app f a => by simp [rename, rename_comp]
  | .zero => rfl
  | .succ e => by simp [rename, rename_comp]
  | .pred e => by simp [rename, rename_comp]
  | .isZero e => by simp [rename, rename_comp]
  | .tt => rfl
  | .ff => rfl
  | .ifThenElse c t e => by simp [rename, rename_comp]
  | .fix f => by simp [rename, rename_comp]

/-- Renaming a numeral yields the same numeral in the target context. -/
theorem rename_numeral {Γ Δ : List PCFType} (r : Rename Γ Δ) :
    ∀ (n : Nat), rename r (numeral n) = numeral n
  | 0 => rfl
  | n + 1 => congrArg PCFTerm.succ (rename_numeral r n)

/-- Renaming a boolean literal yields the same boolean literal in the target context. -/
theorem rename_boolTerm {Γ Δ : List PCFType} (r : Rename Γ Δ) :
    ∀ (b : Bool), rename r (boolTerm b) = boolTerm b
  | true => rfl
  | false => rfl

/-- Type-preserving parallel substitution mapping variables of `Γ` to terms in `Δ`. -/
abbrev Subst (Γ Δ : List PCFType) : Type :=
  ∀ ⦃τ : PCFType⦄, PCFVar Γ τ → PCFTerm Δ τ

/-- Identity substitution sending every variable to itself. -/
def idSubst {Γ : List PCFType} : Subst Γ Γ := fun _ v => .var v

/-- Extending a substitution with a term for the newly bound index-`0` variable. -/
def consSubst {Γ Δ : List PCFType} {σ : PCFType}
    (arg : PCFTerm Δ σ) (s : Subst Γ Δ) : Subst (σ :: Γ) Δ
  | _, .here => arg
  | _, .there v => s v

/-- Lifting a parallel substitution underneath a binder of type `σ`. -/
def liftSubst {Γ Δ : List PCFType} {σ : PCFType} (s : Subst Γ Δ) : Subst (σ :: Γ) (σ :: Δ)
  | _, .here => .var .here
  | _, .there v => weaken (s v)

/-- Capture-avoiding parallel substitution on PCF terms. -/
def subst {Γ Δ : List PCFType} {τ : PCFType} (s : Subst Γ Δ) : PCFTerm Γ τ → PCFTerm Δ τ
  | .var v => s v
  | .lam body => .lam (subst (liftSubst s) body)
  | .app f a => .app (subst s f) (subst s a)
  | .zero => .zero
  | .succ e => .succ (subst s e)
  | .pred e => .pred (subst s e)
  | .isZero e => .isZero (subst s e)
  | .tt => .tt
  | .ff => .ff
  | .ifThenElse c t e => .ifThenElse (subst s c) (subst s t) (subst s e)
  | .fix f => .fix (subst s f)

/-- Single-variable substitution replacing variable `0` of `body` with `arg`. -/
def subst1 {Γ : List PCFType} {σ τ : PCFType}
    (arg : PCFTerm Γ σ) (body : PCFTerm (σ :: Γ) τ) : PCFTerm Γ τ :=
  subst (consSubst arg idSubst) body

/-- Composition of parallel substitutions: `(compSubst s₂ s₁) v = subst s₂ (s₁ v)`. -/
def compSubst {Γ Δ Ξ : List PCFType} (s₂ : Subst Δ Ξ) (s₁ : Subst Γ Δ) : Subst Γ Ξ :=
  fun _ v => subst s₂ (s₁ v)

/-- Pointwise extensionality for `subst`. -/
theorem subst_congr {Γ Δ : List PCFType} {τ : PCFType} {s₁ s₂ : Subst Γ Δ}
    (h : ∀ ⦃σ⦄ (v : PCFVar Γ σ), s₁ v = s₂ v) :
    ∀ (e : PCFTerm Γ τ), subst s₁ e = subst s₂ e
  | .var v => h v
  | .lam body =>
      congrArg PCFTerm.lam <| subst_congr
        (fun _ v => by cases v with
          | here => rfl
          | there v => exact congrArg weaken (h v))
        body
  | .app f a => by simp only [subst]; rw [subst_congr h f, subst_congr h a]
  | .zero => rfl
  | .succ e => congrArg PCFTerm.succ (subst_congr h e)
  | .pred e => congrArg PCFTerm.pred (subst_congr h e)
  | .isZero e => congrArg PCFTerm.isZero (subst_congr h e)
  | .tt => rfl
  | .ff => rfl
  | .ifThenElse c t e => by
      simp only [subst]; rw [subst_congr h c, subst_congr h t, subst_congr h e]
  | .fix f => congrArg PCFTerm.fix (subst_congr h f)

/-- Lifting the identity substitution is pointwise equal to `idSubst`. -/
theorem liftSubst_id {Γ : List PCFType} {σ : PCFType} :
    ∀ ⦃τ⦄ (v : PCFVar (σ :: Γ) τ), liftSubst (idSubst (Γ := Γ)) v = idSubst v
  | _, .here => rfl
  | _, .there _ => rfl

/-- Applying the identity substitution leaves any term unchanged. -/
theorem subst_id {Γ : List PCFType} {τ : PCFType} :
    ∀ (e : PCFTerm Γ τ), subst idSubst e = e
  | .var _ => rfl
  | .lam body => by
      change PCFTerm.lam (subst (liftSubst idSubst) body) = PCFTerm.lam body
      rw [subst_congr liftSubst_id, subst_id]
  | .app f a => by simp [subst, subst_id]
  | .zero => rfl
  | .succ e => by simp [subst, subst_id]
  | .pred e => by simp [subst, subst_id]
  | .isZero e => by simp [subst, subst_id]
  | .tt => rfl
  | .ff => rfl
  | .ifThenElse c t e => by simp [subst, subst_id]
  | .fix f => by simp [subst, subst_id]

/-- Substitution after renaming fuses into a single substitution. -/
theorem subst_rename {Γ Δ Ξ : List PCFType} {τ : PCFType}
    (s : Subst Δ Ξ) (r : Rename Γ Δ) :
    ∀ (e : PCFTerm Γ τ), subst s (rename r e) = subst (fun _ v => s (r v)) e
  | .var _ => rfl
  | .lam body => by
      change PCFTerm.lam (subst (liftSubst s) (rename (liftRen r) body)) =
        PCFTerm.lam (subst (liftSubst (fun _ v => s (r v))) body)
      rw [subst_rename]
      refine congrArg PCFTerm.lam (subst_congr ?_ body)
      intro _ v
      cases v with
      | here => rfl
      | there v => rfl
  | .app f a => by simp [rename, subst, subst_rename]
  | .zero => rfl
  | .succ e => by simp [rename, subst, subst_rename]
  | .pred e => by simp [rename, subst, subst_rename]
  | .isZero e => by simp [rename, subst, subst_rename]
  | .tt => rfl
  | .ff => rfl
  | .ifThenElse c t e => by simp [rename, subst, subst_rename]
  | .fix f => by simp [rename, subst, subst_rename]

/-- Renaming after substitution fuses into a single substitution. -/
theorem rename_subst {Γ Δ Ξ : List PCFType} {τ : PCFType}
    (r : Rename Δ Ξ) (s : Subst Γ Δ) :
    ∀ (e : PCFTerm Γ τ), rename r (subst s e) = subst (fun _ v => rename r (s v)) e
  | .var _ => rfl
  | .lam body => by
      change PCFTerm.lam (rename (liftRen r) (subst (liftSubst s) body)) =
        PCFTerm.lam (subst (liftSubst (fun _ v => rename r (s v))) body)
      rw [rename_subst]
      refine congrArg PCFTerm.lam (subst_congr ?_ body)
      intro _ v
      cases v with
      | here => rfl
      | there v =>
          change rename (liftRen r) (weaken (s v)) = weaken (rename r (s v))
          simp [weaken, rename_comp]
          rfl
  | .app f a => by simp [rename, subst, rename_subst]
  | .zero => rfl
  | .succ e => by simp [rename, subst, rename_subst]
  | .pred e => by simp [rename, subst, rename_subst]
  | .isZero e => by simp [rename, subst, rename_subst]
  | .tt => rfl
  | .ff => rfl
  | .ifThenElse c t e => by simp [rename, subst, rename_subst]
  | .fix f => by simp [rename, subst, rename_subst]

/-- Parallel substitution composition: consecutive substitutions fuse via `compSubst`. -/
theorem subst_comp {Γ Δ Ξ : List PCFType} {τ : PCFType}
    (s₂ : Subst Δ Ξ) (s₁ : Subst Γ Δ) :
    ∀ (e : PCFTerm Γ τ), subst s₂ (subst s₁ e) = subst (compSubst s₂ s₁) e
  | .var _ => rfl
  | .lam body => by
      change PCFTerm.lam (subst (liftSubst s₂) (subst (liftSubst s₁) body)) =
        PCFTerm.lam (subst (liftSubst (compSubst s₂ s₁)) body)
      rw [subst_comp]
      refine congrArg PCFTerm.lam (subst_congr ?_ body)
      intro _ v
      cases v with
      | here => rfl
      | there v =>
          change subst (liftSubst s₂) (weaken (s₁ v)) = weaken (subst s₂ (s₁ v))
          rw [weaken, subst_rename, weaken, rename_subst]
          rfl
  | .app f a => by simp [subst, subst_comp]
  | .zero => rfl
  | .succ e => by simp [subst, subst_comp]
  | .pred e => by simp [subst, subst_comp]
  | .isZero e => by simp [subst, subst_comp]
  | .tt => rfl
  | .ff => rfl
  | .ifThenElse c t e => by simp [subst, subst_comp]
  | .fix f => by simp [subst, subst_comp]

/-- Substituting `arg` into a body after applying `liftSubst s` equals substituting `consSubst arg s`. -/
theorem subst1_subst_lift {Γ Δ : List PCFType} {σ τ : PCFType}
    (arg : PCFTerm Δ σ) (s : Subst Γ Δ) (body : PCFTerm (σ :: Γ) τ) :
    subst1 arg (subst (liftSubst s) body) = subst (consSubst arg s) body := by
  unfold subst1
  rw [subst_comp]
  refine subst_congr ?_ body
  intro _ v
  cases v with
  | here => rfl
  | there v =>
      change subst (consSubst arg idSubst) (weaken (s v)) = s v
      rw [weaken, subst_rename]
      exact subst_id (s v)

/-- Substituting into a numeral leaves it unchanged. -/
theorem subst_numeral {Γ Δ : List PCFType} (s : Subst Γ Δ) :
    ∀ (n : Nat), subst s (numeral n) = numeral n
  | 0 => rfl
  | n + 1 => congrArg PCFTerm.succ (subst_numeral s n)

/-- Substituting into a boolean literal leaves it unchanged. -/
theorem subst_boolTerm {Γ Δ : List PCFType} (s : Subst Γ Δ) :
    ∀ (b : Bool), subst s (boolTerm b) = boolTerm b
  | true => rfl
  | false => rfl

/-- The unique substitution out of the empty context `[]` into any context `Δ`. -/
def emptySubst {Δ : List PCFType} : Subst [] Δ := fun _ v => nomatch v

/-- On closed terms, `emptySubst` into `[]` is the identity. -/
theorem subst_empty_eq_self {τ : PCFType} (e : PCFTerm [] τ) :
    subst (emptySubst (Δ := [])) e = e := by
  have h : ∀ ⦃σ⦄ (v : PCFVar [] σ), emptySubst (Δ := []) v = idSubst v := fun _ v => nomatch v
  rw [subst_congr h, subst_id]

/-! ## Section 2: Multi-Hole Typed Syntactic Contexts -/

/-- A general typed syntactic PCF context `PCFContext Γ₀ τ₀ Γ τ` with arbitrary (possibly multiple
or binder-nested) holes expecting a term of type `τ₀` in context `Γ₀`, producing a term of type
`τ` in context `Γ`. -/
inductive PCFContext (Γ₀ : List PCFType) (τ₀ : PCFType) : List PCFType → PCFType → Type
  -- A context hole at context `Γ₀` and type `τ₀`.
  | hole : PCFContext Γ₀ τ₀ Γ₀ τ₀
  -- A variable reference.
  | var {Γ : List PCFType} {τ : PCFType} : PCFVar Γ τ → PCFContext Γ₀ τ₀ Γ τ
  -- A lambda abstraction wrapping a subcontext.
  | lam {Γ : List PCFType} {σ τ : PCFType} :
      PCFContext Γ₀ τ₀ (σ :: Γ) τ → PCFContext Γ₀ τ₀ Γ (σ ⇒ τ)
  -- An application of two subcontexts.
  | app {Γ : List PCFType} {σ τ : PCFType} :
      PCFContext Γ₀ τ₀ Γ (σ ⇒ τ) → PCFContext Γ₀ τ₀ Γ σ → PCFContext Γ₀ τ₀ Γ τ
  -- Natural-number constant `0`.
  | zero {Γ : List PCFType} : PCFContext Γ₀ τ₀ Γ .nat
  -- Successor context.
  | succ {Γ : List PCFType} : PCFContext Γ₀ τ₀ Γ .nat → PCFContext Γ₀ τ₀ Γ .nat
  -- Predecessor context.
  | pred {Γ : List PCFType} : PCFContext Γ₀ τ₀ Γ .nat → PCFContext Γ₀ τ₀ Γ .nat
  -- Zero-test context.
  | isZero {Γ : List PCFType} : PCFContext Γ₀ τ₀ Γ .nat → PCFContext Γ₀ τ₀ Γ .bool
  -- Boolean constant `true`.
  | tt {Γ : List PCFType} : PCFContext Γ₀ τ₀ Γ .bool
  -- Boolean constant `false`.
  | ff {Γ : List PCFType} : PCFContext Γ₀ τ₀ Γ .bool
  -- Conditional context.
  | ifThenElse {Γ : List PCFType} {τ : PCFType} :
      PCFContext Γ₀ τ₀ Γ .bool → PCFContext Γ₀ τ₀ Γ τ →
      PCFContext Γ₀ τ₀ Γ τ → PCFContext Γ₀ τ₀ Γ τ
  -- Fixed-point context.
  | fix {Γ : List PCFType} {τ : PCFType} :
      PCFContext Γ₀ τ₀ Γ (τ ⇒ τ) → PCFContext Γ₀ τ₀ Γ τ

/-- Plug a term `e : PCFTerm Γ₀ τ₀` into every hole of `C : PCFContext Γ₀ τ₀ Γ τ`. -/
def plug {Γ₀ : List PCFType} {τ₀ : PCFType} {Γ : List PCFType} {τ : PCFType} :
    PCFContext Γ₀ τ₀ Γ τ → PCFTerm Γ₀ τ₀ → PCFTerm Γ τ
  | .hole, e => e
  | .var v, _ => .var v
  | .lam C, e => .lam (plug C e)
  | .app C₁ C₂, e => .app (plug C₁ e) (plug C₂ e)
  | .zero, _ => .zero
  | .succ C, e => .succ (plug C e)
  | .pred C, e => .pred (plug C e)
  | .isZero C, e => .isZero (plug C e)
  | .tt, _ => .tt
  | .ff, _ => .ff
  | .ifThenElse Cc Ct Ce, e => .ifThenElse (plug Cc e) (plug Ct e) (plug Ce e)
  | .fix C, e => .fix (plug C e)

/-! ## Section 3: Call-by-Name Small-Step Operational Semantics -/

/-- Canonical values of closed PCF terms: abstractions, numerals (`zero` / `succ v`), and booleans. -/
inductive IsValue : {τ : PCFType} → PCFTerm [] τ → Prop
  -- Every closed lambda abstraction is a value.
  | lam {σ τ : PCFType} (body : PCFTerm [σ] τ) : IsValue (.lam body)
  -- `0` is a numeral value.
  | zero : IsValue .zero
  -- Successor of a numeral value is a numeral value.
  | succ {v : PCFTerm [] .nat} : IsValue v → IsValue (.succ v)
  -- Boolean `true` is a value.
  | tt : IsValue .tt
  -- Boolean `false` is a value.
  | ff : IsValue .ff

/-- Every numeral `numeral n` is a PCF value. -/
theorem isValue_numeral : ∀ n : Nat, IsValue (numeral (Γ := []) n)
  | 0 => .zero
  | n + 1 => .succ (isValue_numeral n)

/-- Every boolean literal `boolTerm b` is a PCF value. -/
theorem isValue_boolTerm : ∀ b : Bool, IsValue (boolTerm (Γ := []) b)
  | true => .tt
  | false => .ff

/-- Canonical forms at type `.nat`: every closed value of type `.nat` is `numeral n` for some `n`. -/
theorem nat_value_eq_numeral :
    ∀ {v : PCFTerm [] .nat}, IsValue v → ∃ n : Nat, v = numeral n
  | .zero, .zero => ⟨0, rfl⟩
  | .succ v, .succ hv =>
      let ⟨n, hn⟩ := nat_value_eq_numeral hv
      ⟨n + 1, congrArg PCFTerm.succ hn⟩

/-- Canonical forms at type `.bool`: every closed value of type `.bool` is `tt` or `ff`. -/
theorem bool_value_cases :
    ∀ {v : PCFTerm [] .bool}, IsValue v → v = .tt ∨ v = .ff
  | .tt, .tt => Or.inl rfl
  | .ff, .ff => Or.inr rfl

/-- Canonical forms at arrow type `σ ⇒ τ`: every closed value is a lambda abstraction. -/
theorem arr_value_cases {σ τ : PCFType} :
    ∀ {v : PCFTerm [] (σ ⇒ τ)}, IsValue v → ∃ body, v = .lam body
  | .lam body, .lam _ => ⟨body, rfl⟩

/-- Small-step call-by-name operational reduction `PCFStep e e'` (`e ⟶ e'`) on closed PCF terms. -/
inductive PCFStep : {τ : PCFType} → PCFTerm [] τ → PCFTerm [] τ → Prop
  -- Reduce the function position of an application.
  | appL {σ τ : PCFType} {f f' : PCFTerm [] (σ ⇒ τ)} {a : PCFTerm [] σ} :
      PCFStep f f' → PCFStep (.app f a) (.app f' a)
  -- Call-by-name `β`-reduction (substituting unevaluated argument `a`).
  | appBeta {σ τ : PCFType} (body : PCFTerm [σ] τ) (a : PCFTerm [] σ) :
      PCFStep (.app (.lam body) a) (subst1 a body)
  -- Reduce the argument of `succ`.
  | succCong {e e' : PCFTerm [] .nat} :
      PCFStep e e' → PCFStep (.succ e) (.succ e')
  -- Reduce the argument of `pred`.
  | predCong {e e' : PCFTerm [] .nat} :
      PCFStep e e' → PCFStep (.pred e) (.pred e')
  -- Predecessor of `0` evaluates to `0`.
  | predZero : PCFStep (.pred .zero) .zero
  -- Predecessor of a numeral value `succ v` returns `v`.
  | predSucc {v : PCFTerm [] .nat} :
      IsValue v → PCFStep (.pred (.succ v)) v
  -- Reduce the argument of `isZero`.
  | isZeroCong {e e' : PCFTerm [] .nat} :
      PCFStep e e' → PCFStep (.isZero e) (.isZero e')
  -- Zero-test on `0` returns `tt`.
  | isZeroZero : PCFStep (.isZero .zero) .tt
  -- Zero-test on a numeral value `succ v` returns `ff`.
  | isZeroSucc {v : PCFTerm [] .nat} :
      IsValue v → PCFStep (.isZero (.succ v)) .ff
  -- Reduce the condition of `ifThenElse`.
  | ifCong {τ : PCFType} {c c' : PCFTerm [] .bool} {t e : PCFTerm [] τ} :
      PCFStep c c' → PCFStep (.ifThenElse c t e) (.ifThenElse c' t e)
  -- Conditional with `tt` takes the then-branch.
  | ifTrue {τ : PCFType} (t e : PCFTerm [] τ) :
      PCFStep (.ifThenElse .tt t e) t
  -- Conditional with `ff` takes the else-branch.
  | ifFalse {τ : PCFType} (t e : PCFTerm [] τ) :
      PCFStep (.ifThenElse .ff t e) e
  -- Unfolding Plotkin's fixed-point combinator: `fix f ⟶ f (fix f)`.
  | fixUnfold {τ : PCFType} (f : PCFTerm [] (τ ⇒ τ)) :
      PCFStep (.fix f) (.app f (.fix f))

/-- Values are irreducible under `PCFStep`. -/
theorem isValue_not_step {τ : PCFType} :
    ∀ {e e' : PCFTerm [] τ}, IsValue e → ¬ PCFStep e e'
  | _, _, .lam _, h => nomatch h
  | _, _, .zero, h => nomatch h
  | _, _, .succ hv, .succCong h => isValue_not_step hv h
  | _, _, .tt, h => nomatch h
  | _, _, .ff, h => nomatch h

/-- Determinism of call-by-name small-step PCF reduction. -/
theorem pcfStep_det {τ : PCFType} :
    ∀ {e e₁ e₂ : PCFTerm [] τ}, PCFStep e e₁ → PCFStep e e₂ → e₁ = e₂
  | _, _, _, .appL h₁, .appL h₂ => congrArg (fun x => PCFTerm.app x _) (pcfStep_det h₁ h₂)
  | _, _, _, .appL h₁, .appBeta _ _ => (isValue_not_step (.lam _) h₁).elim
  | _, _, _, .appBeta _ _, .appL h₂ => (isValue_not_step (.lam _) h₂).elim
  | _, _, _, .appBeta _ _, .appBeta _ _ => rfl
  | _, _, _, .succCong h₁, .succCong h₂ => congrArg PCFTerm.succ (pcfStep_det h₁ h₂)
  | _, _, _, .predCong h₁, .predCong h₂ => congrArg PCFTerm.pred (pcfStep_det h₁ h₂)
  | _, _, _, .predCong h₁, .predZero => (isValue_not_step .zero h₁).elim
  | _, _, _, .predCong h₁, .predSucc hv => (isValue_not_step (.succ hv) h₁).elim
  | _, _, _, .predZero, .predCong h₂ => (isValue_not_step .zero h₂).elim
  | _, _, _, .predZero, .predZero => rfl
  | _, _, _, .predSucc hv, .predCong h₂ => (isValue_not_step (.succ hv) h₂).elim
  | _, _, _, .predSucc _, .predSucc _ => rfl
  | _, _, _, .isZeroCong h₁, .isZeroCong h₂ => congrArg PCFTerm.isZero (pcfStep_det h₁ h₂)
  | _, _, _, .isZeroCong h₁, .isZeroZero => (isValue_not_step .zero h₁).elim
  | _, _, _, .isZeroCong h₁, .isZeroSucc hv => (isValue_not_step (.succ hv) h₁).elim
  | _, _, _, .isZeroZero, .isZeroCong h₂ => (isValue_not_step .zero h₂).elim
  | _, _, _, .isZeroZero, .isZeroZero => rfl
  | _, _, _, .isZeroSucc hv, .isZeroCong h₂ => (isValue_not_step (.succ hv) h₂).elim
  | _, _, _, .isZeroSucc _, .isZeroSucc _ => rfl
  | _, _, _, .ifCong h₁, .ifCong h₂ =>
      congrArg (fun x => PCFTerm.ifThenElse x _ _) (pcfStep_det h₁ h₂)
  | _, _, _, .ifCong h₁, .ifTrue _ _ => (isValue_not_step .tt h₁).elim
  | _, _, _, .ifCong h₁, .ifFalse _ _ => (isValue_not_step .ff h₁).elim
  | _, _, _, .ifTrue _ _, .ifCong h₂ => (isValue_not_step .tt h₂).elim
  | _, _, _, .ifTrue _ _, .ifTrue _ _ => rfl
  | _, _, _, .ifFalse _ _, .ifCong h₂ => (isValue_not_step .ff h₂).elim
  | _, _, _, .ifFalse _ _, .ifFalse _ _ => rfl
  | _, _, _, .fixUnfold _, .fixUnfold _ => rfl

/-- Progress for closed PCF terms: every closed term is either a value or takes a step. -/
theorem pcf_progress : ∀ {τ : PCFType} (e : PCFTerm [] τ), IsValue e ∨ ∃ e', PCFStep e e'
  | _, .var v => nomatch v
  | _, .lam body => Or.inl (.lam body)
  | _, .zero => Or.inl .zero
  | _, .tt => Or.inl .tt
  | _, .ff => Or.inl .ff
  | _, .succ e =>
      match pcf_progress e with
      | Or.inl hv => Or.inl (.succ hv)
      | Or.inr ⟨e', h⟩ => Or.inr ⟨.succ e', .succCong h⟩
  | _, .pred e =>
      match pcf_progress e with
      | Or.inl hv =>
          match e, hv with
          | .zero, .zero => Or.inr ⟨.zero, .predZero⟩
          | .succ v, .succ hv' => Or.inr ⟨v, .predSucc hv'⟩
      | Or.inr ⟨e', h⟩ => Or.inr ⟨.pred e', .predCong h⟩
  | _, .isZero e =>
      match pcf_progress e with
      | Or.inl hv =>
          match e, hv with
          | .zero, .zero => Or.inr ⟨.tt, .isZeroZero⟩
          | .succ v, .succ hv' => Or.inr ⟨.ff, .isZeroSucc hv'⟩
      | Or.inr ⟨e', h⟩ => Or.inr ⟨.isZero e', .isZeroCong h⟩
  | _, .ifThenElse c t e =>
      match pcf_progress c with
      | Or.inl hv =>
          match c, hv with
          | .tt, .tt => Or.inr ⟨t, .ifTrue t e⟩
          | .ff, .ff => Or.inr ⟨e, .ifFalse t e⟩
      | Or.inr ⟨c', h⟩ => Or.inr ⟨.ifThenElse c' t e, .ifCong h⟩
  | _, .app f a =>
      match pcf_progress f with
      | Or.inl hv =>
          match f, hv with
          | .lam body, .lam _ => Or.inr ⟨subst1 a body, .appBeta body a⟩
      | Or.inr ⟨f', h⟩ => Or.inr ⟨.app f' a, .appL h⟩
  | _, .fix f => Or.inr ⟨.app f (.fix f), .fixUnfold f⟩

/-- Reflexive-transitive closure `PCFRedStar e e'` (`e ⟶* e'`) of `PCFStep`. -/
inductive PCFRedStar : {τ : PCFType} → PCFTerm [] τ → PCFTerm [] τ → Prop
  -- Zero reduction steps.
  | refl {τ : PCFType} (e : PCFTerm [] τ) : PCFRedStar e e
  -- Prepending a single reduction step.
  | step {τ : PCFType} {e₁ e₂ e₃ : PCFTerm [] τ} :
      PCFStep e₁ e₂ → PCFRedStar e₂ e₃ → PCFRedStar e₁ e₃

/-- Transitivity of multi-step PCF reduction. -/
theorem pcfRedStar_trans {τ : PCFType} {e₁ e₂ e₃ : PCFTerm [] τ}
    (h₁ : PCFRedStar e₁ e₂) (h₂ : PCFRedStar e₂ e₃) : PCFRedStar e₁ e₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- A single step embeds into multi-step reduction. -/
theorem pcfRedStar_single {τ : PCFType} {e₁ e₂ : PCFTerm [] τ} (h : PCFStep e₁ e₂) :
    PCFRedStar e₁ e₂ :=
  .step h (.refl _)

/-- Congruence of multi-step reduction under `succ`. -/
theorem pcfRedStar_succ {e e' : PCFTerm [] .nat} (h : PCFRedStar e e') :
    PCFRedStar (.succ e) (.succ e') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.succCong hs) ih

/-- Congruence of multi-step reduction under `pred`. -/
theorem pcfRedStar_pred {e e' : PCFTerm [] .nat} (h : PCFRedStar e e') :
    PCFRedStar (.pred e) (.pred e') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.predCong hs) ih

/-- Congruence of multi-step reduction under `isZero`. -/
theorem pcfRedStar_isZero {e e' : PCFTerm [] .nat} (h : PCFRedStar e e') :
    PCFRedStar (.isZero e) (.isZero e') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.isZeroCong hs) ih

/-- Congruence of multi-step reduction in the condition of `ifThenElse`. -/
theorem pcfRedStar_ifCong {τ : PCFType} {c c' : PCFTerm [] .bool} {t e : PCFTerm [] τ}
    (h : PCFRedStar c c') : PCFRedStar (.ifThenElse c t e) (.ifThenElse c' t e) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.ifCong hs) ih

/-- Congruence of multi-step reduction in the function position of `app`. -/
theorem pcfRedStar_appL {σ τ : PCFType} {f f' : PCFTerm [] (σ ⇒ τ)} {a : PCFTerm [] σ}
    (h : PCFRedStar f f') : PCFRedStar (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.appL hs) ih

/-- Values reduce only to themselves under `PCFRedStar`. -/
theorem pcfRedStar_of_isValue {τ : PCFType} {v e : PCFTerm [] τ}
    (hv : IsValue v) (h : PCFRedStar v e) : v = e := by
  cases h with
  | refl => rfl
  | step hs _ => exact (isValue_not_step hv hs).elim

/-- Determinism of evaluation to values: if `e` reduces to two values `v₁` and `v₂`, then `v₁ = v₂`. -/
theorem pcfRedStar_value_unique {τ : PCFType} {e v₁ v₂ : PCFTerm [] τ}
    (h₁ : PCFRedStar e v₁) (hv₁ : IsValue v₁)
    (h₂ : PCFRedStar e v₂) (hv₂ : IsValue v₂) : v₁ = v₂ := by
  induction h₁ with
  | refl => exact pcfRedStar_of_isValue hv₁ h₂
  | step hs₁ _ ih =>
      cases h₂ with
      | refl => exact (isValue_not_step hv₂ hs₁).elim
      | step hs₂ h₂' =>
          cases pcfStep_det hs₁ hs₂
          exact ih hv₁ h₂'

/-- Operational contextual equivalence (observational congruence) in PCF: two terms `e₁, e₂ :
PCFTerm Γ τ` are contextually equivalent iff plugging them into any ground-type context `C`
(of type `.nat` or `.bool`) yields the exact same terminating ground values. -/
def ContextEquiv {Γ : List PCFType} {τ : PCFType} (e₁ e₂ : PCFTerm Γ τ) : Prop :=
  (∀ (C : PCFContext Γ τ [] .nat) (n : Nat),
    PCFRedStar (plug C e₁) (numeral n) ↔ PCFRedStar (plug C e₂) (numeral n)) ∧
  (∀ (C : PCFContext Γ τ [] .bool) (b : Bool),
    PCFRedStar (plug C e₁) (boolTerm b) ↔ PCFRedStar (plug C e₂) (boolTerm b))

/-- Reflexivity of `ContextEquiv`. -/
theorem contextEquiv_refl {Γ : List PCFType} {τ : PCFType} (e : PCFTerm Γ τ) :
    ContextEquiv e e :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Symmetry of `ContextEquiv`. -/
theorem contextEquiv_symm {Γ : List PCFType} {τ : PCFType} {e₁ e₂ : PCFTerm Γ τ}
    (h : ContextEquiv e₁ e₂) : ContextEquiv e₂ e₁ :=
  ⟨fun C n => (h.1 C n).symm, fun C b => (h.2 C b).symm⟩

/-- Transitivity of `ContextEquiv`. -/
theorem contextEquiv_trans {Γ : List PCFType} {τ : PCFType} {e₁ e₂ e₃ : PCFTerm Γ τ}
    (h₁ : ContextEquiv e₁ e₂) (h₂ : ContextEquiv e₂ e₃) : ContextEquiv e₁ e₃ :=
  ⟨fun C n => (h₁.1 C n).trans (h₂.1 C n), fun C b => (h₁.2 C b).trans (h₂.2 C b)⟩

/-! ## Section 4: Scott Pointed `ω`-CPOs, Continuous Functions, and Kleene Fixed Points -/

/-- A pointed `ω`-complete partial order (`ω`-CPO): a partial order `le` with a least element `bot`
and least upper bounds `lub` for all monotone `ω`-chains. -/
class OmegaCPO (α : Type) where
  -- Domain information order `x ⊑ y`.
  le : α → α → Prop
  -- Reflexivity of `le`.
  le_refl : ∀ x : α, le x x
  -- Transitivity of `le`.
  le_trans : ∀ ⦃x y z : α⦄, le x y → le y z → le x z
  -- Antisymmetry of `le`.
  le_antisymm : ∀ ⦃x y : α⦄, le x y → le y x → x = y
  -- Least element `⊥`.
  bot : α
  -- `bot` lies below every element.
  bot_le : ∀ x : α, le bot x
  -- Least upper bound of any monotone `ω`-chain `f : Nat → α`.
  lub : (f : Nat → α) → (∀ ⦃i j : Nat⦄, i ≤ j → le (f i) (f j)) → α
  -- Upper-bound property of `lub`.
  le_lub : ∀ (f : Nat → α) (hf : ∀ ⦃i j : Nat⦄, i ≤ j → le (f i) (f j)) (n : Nat),
    le (f n) (lub f hf)
  -- Leastness of `lub` among upper bounds.
  lub_le : ∀ (f : Nat → α) (hf : ∀ ⦃i j : Nat⦄, i ≤ j → le (f i) (f j)) (y : α),
    (∀ n, le (f n) y) → le (lub f hf) y

-- Information-order infix notation `x ⊑ y` for `OmegaCPO.le`.
scoped infix:50 " ⊑ " => OmegaCPO.le

/-- Least upper bound of a constant `ω`-chain equals that constant. -/
theorem omegaCPO_lub_const {α : Type} [OmegaCPO α] (x : α) :
    OmegaCPO.lub (fun _ : Nat => x) (fun _ _ _ => OmegaCPO.le_refl x) = x :=
  OmegaCPO.le_antisymm
    (OmegaCPO.lub_le (fun _ => x) (fun _ _ _ => OmegaCPO.le_refl x) x
      (fun _ => OmegaCPO.le_refl x))
    (OmegaCPO.le_lub (fun _ => x) (fun _ _ _ => OmegaCPO.le_refl x) 0)

/-- Monotonicity of `lub`: pointwise-ordered chains have ordered least upper bounds. -/
theorem omegaCPO_lub_mono {α : Type} [OmegaCPO α]
    {f g : Nat → α} (hf : ∀ ⦃i j : Nat⦄, i ≤ j → f i ⊑ f j)
    (hg : ∀ ⦃i j : Nat⦄, i ≤ j → g i ⊑ g j) (hfg : ∀ n, f n ⊑ g n) :
    OmegaCPO.lub f hf ⊑ OmegaCPO.lub g hg :=
  OmegaCPO.lub_le f hf _ (fun n => OmegaCPO.le_trans (hfg n) (OmegaCPO.le_lub g hg n))

instance instOmegaCPOPUnit : OmegaCPO PUnit where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  le_antisymm _ _ _ _ := rfl
  bot := PUnit.unit
  bot_le _ := trivial
  lub _ _ := PUnit.unit
  le_lub _ _ _ := trivial
  lub_le _ _ _ _ := trivial

instance instOmegaCPOProd {α β : Type} [OmegaCPO α] [OmegaCPO β] : OmegaCPO (α × β) where
  le p q := p.1 ⊑ q.1 ∧ p.2 ⊑ q.2
  le_refl p := ⟨OmegaCPO.le_refl p.1, OmegaCPO.le_refl p.2⟩
  le_trans _ _ _ hpq hqr :=
    ⟨OmegaCPO.le_trans hpq.1 hqr.1, OmegaCPO.le_trans hpq.2 hqr.2⟩
  le_antisymm _ _ hpq hqp :=
    Prod.ext (OmegaCPO.le_antisymm hpq.1 hqp.1) (OmegaCPO.le_antisymm hpq.2 hqp.2)
  bot := (OmegaCPO.bot, OmegaCPO.bot)
  bot_le p := ⟨OmegaCPO.bot_le p.1, OmegaCPO.bot_le p.2⟩
  lub f hf :=
    (OmegaCPO.lub (fun n => (f n).1) (fun _ _ h => (hf h).1),
     OmegaCPO.lub (fun n => (f n).2) (fun _ _ h => (hf h).2))
  le_lub f hf n :=
    ⟨OmegaCPO.le_lub (fun k => (f k).1) (fun _ _ h => (hf h).1) n,
     OmegaCPO.le_lub (fun k => (f k).2) (fun _ _ h => (hf h).2) n⟩
  lub_le f hf y hy :=
    ⟨OmegaCPO.lub_le (fun k => (f k).1) (fun _ _ h => (hf h).1) y.1 (fun n => (hy n).1),
     OmegaCPO.lub_le (fun k => (f k).2) (fun _ _ h => (hf h).2) y.2 (fun n => (hy n).2)⟩

/-- Componentwise characterization of the product `ω`-CPO order. -/
theorem prod_le_iff {α β : Type} [OmegaCPO α] [OmegaCPO β] {p q : α × β} :
    p ⊑ q ↔ p.1 ⊑ q.1 ∧ p.2 ⊑ q.2 :=
  Iff.rfl

/-- Flat domain information order on `Option α`: `none` is below every element, and `some a`
is related only to itself. -/
def FlatLe {α : Type} (x y : Option α) : Prop :=
  x = none ∨ x = y

/-- Non-bottom elements in a flat domain are maximal. -/
theorem flatLe_some_eq {α : Type} {a : α} {y : Option α} (h : FlatLe (some a) y) :
    y = some a := by
  rcases h with h | h
  · cases h
  · exact h.symm

/-- Any two defined entries in a flat monotone `ω`-chain agree. -/
theorem flatChain_some_eq {α : Type} {f : Nat → Option α}
    (hf : ∀ ⦃i j : Nat⦄, i ≤ j → FlatLe (f i) (f j))
    {i j : Nat} {a b : α} (hi : f i = some a) (hj : f j = some b) : a = b := by
  have h1 : FlatLe (some a) (f (max i j)) := by
    rw [← hi]; exact hf (Nat.le_max_left i j)
  have h2 : FlatLe (some b) (f (max i j)) := by
    rw [← hj]; exact hf (Nat.le_max_right i j)
  have eq1 := flatLe_some_eq h1
  have eq2 := flatLe_some_eq h2
  rw [eq1] at eq2
  exact Option.some.inj eq2

/-- Classical least upper bound of a monotone `ω`-chain in the flat domain `Option α`. -/
noncomputable def flatLub {α : Type} (f : Nat → Option α) : Option α :=
  @dite _ (∃ n, (f n).isSome = true) (Classical.propDecidable _)
    (fun h => f (Classical.choose h)) (fun _ => none)

/-- Unfolding `flatLub` when the chain has a defined entry. -/
theorem flatLub_eq_of_exists {α : Type} {f : Nat → Option α}
    (hex : ∃ n, (f n).isSome = true) :
    flatLub f = f (Classical.choose hex) := by
  unfold flatLub
  exact dite_eq_left hex

/-- Unfolding `flatLub` when every entry of the chain is `none`. -/
theorem flatLub_eq_none_of_not_exists {α : Type} {f : Nat → Option α}
    (hno : ¬ ∃ n, (f n).isSome = true) :
    flatLub f = none := by
  unfold flatLub
  exact dite_eq_right hno

noncomputable instance instOmegaCPOOption {α : Type} : OmegaCPO (Option α) where
  le := FlatLe
  le_refl _ := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact hyz
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl
    · rcases hyx with rfl | h
      · rfl
      · exact h.symm
    · rfl
  bot := none
  bot_le _ := Or.inl rfl
  lub f _ := flatLub f
  le_lub f hf n := by
    cases hn : f n with
    | none => exact Or.inl rfl
    | some a =>
        have hex : ∃ k, (f k).isSome = true := ⟨n, by simp [hn]⟩
        rw [flatLub_eq_of_exists hex]
        have hch := Classical.choose_spec hex
        cases hc : f (Classical.choose hex) with
        | none => simp [hc] at hch
        | some b =>
            have hab := flatChain_some_eq hf hn hc
            subst hab
            exact Or.inr rfl
  lub_le f _ y hy := by
    by_cases hex : ∃ k, (f k).isSome = true
    · rw [flatLub_eq_of_exists hex]
      exact hy _
    · rw [flatLub_eq_none_of_not_exists hex]
      exact Or.inl rfl

/-- Compactness of flat domains: the least upper bound of a chain equals `some a` iff some
finite stage of the chain already equals `some a`. -/
theorem flatLub_eq_some_iff {α : Type} {f : Nat → Option α}
    (hf : ∀ ⦃i j : Nat⦄, i ≤ j → f i ⊑ f j) (a : α) :
    OmegaCPO.lub f hf = some a ↔ ∃ n, f n = some a := by
  constructor
  · intro h
    change flatLub f = some a at h
    by_cases hex : ∃ k, (f k).isSome = true
    · rw [flatLub_eq_of_exists hex] at h
      exact ⟨Classical.choose hex, h⟩
    · rw [flatLub_eq_none_of_not_exists hex] at h
      cases h
  · rintro ⟨n, hn⟩
    have hle : some a ⊑ OmegaCPO.lub f hf := by
      rw [← hn]; exact OmegaCPO.le_lub f hf n
    exact flatLe_some_eq hle

/-- A flat chain has lub `none` iff every stage of the chain is `none`. -/
theorem flatLub_eq_none_iff {α : Type} {f : Nat → Option α}
    (hf : ∀ ⦃i j : Nat⦄, i ≤ j → f i ⊑ f j) :
    OmegaCPO.lub f hf = none ↔ ∀ n, f n = none := by
  constructor
  · intro h n
    cases hn : f n with
    | none => rfl
    | some a =>
        have hsome := (flatLub_eq_some_iff hf a).2 ⟨n, hn⟩
        rw [h] at hsome
        cases hsome
  · intro h
    cases hEq : OmegaCPO.lub f hf with
    | none => rfl
    | some a =>
        rcases (flatLub_eq_some_iff hf a).1 hEq with ⟨n, hn⟩
        rw [h n] at hn
        cases hn

/-- A Scott-continuous function between pointed `ω`-CPOs: monotone and preserving least upper
bounds of all monotone `ω`-chains. -/
structure ContFun (α β : Type) [OmegaCPO α] [OmegaCPO β] where
  -- Underlying function `α → β`.
  toFun : α → β
  -- Monotonicity with respect to `⊑`.
  mono : ∀ ⦃x y : α⦄, x ⊑ y → toFun x ⊑ toFun y
  -- Preservation of `ω`-chain least upper bounds.
  cont : ∀ (f : Nat → α) (hf : ∀ ⦃i j : Nat⦄, i ≤ j → f i ⊑ f j),
    toFun (OmegaCPO.lub f hf) =
      OmegaCPO.lub (fun n => toFun (f n)) (fun _ _ h => mono (hf h))

/-- Extensionality for Scott-continuous functions. -/
theorem ContFun.ext {α β : Type} [OmegaCPO α] [OmegaCPO β]
    {f g : ContFun α β} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [ContFun.mk.injEq]
  exact funext h

instance instOmegaCPOContFun {α β : Type} [OmegaCPO α] [OmegaCPO β] :
    OmegaCPO (ContFun α β) where
  le f g := ∀ x, f.toFun x ⊑ g.toFun x
  le_refl f x := OmegaCPO.le_refl (f.toFun x)
  le_trans _ _ _ hfg hgh x := OmegaCPO.le_trans (hfg x) (hgh x)
  le_antisymm _ _ hfg hgf := ContFun.ext fun x => OmegaCPO.le_antisymm (hfg x) (hgf x)
  bot :=
    { toFun := fun _ => OmegaCPO.bot
      mono := fun _ _ _ => OmegaCPO.le_refl _
      cont := fun _ _ => (omegaCPO_lub_const OmegaCPO.bot).symm }
  bot_le f x := OmegaCPO.bot_le (f.toFun x)
  lub F hF :=
    { toFun := fun x =>
        OmegaCPO.lub (fun n => (F n).toFun x) (fun _ _ h => hF h x)
      mono := fun x y hxy =>
        OmegaCPO.lub_le (fun n => (F n).toFun x) (fun _ _ h => hF h x)
          (OmegaCPO.lub (fun n => (F n).toFun y) (fun _ _ h => hF h y))
          fun n =>
            OmegaCPO.le_trans ((F n).mono hxy)
              (OmegaCPO.le_lub (fun k => (F k).toFun y) (fun _ _ h => hF h y) n)
      cont := fun g hg => by
        let houter : ∀ ⦃i j : Nat⦄, i ≤ j →
            OmegaCPO.lub (fun k => (F k).toFun (g i)) (fun _ _ h => hF h (g i)) ⊑
            OmegaCPO.lub (fun k => (F k).toFun (g j)) (fun _ _ h => hF h (g j)) :=
          fun _ _ hij =>
            omegaCPO_lub_mono _ _ (fun k => (F k).mono (hg hij))
        apply OmegaCPO.le_antisymm
        · apply OmegaCPO.lub_le
          intro n
          rw [(F n).cont g hg]
          apply OmegaCPO.lub_le
          intro m
          exact OmegaCPO.le_trans
            (OmegaCPO.le_lub (fun k => (F k).toFun (g m)) (fun _ _ h => hF h (g m)) n)
            (OmegaCPO.le_lub
              (fun k => OmegaCPO.lub (fun j => (F j).toFun (g k)) (fun _ _ h => hF h (g k)))
              houter m)
        · apply OmegaCPO.lub_le
          intro m
          apply OmegaCPO.lub_le
          intro n
          exact OmegaCPO.le_trans
            ((F n).mono (OmegaCPO.le_lub g hg m))
            (OmegaCPO.le_lub (fun k => (F k).toFun (OmegaCPO.lub g hg))
              (fun _ _ h => hF h (OmegaCPO.lub g hg)) n) }
  le_lub F hF n x := OmegaCPO.le_lub (fun k => (F k).toFun x) (fun _ _ h => hF h x) n
  lub_le F hF g hg x :=
    OmegaCPO.lub_le (fun k => (F k).toFun x) (fun _ _ h => hF h x) (g.toFun x) (fun n => hg n x)

/-- Pointwise evaluation of the order `f ⊑ g` on `ContFun α β`. -/
theorem contFun_le_apply {α β : Type} [OmegaCPO α] [OmegaCPO β]
    {f g : ContFun α β} (h : f ⊑ g) (x : α) : f.toFun x ⊑ g.toFun x :=
  h x

/-- Pointwise evaluation of the least upper bound of a chain of continuous functions. -/
theorem contFun_lub_apply {α β : Type} [OmegaCPO α] [OmegaCPO β]
    (F : Nat → ContFun α β) (hF : ∀ ⦃i j : Nat⦄, i ≤ j → F i ⊑ F j) (x : α) :
    (OmegaCPO.lub F hF).toFun x =
      OmegaCPO.lub (fun n => (F n).toFun x) (fun _ _ h => contFun_le_apply (hF h) x) :=
  rfl

/-- Constant Scott-continuous function. -/
def ContFun.const {α β : Type} [OmegaCPO α] [OmegaCPO β] (b : β) : ContFun α β where
  toFun _ := b
  mono _ _ _ := OmegaCPO.le_refl b
  cont _ _ := (omegaCPO_lub_const b).symm

/-- Identity Scott-continuous function. -/
def ContFun.id {α : Type} [OmegaCPO α] : ContFun α α where
  toFun x := x
  mono _ _ h := h
  cont _ _ := rfl

/-- Composition of Scott-continuous functions. -/
def ContFun.comp {α β γ : Type} [OmegaCPO α] [OmegaCPO β] [OmegaCPO γ]
    (g : ContFun β γ) (f : ContFun α β) : ContFun α γ where
  toFun x := g.toFun (f.toFun x)
  mono _ _ h := g.mono (f.mono h)
  cont c hc := by
    rw [f.cont c hc, g.cont]

/-- Continuous first projection on a product `ω`-CPO. -/
def ContFun.fst {α β : Type} [OmegaCPO α] [OmegaCPO β] : ContFun (α × β) α where
  toFun p := p.1
  mono _ _ h := (prod_le_iff.1 h).1
  cont _ _ := rfl

/-- Continuous second projection on a product `ω`-CPO. -/
def ContFun.snd {α β : Type} [OmegaCPO α] [OmegaCPO β] : ContFun (α × β) β where
  toFun p := p.2
  mono _ _ h := (prod_le_iff.1 h).2
  cont _ _ := rfl

/-- Currying a Scott-continuous function on a product `ω`-CPO. -/
def ContFun.curry {α β γ : Type} [OmegaCPO α] [OmegaCPO β] [OmegaCPO γ]
    (F : ContFun (α × β) γ) : ContFun β (ContFun α γ) where
  toFun b :=
    { toFun := fun a => F.toFun (a, b)
      mono := fun _ _ h => F.mono (prod_le_iff.2 ⟨h, OmegaCPO.le_refl b⟩)
      cont := fun c hc => by
        let hch : ∀ ⦃i j : Nat⦄, i ≤ j → (c i, b) ⊑ (c j, b) :=
          fun _ _ h => prod_le_iff.2 ⟨hc h, OmegaCPO.le_refl b⟩
        have hpair : (OmegaCPO.lub c hc, b) = OmegaCPO.lub (fun n => (c n, b)) hch :=
          Prod.ext rfl (omegaCPO_lub_const b).symm
        rw [hpair, F.cont] }
  mono _ _ h a := F.mono (prod_le_iff.2 ⟨OmegaCPO.le_refl a, h⟩)
  cont d hd := by
    apply ContFun.ext
    intro a
    let hch : ∀ ⦃i j : Nat⦄, i ≤ j → (a, d i) ⊑ (a, d j) :=
      fun _ _ h => prod_le_iff.2 ⟨OmegaCPO.le_refl a, hd h⟩
    have hpair : (a, OmegaCPO.lub d hd) = OmegaCPO.lub (fun n => (a, d n)) hch :=
      Prod.ext (omegaCPO_lub_const a).symm rfl
    change F.toFun (a, OmegaCPO.lub d hd) =
      OmegaCPO.lub (fun n => F.toFun (a, d n)) _
    rw [hpair, F.cont]

/-- Continuous pointwise application of `F : ContFun E (ContFun α β)` to `A : ContFun E α`. -/
def ContFun.apply {E α β : Type} [OmegaCPO E] [OmegaCPO α] [OmegaCPO β]
    (F : ContFun E (ContFun α β)) (A : ContFun E α) : ContFun E β where
  toFun e := (F.toFun e).toFun (A.toFun e)
  mono e₁ e₂ h :=
    OmegaCPO.le_trans (contFun_le_apply (F.mono h) (A.toFun e₁))
      ((F.toFun e₂).mono (A.mono h))
  cont c hc := by
    rw [F.cont c hc, A.cont c hc, contFun_lub_apply]
    let hA : ∀ ⦃i j : Nat⦄, i ≤ j → A.toFun (c i) ⊑ A.toFun (c j) :=
      fun _ _ h => A.mono (hc h)
    let hFA : ∀ ⦃i j : Nat⦄, i ≤ j →
        (F.toFun (c i)).toFun (A.toFun (c i)) ⊑ (F.toFun (c j)).toFun (A.toFun (c j)) :=
      fun _ _ h =>
        OmegaCPO.le_trans (contFun_le_apply (F.mono (hc h)) (A.toFun (c _)))
          ((F.toFun (c _)).mono (A.mono (hc h)))
    apply OmegaCPO.le_antisymm
    · apply OmegaCPO.lub_le
      intro i
      rw [(F.toFun (c i)).cont (fun j => A.toFun (c j)) hA]
      apply OmegaCPO.lub_le
      intro j
      have h1 : (F.toFun (c i)).toFun (A.toFun (c j)) ⊑
          (F.toFun (c (max i j))).toFun (A.toFun (c (max i j))) :=
        OmegaCPO.le_trans
          (contFun_le_apply (F.mono (hc (Nat.le_max_left i j))) (A.toFun (c j)))
          ((F.toFun (c (max i j))).mono (A.mono (hc (Nat.le_max_right i j))))
      exact OmegaCPO.le_trans h1
        (OmegaCPO.le_lub (fun k => (F.toFun (c k)).toFun (A.toFun (c k))) hFA (max i j))
    · apply OmegaCPO.lub_le
      intro k
      let hFapp : ∀ ⦃i j : Nat⦄, i ≤ j →
          (F.toFun (c i)).toFun (OmegaCPO.lub (fun n => A.toFun (c n)) hA) ⊑
          (F.toFun (c j)).toFun (OmegaCPO.lub (fun n => A.toFun (c n)) hA) :=
        fun _ _ h => contFun_le_apply (F.mono (hc h)) _
      exact OmegaCPO.le_trans
        ((F.toFun (c k)).mono (OmegaCPO.le_lub (fun j => A.toFun (c j)) hA k))
        (OmegaCPO.le_lub
          (fun i => (F.toFun (c i)).toFun (OmegaCPO.lub (fun n => A.toFun (c n)) hA))
          hFapp k)

/-- Lifting any strict function `Option α → Option β` (`none ↦ none`, `some a ↦ g a`) to a
Scott-continuous function between flat domains. -/
def ContFun.flatStrict {α β : Type} (g : α → Option β) :
    ContFun (Option α) (Option β) where
  toFun x := x.bind g
  mono x y h := by
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  cont c hc := by
    let hbind : ∀ ⦃i j : Nat⦄, i ≤ j → (c i).bind g ⊑ (c j).bind g := by
      intro i j hij
      rcases hc hij with hnone | heq
      · simp [hnone]; exact Or.inl rfl
      · rw [heq]; exact Or.inr rfl
    cases hEq : OmegaCPO.lub c hc with
    | none =>
        have hall := (flatLub_eq_none_iff hc).1 hEq
        symm
        exact (flatLub_eq_none_iff hbind).2 fun n => by simp [hall n]
    | some a =>
        rcases (flatLub_eq_some_iff hc a).1 hEq with ⟨k, hk⟩
        apply OmegaCPO.le_antisymm
        · have hk' : (c k).bind g ⊑ OmegaCPO.lub (fun n => (c n).bind g) hbind :=
            OmegaCPO.le_lub (fun n => (c n).bind g) hbind k
          simpa [hk] using hk'
        · apply OmegaCPO.lub_le
          intro n
          have hle : c n ⊑ some a := by
            rw [← hEq]; exact OmegaCPO.le_lub c hc n
          rcases hle with hn | hn
          · simp [hn]; exact Or.inl rfl
          · simp [hn]; exact Or.inr rfl

/-- Semantic strict conditional value at any pointed `ω`-CPO `α`. -/
def semCond {α : Type} [OmegaCPO α] (b : Option Bool) (x y : α) : α :=
  match b with
  | none => OmegaCPO.bot
  | some true => x
  | some false => y

/-- Continuous conditional combinator over an environment `ω`-CPO `E`. -/
def ContFun.cond {E α : Type} [OmegaCPO E] [OmegaCPO α]
    (C : ContFun E (Option Bool)) (T F : ContFun E α) : ContFun E α where
  toFun e := semCond (C.toFun e) (T.toFun e) (F.toFun e)
  mono e₁ e₂ h := by
    have hc : C.toFun e₁ ⊑ C.toFun e₂ := C.mono h
    rcases hc with hnone | heq
    · simp [semCond, hnone, OmegaCPO.bot_le]
    · rw [← heq]
      cases C.toFun e₁ with
      | none => exact OmegaCPO.bot_le _
      | some b =>
          cases b with
          | true => exact T.mono h
          | false => exact F.mono h
  cont c hc := by
    let hC : ∀ ⦃i j : Nat⦄, i ≤ j → C.toFun (c i) ⊑ C.toFun (c j) :=
      fun _ _ h => C.mono (hc h)
    let hT : ∀ ⦃i j : Nat⦄, i ≤ j → T.toFun (c i) ⊑ T.toFun (c j) :=
      fun _ _ h => T.mono (hc h)
    let hF : ∀ ⦃i j : Nat⦄, i ≤ j → F.toFun (c i) ⊑ F.toFun (c j) :=
      fun _ _ h => F.mono (hc h)
    let hS : ∀ ⦃i j : Nat⦄, i ≤ j →
        semCond (C.toFun (c i)) (T.toFun (c i)) (F.toFun (c i)) ⊑
        semCond (C.toFun (c j)) (T.toFun (c j)) (F.toFun (c j)) := by
      intro i j hij
      rcases hC hij with hnone | heq
      · simp [semCond, hnone, OmegaCPO.bot_le]
      · rw [← heq]
        cases C.toFun (c i) with
        | none => exact OmegaCPO.bot_le _
        | some b =>
            cases b with
            | true => exact hT hij
            | false => exact hF hij
    rw [C.cont c hc, T.cont c hc, F.cont c hc]
    cases hEq : OmegaCPO.lub (fun n => C.toFun (c n)) hC with
    | none =>
        have hall := (flatLub_eq_none_iff hC).1 hEq
        simp only [semCond]
        apply OmegaCPO.le_antisymm
        · exact OmegaCPO.bot_le _
        · apply OmegaCPO.lub_le
          intro n
          simp [hall n, OmegaCPO.le_refl]
    | some b =>
        rcases (flatLub_eq_some_iff hC b).1 hEq with ⟨N, hN⟩
        have hge : ∀ n, N ≤ n → C.toFun (c n) = some b := fun n hn =>
          flatLe_some_eq (by rw [← hN]; exact hC hn)
        cases b with
        | true =>
            simp only [semCond]
            apply OmegaCPO.le_antisymm
            · apply OmegaCPO.lub_le
              intro n
              have h1 : T.toFun (c n) ⊑ T.toFun (c (max n N)) :=
                T.mono (hc (Nat.le_max_left n N))
              have h2 : T.toFun (c (max n N)) =
                  semCond (C.toFun (c (max n N))) (T.toFun (c (max n N)))
                    (F.toFun (c (max n N))) := by
                simp [semCond, hge (max n N) (Nat.le_max_right n N)]
              rw [h2] at h1
              exact OmegaCPO.le_trans h1
                (OmegaCPO.le_lub
                  (fun k => semCond (C.toFun (c k)) (T.toFun (c k)) (F.toFun (c k)))
                  hS (max n N))
            · apply OmegaCPO.lub_le
              intro n
              have hle : C.toFun (c n) ⊑ some true := by
                rw [← hEq]; exact OmegaCPO.le_lub (fun k => C.toFun (c k)) hC n
              rcases hle with hn | hn
              · simp [hn, OmegaCPO.bot_le]
              · simp [hn]
                exact OmegaCPO.le_lub (fun k => T.toFun (c k)) hT n
        | false =>
            simp only [semCond]
            apply OmegaCPO.le_antisymm
            · apply OmegaCPO.lub_le
              intro n
              have h1 : F.toFun (c n) ⊑ F.toFun (c (max n N)) :=
                F.mono (hc (Nat.le_max_left n N))
              have h2 : F.toFun (c (max n N)) =
                  semCond (C.toFun (c (max n N))) (T.toFun (c (max n N)))
                    (F.toFun (c (max n N))) := by
                simp [semCond, hge (max n N) (Nat.le_max_right n N)]
              rw [h2] at h1
              exact OmegaCPO.le_trans h1
                (OmegaCPO.le_lub
                  (fun k => semCond (C.toFun (c k)) (T.toFun (c k)) (F.toFun (c k)))
                  hS (max n N))
            · apply OmegaCPO.lub_le
              intro n
              have hle : C.toFun (c n) ⊑ some false := by
                rw [← hEq]; exact OmegaCPO.le_lub (fun k => C.toFun (c k)) hC n
              rcases hle with hn | hn
              · simp [hn, OmegaCPO.bot_le]
              · simp [hn]
                exact OmegaCPO.le_lub (fun k => F.toFun (c k)) hF n

/-- Kleene iteration chain `f^[n](⊥)` starting from the bottom element of `α`. -/
def iterBot {α : Type} [OmegaCPO α] (f : ContFun α α) : Nat → α
  | 0 => OmegaCPO.bot
  | n + 1 => f.toFun (iterBot f n)

/-- Stepwise monotonicity `f^[n](⊥) ⊑ f^[n+1](⊥)` of the Kleene chain. -/
theorem iterBot_step {α : Type} [OmegaCPO α] (f : ContFun α α) :
    ∀ n : Nat, iterBot f n ⊑ iterBot f (n + 1)
  | 0 => OmegaCPO.bot_le _
  | n + 1 => f.mono (iterBot_step f n)

/-- Monotonicity of the Kleene chain `n ↦ f^[n](⊥)`. -/
theorem iterBot_mono {α : Type} [OmegaCPO α] (f : ContFun α α) :
    ∀ ⦃i j : Nat⦄, i ≤ j → iterBot f i ⊑ iterBot f j := by
  intro i j hij
  induction hij with
  | refl => exact OmegaCPO.le_refl _
  | step _ ih => exact OmegaCPO.le_trans ih (iterBot_step f _)

/-- Pointwise monotonicity of `iterBot` in the continuous endomap `f`. -/
theorem iterBot_mono_fun {α : Type} [OmegaCPO α] {f g : ContFun α α} (hfg : f ⊑ g) :
    ∀ n : Nat, iterBot f n ⊑ iterBot g n
  | 0 => OmegaCPO.le_refl _
  | n + 1 =>
      OmegaCPO.le_trans (contFun_le_apply hfg (iterBot f n))
        (g.mono (iterBot_mono_fun hfg n))

/-- Kleene's least fixed point `kleeneFix f = ⨆ n, f^[n](⊥)` of a Scott-continuous endomap. -/
def kleeneFix {α : Type} [OmegaCPO α] (f : ContFun α α) : α :=
  OmegaCPO.lub (iterBot f) (iterBot_mono f)

/-- Fixed-point equation `f (kleeneFix f) = kleeneFix f`. -/
theorem kleeneFix_unfold {α : Type} [OmegaCPO α] (f : ContFun α α) :
    f.toFun (kleeneFix f) = kleeneFix f := by
  unfold kleeneFix
  rw [f.cont]
  apply OmegaCPO.le_antisymm
  · apply OmegaCPO.lub_le
    intro n
    exact OmegaCPO.le_lub (iterBot f) (iterBot_mono f) (n + 1)
  · apply OmegaCPO.lub_le
    intro n
    exact OmegaCPO.le_trans (iterBot_step f n)
      (OmegaCPO.le_lub (fun k => f.toFun (iterBot f k))
        (fun _ _ h => f.mono (iterBot_mono f h)) n)

/-- Leastness of `kleeneFix f`: every pre-fixed point `f y ⊑ y` lies above `kleeneFix f`. -/
theorem kleeneFix_least {α : Type} [OmegaCPO α] (f : ContFun α α) {y : α}
    (hy : f.toFun y ⊑ y) : kleeneFix f ⊑ y := by
  apply OmegaCPO.lub_le
  intro n
  induction n with
  | zero => exact OmegaCPO.bot_le y
  | succ n ih => exact OmegaCPO.le_trans (f.mono ih) hy

/-- Monotonicity of `kleeneFix` in its continuous endomap argument. -/
theorem kleeneFix_mono {α : Type} [OmegaCPO α] {f g : ContFun α α} (hfg : f ⊑ g) :
    kleeneFix f ⊑ kleeneFix g :=
  omegaCPO_lub_mono (iterBot_mono f) (iterBot_mono g) (iterBot_mono_fun hfg)

/-- Every finite Kleene iterate of a chain lub lies below the lub of the stage-wise iterates. -/
theorem iterBot_lub_le {α : Type} [OmegaCPO α]
    (F : Nat → ContFun α α) (hF : ∀ ⦃i j : Nat⦄, i ≤ j → F i ⊑ F j) :
    ∀ k : Nat, iterBot (OmegaCPO.lub F hF) k ⊑
      OmegaCPO.lub (fun n => iterBot (F n) k) (fun _ _ h => iterBot_mono_fun (hF h) k)
  | 0 => OmegaCPO.bot_le _
  | k + 1 => by
      let hIterK : ∀ ⦃i j : Nat⦄, i ≤ j → iterBot (F i) k ⊑ iterBot (F j) k :=
        fun _ _ h => iterBot_mono_fun (hF h) k
      let hIterK1 : ∀ ⦃i j : Nat⦄, i ≤ j → iterBot (F i) (k + 1) ⊑ iterBot (F j) (k + 1) :=
        fun _ _ h => iterBot_mono_fun (hF h) (k + 1)
      have h1 : (OmegaCPO.lub F hF).toFun (iterBot (OmegaCPO.lub F hF) k) ⊑
          (OmegaCPO.lub F hF).toFun (OmegaCPO.lub (fun n => iterBot (F n) k) hIterK) :=
        (OmegaCPO.lub F hF).mono (iterBot_lub_le F hF k)
      refine OmegaCPO.le_trans h1 ?_
      rw [contFun_lub_apply]
      apply OmegaCPO.lub_le
      intro m
      rw [(F m).cont (fun n => iterBot (F n) k) hIterK]
      apply OmegaCPO.lub_le
      intro n
      have h2 : (F m).toFun (iterBot (F n) k) ⊑
          (F (max m n)).toFun (iterBot (F (max m n)) k) :=
        OmegaCPO.le_trans
          (contFun_le_apply (hF (Nat.le_max_left m n)) (iterBot (F n) k))
          ((F (max m n)).mono (iterBot_mono_fun (hF (Nat.le_max_right m n)) k))
      exact OmegaCPO.le_trans h2
        (OmegaCPO.le_lub (fun p => iterBot (F p) (k + 1)) hIterK1 (max m n))

/-- The Kleene least fixed-point operator `kleeneFixFun` is itself Scott-continuous. -/
def kleeneFixFun {α : Type} [OmegaCPO α] : ContFun (ContFun α α) α where
  toFun := kleeneFix
  mono _ _ h := kleeneFix_mono h
  cont F hF := by
    let hFix : ∀ ⦃i j : Nat⦄, i ≤ j → kleeneFix (F i) ⊑ kleeneFix (F j) :=
      fun _ _ h => kleeneFix_mono (hF h)
    apply OmegaCPO.le_antisymm
    · apply OmegaCPO.lub_le
      intro k
      refine OmegaCPO.le_trans (iterBot_lub_le F hF k) ?_
      apply OmegaCPO.lub_le
      intro n
      exact OmegaCPO.le_trans
        (OmegaCPO.le_lub (iterBot (F n)) (iterBot_mono (F n)) k)
        (OmegaCPO.le_lub (fun m => kleeneFix (F m)) hFix n)
    · apply OmegaCPO.lub_le
      intro n
      exact kleeneFix_mono (OmegaCPO.le_lub F hF n)

/-! ## Section 5: Denotational Semantics of PCF and Denotational Soundness -/

/-- Bundled Scott `ω`-CPO semantic domain (carrier type together with its `OmegaCPO` instance)
for every PCF type `τ`. -/
noncomputable def semDomain : PCFType → Sigma OmegaCPO
  | .nat => ⟨Option Nat, instOmegaCPOOption⟩
  | .bool => ⟨Option Bool, instOmegaCPOOption⟩
  | .arr σ τ =>
      let ⟨A, instA⟩ := semDomain σ
      let ⟨B, instB⟩ := semDomain τ
      ⟨@ContFun A B instA instB, @instOmegaCPOContFun A B instA instB⟩

/-- Scott `ω`-CPO semantic domain `Sem τ` interpreting each PCF type `τ`. -/
abbrev Sem (τ : PCFType) : Type := (semDomain τ).1

noncomputable instance semOmegaCPO (τ : PCFType) : OmegaCPO (Sem τ) := (semDomain τ).2

/-- Semantic environment domain `SemEnv Γ` assigning a value in `Sem τ` to each variable of `Γ`. -/
abbrev SemEnv : List PCFType → Type
  | [] => PUnit
  | τ :: Γ => Sem τ × SemEnv Γ

noncomputable instance semEnvOmegaCPO : (Γ : List PCFType) → OmegaCPO (SemEnv Γ)
  | [] => instOmegaCPOPUnit
  | τ :: Γ => @instOmegaCPOProd (Sem τ) (SemEnv Γ) (semOmegaCPO τ) (semEnvOmegaCPO Γ)

/-- Continuous lookup of a de Bruijn variable in a semantic environment. -/
noncomputable def lookupCont {Γ : List PCFType} {τ : PCFType} :
    PCFVar Γ τ → ContFun (SemEnv Γ) (Sem τ)
  | .here => ContFun.fst
  | .there v => ContFun.comp (lookupCont v) ContFun.snd

/-- Value-level lookup of a variable in a semantic environment. -/
noncomputable def lookupEnv {Γ : List PCFType} {τ : PCFType}
    (v : PCFVar Γ τ) (ρ : SemEnv Γ) : Sem τ :=
  (lookupCont v).toFun ρ

/-- Scott-continuous denotational semantics `denote e : ContFun (SemEnv Γ) (Sem τ)` of a PCF term. -/
noncomputable def denote {Γ : List PCFType} {τ : PCFType} :
    PCFTerm Γ τ → ContFun (SemEnv Γ) (Sem τ)
  | .var v => lookupCont v
  | .lam body => ContFun.curry (denote body)
  | .app f a => ContFun.apply (denote f) (denote a)
  | .zero => ContFun.const (some 0)
  | .succ e => ContFun.comp (ContFun.flatStrict fun n => some (n + 1)) (denote e)
  | .pred e => ContFun.comp (ContFun.flatStrict fun n => some n.pred) (denote e)
  | .isZero e => ContFun.comp (ContFun.flatStrict fun n => some (n == 0)) (denote e)
  | .tt => ContFun.const (some true)
  | .ff => ContFun.const (some false)
  | .ifThenElse c t e => ContFun.cond (denote c) (denote t) (denote e)
  | .fix f => ContFun.comp kleeneFixFun (denote f)

/-- Denotation of a closed PCF term `e : PCFTerm [] τ` evaluated in the empty environment. -/
noncomputable def denoteClosed {τ : PCFType} (e : PCFTerm [] τ) : Sem τ :=
  (denote e).toFun PUnit.unit

/-- Denotation of a numeral `numeral n` is `some n` in every environment. -/
theorem denote_numeral {Γ : List PCFType} (n : Nat) (ρ : SemEnv Γ) :
    (denote (numeral (Γ := Γ) n)).toFun ρ = some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((denote (numeral n)).toFun ρ).bind (fun k => some (k + 1)) = some (n + 1)
      rw [ih]
      rfl

/-- Denotation of a closed numeral `numeral n` is `some n`. -/
theorem denoteClosed_numeral (n : Nat) : denoteClosed (numeral n) = some n :=
  denote_numeral (Γ := []) n PUnit.unit

/-- Denotation of a boolean literal `boolTerm b` is `some b` in every environment. -/
theorem denote_boolTerm {Γ : List PCFType} (b : Bool) (ρ : SemEnv Γ) :
    (denote (boolTerm (Γ := Γ) b)).toFun ρ = some b := by
  cases b <;> rfl

/-- Denotation of a closed boolean literal `boolTerm b` is `some b`. -/
theorem denoteClosed_boolTerm (b : Bool) : denoteClosed (boolTerm b) = some b :=
  denote_boolTerm (Γ := []) b PUnit.unit

/-- Denotation of the canonical divergent term `omegaTerm Γ τ` is `⊥` in every environment. -/
theorem denote_omegaTerm (Γ : List PCFType) (τ : PCFType) (ρ : SemEnv Γ) :
    (denote (omegaTerm Γ τ)).toFun ρ = OmegaCPO.bot := by
  apply OmegaCPO.le_antisymm
  · exact kleeneFix_least _ (OmegaCPO.le_refl OmegaCPO.bot)
  · exact OmegaCPO.bot_le _

/-- Denotation of closed `omegaTerm [] τ` is `⊥`. -/
theorem denoteClosed_omegaTerm (τ : PCFType) :
    denoteClosed (omegaTerm [] τ) = OmegaCPO.bot :=
  denote_omegaTerm [] τ PUnit.unit

/-- Pull back a semantic environment `ρ : SemEnv Δ` along a variable renaming `r : Rename Γ Δ`. -/
noncomputable def renameEnv {Δ : List PCFType} :
    ∀ {Γ : List PCFType}, Rename Γ Δ → SemEnv Δ → SemEnv Γ
  | [], _, _ => PUnit.unit
  | _ :: _, r, ρ => (lookupEnv (r .here) ρ, renameEnv (fun _ v => r (.there v)) ρ)

/-- Looking up a variable in `renameEnv r ρ` equals looking up `r v` in `ρ`. -/
theorem lookupEnv_renameEnv {Δ : List PCFType} {τ : PCFType} :
    ∀ {Γ : List PCFType} (r : Rename Γ Δ) (ρ : SemEnv Δ) (v : PCFVar Γ τ),
      lookupEnv v (renameEnv r ρ) = lookupEnv (r v) ρ
  | _ :: _, _, _, .here => rfl
  | _ :: _, r, ρ, .there v => lookupEnv_renameEnv (fun _ w => r (.there w)) ρ v

/-- Lifting a renaming corresponds semantically to extending the environment with `d`. -/
theorem renameEnv_liftRen {Γ Δ : List PCFType} {σ : PCFType} (r : Rename Γ Δ)
    (d : Sem σ) (ρ : SemEnv Δ) :
    renameEnv (liftRen r) (d, ρ) = (d, renameEnv r ρ) := by
  refine Prod.ext rfl ?_
  induction Γ with
  | nil => rfl
  | cons τ Γ ih =>
      refine Prod.ext rfl ?_
      exact ih (fun _ v => r (.there v))

/-- Semantic renaming lemma: `denote (rename r e) ρ = denote e (renameEnv r ρ)`. -/
theorem denote_rename :
    ∀ {Γ Δ : List PCFType} {τ : PCFType} (r : Rename Γ Δ) (e : PCFTerm Γ τ) (ρ : SemEnv Δ),
      (denote (rename r e)).toFun ρ = (denote e).toFun (renameEnv r ρ)
  | _, _, _, r, .var v, ρ => (lookupEnv_renameEnv r ρ v).symm
  | _, _, _, r, .lam body, ρ => by
      apply ContFun.ext
      intro d
      change (denote (rename (liftRen r) body)).toFun (d, ρ) =
        (denote body).toFun (d, renameEnv r ρ)
      rw [denote_rename (liftRen r) body (d, ρ), renameEnv_liftRen]
  | _, _, _, r, .app f a, ρ => by
      change ((denote (rename r f)).toFun ρ).toFun ((denote (rename r a)).toFun ρ) =
        ((denote f).toFun (renameEnv r ρ)).toFun ((denote a).toFun (renameEnv r ρ))
      rw [denote_rename r f ρ, denote_rename r a ρ]
  | _, _, _, _, .zero, _ => rfl
  | _, _, _, r, .succ e, ρ => by
      change ((denote (rename r e)).toFun ρ).bind _ =
        ((denote e).toFun (renameEnv r ρ)).bind _
      rw [denote_rename r e ρ]
  | _, _, _, r, .pred e, ρ => by
      change ((denote (rename r e)).toFun ρ).bind _ =
        ((denote e).toFun (renameEnv r ρ)).bind _
      rw [denote_rename r e ρ]
  | _, _, _, r, .isZero e, ρ => by
      change ((denote (rename r e)).toFun ρ).bind _ =
        ((denote e).toFun (renameEnv r ρ)).bind _
      rw [denote_rename r e ρ]
  | _, _, _, _, .tt, _ => rfl
  | _, _, _, _, .ff, _ => rfl
  | _, _, _, r, .ifThenElse c t e, ρ => by
      change semCond ((denote (rename r c)).toFun ρ)
          ((denote (rename r t)).toFun ρ) ((denote (rename r e)).toFun ρ) =
        semCond ((denote c).toFun (renameEnv r ρ))
          ((denote t).toFun (renameEnv r ρ)) ((denote e).toFun (renameEnv r ρ))
      rw [denote_rename r c ρ, denote_rename r t ρ, denote_rename r e ρ]
  | _, _, _, r, .fix f, ρ => by
      change kleeneFix ((denote (rename r f)).toFun ρ) =
        kleeneFix ((denote f).toFun (renameEnv r ρ))
      rw [denote_rename r f ρ]

/-- Evaluate a parallel substitution `s : Subst Γ Δ` in a semantic environment `ρ : SemEnv Δ`. -/
noncomputable def substEnv {Δ : List PCFType} :
    ∀ {Γ : List PCFType}, Subst Γ Δ → SemEnv Δ → SemEnv Γ
  | [], _, _ => PUnit.unit
  | _ :: _, s, ρ => ((denote (s .here)).toFun ρ, substEnv (fun _ v => s (.there v)) ρ)

/-- Looking up a variable in `substEnv s ρ` yields the denotation of `s v` in `ρ`. -/
theorem lookupEnv_substEnv {Δ : List PCFType} {τ : PCFType} :
    ∀ {Γ : List PCFType} (s : Subst Γ Δ) (ρ : SemEnv Δ) (v : PCFVar Γ τ),
      lookupEnv v (substEnv s ρ) = (denote (s v)).toFun ρ
  | _ :: _, _, _, .here => rfl
  | _ :: _, s, ρ, .there v => lookupEnv_substEnv (fun _ w => s (.there w)) ρ v

/-- Shifting a renamed environment past one unused binder matches dropping the binder. -/
theorem renameEnv_there_self {Γ : List PCFType} {σ : PCFType} (d : Sem σ) (ρ : SemEnv Γ) :
    renameEnv (fun _ v => PCFVar.there v) (d, ρ) = ρ := by
  induction Γ generalizing σ with
  | nil => rfl
  | cons τ Γ ih =>
      cases ρ with
      | mk x ρ' =>
          refine Prod.ext rfl ?_
          have hshift :
              ∀ {Ξ : List PCFType} (r : Rename Ξ Γ),
                renameEnv (fun _ v => PCFVar.there (PCFVar.there (r v))) (d, x, ρ') =
                  renameEnv (fun _ v => PCFVar.there (r v)) (x, ρ') := by
            intro Ξ
            induction Ξ with
            | nil => intros; rfl
            | cons _ _ ih2 => intro r; exact Prod.ext rfl (ih2 (fun _ v => r (.there v)))
          change renameEnv (fun _ v => PCFVar.there (PCFVar.there (idRen v))) (d, x, ρ') = ρ'
          rw [hshift idRen]
          exact ih x ρ'

/-- Weakening a term does not depend on the newly bound environment slot `d`. -/
theorem denote_weaken {Γ : List PCFType} {σ τ : PCFType}
    (e : PCFTerm Γ τ) (d : Sem σ) (ρ : SemEnv Γ) :
    (denote (weaken (σ := σ) e)).toFun (d, ρ) = (denote e).toFun ρ := by
  rw [weaken, denote_rename, renameEnv_there_self]

/-- Lifting a substitution corresponds semantically to extending the environment with `d`. -/
theorem substEnv_liftSubst {Γ Δ : List PCFType} {σ : PCFType} (s : Subst Γ Δ)
    (d : Sem σ) (ρ : SemEnv Δ) :
    substEnv (liftSubst s) (d, ρ) = (d, substEnv s ρ) := by
  refine Prod.ext rfl ?_
  induction Γ with
  | nil => rfl
  | cons τ Γ ih =>
      refine Prod.ext ?_ ?_
      · exact denote_weaken (s .here) d ρ
      · exact ih (fun _ v => s (.there v))

/-- Semantic substitution lemma: `denote (subst s e) ρ = denote e (substEnv s ρ)`. -/
theorem denote_subst :
    ∀ {Γ Δ : List PCFType} {τ : PCFType} (s : Subst Γ Δ) (e : PCFTerm Γ τ) (ρ : SemEnv Δ),
      (denote (subst s e)).toFun ρ = (denote e).toFun (substEnv s ρ)
  | _, _, _, s, .var v, ρ => (lookupEnv_substEnv s ρ v).symm
  | _, _, _, s, .lam body, ρ => by
      apply ContFun.ext
      intro d
      change (denote (subst (liftSubst s) body)).toFun (d, ρ) =
        (denote body).toFun (d, substEnv s ρ)
      rw [denote_subst (liftSubst s) body (d, ρ), substEnv_liftSubst]
  | _, _, _, s, .app f a, ρ => by
      change ((denote (subst s f)).toFun ρ).toFun ((denote (subst s a)).toFun ρ) =
        ((denote f).toFun (substEnv s ρ)).toFun ((denote a).toFun (substEnv s ρ))
      rw [denote_subst s f ρ, denote_subst s a ρ]
  | _, _, _, _, .zero, _ => rfl
  | _, _, _, s, .succ e, ρ => by
      change ((denote (subst s e)).toFun ρ).bind _ =
        ((denote e).toFun (substEnv s ρ)).bind _
      rw [denote_subst s e ρ]
  | _, _, _, s, .pred e, ρ => by
      change ((denote (subst s e)).toFun ρ).bind _ =
        ((denote e).toFun (substEnv s ρ)).bind _
      rw [denote_subst s e ρ]
  | _, _, _, s, .isZero e, ρ => by
      change ((denote (subst s e)).toFun ρ).bind _ =
        ((denote e).toFun (substEnv s ρ)).bind _
      rw [denote_subst s e ρ]
  | _, _, _, _, .tt, _ => rfl
  | _, _, _, _, .ff, _ => rfl
  | _, _, _, s, .ifThenElse c t e, ρ => by
      change semCond ((denote (subst s c)).toFun ρ)
          ((denote (subst s t)).toFun ρ) ((denote (subst s e)).toFun ρ) =
        semCond ((denote c).toFun (substEnv s ρ))
          ((denote t).toFun (substEnv s ρ)) ((denote e).toFun (substEnv s ρ))
      rw [denote_subst s c ρ, denote_subst s t ρ, denote_subst s e ρ]
  | _, _, _, s, .fix f, ρ => by
      change kleeneFix ((denote (subst s f)).toFun ρ) =
        kleeneFix ((denote f).toFun (substEnv s ρ))
      rw [denote_subst s f ρ]

/-- Evaluating a variable-only substitution equals `renameEnv`. -/
theorem substEnv_var {Δ : List PCFType} :
    ∀ {Γ : List PCFType} (r : Rename Γ Δ) (ρ : SemEnv Δ),
      substEnv (fun _ v => PCFTerm.var (r v)) ρ = renameEnv r ρ
  | [], _, _ => rfl
  | _ :: _, r, ρ => Prod.ext rfl (substEnv_var (fun _ v => r (.there v)) ρ)

/-- Evaluating the identity substitution on `ρ` recovers `ρ`. -/
theorem substEnv_id : ∀ {Γ : List PCFType} (ρ : SemEnv Γ), substEnv idSubst ρ = ρ
  | [], _ => rfl
  | _ :: _, (d, ρ) => by
      refine Prod.ext rfl ?_
      change substEnv (fun _ v => PCFTerm.var (.there v)) (d, ρ) = ρ
      rw [substEnv_var]
      exact renameEnv_there_self d ρ

/-- Semantic single-variable substitution lemma (`β`-reduction semantics). -/
theorem denote_subst1 {Γ : List PCFType} {σ τ : PCFType}
    (arg : PCFTerm Γ σ) (body : PCFTerm (σ :: Γ) τ) (ρ : SemEnv Γ) :
    (denote (subst1 arg body)).toFun ρ = (denote body).toFun ((denote arg).toFun ρ, ρ) := by
  unfold subst1
  rw [denote_subst]
  change (denote body).toFun ((denote arg).toFun ρ, substEnv idSubst ρ) = _
  rw [substEnv_id]

/-- Compositionality of `denote` under arbitrary syntactic context plugging: semantically equal
terms remain semantically equal inside every context `C`. -/
theorem denote_plug_congr {Γ₀ : List PCFType} {τ₀ : PCFType} {e₁ e₂ : PCFTerm Γ₀ τ₀}
    (heq : ∀ ρ, (denote e₁).toFun ρ = (denote e₂).toFun ρ) :
    ∀ {Γ : List PCFType} {τ : PCFType} (C : PCFContext Γ₀ τ₀ Γ τ) (ρ : SemEnv Γ),
      (denote (plug C e₁)).toFun ρ = (denote (plug C e₂)).toFun ρ
  | _, _, .hole, ρ => heq ρ
  | _, _, .var _, _ => rfl
  | _, _, .lam C, ρ => ContFun.ext fun d => denote_plug_congr heq C (d, ρ)
  | _, _, .app C₁ C₂, ρ => by
      change ((denote (plug C₁ e₁)).toFun ρ).toFun ((denote (plug C₂ e₁)).toFun ρ) =
        ((denote (plug C₁ e₂)).toFun ρ).toFun ((denote (plug C₂ e₂)).toFun ρ)
      rw [denote_plug_congr heq C₁ ρ, denote_plug_congr heq C₂ ρ]
  | _, _, .zero, _ => rfl
  | _, _, .succ C, ρ =>
      congrArg (fun x => x.bind fun n => some (n + 1)) (denote_plug_congr heq C ρ)
  | _, _, .pred C, ρ =>
      congrArg (fun x => x.bind fun n => some n.pred) (denote_plug_congr heq C ρ)
  | _, _, .isZero C, ρ =>
      congrArg (fun x => x.bind fun n => some (n == 0)) (denote_plug_congr heq C ρ)
  | _, _, .tt, _ => rfl
  | _, _, .ff, _ => rfl
  | _, _, .ifThenElse Cc Ct Ce, ρ => by
      change semCond ((denote (plug Cc e₁)).toFun ρ)
          ((denote (plug Ct e₁)).toFun ρ) ((denote (plug Ce e₁)).toFun ρ) =
        semCond ((denote (plug Cc e₂)).toFun ρ)
          ((denote (plug Ct e₂)).toFun ρ) ((denote (plug Ce e₂)).toFun ρ)
      rw [denote_plug_congr heq Cc ρ, denote_plug_congr heq Ct ρ, denote_plug_congr heq Ce ρ]
  | _, _, .fix C, ρ => congrArg kleeneFix (denote_plug_congr heq C ρ)

/-- Monotonicity of `denote` with respect to syntactic context plugging: if `e₁ ⊑ e₂` semantically,
then `plug C e₁ ⊑ plug C e₂` for every context `C`. -/
theorem denote_plug_mono {Γ₀ : List PCFType} {τ₀ : PCFType} {e₁ e₂ : PCFTerm Γ₀ τ₀}
    (hle : ∀ ρ, (denote e₁).toFun ρ ⊑ (denote e₂).toFun ρ) :
    ∀ {Γ : List PCFType} {τ : PCFType} (C : PCFContext Γ₀ τ₀ Γ τ) (ρ : SemEnv Γ),
      (denote (plug C e₁)).toFun ρ ⊑ (denote (plug C e₂)).toFun ρ
  | _, _, .hole, ρ => hle ρ
  | _, _, .var _, _ => OmegaCPO.le_refl _
  | _, _, .lam C, ρ => fun d => denote_plug_mono hle C (d, ρ)
  | _, _, .app C₁ C₂, ρ =>
      OmegaCPO.le_trans
        (contFun_le_apply (denote_plug_mono hle C₁ ρ) ((denote (plug C₂ e₁)).toFun ρ))
        (((denote (plug C₁ e₂)).toFun ρ).mono (denote_plug_mono hle C₂ ρ))
  | _, _, .zero, _ => OmegaCPO.le_refl _
  | _, _, .succ C, ρ =>
      (ContFun.flatStrict fun n => some (n + 1)).mono (denote_plug_mono hle C ρ)
  | _, _, .pred C, ρ =>
      (ContFun.flatStrict fun (n : Nat) => some n.pred).mono (denote_plug_mono hle C ρ)
  | _, _, .isZero C, ρ =>
      (ContFun.flatStrict fun n => some (n == 0)).mono (denote_plug_mono hle C ρ)
  | _, _, .tt, _ => OmegaCPO.le_refl _
  | _, _, .ff, _ => OmegaCPO.le_refl _
  | _, _, .ifThenElse Cc Ct Ce, ρ => by
      have hc := denote_plug_mono hle Cc ρ
      rcases hc with hnone | heq
      · change semCond ((denote (plug Cc e₁)).toFun ρ) _ _ ⊑ _
        rw [hnone]
        exact OmegaCPO.bot_le _
      · change semCond ((denote (plug Cc e₁)).toFun ρ) _ _ ⊑
          semCond ((denote (plug Cc e₂)).toFun ρ) _ _
        rw [← heq]
        cases (denote (plug Cc e₁)).toFun ρ with
        | none => exact OmegaCPO.bot_le _
        | some b =>
            cases b with
            | true => exact denote_plug_mono hle Ct ρ
            | false => exact denote_plug_mono hle Ce ρ
  | _, _, .fix C, ρ => kleeneFix_mono (denote_plug_mono hle C ρ)

/-- Single-step Denotational Soundness (Plotkin 1977): every call-by-name operational reduction step
preserves Scott `ω`-CPO denotation exactly. -/
theorem plotkin77_soundness_step {τ : PCFType} :
    ∀ {e e' : PCFTerm [] τ}, PCFStep e e' → denoteClosed e = denoteClosed e'
  | _, _, .appL (f := f) (f' := f') (a := a) h => by
      change (denoteClosed f).toFun (denoteClosed a) = (denoteClosed f').toFun (denoteClosed a)
      rw [plotkin77_soundness_step h]
  | _, _, .appBeta body a => (denote_subst1 a body PUnit.unit).symm
  | _, _, .succCong (e := e) (e' := e') h => by
      change (denoteClosed e).bind (fun k => some (k + 1)) =
        (denoteClosed e').bind (fun k => some (k + 1))
      rw [plotkin77_soundness_step h]
  | _, _, .predCong (e := e) (e' := e') h => by
      change (denoteClosed e).bind (fun k => some k.pred) =
        (denoteClosed e').bind (fun k => some k.pred)
      rw [plotkin77_soundness_step h]
  | _, _, .predZero => rfl
  | _, _, .predSucc hv => by
      rcases nat_value_eq_numeral hv with ⟨n, rfl⟩
      change ((denoteClosed (numeral n)).bind fun k => some (k + 1)).bind
          (fun k => some k.pred) = denoteClosed (numeral n)
      rw [denoteClosed_numeral]
      rfl
  | _, _, .isZeroCong (e := e) (e' := e') h => by
      change (denoteClosed e).bind (fun k => some (k == 0)) =
        (denoteClosed e').bind (fun k => some (k == 0))
      rw [plotkin77_soundness_step h]
  | _, _, .isZeroZero => rfl
  | _, _, .isZeroSucc hv => by
      rcases nat_value_eq_numeral hv with ⟨n, rfl⟩
      change ((denoteClosed (numeral n)).bind fun k => some (k + 1)).bind
          (fun k => some (k == 0)) = some false
      rw [denoteClosed_numeral]
      rfl
  | _, _, .ifCong (c := c) (c' := c') (t := t) (e := e) h => by
      change semCond (denoteClosed c) (denoteClosed t) (denoteClosed e) =
        semCond (denoteClosed c') (denoteClosed t) (denoteClosed e)
      rw [plotkin77_soundness_step h]
  | _, _, .ifTrue _ _ => rfl
  | _, _, .ifFalse _ _ => rfl
  | _, _, .fixUnfold f => (kleeneFix_unfold (denoteClosed f)).symm

/-- Multi-step Denotational Soundness (Plotkin 1977): `PCFRedStar e e' → denoteClosed e =
denoteClosed e'`. -/
theorem plotkin77_soundness {τ : PCFType} {e e' : PCFTerm [] τ} (h : PCFRedStar e e') :
    denoteClosed e = denoteClosed e' := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (plotkin77_soundness_step hs).trans ih

/-- Ground-type soundness for numerals: if `e ⟶* numeral n`, then `denoteClosed e = some n`. -/
theorem plotkin77_soundness_nat {e : PCFTerm [] .nat} {n : Nat} (h : PCFRedStar e (numeral n)) :
    denoteClosed e = some n :=
  (plotkin77_soundness h).trans (denoteClosed_numeral n)

/-- Ground-type soundness for booleans: if `e ⟶* boolTerm b`, then `denoteClosed e = some b`. -/
theorem plotkin77_soundness_bool {e : PCFTerm [] .bool} {b : Bool}
    (h : PCFRedStar e (boolTerm b)) : denoteClosed e = some b :=
  (plotkin77_soundness h).trans (denoteClosed_boolTerm b)

end PNP.Plotkin77PCFSemanticsCore
