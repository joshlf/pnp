/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# System `F`: Syntax, Substitution, Operational Semantics, Confluence, and Church Encodings

This module formalizes the syntax, typing discipline, full `β`-reduction operational semantics,
metatheory, and polymorphic data encodings of **System `F`** (the second-order polymorphic
`λ`-calculus), introduced independently by Jean-Yves Girard (1972) and John C. Reynolds,
*"Towards a theory of type structure"*, *Programming Symposium (Paris 1974)*, *Lecture Notes in
Computer Science* **19**:408–425 (1974), `doi:10.1007/3-540-06859-7_148`.

## Distinction from Related Concepts

- Unlike Hindley–Milner rank-1 `let`-polymorphism (Milner 1978), where universal quantifiers are
  confined to top-level prenex type schemes and `λ`-parameters must be monomorphic, System `F`
  allows impredicative universal types `∀α. τ` in arbitrary positions (including function domains
  and instantiations of type applications `t [σ]`).
- Type-theoretic polymorphism in System `F` is distinct from algebraic polymorphisms of relational
  structures in constraint satisfaction problems (CSP).

## Contents

1. **Syntax (`Ty`, `Term`)**: Church-style de Bruijn representation of System `F` types (`tvar`,
   `arr`, `all`) and explicitly annotated terms (`var`, `lam`, `app`, `tlam`, `tapp`).
2. **Parallel Renaming & Substitution**: Autosubst-style parallel renaming and substitution for
   type variables in types, type variables in terms, and term variables in terms, together with
   complete composition, commutation, and cancellation laws.
3. **Typing Judgment (`TyWF`, `HasType`)**: Explicit kinding/scoping `TyWF Δ τ` and typing
   `HasType Δ Γ t τ`, with full weakening, renaming, substitution, and closedness lemmas.
4. **Operational Semantics & Metatheory (`Step`, `StepStar`, `BetaConv`)**: Full one-step term
   and type `β`-reduction, **Subject Reduction (Type Preservation)** (`subject_reduction`,
   `subject_reduction_star`), **Canonical Forms**, **Progress** (`progress`), and **Church–Rosser
   Confluence** (`church_rosser`, `normal_form_unique`) via Tait–Martin-Löf parallel reduction
   and Takahashi complete developments (`ParStep`, `completeDev`).
5. **Computable Normal-Order Evaluator (`stepNO?`, `evalFuel`)**: Verified sound against
   `StepStar` for kernel-checked `rfl` concrete reduction witnesses.
6. **Church–Böhm–Berarducci Polymorphic Encodings**: Verified typing derivations and exact
   operational behavior for polymorphic void (`VoidF`), identity (`idF`), Booleans (`trueF`,
   `falseF`, `notF`, `andF`), products (`pairF`, `fstF`, `sndF`), sums (`inlF`, `inrF`, `caseF`),
   and Church numerals (`churchNat`, `zeroF`, `oneF`, `succF`, `addF`, `mulF`).

## Prior Art Credit

System `F` syntax, substitution metatheory, confluence, strong normalization, and parametricity
have a rich formalization history across proof assistants, including developments in Coq/Rocq
(e.g., Autosubst, POPLmark/POPLmark Reloaded, Girard's SN), Agda (PLFA and Girard's candidates),
Abella, Isabelle/HOL, and Lean. Our de Bruijn parallel-substitution algebra follows the
Autosubst / Schäfer–Tebbi–Smolka discipline, and our confluence proof follows Takahashi's
complete-development method.
-/

namespace PNP.Reynolds74SystemFSyntaxCore

/-! ## Section 1: Syntax of System `F` Types and Terms -/

/-- System `F` types in de Bruijn representation: type variables (`tvar`), function arrows (`arr`),
and impredicative universal quantification (`all`, binding type variable `0` in its body). -/
inductive Ty where
  | tvar : Nat → Ty
  | arr  : Ty → Ty → Ty
  | all  : Ty → Ty
  deriving DecidableEq, Repr

/-- Church-style System `F` terms in de Bruijn representation: term variables (`var`),
type-annotated term abstraction (`lam`), term application (`app`), type abstraction (`tlam`,
binding type variable `0`), and type application (`tapp`). -/
inductive Term where
  | var  : Nat → Term
  | lam  : Ty → Term → Term
  | app  : Term → Term → Term
  | tlam : Term → Term
  | tapp : Term → Ty → Term
  deriving DecidableEq, Repr

/-! ## Section 2: Parallel Environments, Renamings, and Substitutions -/

/-- Prepend a single entry `x` at de Bruijn index `0`, shifting all entries of `f` up by `1`. -/
def consEnv {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0     => x
  | n + 1 => f n

/-- Lift a variable renaming `r` under one binder (`0 ↦ 0`, `n + 1 ↦ r n + 1`). -/
def upRen (r : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => r n + 1

/-- Parallel type-variable renaming on System `F` types. -/
def renameTy (r : Nat → Nat) : Ty → Ty
  | .tvar n    => .tvar (r n)
  | .arr τ₁ τ₂ => .arr (renameTy r τ₁) (renameTy r τ₂)
  | .all τ     => .all (renameTy (upRen r) τ)

/-- Lift a parallel type substitution `ξ` under one `∀` / `Λ` binder. -/
def upTySubst (ξ : Nat → Ty) : Nat → Ty
  | 0     => .tvar 0
  | n + 1 => renameTy Nat.succ (ξ n)

/-- Parallel type-variable substitution on System `F` types. -/
def substTy (ξ : Nat → Ty) : Ty → Ty
  | .tvar n    => ξ n
  | .arr τ₁ τ₂ => .arr (substTy ξ τ₁) (substTy ξ τ₂)
  | .all τ     => .all (substTy (upTySubst ξ) τ)

/-- Single-variable type substitution `τ[σ/0]` replacing type variable `0` by `σ` and decrementing
all higher type variables. -/
def substTy0 (σ τ : Ty) : Ty :=
  substTy (consEnv σ Ty.tvar) τ

/-- Parallel type-variable renaming inside System `F` terms. -/
def renameTyInTerm (r : Nat → Nat) : Term → Term
  | .var x     => .var x
  | .lam τ t   => .lam (renameTy r τ) (renameTyInTerm r t)
  | .app t₁ t₂ => .app (renameTyInTerm r t₁) (renameTyInTerm r t₂)
  | .tlam t    => .tlam (renameTyInTerm (upRen r) t)
  | .tapp t σ  => .tapp (renameTyInTerm r t) (renameTy r σ)

/-- Parallel type-variable substitution inside System `F` terms. -/
def substTyInTerm (ξ : Nat → Ty) : Term → Term
  | .var x     => .var x
  | .lam τ t   => .lam (substTy ξ τ) (substTyInTerm ξ t)
  | .app t₁ t₂ => .app (substTyInTerm ξ t₁) (substTyInTerm ξ t₂)
  | .tlam t    => .tlam (substTyInTerm (upTySubst ξ) t)
  | .tapp t σ  => .tapp (substTyInTerm ξ t) (substTy ξ σ)

/-- Single type-variable substitution `t[σ/0]` inside a term. -/
def substTyInTerm0 (σ : Ty) (t : Term) : Term :=
  substTyInTerm (consEnv σ Ty.tvar) t

/-- Parallel term-variable renaming inside System `F` terms. -/
def renameTerm (r : Nat → Nat) : Term → Term
  | .var x     => .var (r x)
  | .lam τ t   => .lam τ (renameTerm (upRen r) t)
  | .app t₁ t₂ => .app (renameTerm r t₁) (renameTerm r t₂)
  | .tlam t    => .tlam (renameTerm r t)
  | .tapp t σ  => .tapp (renameTerm r t) σ

/-- Lift a parallel term substitution `γ` under one `λ` binder. -/
def upTermSubst (γ : Nat → Term) : Nat → Term
  | 0     => .var 0
  | n + 1 => renameTerm Nat.succ (γ n)

/-- Parallel term-variable substitution inside System `F` terms, shifting free type variables in
substituted terms when crossing a `Λ` type binder (`tlam`) to avoid type-variable capture. -/
def substTerm (γ : Nat → Term) : Term → Term
  | .var x     => γ x
  | .lam τ t   => .lam τ (substTerm (upTermSubst γ) t)
  | .app t₁ t₂ => .app (substTerm γ t₁) (substTerm γ t₂)
  | .tlam t    => .tlam (substTerm (fun i => renameTyInTerm Nat.succ (γ i)) t)
  | .tapp t σ  => .tapp (substTerm γ t) σ

/-- Single term-variable substitution `t[u/0]` replacing term variable `0` by `u` and decrementing
all higher term variables. -/
def substTerm0 (u t : Term) : Term :=
  substTerm (consEnv u Term.var) t

/-! ## Section 3: Renaming and Substitution Algebra -/

/-- `upRen id` is pointwise the identity. -/
@[simp] theorem upRen_id : upRen id = id := by
  funext n; cases n <;> rfl

/-- `upRen` preserves function composition. -/
theorem upRen_comp (r₂ r₁ : Nat → Nat) : upRen r₂ ∘ upRen r₁ = upRen (r₂ ∘ r₁) := by
  funext n; cases n <;> rfl

/-- Pointwise extensionality for `renameTy`. -/
theorem renameTy_ext {r₁ r₂ : Nat → Nat} (h : ∀ n, r₁ n = r₂ n) :
    ∀ τ, renameTy r₁ τ = renameTy r₂ τ
  | .tvar n    => by simp [renameTy, h]
  | .arr τ₁ τ₂ => by simp [renameTy, renameTy_ext h τ₁, renameTy_ext h τ₂]
  | .all τ     => by
      simp only [renameTy]
      congr 1
      apply renameTy_ext
      intro n; cases n with
      | zero => rfl
      | succ k => simp [upRen, h]

/-- Renaming a type by the identity is the identity. -/
@[simp] theorem renameTy_id : ∀ τ : Ty, renameTy id τ = τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by simp [renameTy, renameTy_id τ₁, renameTy_id τ₂]
  | .all τ     => by simp [renameTy, renameTy_id τ]

/-- Composition law for type renaming. -/
theorem renameTy_comp (r₂ r₁ : Nat → Nat) :
    ∀ τ : Ty, renameTy r₂ (renameTy r₁ τ) = renameTy (r₂ ∘ r₁) τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by simp [renameTy, renameTy_comp r₂ r₁ τ₁, renameTy_comp r₂ r₁ τ₂]
  | .all τ     => by simp [renameTy, renameTy_comp (upRen r₂) (upRen r₁) τ, upRen_comp]

/-- Pointwise extensionality for `substTy`. -/
theorem substTy_ext {ξ₁ ξ₂ : Nat → Ty} (h : ∀ n, ξ₁ n = ξ₂ n) :
    ∀ τ, substTy ξ₁ τ = substTy ξ₂ τ
  | .tvar n    => h n
  | .arr τ₁ τ₂ => by simp [substTy, substTy_ext h τ₁, substTy_ext h τ₂]
  | .all τ     => by
      simp only [substTy]
      congr 1
      apply substTy_ext
      intro n; cases n with
      | zero => rfl
      | succ k => simp [upTySubst, h]

/-- Lifting the identity type substitution `Ty.tvar` yields `Ty.tvar`. -/
@[simp] theorem upTySubst_tvar : upTySubst Ty.tvar = Ty.tvar := by
  funext n; cases n <;> rfl

/-- Substituting every type variable by itself is the identity. -/
@[simp] theorem substTy_id : ∀ τ : Ty, substTy Ty.tvar τ = τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by simp [substTy, substTy_id τ₁, substTy_id τ₂]
  | .all τ     => by simp [substTy, substTy_id τ]

/-- Type substitution along `Ty.tvar ∘ r` equals `renameTy r`. -/
theorem substTy_tvar_comp (r : Nat → Nat) :
    ∀ τ : Ty, substTy (fun n => .tvar (r n)) τ = renameTy r τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by simp [substTy, renameTy, substTy_tvar_comp r τ₁, substTy_tvar_comp r τ₂]
  | .all τ     => by
      simp only [substTy, renameTy]
      congr 1
      rw [← substTy_tvar_comp (upRen r) τ]
      apply substTy_ext
      intro n; cases n <;> rfl

/-- Fusing a type substitution after a type renaming. -/
theorem substTy_renameTy (ξ : Nat → Ty) (r : Nat → Nat) :
    ∀ τ : Ty, substTy ξ (renameTy r τ) = substTy (fun n => ξ (r n)) τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by simp [renameTy, substTy, substTy_renameTy ξ r τ₁, substTy_renameTy ξ r τ₂]
  | .all τ     => by
      simp only [renameTy, substTy]
      congr 1
      rw [substTy_renameTy (upTySubst ξ) (upRen r) τ]
      apply substTy_ext
      intro n; cases n <;> rfl

/-- Fusing a type renaming after a type substitution. -/
theorem renameTy_substTy (r : Nat → Nat) (ξ : Nat → Ty) :
    ∀ τ : Ty, renameTy r (substTy ξ τ) = substTy (fun n => renameTy r (ξ n)) τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by simp [renameTy, substTy, renameTy_substTy r ξ τ₁, renameTy_substTy r ξ τ₂]
  | .all τ     => by
      simp only [renameTy, substTy]
      congr 1
      rw [renameTy_substTy (upRen r) (upTySubst ξ) τ]
      apply substTy_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upTySubst, renameTy_comp]
          apply renameTy_ext
          intro m; rfl

/-- Composition law for parallel type substitutions. -/
theorem substTy_comp (ξ₂ ξ₁ : Nat → Ty) :
    ∀ τ : Ty, substTy ξ₂ (substTy ξ₁ τ) = substTy (fun n => substTy ξ₂ (ξ₁ n)) τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by simp [substTy, substTy_comp ξ₂ ξ₁ τ₁, substTy_comp ξ₂ ξ₁ τ₂]
  | .all τ     => by
      simp only [substTy]
      congr 1
      rw [substTy_comp (upTySubst ξ₂) (upTySubst ξ₁) τ]
      apply substTy_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upTySubst]
          rw [substTy_renameTy, renameTy_substTy]
          apply substTy_ext
          intro m; rfl

/-- Shifting a type up by `1` and substituting for index `0` cancels out. -/
@[simp] theorem substTy0_renameTy_succ (σ τ : Ty) :
    substTy0 σ (renameTy Nat.succ τ) = τ := by
  unfold substTy0
  rw [substTy_renameTy]
  have h : (fun n => consEnv σ Ty.tvar (Nat.succ n)) = Ty.tvar := by funext n; rfl
  rw [h, substTy_id]

/-- Commutation of type renaming with single type substitution. -/
theorem renameTy_substTy0 (r : Nat → Nat) (σ τ : Ty) :
    renameTy r (substTy0 σ τ) = substTy0 (renameTy r σ) (renameTy (upRen r) τ) := by
  unfold substTy0
  rw [renameTy_substTy, substTy_renameTy]
  apply substTy_ext
  intro n; cases n <;> rfl

/-- Commutation of parallel type substitution with single type substitution. -/
theorem substTy_substTy0 (ξ : Nat → Ty) (σ τ : Ty) :
    substTy ξ (substTy0 σ τ) = substTy0 (substTy ξ σ) (substTy (upTySubst ξ) τ) := by
  unfold substTy0
  rw [substTy_comp, substTy_comp]
  apply substTy_ext
  intro n; cases n with
  | zero => rfl
  | succ k =>
      simp only [consEnv, upTySubst]
      exact (substTy0_renameTy_succ (substTy ξ σ) (ξ k)).symm

/-- Pointwise extensionality for `renameTyInTerm`. -/
theorem renameTyInTerm_ext {r₁ r₂ : Nat → Nat} (h : ∀ n, r₁ n = r₂ n) :
    ∀ t, renameTyInTerm r₁ t = renameTyInTerm r₂ t
  | .var _     => rfl
  | .lam τ t   => by simp [renameTyInTerm, renameTy_ext h τ, renameTyInTerm_ext h t]
  | .app t₁ t₂ => by simp [renameTyInTerm, renameTyInTerm_ext h t₁, renameTyInTerm_ext h t₂]
  | .tlam t    => by
      simp only [renameTyInTerm]
      congr 1
      apply renameTyInTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k => simp [upRen, h]
  | .tapp t σ  => by simp [renameTyInTerm, renameTyInTerm_ext h t, renameTy_ext h σ]

/-- Identity law for `renameTyInTerm`. -/
@[simp] theorem renameTyInTerm_id : ∀ t : Term, renameTyInTerm id t = t
  | .var _     => rfl
  | .lam τ t   => by simp [renameTyInTerm, renameTyInTerm_id t]
  | .app t₁ t₂ => by simp [renameTyInTerm, renameTyInTerm_id t₁, renameTyInTerm_id t₂]
  | .tlam t    => by simp [renameTyInTerm, renameTyInTerm_id t]
  | .tapp t σ  => by simp [renameTyInTerm, renameTyInTerm_id t]

/-- Composition law for `renameTyInTerm`. -/
theorem renameTyInTerm_comp (r₂ r₁ : Nat → Nat) :
    ∀ t : Term, renameTyInTerm r₂ (renameTyInTerm r₁ t) = renameTyInTerm (r₂ ∘ r₁) t
  | .var _     => rfl
  | .lam τ t   => by simp [renameTyInTerm, renameTy_comp, renameTyInTerm_comp r₂ r₁ t]
  | .app t₁ t₂ => by
      simp [renameTyInTerm, renameTyInTerm_comp r₂ r₁ t₁, renameTyInTerm_comp r₂ r₁ t₂]
  | .tlam t    => by
      simp [renameTyInTerm, renameTyInTerm_comp (upRen r₂) (upRen r₁) t, upRen_comp]
  | .tapp t σ  => by simp [renameTyInTerm, renameTyInTerm_comp r₂ r₁ t, renameTy_comp]

/-- Pointwise extensionality for `substTyInTerm`. -/
theorem substTyInTerm_ext {ξ₁ ξ₂ : Nat → Ty} (h : ∀ n, ξ₁ n = ξ₂ n) :
    ∀ t, substTyInTerm ξ₁ t = substTyInTerm ξ₂ t
  | .var _     => rfl
  | .lam τ t   => by simp [substTyInTerm, substTy_ext h τ, substTyInTerm_ext h t]
  | .app t₁ t₂ => by simp [substTyInTerm, substTyInTerm_ext h t₁, substTyInTerm_ext h t₂]
  | .tlam t    => by
      simp only [substTyInTerm]
      congr 1
      apply substTyInTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k => simp [upTySubst, h]
  | .tapp t σ  => by simp [substTyInTerm, substTyInTerm_ext h t, substTy_ext h σ]

/-- Identity law for `substTyInTerm`. -/
@[simp] theorem substTyInTerm_id : ∀ t : Term, substTyInTerm Ty.tvar t = t
  | .var _     => rfl
  | .lam τ t   => by simp [substTyInTerm, substTyInTerm_id t]
  | .app t₁ t₂ => by simp [substTyInTerm, substTyInTerm_id t₁, substTyInTerm_id t₂]
  | .tlam t    => by simp [substTyInTerm, substTyInTerm_id t]
  | .tapp t σ  => by simp [substTyInTerm, substTyInTerm_id t]

/-- Type substitution along `Ty.tvar ∘ r` inside a term equals `renameTyInTerm r`. -/
theorem substTyInTerm_tvar_comp (r : Nat → Nat) :
    ∀ t : Term, substTyInTerm (fun n => .tvar (r n)) t = renameTyInTerm r t
  | .var _     => rfl
  | .lam τ t   => by
      simp [substTyInTerm, renameTyInTerm, substTy_tvar_comp, substTyInTerm_tvar_comp r t]
  | .app t₁ t₂ => by
      simp [substTyInTerm, renameTyInTerm,
            substTyInTerm_tvar_comp r t₁, substTyInTerm_tvar_comp r t₂]
  | .tlam t    => by
      simp only [substTyInTerm, renameTyInTerm]
      congr 1
      rw [← substTyInTerm_tvar_comp (upRen r) t]
      apply substTyInTerm_ext
      intro n; cases n <;> rfl
  | .tapp t σ  => by
      simp [substTyInTerm, renameTyInTerm, substTy_tvar_comp, substTyInTerm_tvar_comp r t]

/-- Substituting `.tvar 0` for type variable `0` inside a term is a pure type-variable renaming. -/
theorem substTyInTerm0_tvar0_eq_rename (t : Term) :
    substTyInTerm0 (.tvar 0) t = renameTyInTerm (fun n => match n with | 0 => 0 | k + 1 => k) t := by
  unfold substTyInTerm0
  rw [← substTyInTerm_tvar_comp]
  apply substTyInTerm_ext
  intro n; cases n <;> rfl

/-- Fusing `substTyInTerm` after `renameTyInTerm`. -/
theorem substTyInTerm_renameTyInTerm (ξ : Nat → Ty) (r : Nat → Nat) :
    ∀ t : Term, substTyInTerm ξ (renameTyInTerm r t) = substTyInTerm (fun n => ξ (r n)) t
  | .var _     => rfl
  | .lam τ t   => by
      simp [renameTyInTerm, substTyInTerm, substTy_renameTy, substTyInTerm_renameTyInTerm ξ r t]
  | .app t₁ t₂ => by
      simp [renameTyInTerm, substTyInTerm,
            substTyInTerm_renameTyInTerm ξ r t₁, substTyInTerm_renameTyInTerm ξ r t₂]
  | .tlam t    => by
      simp only [renameTyInTerm, substTyInTerm]
      congr 1
      rw [substTyInTerm_renameTyInTerm (upTySubst ξ) (upRen r) t]
      apply substTyInTerm_ext
      intro n; cases n <;> rfl
  | .tapp t σ  => by
      simp [renameTyInTerm, substTyInTerm, substTy_renameTy, substTyInTerm_renameTyInTerm ξ r t]

/-- Fusing `renameTyInTerm` after `substTyInTerm`. -/
theorem renameTyInTerm_substTyInTerm (r : Nat → Nat) (ξ : Nat → Ty) :
    ∀ t : Term, renameTyInTerm r (substTyInTerm ξ t) =
      substTyInTerm (fun n => renameTy r (ξ n)) t
  | .var _     => rfl
  | .lam τ t   => by
      simp [renameTyInTerm, substTyInTerm, renameTy_substTy, renameTyInTerm_substTyInTerm r ξ t]
  | .app t₁ t₂ => by
      simp [renameTyInTerm, substTyInTerm,
            renameTyInTerm_substTyInTerm r ξ t₁, renameTyInTerm_substTyInTerm r ξ t₂]
  | .tlam t    => by
      simp only [renameTyInTerm, substTyInTerm]
      congr 1
      rw [renameTyInTerm_substTyInTerm (upRen r) (upTySubst ξ) t]
      apply substTyInTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upTySubst, renameTy_comp]
          apply renameTy_ext
          intro m; rfl
  | .tapp t σ  => by
      simp [renameTyInTerm, substTyInTerm, renameTy_substTy, renameTyInTerm_substTyInTerm r ξ t]

/-- Composition law for `substTyInTerm`. -/
theorem substTyInTerm_comp (ξ₂ ξ₁ : Nat → Ty) :
    ∀ t : Term, substTyInTerm ξ₂ (substTyInTerm ξ₁ t) =
      substTyInTerm (fun n => substTy ξ₂ (ξ₁ n)) t
  | .var _     => rfl
  | .lam τ t   => by simp [substTyInTerm, substTy_comp, substTyInTerm_comp ξ₂ ξ₁ t]
  | .app t₁ t₂ => by
      simp [substTyInTerm, substTyInTerm_comp ξ₂ ξ₁ t₁, substTyInTerm_comp ξ₂ ξ₁ t₂]
  | .tlam t    => by
      simp only [substTyInTerm]
      congr 1
      rw [substTyInTerm_comp (upTySubst ξ₂) (upTySubst ξ₁) t]
      apply substTyInTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upTySubst]
          rw [substTy_renameTy, renameTy_substTy]
          apply substTy_ext
          intro m; rfl
  | .tapp t σ  => by simp [substTyInTerm, substTy_comp, substTyInTerm_comp ξ₂ ξ₁ t]

/-- Shifting all type variables in a term up by `1` and substituting for index `0` cancels out. -/
@[simp] theorem substTyInTerm0_renameTyInTerm_succ (σ : Ty) (t : Term) :
    substTyInTerm0 σ (renameTyInTerm Nat.succ t) = t := by
  unfold substTyInTerm0
  rw [substTyInTerm_renameTyInTerm]
  have h : (fun n => consEnv σ Ty.tvar (Nat.succ n)) = Ty.tvar := by funext n; rfl
  rw [h, substTyInTerm_id]

/-- Single type substitution after a lifted parallel type substitution extends the environment. -/
theorem substTyInTerm0_upTySubst (σ : Ty) (ξ : Nat → Ty) (t : Term) :
    substTyInTerm0 σ (substTyInTerm (upTySubst ξ) t) = substTyInTerm (consEnv σ ξ) t := by
  unfold substTyInTerm0
  rw [substTyInTerm_comp]
  apply substTyInTerm_ext
  intro n; cases n with
  | zero => rfl
  | succ k => exact substTy0_renameTy_succ σ (ξ k)

/-- Commutation of `substTyInTerm` with `substTyInTerm0`. -/
theorem substTyInTerm_substTyInTerm0 (ξ : Nat → Ty) (σ : Ty) (t : Term) :
    substTyInTerm ξ (substTyInTerm0 σ t) =
      substTyInTerm0 (substTy ξ σ) (substTyInTerm (upTySubst ξ) t) := by
  unfold substTyInTerm0
  rw [substTyInTerm_comp, substTyInTerm_comp]
  apply substTyInTerm_ext
  intro n; cases n with
  | zero => rfl
  | succ k =>
      simp only [consEnv, upTySubst]
      exact (substTy0_renameTy_succ (substTy ξ σ) (ξ k)).symm

/-- Pointwise extensionality for `renameTerm`. -/
theorem renameTerm_ext {r₁ r₂ : Nat → Nat} (h : ∀ n, r₁ n = r₂ n) :
    ∀ t, renameTerm r₁ t = renameTerm r₂ t
  | .var x     => by simp [renameTerm, h]
  | .lam τ t   => by
      simp only [renameTerm]
      congr 1
      apply renameTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k => simp [upRen, h]
  | .app t₁ t₂ => by simp [renameTerm, renameTerm_ext h t₁, renameTerm_ext h t₂]
  | .tlam t    => by simp [renameTerm, renameTerm_ext h t]
  | .tapp t σ  => by simp [renameTerm, renameTerm_ext h t]

/-- Identity law for `renameTerm`. -/
@[simp] theorem renameTerm_id : ∀ t : Term, renameTerm id t = t
  | .var _     => rfl
  | .lam τ t   => by simp [renameTerm, renameTerm_id t]
  | .app t₁ t₂ => by simp [renameTerm, renameTerm_id t₁, renameTerm_id t₂]
  | .tlam t    => by simp [renameTerm, renameTerm_id t]
  | .tapp t σ  => by simp [renameTerm, renameTerm_id t]

/-- Composition law for `renameTerm`. -/
theorem renameTerm_comp (r₂ r₁ : Nat → Nat) :
    ∀ t : Term, renameTerm r₂ (renameTerm r₁ t) = renameTerm (r₂ ∘ r₁) t
  | .var _     => rfl
  | .lam τ t   => by simp [renameTerm, renameTerm_comp (upRen r₂) (upRen r₁) t, upRen_comp]
  | .app t₁ t₂ => by simp [renameTerm, renameTerm_comp r₂ r₁ t₁, renameTerm_comp r₂ r₁ t₂]
  | .tlam t    => by simp [renameTerm, renameTerm_comp r₂ r₁ t]
  | .tapp t σ  => by simp [renameTerm, renameTerm_comp r₂ r₁ t]

/-- Term-variable renaming and type-variable renaming commute. -/
theorem renameTerm_renameTyInTerm (r s : Nat → Nat) :
    ∀ t : Term, renameTerm r (renameTyInTerm s t) = renameTyInTerm s (renameTerm r t)
  | .var _     => rfl
  | .lam τ t   => by simp [renameTerm, renameTyInTerm, renameTerm_renameTyInTerm (upRen r) s t]
  | .app t₁ t₂ => by
      simp [renameTerm, renameTyInTerm,
            renameTerm_renameTyInTerm r s t₁, renameTerm_renameTyInTerm r s t₂]
  | .tlam t    => by simp [renameTerm, renameTyInTerm, renameTerm_renameTyInTerm r (upRen s) t]
  | .tapp t σ  => by simp [renameTerm, renameTyInTerm, renameTerm_renameTyInTerm r s t]

/-- Term-variable renaming and type-variable substitution commute. -/
theorem renameTerm_substTyInTerm (r : Nat → Nat) (ξ : Nat → Ty) :
    ∀ t : Term, renameTerm r (substTyInTerm ξ t) = substTyInTerm ξ (renameTerm r t)
  | .var _     => rfl
  | .lam τ t   => by simp [renameTerm, substTyInTerm, renameTerm_substTyInTerm (upRen r) ξ t]
  | .app t₁ t₂ => by
      simp [renameTerm, substTyInTerm,
            renameTerm_substTyInTerm r ξ t₁, renameTerm_substTyInTerm r ξ t₂]
  | .tlam t    => by
      simp [renameTerm, substTyInTerm, renameTerm_substTyInTerm r (upTySubst ξ) t]
  | .tapp t σ  => by simp [renameTerm, substTyInTerm, renameTerm_substTyInTerm r ξ t]

/-- Pointwise extensionality for `substTerm`. -/
theorem substTerm_ext {γ₁ γ₂ : Nat → Term} (h : ∀ n, γ₁ n = γ₂ n) :
    ∀ t, substTerm γ₁ t = substTerm γ₂ t
  | .var x     => h x
  | .lam τ t   => by
      simp only [substTerm]
      congr 1
      apply substTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k => simp [upTermSubst, h]
  | .app t₁ t₂ => by simp [substTerm, substTerm_ext h t₁, substTerm_ext h t₂]
  | .tlam t    => by
      simp only [substTerm]
      congr 1
      apply substTerm_ext
      intro n; simp [h]
  | .tapp t σ  => by simp [substTerm, substTerm_ext h t]

/-- Lifting the identity term substitution yields `Term.var`. -/
@[simp] theorem upTermSubst_var : upTermSubst Term.var = Term.var := by
  funext n; cases n <;> rfl

/-- Identity law for `substTerm`. -/
@[simp] theorem substTerm_id : ∀ t : Term, substTerm Term.var t = t
  | .var _     => rfl
  | .lam τ t   => by simp [substTerm, substTerm_id t]
  | .app t₁ t₂ => by simp [substTerm, substTerm_id t₁, substTerm_id t₂]
  | .tlam t    => by
      simp only [substTerm]
      congr 1
      have h : (fun i => renameTyInTerm Nat.succ (Term.var i)) = Term.var := by funext i; rfl
      rw [h, substTerm_id]
  | .tapp t σ  => by simp [substTerm, substTerm_id t]

/-- Term substitution along `Term.var ∘ r` equals `renameTerm r`. -/
theorem substTerm_var_comp (r : Nat → Nat) :
    ∀ t : Term, substTerm (fun i => .var (r i)) t = renameTerm r t
  | .var _     => rfl
  | .lam τ t   => by
      simp only [substTerm, renameTerm]
      congr 1
      rw [← substTerm_var_comp (upRen r) t]
      apply substTerm_ext
      intro n; cases n <;> rfl
  | .app t₁ t₂ => by
      simp [substTerm, renameTerm, substTerm_var_comp r t₁, substTerm_var_comp r t₂]
  | .tlam t    => by
      simp only [substTerm, renameTerm]
      congr 1
      exact substTerm_var_comp r t
  | .tapp t σ  => by simp [substTerm, renameTerm, substTerm_var_comp r t]

/-- Substituting `.var 0` for term variable `0` is a pure term-variable renaming. -/
theorem substTerm0_var0_eq_rename (t : Term) :
    substTerm0 (.var 0) t = renameTerm (fun n => match n with | 0 => 0 | k + 1 => k) t := by
  unfold substTerm0
  rw [← substTerm_var_comp]
  apply substTerm_ext
  intro n; cases n <;> rfl

/-- Fusing `substTerm` after `renameTerm`. -/
theorem substTerm_renameTerm (γ : Nat → Term) (r : Nat → Nat) :
    ∀ t : Term, substTerm γ (renameTerm r t) = substTerm (fun i => γ (r i)) t
  | .var _     => rfl
  | .lam τ t   => by
      simp only [renameTerm, substTerm]
      congr 1
      rw [substTerm_renameTerm (upTermSubst γ) (upRen r) t]
      apply substTerm_ext
      intro n; cases n <;> rfl
  | .app t₁ t₂ => by
      simp [renameTerm, substTerm, substTerm_renameTerm γ r t₁, substTerm_renameTerm γ r t₂]
  | .tlam t    => by
      simp only [renameTerm, substTerm]
      congr 1
      exact substTerm_renameTerm (fun i => renameTyInTerm Nat.succ (γ i)) r t
  | .tapp t σ  => by simp [renameTerm, substTerm, substTerm_renameTerm γ r t]

/-- Fusing `renameTerm` after `substTerm`. -/
theorem renameTerm_substTerm (r : Nat → Nat) (γ : Nat → Term) :
    ∀ t : Term, renameTerm r (substTerm γ t) = substTerm (fun i => renameTerm r (γ i)) t
  | .var _     => rfl
  | .lam τ t   => by
      simp only [renameTerm, substTerm]
      congr 1
      rw [renameTerm_substTerm (upRen r) (upTermSubst γ) t]
      apply substTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upTermSubst, renameTerm_comp]
          apply renameTerm_ext
          intro m; rfl
  | .app t₁ t₂ => by
      simp [renameTerm, substTerm, renameTerm_substTerm r γ t₁, renameTerm_substTerm r γ t₂]
  | .tlam t    => by
      simp only [renameTerm, substTerm]
      congr 1
      rw [renameTerm_substTerm r (fun i => renameTyInTerm Nat.succ (γ i)) t]
      apply substTerm_ext
      intro i
      exact renameTerm_renameTyInTerm r Nat.succ (γ i)
  | .tapp t σ  => by simp [renameTerm, substTerm, renameTerm_substTerm r γ t]

/-- Commutation of type-variable renaming with parallel term substitution. -/
theorem renameTyInTerm_substTerm (s : Nat → Nat) (γ : Nat → Term) :
    ∀ t : Term, renameTyInTerm s (substTerm γ t) =
      substTerm (fun i => renameTyInTerm s (γ i)) (renameTyInTerm s t)
  | .var _     => rfl
  | .lam τ t   => by
      simp only [renameTyInTerm, substTerm]
      congr 1
      rw [renameTyInTerm_substTerm s (upTermSubst γ) t]
      apply substTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upTermSubst]
          exact (renameTerm_renameTyInTerm Nat.succ s (γ k)).symm
  | .app t₁ t₂ => by
      simp [renameTyInTerm, substTerm,
            renameTyInTerm_substTerm s γ t₁, renameTyInTerm_substTerm s γ t₂]
  | .tlam t    => by
      simp only [renameTyInTerm, substTerm]
      congr 1
      rw [renameTyInTerm_substTerm (upRen s) (fun i => renameTyInTerm Nat.succ (γ i)) t]
      apply substTerm_ext
      intro i
      rw [renameTyInTerm_comp, renameTyInTerm_comp]
      apply renameTyInTerm_ext
      intro n; rfl
  | .tapp t σ  => by simp [renameTyInTerm, substTerm, renameTyInTerm_substTerm s γ t]

/-- Commutation of parallel type substitution with parallel term substitution. -/
theorem substTyInTerm_substTerm (ξ : Nat → Ty) (γ : Nat → Term) :
    ∀ t : Term, substTyInTerm ξ (substTerm γ t) =
      substTerm (fun i => substTyInTerm ξ (γ i)) (substTyInTerm ξ t)
  | .var _     => rfl
  | .lam τ t   => by
      simp only [substTyInTerm, substTerm]
      congr 1
      rw [substTyInTerm_substTerm ξ (upTermSubst γ) t]
      apply substTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upTermSubst]
          exact (renameTerm_substTyInTerm Nat.succ ξ (γ k)).symm
  | .app t₁ t₂ => by
      simp [substTyInTerm, substTerm,
            substTyInTerm_substTerm ξ γ t₁, substTyInTerm_substTerm ξ γ t₂]
  | .tlam t    => by
      simp only [substTyInTerm, substTerm]
      congr 1
      rw [substTyInTerm_substTerm (upTySubst ξ) (fun i => renameTyInTerm Nat.succ (γ i)) t]
      apply substTerm_ext
      intro i
      rw [substTyInTerm_renameTyInTerm, renameTyInTerm_substTyInTerm]
      apply substTyInTerm_ext
      intro n; rfl
  | .tapp t σ  => by simp [substTyInTerm, substTerm, substTyInTerm_substTerm ξ γ t]

/-- Composition law for parallel term substitutions. -/
theorem substTerm_comp (γ₂ γ₁ : Nat → Term) :
    ∀ t : Term, substTerm γ₂ (substTerm γ₁ t) = substTerm (fun i => substTerm γ₂ (γ₁ i)) t
  | .var _     => rfl
  | .lam τ t   => by
      simp only [substTerm]
      congr 1
      rw [substTerm_comp (upTermSubst γ₂) (upTermSubst γ₁) t]
      apply substTerm_ext
      intro n; cases n with
      | zero => rfl
      | succ k =>
          simp only [upTermSubst]
          rw [substTerm_renameTerm, renameTerm_substTerm]
          apply substTerm_ext
          intro m; rfl
  | .app t₁ t₂ => by simp [substTerm, substTerm_comp γ₂ γ₁ t₁, substTerm_comp γ₂ γ₁ t₂]
  | .tlam t    => by
      simp only [substTerm]
      congr 1
      rw [substTerm_comp (fun i => renameTyInTerm Nat.succ (γ₂ i))
                         (fun i => renameTyInTerm Nat.succ (γ₁ i)) t]
      apply substTerm_ext
      intro i
      exact (renameTyInTerm_substTerm Nat.succ γ₂ (γ₁ i)).symm
  | .tapp t σ  => by simp [substTerm, substTerm_comp γ₂ γ₁ t]

/-- Shifting all term variables up by `1` and substituting for index `0` cancels out. -/
@[simp] theorem substTerm0_renameTerm_succ (u t : Term) :
    substTerm0 u (renameTerm Nat.succ t) = t := by
  unfold substTerm0
  rw [substTerm_renameTerm]
  have h : (fun i => consEnv u Term.var (Nat.succ i)) = Term.var := by funext i; rfl
  rw [h, substTerm_id]

/-- Single term substitution after a lifted parallel term substitution extends the environment. -/
theorem substTerm0_upTermSubst (u : Term) (γ : Nat → Term) (t : Term) :
    substTerm0 u (substTerm (upTermSubst γ) t) = substTerm (consEnv u γ) t := by
  unfold substTerm0
  rw [substTerm_comp]
  apply substTerm_ext
  intro i; cases i with
  | zero => rfl
  | succ k => exact substTerm0_renameTerm_succ u (γ k)

/-- Commutation of parallel term substitution with single term substitution. -/
theorem substTerm_substTerm0 (γ : Nat → Term) (u t : Term) :
    substTerm γ (substTerm0 u t) =
      substTerm0 (substTerm γ u) (substTerm (upTermSubst γ) t) := by
  unfold substTerm0
  rw [substTerm_comp, substTerm_comp]
  apply substTerm_ext
  intro i; cases i with
  | zero => rfl
  | succ k =>
      simp only [consEnv, upTermSubst]
      exact (substTerm0_renameTerm_succ (substTerm γ u) (γ k)).symm

/-- Commutation of parallel type substitution with single term substitution. -/
theorem substTyInTerm_substTerm0 (ξ : Nat → Ty) (u t : Term) :
    substTyInTerm ξ (substTerm0 u t) =
      substTerm0 (substTyInTerm ξ u) (substTyInTerm ξ t) := by
  unfold substTerm0
  rw [substTyInTerm_substTerm]
  apply substTerm_ext
  intro i; cases i <;> rfl

/-- Commutation of type renaming with single term substitution. -/
theorem renameTyInTerm_substTerm0 (s : Nat → Nat) (u t : Term) :
    renameTyInTerm s (substTerm0 u t) =
      substTerm0 (renameTyInTerm s u) (renameTyInTerm s t) := by
  unfold substTerm0
  rw [renameTyInTerm_substTerm]
  apply substTerm_ext
  intro i; cases i <;> rfl

/-- Commutation of term renaming with single term substitution. -/
theorem renameTerm_substTerm0 (r : Nat → Nat) (u t : Term) :
    renameTerm r (substTerm0 u t) =
      substTerm0 (renameTerm r u) (renameTerm (upRen r) t) := by
  unfold substTerm0
  rw [renameTerm_substTerm, substTerm_renameTerm]
  apply substTerm_ext
  intro i; cases i <;> rfl

/-- Key `tlam`-beta identity: substituting `σ` for type variable `0` after shifting `γ` and
lifting `ξ` collapses to simultaneous substitution `(consEnv σ ξ, γ)`. -/
theorem substTyInTerm0_substTerm_shift_up (σ : Ty) (γ : Nat → Term) (ξ : Nat → Ty) (t : Term) :
    substTyInTerm0 σ
      (substTerm (fun i => renameTyInTerm Nat.succ (γ i)) (substTyInTerm (upTySubst ξ) t)) =
    substTerm γ (substTyInTerm (consEnv σ ξ) t) := by
  unfold substTyInTerm0
  rw [substTyInTerm_substTerm]
  have h1 : (fun i => substTyInTerm (consEnv σ Ty.tvar) (renameTyInTerm Nat.succ (γ i))) = γ := by
    funext i
    exact substTyInTerm0_renameTyInTerm_succ σ (γ i)
  rw [h1]
  congr 1
  exact substTyInTerm0_upTySubst σ ξ t

/-- Commutation of parallel term substitution with single type substitution. -/
theorem substTerm_substTyInTerm0 (γ : Nat → Term) (σ : Ty) (t : Term) :
    substTerm γ (substTyInTerm0 σ t) =
      substTyInTerm0 σ (substTerm (fun i => renameTyInTerm Nat.succ (γ i)) t) := by
  unfold substTyInTerm0
  rw [substTyInTerm_substTerm]
  have h : (fun i => substTyInTerm (consEnv σ Ty.tvar) (renameTyInTerm Nat.succ (γ i))) = γ := by
    funext i
    exact substTyInTerm0_renameTyInTerm_succ σ (γ i)
  rw [h]

/-- Commutation of type renaming with single type substitution inside a term. -/
theorem renameTyInTerm_substTyInTerm0 (r : Nat → Nat) (σ : Ty) (t : Term) :
    renameTyInTerm r (substTyInTerm0 σ t) =
      substTyInTerm0 (renameTy r σ) (renameTyInTerm (upRen r) t) := by
  unfold substTyInTerm0
  rw [renameTyInTerm_substTyInTerm, substTyInTerm_renameTyInTerm]
  apply substTyInTerm_ext
  intro n; cases n <;> rfl

/-! ## Section 4: Type Well-Formedness and System `F` Typing Judgment -/

/-- Well-formedness `TyWF Δ τ`: all free type variables of `τ` are strictly below `Δ`. -/
def TyWF (Δ : Nat) : Ty → Prop
  | .tvar n    => n < Δ
  | .arr τ₁ τ₂ => TyWF Δ τ₁ ∧ TyWF Δ τ₂
  | .all τ     => TyWF (Δ + 1) τ

/-- Type well-formedness is preserved by type renaming. -/
theorem tyWF_renameTy {Δ Δ' : Nat} {r : Nat → Nat} (hr : ∀ n < Δ, r n < Δ') :
    ∀ {τ : Ty}, TyWF Δ τ → TyWF Δ' (renameTy r τ)
  | .tvar n, h => hr n h
  | .arr _ _, ⟨h₁, h₂⟩ => ⟨tyWF_renameTy hr h₁, tyWF_renameTy hr h₂⟩
  | .all _, h => by
      refine tyWF_renameTy (Δ := Δ + 1) (Δ' := Δ' + 1) (r := upRen r) ?_ h
      intro n hn
      cases n with
      | zero => exact Nat.zero_lt_succ Δ'
      | succ k => exact Nat.succ_lt_succ (hr k (Nat.lt_of_succ_lt_succ hn))

/-- General reflection of `TyWF` backward along a renaming `r`. -/
theorem tyWF_reflect_renameTy {Δ Δ' : Nat} {r : Nat → Nat} (hr : ∀ n, r n < Δ' → n < Δ) :
    ∀ {τ : Ty}, TyWF Δ' (renameTy r τ) → TyWF Δ τ
  | .tvar n, h => hr n h
  | .arr _ _, ⟨h₁, h₂⟩ => ⟨tyWF_reflect_renameTy hr h₁, tyWF_reflect_renameTy hr h₂⟩
  | .all _, h => by
      refine tyWF_reflect_renameTy (Δ := Δ + 1) (Δ' := Δ' + 1) (r := upRen r) ?_ h
      intro n hn
      cases n with
      | zero => exact Nat.zero_lt_succ Δ
      | succ k => exact Nat.succ_lt_succ (hr k (Nat.lt_of_succ_lt_succ hn))

/-- Shifting a type up by `1` preserves `TyWF` into `Δ + 1`. -/
theorem tyWF_renameTy_succ {Δ : Nat} {τ : Ty} (h : TyWF Δ τ) :
    TyWF (Δ + 1) (renameTy Nat.succ τ) :=
  tyWF_renameTy (fun _ hn => Nat.succ_lt_succ hn) h

/-- Reflecting `TyWF (Δ + 1)` back along `renameTy Nat.succ`. -/
theorem tyWF_of_renameTy_succ {Δ : Nat} {τ : Ty} (h : TyWF (Δ + 1) (renameTy Nat.succ τ)) :
    TyWF Δ τ :=
  tyWF_reflect_renameTy (fun _ hn => Nat.lt_of_succ_lt_succ hn) h

/-- Parallel type substitution preserves `TyWF`. -/
theorem tyWF_substTy {Δ Δ' : Nat} {ξ : Nat → Ty} (hξ : ∀ n < Δ, TyWF Δ' (ξ n)) :
    ∀ {τ : Ty}, TyWF Δ τ → TyWF Δ' (substTy ξ τ)
  | .tvar n, h => hξ n h
  | .arr _ _, ⟨h₁, h₂⟩ => ⟨tyWF_substTy hξ h₁, tyWF_substTy hξ h₂⟩
  | .all _, h => by
      refine tyWF_substTy (Δ := Δ + 1) (Δ' := Δ' + 1) (ξ := upTySubst ξ) ?_ h
      intro n hn
      cases n with
      | zero => exact Nat.zero_lt_succ Δ'
      | succ k => exact tyWF_renameTy_succ (hξ k (Nat.lt_of_succ_lt_succ hn))

/-- Single type substitution `substTy0 σ τ` preserves `TyWF`. -/
theorem tyWF_substTy0 {Δ : Nat} {σ τ : Ty} (hτ : TyWF (Δ + 1) τ) (hσ : TyWF Δ σ) :
    TyWF Δ (substTy0 σ τ) := by
  refine tyWF_substTy (Δ := Δ + 1) (Δ' := Δ) (ξ := consEnv σ Ty.tvar) ?_ hτ
  intro n hn
  cases n with
  | zero => exact hσ
  | succ k => exact Nat.lt_of_succ_lt_succ hn

/-- A type well-formed in `Δ` is invariant under substitutions fixing all indices `< Δ`. -/
theorem substTy_eq_self_of_tyWF {Δ : Nat} {ξ : Nat → Ty} (hξ : ∀ n < Δ, ξ n = .tvar n) :
    ∀ {τ : Ty}, TyWF Δ τ → substTy ξ τ = τ
  | .tvar n, h => hξ n h
  | .arr _ _, ⟨h₁, h₂⟩ => by
      simp [substTy, substTy_eq_self_of_tyWF hξ h₁, substTy_eq_self_of_tyWF hξ h₂]
  | .all _, h => by
      simp only [substTy]
      congr 1
      refine substTy_eq_self_of_tyWF (Δ := Δ + 1) (ξ := upTySubst ξ) ?_ h
      intro n hn
      cases n with
      | zero => rfl
      | succ k => simp [upTySubst, hξ k (Nat.lt_of_succ_lt_succ hn), renameTy]

/-- Any closed type (`TyWF 0 τ`) is invariant under every type substitution. -/
theorem substTy_closed {τ : Ty} (h : TyWF 0 τ) (ξ : Nat → Ty) : substTy ξ τ = τ :=
  substTy_eq_self_of_tyWF (fun _ hn => absurd hn (Nat.not_lt_zero _)) h

/-- Any closed type (`TyWF 0 τ`) is invariant under every type renaming. -/
theorem renameTy_closed {τ : Ty} (h : TyWF 0 τ) (r : Nat → Nat) : renameTy r τ = τ := by
  rw [← substTy_tvar_comp]
  exact substTy_closed h _

/-- System `F` typing judgment `HasType Δ Γ t τ`: term `t` has type `τ` under `Δ` type variables
and term-variable context `Γ`. -/
inductive HasType : Nat → List Ty → Term → Ty → Prop where
  | var {Δ Γ i τ} :
      Γ[i]? = some τ →
      TyWF Δ τ →
      HasType Δ Γ (.var i) τ
  | lam {Δ Γ σ t τ} :
      TyWF Δ σ →
      HasType Δ (σ :: Γ) t τ →
      HasType Δ Γ (.lam σ t) (.arr σ τ)
  | app {Δ Γ t₁ t₂ σ τ} :
      HasType Δ Γ t₁ (.arr σ τ) →
      HasType Δ Γ t₂ σ →
      HasType Δ Γ (.app t₁ t₂) τ
  | tlam {Δ Γ t τ} :
      HasType (Δ + 1) (Γ.map (renameTy Nat.succ)) t τ →
      HasType Δ Γ (.tlam t) (.all τ)
  | tapp {Δ Γ t τ σ} :
      HasType Δ Γ t (.all τ) →
      TyWF Δ σ →
      HasType Δ Γ (.tapp t σ) (substTy0 σ τ)

/-- Every well-typed term has a well-formed type in `Δ`. -/
theorem hasType_tyWF {Δ : Nat} {Γ : List Ty} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) : TyWF Δ τ := by
  induction ht with
  | var _ hwf => exact hwf
  | lam hσ _ ih => exact ⟨hσ, ih⟩
  | app _ _ ih₁ _ => exact ih₁.2
  | tlam _ ih => exact ih
  | tapp _ hσ ih => exact tyWF_substTy0 ih hσ

/-- Helper: list lookup under `List.map`. -/
private theorem getElem?_map_eq {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (xs.map f)[i]? = (xs[i]?).map f := by
  induction xs generalizing i with
  | nil => simp
  | cons a tl ih =>
      cases i with
      | zero => rfl
      | succ k => exact ih k

/-- Term-variable renaming preserves System `F` typing. -/
theorem hasType_renameTerm {Δ : Nat} {Γ Γ' : List Ty} {r : Nat → Nat} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ)
    (hr : ∀ i σ, Γ[i]? = some σ → Γ'[r i]? = some σ) :
    HasType Δ Γ' (renameTerm r t) τ := by
  induction ht generalizing Γ' r with
  | var hi hwf => exact .var (hr _ _ hi) hwf
  | lam hσ _ ih =>
      refine .lam hσ (ih ?_)
      intro i τ' hi
      cases i with
      | zero => exact hi
      | succ k => exact hr k τ' hi
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hr) (ih₂ hr)
  | @tlam Δ₁ Γ₁ _ _ _ ih =>
      refine .tlam (ih ?_)
      intro i τ' hi
      rw [getElem?_map_eq] at hi ⊢
      cases hΓ : Γ₁[i]? with
      | none => simp [hΓ] at hi
      | some σ =>
          simp only [hΓ, Option.map_some, Option.some.injEq] at hi
          rw [hr i σ hΓ]
          simp [hi]
  | tapp _ hσ ih => exact .tapp (ih hr) hσ

/-- Single-variable term weakening: extending `Γ` with a head binding `σ`. -/
theorem hasType_weakenTerm {Δ : Nat} {Γ : List Ty} {σ τ : Ty} {t : Term}
    (ht : HasType Δ Γ t τ) : HasType Δ (σ :: Γ) (renameTerm Nat.succ t) τ :=
  hasType_renameTerm ht (fun _ _ hi => hi)

/-- Type-variable renaming preserves System `F` typing. -/
theorem hasType_renameTy {Δ Δ' : Nat} {Γ : List Ty} {r : Nat → Nat} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ)
    (hr : ∀ n < Δ, r n < Δ') :
    HasType Δ' (Γ.map (renameTy r)) (renameTyInTerm r t) (renameTy r τ) := by
  induction ht generalizing Δ' r with
  | var hi hwf =>
      refine .var ?_ (tyWF_renameTy hr hwf)
      rw [getElem?_map_eq, hi]; rfl
  | lam hσ _ ih =>
      exact .lam (tyWF_renameTy hr hσ) (ih hr)
  | app _ _ ih₁ ih₂ =>
      exact .app (ih₁ hr) (ih₂ hr)
  | @tlam Δ₁ Γ₁ _ _ _ ih =>
      apply HasType.tlam
      have hr' : ∀ n < Δ₁ + 1, upRen r n < Δ' + 1 := by
        intro n hn
        cases n with
        | zero => exact Nat.zero_lt_succ Δ'
        | succ k => exact Nat.succ_lt_succ (hr k (Nat.lt_of_succ_lt_succ hn))
      have hmap : (Γ₁.map (renameTy Nat.succ)).map (renameTy (upRen r)) =
          (Γ₁.map (renameTy r)).map (renameTy Nat.succ) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro σ _
        simp only [Function.comp_apply, renameTy_comp]
        apply renameTy_ext
        intro n; rfl
      rw [← hmap]
      exact ih hr'
  | tapp _ hσ ih =>
      rw [renameTy_substTy0]
      exact .tapp (ih hr) (tyWF_renameTy hr hσ)

/-- Single type-variable weakening into `Δ + 1`. -/
theorem hasType_weakenTy {Δ : Nat} {Γ : List Ty} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) :
    HasType (Δ + 1) (Γ.map (renameTy Nat.succ)) (renameTyInTerm Nat.succ t) (renameTy Nat.succ τ) :=
  hasType_renameTy ht (fun _ hn => Nat.succ_lt_succ hn)

/-- Parallel type-variable substitution preserves System `F` typing. -/
theorem hasType_substTy {Δ Δ' : Nat} {Γ : List Ty} {ξ : Nat → Ty} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ)
    (hξ : ∀ n < Δ, TyWF Δ' (ξ n)) :
    HasType Δ' (Γ.map (substTy ξ)) (substTyInTerm ξ t) (substTy ξ τ) := by
  induction ht generalizing Δ' ξ with
  | var hi hwf =>
      refine .var ?_ (tyWF_substTy hξ hwf)
      rw [getElem?_map_eq, hi]; rfl
  | lam hσ _ ih =>
      exact .lam (tyWF_substTy hξ hσ) (ih hξ)
  | app _ _ ih₁ ih₂ =>
      exact .app (ih₁ hξ) (ih₂ hξ)
  | @tlam Δ₁ Γ₁ _ _ _ ih =>
      apply HasType.tlam
      have hξ' : ∀ n < Δ₁ + 1, TyWF (Δ' + 1) (upTySubst ξ n) := by
        intro n hn
        cases n with
        | zero => exact Nat.zero_lt_succ Δ'
        | succ k => exact tyWF_renameTy_succ (hξ k (Nat.lt_of_succ_lt_succ hn))
      have hmap : (Γ₁.map (renameTy Nat.succ)).map (substTy (upTySubst ξ)) =
          (Γ₁.map (substTy ξ)).map (renameTy Nat.succ) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro σ _
        simp only [Function.comp_apply, substTy_renameTy, renameTy_substTy]
        apply substTy_ext
        intro n; rfl
      rw [← hmap]
      exact ih hξ'
  | tapp _ hσ ih =>
      rw [substTy_substTy0]
      exact .tapp (ih hξ) (tyWF_substTy hξ hσ)

/-- Single type-variable substitution preserves System `F` typing (for type `β`-reduction). -/
theorem hasType_substTy0 {Δ : Nat} {Γ : List Ty} {t : Term} {τ σ : Ty}
    (ht : HasType (Δ + 1) (Γ.map (renameTy Nat.succ)) t τ)
    (hσ : TyWF Δ σ) :
    HasType Δ Γ (substTyInTerm0 σ t) (substTy0 σ τ) := by
  have hξ : ∀ n < Δ + 1, TyWF Δ (consEnv σ Ty.tvar n) := by
    intro n hn
    cases n with
    | zero => exact hσ
    | succ k => exact Nat.lt_of_succ_lt_succ hn
  have hsub := hasType_substTy ht hξ
  have hmap : (Γ.map (renameTy Nat.succ)).map (substTy (consEnv σ Ty.tvar)) = Γ := by
    simp only [List.map_map]
    have hfun : substTy (consEnv σ Ty.tvar) ∘ renameTy Nat.succ = id := by
      funext τ'
      exact substTy0_renameTy_succ σ τ'
    rw [hfun, List.map_id]
  rw [hmap] at hsub
  exact hsub

/-- Parallel term-variable substitution preserves System `F` typing. -/
theorem hasType_substTerm {Δ : Nat} {Γ Γ' : List Ty} {γ : Nat → Term} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ)
    (hγ : ∀ i σ, Γ[i]? = some σ → TyWF Δ σ → HasType Δ Γ' (γ i) σ) :
    HasType Δ Γ' (substTerm γ t) τ := by
  induction ht generalizing Γ' γ with
  | var hi hwf => exact hγ _ _ hi hwf
  | lam hσ _ ih =>
      refine .lam hσ (ih ?_)
      intro i τ' hi hwf
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact .var rfl hσ
      | succ k =>
          exact hasType_weakenTerm (hγ k τ' hi hwf)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hγ) (ih₂ hγ)
  | @tlam Δ₁ Γ₁ _ _ _ ih =>
      refine .tlam (ih ?_)
      intro i τ' hi hwf
      rw [getElem?_map_eq] at hi
      cases hΓ : Γ₁[i]? with
      | none => simp [hΓ] at hi
      | some σ =>
          simp only [hΓ, Option.map_some, Option.some.injEq] at hi
          subst hi
          exact hasType_weakenTy (hγ i σ hΓ (tyWF_of_renameTy_succ hwf))
  | tapp _ hσ ih => exact .tapp (ih hγ) hσ

/-- Single term-variable substitution preserves System `F` typing (for term `β`-reduction). -/
theorem hasType_substTerm0 {Δ : Nat} {Γ : List Ty} {t u : Term} {σ τ : Ty}
    (ht : HasType Δ (σ :: Γ) t τ)
    (hu : HasType Δ Γ u σ) :
    HasType Δ Γ (substTerm0 u t) τ := by
  refine hasType_substTerm ht ?_
  intro i τ' hi hwf
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hu
  | succ k => exact .var hi hwf

/-- A well-typed term in `Δ` is invariant under type substitutions fixing all indices `< Δ`. -/
theorem substTyInTerm_eq_self_of_hasType {Δ : Nat} {Γ : List Ty} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) {ξ : Nat → Ty} (hξ : ∀ n < Δ, ξ n = .tvar n) :
    substTyInTerm ξ t = t := by
  induction ht generalizing ξ with
  | var _ _ => rfl
  | lam hσ _ ih =>
      simp [substTyInTerm, substTy_eq_self_of_tyWF hξ hσ, ih hξ]
  | app _ _ ih₁ ih₂ =>
      simp [substTyInTerm, ih₁ hξ, ih₂ hξ]
  | tlam _ ih =>
      simp only [substTyInTerm]
      congr 1
      apply ih
      intro n hn
      cases n with
      | zero => rfl
      | succ k => simp [upTySubst, hξ k (Nat.lt_of_succ_lt_succ hn), renameTy]
  | tapp _ hσ ih =>
      simp [substTyInTerm, ih hξ, substTy_eq_self_of_tyWF hξ hσ]

/-- A well-typed term in `Γ` is invariant under term substitutions fixing all indices `< Γ.length`. -/
theorem substTerm_eq_self_of_hasType {Δ : Nat} {Γ : List Ty} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) {γ : Nat → Term} (hγ : ∀ i < Γ.length, γ i = .var i) :
    substTerm γ t = t := by
  induction ht generalizing γ with
  | @var Δ₁ Γ₁ i τ₁ hi _ =>
      have hlt : i < Γ₁.length := (List.getElem?_eq_some_iff.mp hi).1
      exact hγ i hlt
  | lam _ _ ih =>
      simp only [substTerm]
      congr 1
      apply ih
      intro i hi
      cases i with
      | zero => rfl
      | succ k =>
          simp only [upTermSubst]
          rw [hγ k (Nat.lt_of_succ_lt_succ hi)]
          rfl
  | app _ _ ih₁ ih₂ => simp [substTerm, ih₁ hγ, ih₂ hγ]
  | tlam _ ih =>
      simp only [substTerm]
      congr 1
      apply ih
      intro i hi
      simp only [List.length_map] at hi
      rw [hγ i hi]
      rfl
  | tapp _ _ ih => simp [substTerm, ih hγ]

/-- Every closed well-typed System `F` term (`Δ = 0, Γ = []`) is invariant under all type
substitutions. -/
theorem substTyInTerm_closed {t : Term} {τ : Ty} (ht : HasType 0 [] t τ) (ξ : Nat → Ty) :
    substTyInTerm ξ t = t :=
  substTyInTerm_eq_self_of_hasType ht (fun _ hn => absurd hn (Nat.not_lt_zero _))

/-- Every closed well-typed System `F` term (`Δ = 0, Γ = []`) is invariant under all term
substitutions. -/
theorem substTerm_closed {t : Term} {τ : Ty} (ht : HasType 0 [] t τ) (γ : Nat → Term) :
    substTerm γ t = t :=
  substTerm_eq_self_of_hasType ht (fun _ hn => absurd hn (Nat.not_lt_zero _))

/-! ## Section 5: Operational Semantics, Subject Reduction, and Progress -/

/-- Full one-step `β`-reduction on System `F` terms, including term `β` (`beta`), type `β`
(`tbeta`), and all five congruence rules. -/
inductive Step : Term → Term → Prop where
  | beta {τ t u} :
      Step (.app (.lam τ t) u) (substTerm0 u t)
  | tbeta {t σ} :
      Step (.tapp (.tlam t) σ) (substTyInTerm0 σ t)
  | lamCong {τ t t'} :
      Step t t' → Step (.lam τ t) (.lam τ t')
  | appL {t₁ t₁' t₂} :
      Step t₁ t₁' → Step (.app t₁ t₂) (.app t₁' t₂)
  | appR {t₁ t₂ t₂'} :
      Step t₂ t₂' → Step (.app t₁ t₂) (.app t₁ t₂')
  | tlamCong {t t'} :
      Step t t' → Step (.tlam t) (.tlam t')
  | tappCong {t t' σ} :
      Step t t' → Step (.tapp t σ) (.tapp t' σ)

/-- Reflexive-transitive closure of one-step `β`-reduction `Step`. -/
inductive StepStar : Term → Term → Prop where
  | refl (t : Term) : StepStar t t
  | step {t₁ t₂ t₃ : Term} : Step t₁ t₂ → StepStar t₂ t₃ → StepStar t₁ t₃

/-- Single step embeds into `StepStar`. -/
theorem StepStar.single {t₁ t₂ : Term} (h : Step t₁ t₂) : StepStar t₁ t₂ :=
  .step h (.refl t₂)

/-- Transitivity of `StepStar`. -/
theorem StepStar.trans {t₁ t₂ t₃ : Term} (h₁ : StepStar t₁ t₂) (h₂ : StepStar t₂ t₃) :
    StepStar t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Congruence of `StepStar` under `lam`. -/
theorem StepStar.lamCong {τ : Ty} {t t' : Term} (h : StepStar t t') :
    StepStar (.lam τ t) (.lam τ t') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.lamCong hs) ih

/-- Left congruence of `StepStar` under `app`. -/
theorem StepStar.appL {t₁ t₁' t₂ : Term} (h : StepStar t₁ t₁') :
    StepStar (.app t₁ t₂) (.app t₁' t₂) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appL hs) ih

/-- Right congruence of `StepStar` under `app`. -/
theorem StepStar.appR {t₁ t₂ t₂' : Term} (h : StepStar t₂ t₂') :
    StepStar (.app t₁ t₂) (.app t₁ t₂') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appR hs) ih

/-- Simultaneous congruence of `StepStar` under `app`. -/
theorem StepStar.app {t₁ t₁' t₂ t₂' : Term} (h₁ : StepStar t₁ t₁') (h₂ : StepStar t₂ t₂') :
    StepStar (.app t₁ t₂) (.app t₁' t₂') :=
  (StepStar.appL h₁).trans (StepStar.appR h₂)

/-- Congruence of `StepStar` under `tlam`. -/
theorem StepStar.tlamCong {t t' : Term} (h : StepStar t t') :
    StepStar (.tlam t) (.tlam t') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.tlamCong hs) ih

/-- Congruence of `StepStar` under `tapp`. -/
theorem StepStar.tappCong {t t' : Term} {σ : Ty} (h : StepStar t t') :
    StepStar (.tapp t σ) (.tapp t' σ) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.tappCong hs) ih

/-- Equivalence closure `BetaConv` (`=β`) of one-step `β`-reduction. -/
inductive BetaConv : Term → Term → Prop where
  | refl (t : Term) : BetaConv t t
  | step {t₁ t₂ : Term} : Step t₁ t₂ → BetaConv t₁ t₂
  | symm {t₁ t₂ : Term} : BetaConv t₁ t₂ → BetaConv t₂ t₁
  | trans {t₁ t₂ t₃ : Term} : BetaConv t₁ t₂ → BetaConv t₂ t₃ → BetaConv t₁ t₃

/-- Multi-step reduction implies `β`-convertibility. -/
theorem BetaConv.ofStepStar {t₁ t₂ : Term} (h : StepStar t₁ t₂) : BetaConv t₁ t₂ := by
  induction h with
  | refl t => exact .refl t
  | step hs _ ih => exact .trans (.step hs) ih

/-- Term renaming preserves one-step reduction `Step`. -/
theorem step_renameTerm (r : Nat → Nat) {t t' : Term} (h : Step t t') :
    Step (renameTerm r t) (renameTerm r t') := by
  induction h generalizing r with
  | beta =>
      rw [renameTerm_substTerm0]
      exact .beta
  | tbeta =>
      unfold substTyInTerm0
      rw [renameTerm_substTyInTerm]
      exact .tbeta
  | lamCong _ ih => exact .lamCong (ih (upRen r))
  | appL _ ih => exact .appL (ih r)
  | appR _ ih => exact .appR (ih r)
  | tlamCong _ ih => exact .tlamCong (ih r)
  | tappCong _ ih => exact .tappCong (ih r)

/-- Type renaming inside a term preserves one-step reduction `Step`. -/
theorem step_renameTyInTerm (r : Nat → Nat) {t t' : Term} (h : Step t t') :
    Step (renameTyInTerm r t) (renameTyInTerm r t') := by
  induction h generalizing r with
  | beta =>
      rw [renameTyInTerm_substTerm0]
      exact .beta
  | tbeta =>
      rw [renameTyInTerm_substTyInTerm0]
      exact .tbeta
  | lamCong _ ih => exact .lamCong (ih r)
  | appL _ ih => exact .appL (ih r)
  | appR _ ih => exact .appR (ih r)
  | tlamCong _ ih => exact .tlamCong (ih (upRen r))
  | tappCong _ ih => exact .tappCong (ih r)

/-- Parallel type substitution preserves one-step reduction `Step`. -/
theorem step_substTyInTerm (ξ : Nat → Ty) {t t' : Term} (h : Step t t') :
    Step (substTyInTerm ξ t) (substTyInTerm ξ t') := by
  induction h generalizing ξ with
  | beta =>
      rw [substTyInTerm_substTerm0]
      exact .beta
  | tbeta =>
      rw [substTyInTerm_substTyInTerm0]
      exact .tbeta
  | lamCong _ ih => exact .lamCong (ih ξ)
  | appL _ ih => exact .appL (ih ξ)
  | appR _ ih => exact .appR (ih ξ)
  | tlamCong _ ih => exact .tlamCong (ih (upTySubst ξ))
  | tappCong _ ih => exact .tappCong (ih ξ)

/-- Single type substitution preserves one-step reduction `Step`. -/
theorem step_substTyInTerm0 (σ : Ty) {t t' : Term} (h : Step t t') :
    Step (substTyInTerm0 σ t) (substTyInTerm0 σ t') :=
  step_substTyInTerm (consEnv σ Ty.tvar) h

/-- Parallel term substitution preserves one-step reduction `Step`. -/
theorem step_substTerm (γ : Nat → Term) {t t' : Term} (h : Step t t') :
    Step (substTerm γ t) (substTerm γ t') := by
  induction h generalizing γ with
  | beta =>
      rw [substTerm_substTerm0]
      exact .beta
  | tbeta =>
      rw [substTerm_substTyInTerm0]
      exact .tbeta
  | lamCong _ ih => exact .lamCong (ih (upTermSubst γ))
  | appL _ ih => exact .appL (ih γ)
  | appR _ ih => exact .appR (ih γ)
  | tlamCong _ ih => exact .tlamCong (ih (fun i => renameTyInTerm Nat.succ (γ i)))
  | tappCong _ ih => exact .tappCong (ih γ)

/-- Single term substitution preserves one-step reduction `Step`. -/
theorem step_substTerm0 (u : Term) {t t' : Term} (h : Step t t') :
    Step (substTerm0 u t) (substTerm0 u t') :=
  step_substTerm (consEnv u Term.var) h

/-- Parallel term substitution preserves multi-step reduction `StepStar`. -/
theorem stepStar_substTerm (γ : Nat → Term) {t t' : Term} (h : StepStar t t') :
    StepStar (substTerm γ t) (substTerm γ t') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (step_substTerm γ hs) ih

/-- Parallel type substitution preserves multi-step reduction `StepStar`. -/
theorem stepStar_substTyInTerm (ξ : Nat → Ty) {t t' : Term} (h : StepStar t t') :
    StepStar (substTyInTerm ξ t) (substTyInTerm ξ t') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (step_substTyInTerm ξ hs) ih

/-- **Subject Reduction (Type Preservation)** for one-step System `F` `β`-reduction. -/
theorem subject_reduction {Δ : Nat} {Γ : List Ty} {t t' : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) (hs : Step t t') : HasType Δ Γ t' τ := by
  induction hs generalizing Δ Γ τ with
  | beta =>
      cases ht with
      | app hfun harg =>
          cases hfun with
          | lam _ hbody => exact hasType_substTerm0 hbody harg
  | tbeta =>
      cases ht with
      | tapp hfun hσ =>
          cases hfun with
          | tlam hbody => exact hasType_substTy0 hbody hσ
  | lamCong _ ih =>
      cases ht with
      | lam hσ hbody => exact .lam hσ (ih hbody)
  | appL _ ih =>
      cases ht with
      | app h₁ h₂ => exact .app (ih h₁) h₂
  | appR _ ih =>
      cases ht with
      | app h₁ h₂ => exact .app h₁ (ih h₂)
  | tlamCong _ ih =>
      cases ht with
      | tlam hbody => exact .tlam (ih hbody)
  | tappCong _ ih =>
      cases ht with
      | tapp hbody hσ => exact .tapp (ih hbody) hσ

/-- Multi-step **Subject Reduction**: `StepStar` preserves System `F` typing. -/
theorem subject_reduction_star {Δ : Nat} {Γ : List Ty} {t t' : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) (hs : StepStar t t') : HasType Δ Γ t' τ := by
  induction hs with
  | refl _ => exact ht
  | step h _ ih => exact ih (subject_reduction ht h)

/-- Values of System `F` are term abstractions (`lam`) and type abstractions (`tlam`). -/
inductive IsValue : Term → Prop where
  | lam  (τ : Ty) (t : Term) : IsValue (.lam τ t)
  | tlam (t : Term)          : IsValue (.tlam t)

/-- A term is in `β`-normal form when no one-step reduction applies to it. -/
def Normal (t : Term) : Prop := ∀ t', ¬ Step t t'

/-- Canonical forms for arrow-typed values: every value of type `σ → τ` is a `lam`. -/
theorem canonical_forms_arr {Δ : Nat} {Γ : List Ty} {v : Term} {σ τ : Ty}
    (hv : IsValue v) (ht : HasType Δ Γ v (.arr σ τ)) :
    ∃ t, v = .lam σ t := by
  cases hv with
  | lam _ body =>
      cases ht
      exact ⟨body, rfl⟩
  | tlam _ => cases ht

/-- Canonical forms for universally typed values: every value of type `∀α. τ` is a `tlam`. -/
theorem canonical_forms_all {Δ : Nat} {Γ : List Ty} {v : Term} {τ : Ty}
    (hv : IsValue v) (ht : HasType Δ Γ v (.all τ)) :
    ∃ t, v = .tlam t := by
  cases hv with
  | lam _ _ => cases ht
  | tlam body => exact ⟨body, rfl⟩

/-- **Progress** for closed System `F` terms (`Γ = []`, arbitrary type scope `Δ`): every closed
well-typed term is either a value or can take a one-step `β`-reduction. -/
theorem progress {Δ : Nat} {t : Term} {τ : Ty} (ht : HasType Δ [] t τ) :
    IsValue t ∨ ∃ t', Step t t' := by
  generalize hΓ : ([] : List Ty) = Γ at ht
  induction ht with
  | var hi _ => subst hΓ; simp at hi
  | lam _ _ _ => exact Or.inl (.lam _ _)
  | tlam _ _ => exact Or.inl (.tlam _)
  | app h₁ _ ih₁ _ =>
      subst hΓ
      rcases ih₁ rfl with hv | ⟨t₁', hs⟩
      · obtain ⟨body, rfl⟩ := canonical_forms_arr hv h₁
        exact Or.inr ⟨_, .beta⟩
      · exact Or.inr ⟨_, .appL hs⟩
  | tapp h₁ _ ih₁ =>
      subst hΓ
      rcases ih₁ rfl with hv | ⟨t₁', hs⟩
      · obtain ⟨body, rfl⟩ := canonical_forms_all hv h₁
        exact Or.inr ⟨_, .tbeta⟩
      · exact Or.inr ⟨_, .tappCong hs⟩

/-- No closed value can have a type-variable type `.tvar α`. -/
theorem no_value_of_tvar {Δ : Nat} {Γ : List Ty} {v : Term} {α : Nat}
    (hv : IsValue v) (ht : HasType Δ Γ v (.tvar α)) : False := by
  cases hv <;> cases ht

/-! ## Section 6: Church–Rosser Confluence via Tait–Martin-Löf Parallel Reduction -/

/-- Tait–Martin-Löf parallel reduction for System `F`. -/
inductive ParStep : Term → Term → Prop where
  | var   (x : Nat) : ParStep (.var x) (.var x)
  | lam   {τ t t'} : ParStep t t' → ParStep (.lam τ t) (.lam τ t')
  | app   {t₁ t₁' t₂ t₂'} :
      ParStep t₁ t₁' → ParStep t₂ t₂' → ParStep (.app t₁ t₂) (.app t₁' t₂')
  | tlam  {t t'} : ParStep t t' → ParStep (.tlam t) (.tlam t')
  | tapp  {t t' σ} : ParStep t t' → ParStep (.tapp t σ) (.tapp t' σ)
  | beta  {τ t t' u u'} :
      ParStep t t' → ParStep u u' → ParStep (.app (.lam τ t) u) (substTerm0 u' t')
  | tbeta {t t' σ} :
      ParStep t t' → ParStep (.tapp (.tlam t) σ) (substTyInTerm0 σ t')

/-- Parallel reduction is reflexive. -/
theorem parStep_refl : ∀ t : Term, ParStep t t
  | .var x     => .var x
  | .lam _ t   => .lam (parStep_refl t)
  | .app t₁ t₂ => .app (parStep_refl t₁) (parStep_refl t₂)
  | .tlam t    => .tlam (parStep_refl t)
  | .tapp t _  => .tapp (parStep_refl t)

/-- Every one-step reduction `Step` is a parallel reduction `ParStep`. -/
theorem step_to_parStep {t t' : Term} (h : Step t t') : ParStep t t' := by
  induction h with
  | beta => exact .beta (parStep_refl _) (parStep_refl _)
  | tbeta => exact .tbeta (parStep_refl _)
  | lamCong _ ih => exact .lam ih
  | appL _ ih => exact .app ih (parStep_refl _)
  | appR _ ih => exact .app (parStep_refl _) ih
  | tlamCong _ ih => exact .tlam ih
  | tappCong _ ih => exact .tapp ih

/-- Every parallel reduction `ParStep` is a multi-step reduction `StepStar`. -/
theorem parStep_to_stepStar {t t' : Term} (h : ParStep t t') : StepStar t t' := by
  induction h with
  | var _ => exact .refl _
  | lam _ ih => exact StepStar.lamCong ih
  | app _ _ ih₁ ih₂ => exact StepStar.app ih₁ ih₂
  | tlam _ ih => exact StepStar.tlamCong ih
  | tapp _ ih => exact StepStar.tappCong ih
  | beta _ _ ih₁ ih₂ =>
      exact (StepStar.app (StepStar.lamCong ih₁) ih₂).trans (.single .beta)
  | tbeta _ ih =>
      exact (StepStar.tappCong (StepStar.tlamCong ih)).trans (.single .tbeta)

/-- Term renaming preserves parallel reduction. -/
theorem parStep_renameTerm (r : Nat → Nat) {t t' : Term} (h : ParStep t t') :
    ParStep (renameTerm r t) (renameTerm r t') := by
  induction h generalizing r with
  | var _ => exact .var _
  | lam _ ih => exact .lam (ih (upRen r))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ r) (ih₂ r)
  | tlam _ ih => exact .tlam (ih r)
  | tapp _ ih => exact .tapp (ih r)
  | beta _ _ ih₁ ih₂ =>
      rw [renameTerm_substTerm0]
      exact .beta (ih₁ (upRen r)) (ih₂ r)
  | tbeta _ ih =>
      unfold substTyInTerm0
      rw [renameTerm_substTyInTerm]
      exact .tbeta (ih r)

/-- Type renaming inside a term preserves parallel reduction. -/
theorem parStep_renameTyInTerm (r : Nat → Nat) {t t' : Term} (h : ParStep t t') :
    ParStep (renameTyInTerm r t) (renameTyInTerm r t') := by
  induction h generalizing r with
  | var _ => exact .var _
  | lam _ ih => exact .lam (ih r)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ r) (ih₂ r)
  | tlam _ ih => exact .tlam (ih (upRen r))
  | tapp _ ih => exact .tapp (ih r)
  | beta _ _ ih₁ ih₂ =>
      rw [renameTyInTerm_substTerm0]
      exact .beta (ih₁ r) (ih₂ r)
  | tbeta _ ih =>
      rw [renameTyInTerm_substTyInTerm0]
      exact .tbeta (ih (upRen r))

/-- Parallel type substitution preserves parallel reduction. -/
theorem parStep_substTyInTerm (ξ : Nat → Ty) {t t' : Term} (h : ParStep t t') :
    ParStep (substTyInTerm ξ t) (substTyInTerm ξ t') := by
  induction h generalizing ξ with
  | var _ => exact .var _
  | lam _ ih => exact .lam (ih ξ)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ ξ) (ih₂ ξ)
  | tlam _ ih => exact .tlam (ih (upTySubst ξ))
  | tapp _ ih => exact .tapp (ih ξ)
  | beta _ _ ih₁ ih₂ =>
      rw [substTyInTerm_substTerm0]
      exact .beta (ih₁ ξ) (ih₂ ξ)
  | tbeta _ ih =>
      rw [substTyInTerm_substTyInTerm0]
      exact .tbeta (ih (upTySubst ξ))

/-- Parallel term substitution preserves parallel reduction in both term and environment. -/
theorem parStep_substTerm {γ γ' : Nat → Term} (hγ : ∀ i, ParStep (γ i) (γ' i))
    {t t' : Term} (h : ParStep t t') :
    ParStep (substTerm γ t) (substTerm γ' t') := by
  induction h generalizing γ γ' with
  | var i => exact hγ i
  | lam _ ih =>
      refine .lam (ih ?_)
      intro i; cases i with
      | zero => exact .var 0
      | succ k => exact parStep_renameTerm Nat.succ (hγ k)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hγ) (ih₂ hγ)
  | tlam _ ih =>
      exact .tlam (ih (fun i => parStep_renameTyInTerm Nat.succ (hγ i)))
  | tapp _ ih => exact .tapp (ih hγ)
  | beta _ _ ih₁ ih₂ =>
      rw [substTerm_substTerm0]
      refine .beta (ih₁ ?_) (ih₂ hγ)
      intro i; cases i with
      | zero => exact .var 0
      | succ k => exact parStep_renameTerm Nat.succ (hγ k)
  | tbeta _ ih =>
      rw [substTerm_substTyInTerm0]
      exact .tbeta (ih (fun i => parStep_renameTyInTerm Nat.succ (hγ i)))

/-- Single term substitution preserves parallel reduction in both arguments. -/
theorem parStep_substTerm0 {t t' u u' : Term}
    (ht : ParStep t t') (hu : ParStep u u') :
    ParStep (substTerm0 u t) (substTerm0 u' t') := by
  refine parStep_substTerm ?_ ht
  intro i; cases i with
  | zero => exact hu
  | succ k => exact .var k

/-- Takahashi complete development: simultaneously contracts every visible `β` and type-`β` redex. -/
def completeDev : Term → Term
  | .var x            => .var x
  | .lam τ t          => .lam τ (completeDev t)
  | .app (.lam _ t) u => substTerm0 (completeDev u) (completeDev t)
  | .app t₁ t₂        => .app (completeDev t₁) (completeDev t₂)
  | .tlam t           => .tlam (completeDev t)
  | .tapp (.tlam t) σ => substTyInTerm0 σ (completeDev t)
  | .tapp t σ         => .tapp (completeDev t) σ

/-- Triangle property (Takahashi): every parallel reduct `t'` of `t` parallel-reduces to
`completeDev t`. -/
theorem parStep_completeDev {t t' : Term} (h : ParStep t t') : ParStep t' (completeDev t) := by
  induction h with
  | var x => exact .var x
  | lam _ ih => exact .lam ih
  | tlam _ ih => exact .tlam ih
  | @app t₁ t₁' t₂ t₂' h₁ _ ih₁ ih₂ =>
      cases t₁ with
      | lam τ body =>
          cases h₁ with
          | lam hbody =>
              cases ih₁ with
              | lam ihb => exact .beta ihb ih₂
      | var _ => exact .app ih₁ ih₂
      | app _ _ => exact .app ih₁ ih₂
      | tlam _ => exact .app ih₁ ih₂
      | tapp _ _ => exact .app ih₁ ih₂
  | @tapp t₁ t₁' σ h₁ ih₁ =>
      cases t₁ with
      | tlam body =>
          cases h₁ with
          | tlam hbody =>
              cases ih₁ with
              | tlam ihb => exact .tbeta ihb
      | var _ => exact .tapp ih₁
      | lam _ _ => exact .tapp ih₁
      | app _ _ => exact .tapp ih₁
      | tapp _ _ => exact .tapp ih₁
  | beta _ _ ih₁ ih₂ => exact parStep_substTerm0 ih₁ ih₂
  | tbeta _ ih => exact parStep_substTyInTerm _ ih

/-- Diamond property of `ParStep`. -/
theorem parStep_diamond {t t₁ t₂ : Term} (h₁ : ParStep t t₁) (h₂ : ParStep t t₂) :
    ∃ u, ParStep t₁ u ∧ ParStep t₂ u :=
  ⟨completeDev t, parStep_completeDev h₁, parStep_completeDev h₂⟩

/-- Reflexive-transitive closure of `ParStep`. -/
inductive ParStepStar : Term → Term → Prop where
  | refl (t : Term) : ParStepStar t t
  | step {t₁ t₂ t₃ : Term} : ParStep t₁ t₂ → ParStepStar t₂ t₃ → ParStepStar t₁ t₃

/-- Strip lemma for `ParStep` against `ParStepStar`. -/
private theorem parStep_strip {t t₁ t₂ : Term}
    (h₁ : ParStep t t₁) (h₂ : ParStepStar t t₂) :
    ∃ u, ParStepStar t₁ u ∧ ParStep t₂ u := by
  induction h₂ generalizing t₁ with
  | refl _ => exact ⟨t₁, .refl t₁, h₁⟩
  | step hstep _ ih =>
      obtain ⟨w, hw₁, hw₂⟩ := parStep_diamond h₁ hstep
      obtain ⟨u, hu₁, hu₂⟩ := ih hw₂
      exact ⟨u, .step hw₁ hu₁, hu₂⟩

/-- Confluence of `ParStepStar`. -/
private theorem parStepStar_confluent {t t₁ t₂ : Term}
    (h₁ : ParStepStar t t₁) (h₂ : ParStepStar t t₂) :
    ∃ u, ParStepStar t₁ u ∧ ParStepStar t₂ u := by
  induction h₁ generalizing t₂ with
  | refl _ => exact ⟨t₂, h₂, .refl t₂⟩
  | step hstep _ ih =>
      obtain ⟨w, hw₁, hw₂⟩ := parStep_strip hstep h₂
      obtain ⟨u, hu₁, hu₂⟩ := ih hw₁
      exact ⟨u, hu₁, .step hw₂ hu₂⟩

private theorem stepStar_to_parStepStar {t₁ t₂ : Term} (h : StepStar t₁ t₂) :
    ParStepStar t₁ t₂ := by
  induction h with
  | refl t => exact .refl t
  | step hs _ ih => exact .step (step_to_parStep hs) ih

private theorem parStepStar_to_stepStar {t₁ t₂ : Term} (h : ParStepStar t₁ t₂) :
    StepStar t₁ t₂ := by
  induction h with
  | refl t => exact .refl t
  | step hp _ ih => exact (parStep_to_stepStar hp).trans ih

/-- **Church–Rosser Theorem (Confluence)** for System `F` full `β`-reduction. -/
theorem church_rosser {t t₁ t₂ : Term} (h₁ : StepStar t t₁) (h₂ : StepStar t t₂) :
    ∃ u, StepStar t₁ u ∧ StepStar t₂ u := by
  obtain ⟨u, hu₁, hu₂⟩ :=
    parStepStar_confluent (stepStar_to_parStepStar h₁) (stepStar_to_parStepStar h₂)
  exact ⟨u, parStepStar_to_stepStar hu₁, parStepStar_to_stepStar hu₂⟩

/-- A normal form reduces via `StepStar` only to itself. -/
theorem stepStar_of_normal {v t : Term} (hn : Normal v) (h : StepStar v t) : t = v := by
  cases h with
  | refl _ => rfl
  | step hs _ => exact absurd hs (hn _)

/-- **Uniqueness of Normal Forms** in System `F`: if a term reduces to two normal forms `v₁` and
`v₂`, then `v₁ = v₂`. -/
theorem normal_form_unique {t v₁ v₂ : Term}
    (h₁ : StepStar t v₁) (h₂ : StepStar t v₂) (hn₁ : Normal v₁) (hn₂ : Normal v₂) :
    v₁ = v₂ := by
  obtain ⟨u, hu₁, hu₂⟩ := church_rosser h₁ h₂
  rw [← stepStar_of_normal hn₁ hu₁, stepStar_of_normal hn₂ hu₂]

/-- Joinability characterization of `β`-convertibility (`BetaConv`) via Church–Rosser. -/
theorem betaConv_joinable {t₁ t₂ : Term} (h : BetaConv t₁ t₂) :
    ∃ u, StepStar t₁ u ∧ StepStar t₂ u := by
  induction h with
  | refl t => exact ⟨t, .refl t, .refl t⟩
  | step hs => exact ⟨_, .single hs, .refl _⟩
  | symm _ ih => obtain ⟨u, h₁, h₂⟩ := ih; exact ⟨u, h₂, h₁⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨u₁, h₁, h₂⟩ := ih₁
      obtain ⟨u₂, h₃, h₄⟩ := ih₂
      obtain ⟨w, hw₁, hw₂⟩ := church_rosser h₂ h₃
      exact ⟨w, h₁.trans hw₁, h₄.trans hw₂⟩

/-- Two `β`-convertible normal forms are syntactically equal. -/
theorem normal_eq_of_betaConv {v₁ v₂ : Term}
    (h : BetaConv v₁ v₂) (hn₁ : Normal v₁) (hn₂ : Normal v₂) : v₁ = v₂ := by
  obtain ⟨u, hu₁, hu₂⟩ := betaConv_joinable h
  rw [← stepStar_of_normal hn₁ hu₁, stepStar_of_normal hn₂ hu₂]

/-! ## Section 7: Computable Normal-Order Evaluator -/

/-- One step of computable leftmost-outermost (normal-order) `β`-reduction. -/
def stepNO? : Term → Option Term
  | .var _            => none
  | .lam τ t          => (stepNO? t).map (.lam τ)
  | .app (.lam _ t) u => some (substTerm0 u t)
  | .app t₁ t₂        =>
      match stepNO? t₁ with
      | some t₁' => some (.app t₁' t₂)
      | none     => (stepNO? t₂).map (.app t₁)
  | .tlam t           => (stepNO? t).map .tlam
  | .tapp (.tlam t) σ => some (substTyInTerm0 σ t)
  | .tapp t σ         => (stepNO? t).map (fun t' => .tapp t' σ)

/-- Every step taken by `stepNO?` is a valid `Step` in System `F`. -/
theorem stepNO?_sound : ∀ {t t' : Term}, stepNO? t = some t' → Step t t'
  | .var _, _, h => by simp [stepNO?] at h
  | .lam τ t, t', h => by
      simp only [stepNO?] at h
      cases hs : stepNO? t with
      | none => simp [hs] at h
      | some u =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst h
          exact .lamCong (stepNO?_sound hs)
  | .app (.lam τ t) u, t', h => by
      simp only [stepNO?, Option.some.injEq] at h
      subst h
      exact .beta
  | .app (.var x) t₂, t', h => by
      simp only [stepNO?] at h
      cases hs : stepNO? t₂ with
      | none => simp [hs] at h
      | some u =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst h
          exact .appR (stepNO?_sound hs)
  | .app (.app a b) t₂, t', h => by
      simp only [stepNO?] at h
      cases hs₁ : stepNO? (.app a b) with
      | some u =>
          simp only [hs₁, Option.some.injEq] at h
          subst h
          exact .appL (stepNO?_sound hs₁)
      | none =>
          simp only [hs₁] at h
          cases hs₂ : stepNO? t₂ with
          | none => simp [hs₂] at h
          | some v =>
              simp only [hs₂, Option.map_some, Option.some.injEq] at h
              subst h
              exact .appR (stepNO?_sound hs₂)
  | .app (.tlam body) t₂, t', h => by
      simp only [stepNO?] at h
      cases hs₁ : stepNO? body with
      | some u =>
          simp only [hs₁, Option.map_some, Option.some.injEq] at h
          subst h
          exact .appL (.tlamCong (stepNO?_sound hs₁))
      | none =>
          simp only [hs₁, Option.map_none] at h
          cases hs₂ : stepNO? t₂ with
          | none => simp [hs₂] at h
          | some v =>
              simp only [hs₂, Option.map_some, Option.some.injEq] at h
              subst h
              exact .appR (stepNO?_sound hs₂)
  | .app (.tapp a σ) t₂, t', h => by
      simp only [stepNO?] at h
      cases hs₁ : stepNO? (.tapp a σ) with
      | some u =>
          simp only [hs₁, Option.some.injEq] at h
          subst h
          exact .appL (stepNO?_sound hs₁)
      | none =>
          simp only [hs₁] at h
          cases hs₂ : stepNO? t₂ with
          | none => simp [hs₂] at h
          | some v =>
              simp only [hs₂, Option.map_some, Option.some.injEq] at h
              subst h
              exact .appR (stepNO?_sound hs₂)
  | .tlam t, t', h => by
      simp only [stepNO?] at h
      cases hs : stepNO? t with
      | none => simp [hs] at h
      | some u =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst h
          exact .tlamCong (stepNO?_sound hs)
  | .tapp (.tlam t) σ, t', h => by
      simp only [stepNO?, Option.some.injEq] at h
      subst h
      exact .tbeta
  | .tapp (.var x) σ, t', h => by simp [stepNO?] at h
  | .tapp (.lam τ t) σ, t', h => by
      simp only [stepNO?] at h
      cases hs : stepNO? t with
      | none => simp [hs] at h
      | some u =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst h
          exact .tappCong (.lamCong (stepNO?_sound hs))
  | .tapp (.app a b) σ, t', h => by
      simp only [stepNO?] at h
      cases hs : stepNO? (.app a b) with
      | none => simp [hs] at h
      | some u =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst h
          exact .tappCong (stepNO?_sound hs)
  | .tapp (.tapp a σ₁) σ₂, t', h => by
      simp only [stepNO?] at h
      cases hs : stepNO? (.tapp a σ₁) with
      | none => simp [hs] at h
      | some u =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst h
          exact .tappCong (stepNO?_sound hs)

/-- Fuel-bounded normal-order evaluator iterating `stepNO?`. -/
def evalFuel : Nat → Term → Term
  | 0,     t => t
  | n + 1, t =>
      match stepNO? t with
      | none    => t
      | some t' => evalFuel n t'

/-- Every result of `evalFuel` is reachable from the input via `StepStar`. -/
theorem evalFuel_sound : ∀ (fuel : Nat) (t : Term), StepStar t (evalFuel fuel t)
  | 0,     t => .refl t
  | n + 1, t => by
      unfold evalFuel
      cases hs : stepNO? t with
      | none => exact .refl t
      | some t' => exact .step (stepNO?_sound hs) (evalFuel_sound n t')

/-! ## Section 8: Church–Böhm–Berarducci Polymorphic Encodings -/

/-- Polymorphic empty type (absurdity) `∀α. α`. -/
def VoidF : Ty := .all (.tvar 0)

/-- Polymorphic identity type `∀α. α → α`. -/
def IdF : Ty := .all (.arr (.tvar 0) (.tvar 0))

/-- Polymorphic Church Boolean type `∀α. α → α → α`. -/
def BoolF : Ty := .all (.arr (.tvar 0) (.arr (.tvar 0) (.tvar 0)))

/-- Polymorphic Church product type `∀α. (A → B → α) → α` (shifting `A, B` under the binder). -/
def ProdF (A B : Ty) : Ty :=
  .all (.arr (.arr (renameTy Nat.succ A) (.arr (renameTy Nat.succ B) (.tvar 0))) (.tvar 0))

/-- Polymorphic Church sum type `∀α. (A → α) → (B → α) → α` (shifting `A, B` under the binder). -/
def SumF (A B : Ty) : Ty :=
  .all (.arr (.arr (renameTy Nat.succ A) (.tvar 0))
             (.arr (.arr (renameTy Nat.succ B) (.tvar 0)) (.tvar 0)))

/-- Polymorphic Church numeral type `∀α. (α → α) → α → α`. -/
def NatF : Ty := .all (.arr (.arr (.tvar 0) (.tvar 0)) (.arr (.tvar 0) (.tvar 0)))

/-- Closedness of `VoidF`. -/
theorem tyWF_voidF : TyWF 0 VoidF := Nat.zero_lt_succ 0
/-- `IdF` is a closed System `F` type. -/
theorem tyWF_idF : TyWF 0 IdF := by simp [TyWF, IdF]
/-- `BoolF` is a closed System `F` type. -/
theorem tyWF_boolF : TyWF 0 BoolF := by simp [TyWF, BoolF]
/-- `NatF` is a closed System `F` type. -/
theorem tyWF_natF : TyWF 0 NatF := by simp [TyWF, NatF]
/-- `ProdF A B` is well-formed in `Δ` whenever `A` and `B` are. -/
theorem tyWF_prodF {Δ : Nat} {A B : Ty} (hA : TyWF Δ A) (hB : TyWF Δ B) :
    TyWF Δ (ProdF A B) :=
  ⟨⟨tyWF_renameTy_succ hA, tyWF_renameTy_succ hB, Nat.zero_lt_succ Δ⟩, Nat.zero_lt_succ Δ⟩
/-- `SumF A B` is well-formed in `Δ` whenever `A` and `B` are. -/
theorem tyWF_sumF {Δ : Nat} {A B : Ty} (hA : TyWF Δ A) (hB : TyWF Δ B) :
    TyWF Δ (SumF A B) :=
  ⟨⟨tyWF_renameTy_succ hA, Nat.zero_lt_succ Δ⟩,
   ⟨tyWF_renameTy_succ hB, Nat.zero_lt_succ Δ⟩, Nat.zero_lt_succ Δ⟩

/-- Polymorphic identity `Λα. λ(x : α). x : ∀α. α → α`. -/
def idF : Term := .tlam (.lam (.tvar 0) (.var 0))

/-- Typing derivation for `idF : IdF`. -/
theorem hasType_idF : HasType 0 [] idF IdF :=
  .tlam (.lam (Nat.zero_lt_succ 0) (.var rfl (Nat.zero_lt_succ 0)))

/-- Operational behavior of `idF`: `idF [A] x →* x` in two `β`-steps. -/
theorem idF_beta (A : Ty) (x : Term) : StepStar (.app (.tapp idF A) x) x :=
  .step (.appL .tbeta) (.single .beta)

/-- Church Boolean `trueF := Λα. λ(x : α). λ(y : α). x : BoolF`. -/
def trueF : Term := .tlam (.lam (.tvar 0) (.lam (.tvar 0) (.var 1)))

/-- Church Boolean `falseF := Λα. λ(x : α). λ(y : α). y : BoolF`. -/
def falseF : Term := .tlam (.lam (.tvar 0) (.lam (.tvar 0) (.var 0)))

/-- Church Boolean negation `notF : BoolF → BoolF`. -/
def notF : Term :=
  .lam BoolF (.tlam (.lam (.tvar 0) (.lam (.tvar 0)
    (.app (.app (.tapp (.var 2) (.tvar 0)) (.var 0)) (.var 1)))))

/-- Church Boolean conjunction `andF : BoolF → BoolF → BoolF`. -/
def andF : Term :=
  .lam BoolF (.lam BoolF (.app (.app (.tapp (.var 1) BoolF) (.var 0)) falseF))

/-- Typing derivation for `trueF : BoolF`. -/
theorem hasType_trueF : HasType 0 [] trueF BoolF :=
  .tlam (.lam (Nat.zero_lt_succ 0) (.lam (Nat.zero_lt_succ 0) (.var rfl (Nat.zero_lt_succ 0))))

/-- Typing derivation for `falseF : BoolF`. -/
theorem hasType_falseF : HasType 0 [] falseF BoolF :=
  .tlam (.lam (Nat.zero_lt_succ 0) (.lam (Nat.zero_lt_succ 0) (.var rfl (Nat.zero_lt_succ 0))))

/-- Typing derivation for `notF : BoolF → BoolF`. -/
theorem hasType_notF : HasType 0 [] notF (.arr BoolF BoolF) := by
  refine .lam tyWF_boolF (.tlam (.lam (Nat.zero_lt_succ 0) (.lam (Nat.zero_lt_succ 0) ?_)))
  have hvar2 : HasType 1 [.tvar 0, .tvar 0, BoolF] (.var 2) BoolF :=
    .var rfl (by simp [TyWF, BoolF])
  have htapp : HasType 1 [.tvar 0, .tvar 0, BoolF] (.tapp (.var 2) (.tvar 0))
      (.arr (.tvar 0) (.arr (.tvar 0) (.tvar 0))) :=
    HasType.tapp (σ := .tvar 0) hvar2 (Nat.zero_lt_succ 0)
  exact .app (.app htapp (.var rfl (Nat.zero_lt_succ 0))) (.var rfl (Nat.zero_lt_succ 0))

/-- Typing derivation for `andF : BoolF → BoolF → BoolF`. -/
theorem hasType_andF : HasType 0 [] andF (.arr BoolF (.arr BoolF BoolF)) := by
  refine .lam tyWF_boolF (.lam tyWF_boolF ?_)
  have hv1 : HasType 0 [BoolF, BoolF] (.var 1) BoolF := .var rfl tyWF_boolF
  have htapp : HasType 0 [BoolF, BoolF] (.tapp (.var 1) BoolF)
      (.arr BoolF (.arr BoolF BoolF)) := HasType.tapp hv1 tyWF_boolF
  have hf : HasType 0 [BoolF, BoolF] falseF BoolF :=
    hasType_weakenTerm (hasType_weakenTerm hasType_falseF)
  exact .app (.app htapp (.var rfl tyWF_boolF)) hf

/-- Operational behavior of `trueF`: `trueF [A] x y →* x`. -/
theorem trueF_beta (A : Ty) (x y : Term) :
    StepStar (.app (.app (.tapp trueF A) x) y) x := by
  refine .step (.appL (.appL .tbeta)) ?_
  have h0 : substTyInTerm0 A (.lam (.tvar 0) (.lam (.tvar 0) (.var 1))) =
      .lam A (.lam A (.var 1)) := rfl
  rw [h0]
  refine .step (.appL .beta) ?_
  have hsub : substTerm0 x (.lam A (.var 1)) = .lam A (renameTerm Nat.succ x) := rfl
  rw [hsub]
  refine .step .beta ?_
  rw [substTerm0_renameTerm_succ]
  exact .refl x

/-- Operational behavior of `falseF`: `falseF [A] x y →* y`. -/
theorem falseF_beta (A : Ty) (x y : Term) :
    StepStar (.app (.app (.tapp falseF A) x) y) y := by
  refine .step (.appL (.appL .tbeta)) ?_
  refine .step (.appL .beta) ?_
  exact .single .beta

/-- Church pair constructor `pairF A B := λ(a : A). λ(b : B). Λα. λ(k : A → B → α). k a b`. -/
def pairF (A B : Ty) : Term :=
  .lam A (.lam B (.tlam (.lam (.arr (renameTy Nat.succ A) (.arr (renameTy Nat.succ B) (.tvar 0)))
    (.app (.app (.var 0) (.var 2)) (.var 1)))))

/-- Church first projection `fstF A B := λ(p : ProdF A B). p [A] (λ(a : A). λ(b : B). a)`. -/
def fstF (A B : Ty) : Term :=
  .lam (ProdF A B) (.app (.tapp (.var 0) A) (.lam A (.lam B (.var 1))))

/-- Church second projection `sndF A B := λ(p : ProdF A B). p [B] (λ(a : A). λ(b : B). b)`. -/
def sndF (A B : Ty) : Term :=
  .lam (ProdF A B) (.app (.tapp (.var 0) B) (.lam A (.lam B (.var 0))))

/-- Typing derivation for `pairF A B : A → B → ProdF A B` for closed types `A, B`. -/
theorem hasType_pairF {A B : Ty} (hA : TyWF 0 A) (hB : TyWF 0 B) :
    HasType 0 [] (pairF A B) (.arr A (.arr B (ProdF A B))) := by
  refine .lam hA (.lam hB (.tlam ?_))
  have hA1 : TyWF 1 (renameTy Nat.succ A) := tyWF_renameTy_succ hA
  have hB1 : TyWF 1 (renameTy Nat.succ B) := tyWF_renameTy_succ hB
  refine .lam ⟨hA1, hB1, Nat.zero_lt_succ 0⟩ ?_
  exact .app (.app (.var rfl ⟨hA1, hB1, Nat.zero_lt_succ 0⟩) (.var rfl hA1)) (.var rfl hB1)

/-- Typing derivation for `fstF A B : ProdF A B → A` for closed types `A, B`. -/
theorem hasType_fstF {A B : Ty} (hA : TyWF 0 A) (hB : TyWF 0 B) :
    HasType 0 [] (fstF A B) (.arr (ProdF A B) A) := by
  refine .lam (tyWF_prodF hA hB) ?_
  have hv0 : HasType 0 [ProdF A B] (.var 0) (ProdF A B) := .var rfl (tyWF_prodF hA hB)
  have htapp := HasType.tapp hv0 hA
  have hty : substTy0 A (.arr (.arr (renameTy Nat.succ A) (.arr (renameTy Nat.succ B) (.tvar 0)))
      (.tvar 0)) = .arr (.arr A (.arr B A)) A := by
    change Ty.arr (.arr (substTy0 A (renameTy Nat.succ A))
      (.arr (substTy0 A (renameTy Nat.succ B)) A)) A = _
    rw [substTy0_renameTy_succ, substTy0_renameTy_succ]
  rw [hty] at htapp
  exact .app htapp (.lam hA (.lam hB (.var rfl hA)))

/-- Typing derivation for `sndF A B : ProdF A B → B` for closed types `A, B`. -/
theorem hasType_sndF {A B : Ty} (hA : TyWF 0 A) (hB : TyWF 0 B) :
    HasType 0 [] (sndF A B) (.arr (ProdF A B) B) := by
  refine .lam (tyWF_prodF hA hB) ?_
  have hv0 : HasType 0 [ProdF A B] (.var 0) (ProdF A B) := .var rfl (tyWF_prodF hA hB)
  have htapp := HasType.tapp hv0 hB
  have hty : substTy0 B (.arr (.arr (renameTy Nat.succ A) (.arr (renameTy Nat.succ B) (.tvar 0)))
      (.tvar 0)) = .arr (.arr A (.arr B B)) B := by
    change Ty.arr (.arr (substTy0 B (renameTy Nat.succ A))
      (.arr (substTy0 B (renameTy Nat.succ B)) B)) B = _
    rw [substTy0_renameTy_succ, substTy0_renameTy_succ]
  rw [hty] at htapp
  exact .app htapp (.lam hA (.lam hB (.var rfl hB)))

/-- Church left sum injection `inlF A B : A → SumF A B`. -/
def inlF (A B : Ty) : Term :=
  .lam A (.tlam (.lam (.arr (renameTy Nat.succ A) (.tvar 0))
    (.lam (.arr (renameTy Nat.succ B) (.tvar 0)) (.app (.var 1) (.var 2)))))

/-- Church right sum injection `inrF A B : B → SumF A B`. -/
def inrF (A B : Ty) : Term :=
  .lam B (.tlam (.lam (.arr (renameTy Nat.succ A) (.tvar 0))
    (.lam (.arr (renameTy Nat.succ B) (.tvar 0)) (.app (.var 0) (.var 2)))))

/-- Church sum eliminator `caseF A B C : SumF A B → (A → C) → (B → C) → C`. -/
def caseF (A B C : Ty) : Term :=
  .lam (SumF A B) (.lam (.arr A C) (.lam (.arr B C)
    (.app (.app (.tapp (.var 2) C) (.var 1)) (.var 0))))

/-- Typing derivation for `inlF A B : A → SumF A B`. -/
theorem hasType_inlF {A B : Ty} (hA : TyWF 0 A) (hB : TyWF 0 B) :
    HasType 0 [] (inlF A B) (.arr A (SumF A B)) := by
  refine .lam hA (.tlam ?_)
  have hA1 : TyWF 1 (renameTy Nat.succ A) := tyWF_renameTy_succ hA
  have hB1 : TyWF 1 (renameTy Nat.succ B) := tyWF_renameTy_succ hB
  refine .lam ⟨hA1, Nat.zero_lt_succ 0⟩ (.lam ⟨hB1, Nat.zero_lt_succ 0⟩ ?_)
  exact .app (.var rfl ⟨hA1, Nat.zero_lt_succ 0⟩) (.var rfl hA1)

/-- Typing derivation for `inrF A B : B → SumF A B`. -/
theorem hasType_inrF {A B : Ty} (hA : TyWF 0 A) (hB : TyWF 0 B) :
    HasType 0 [] (inrF A B) (.arr B (SumF A B)) := by
  refine .lam hB (.tlam ?_)
  have hA1 : TyWF 1 (renameTy Nat.succ A) := tyWF_renameTy_succ hA
  have hB1 : TyWF 1 (renameTy Nat.succ B) := tyWF_renameTy_succ hB
  refine .lam ⟨hA1, Nat.zero_lt_succ 0⟩ (.lam ⟨hB1, Nat.zero_lt_succ 0⟩ ?_)
  exact .app (.var rfl ⟨hB1, Nat.zero_lt_succ 0⟩) (.var rfl hB1)

/-- Typing derivation for `caseF A B C : SumF A B → (A → C) → (B → C) → C`. -/
theorem hasType_caseF {A B C : Ty} (hA : TyWF 0 A) (hB : TyWF 0 B) (hC : TyWF 0 C) :
    HasType 0 [] (caseF A B C) (.arr (SumF A B) (.arr (.arr A C) (.arr (.arr B C) C))) := by
  refine .lam (tyWF_sumF hA hB) (.lam ⟨hA, hC⟩ (.lam ⟨hB, hC⟩ ?_))
  have hv2 : HasType 0 [.arr B C, .arr A C, SumF A B] (.var 2) (SumF A B) :=
    .var rfl (tyWF_sumF hA hB)
  have htapp := HasType.tapp hv2 hC
  have hty : substTy0 C (.arr (.arr (renameTy Nat.succ A) (.tvar 0))
      (.arr (.arr (renameTy Nat.succ B) (.tvar 0)) (.tvar 0))) =
      .arr (.arr A C) (.arr (.arr B C) C) := by
    change Ty.arr (.arr (substTy0 C (renameTy Nat.succ A)) C)
      (.arr (.arr (substTy0 C (renameTy Nat.succ B)) C) C) = _
    rw [substTy0_renameTy_succ, substTy0_renameTy_succ]
  rw [hty] at htapp
  exact .app (.app htapp (.var rfl ⟨hA, hC⟩)) (.var rfl ⟨hB, hC⟩)

/-- `k`-fold iterated term application `f (f (... (f x)...))`. -/
def iterApp : Nat → Term → Term → Term
  | 0,     _, x => x
  | k + 1, f, x => .app f (iterApp k f x)

/-- Addition splits iterated applications: `iterApp (m + n) f x = iterApp m f (iterApp n f x)`. -/
theorem iterApp_add (m n : Nat) (f x : Term) :
    iterApp (m + n) f x = iterApp m f (iterApp n f x) := by
  induction m with
  | zero => simp [iterApp]
  | succ k ih => simp [Nat.succ_add, iterApp, ih]

/-- Term substitution distributes over `iterApp`. -/
theorem substTerm_iterApp (γ : Nat → Term) (k : Nat) (f x : Term) :
    substTerm γ (iterApp k f x) = iterApp k (substTerm γ f) (substTerm γ x) := by
  induction k with
  | zero => rfl
  | succ m ih => simp [iterApp, substTerm, ih]

/-- Type substitution inside terms distributes over `iterApp`. -/
theorem substTyInTerm_iterApp (ξ : Nat → Ty) (k : Nat) (f x : Term) :
    substTyInTerm ξ (iterApp k f x) = iterApp k (substTyInTerm ξ f) (substTyInTerm ξ x) := by
  induction k with
  | zero => rfl
  | succ m ih => simp [iterApp, substTyInTerm, ih]

/-- `iterApp k` preserves `StepStar` in its base argument. -/
theorem StepStar.iterApp_arg {k : Nat} {f x x' : Term} (h : StepStar x x') :
    StepStar (iterApp k f x) (iterApp k f x') := by
  induction k with
  | zero => exact h
  | succ m ih => exact StepStar.appR ih

/-- The `k`-th System `F` Church numeral `Λα. λ(f : α → α). λ(x : α). f^k x`. -/
def churchNat (k : Nat) : Term :=
  .tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0) (iterApp k (.var 1) (.var 0))))

/-- Church numeral `0`. -/
def zeroF : Term := churchNat 0

/-- Church numeral `1`. -/
def oneF : Term := churchNat 1

/-- Church numeral successor `succF := λ(n : NatF). Λα. λ(f : α → α). λ(x : α). f (n [α] f x)`. -/
def succF : Term :=
  .lam NatF (.tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
    (.app (.var 1) (.app (.app (.tapp (.var 2) (.tvar 0)) (.var 1)) (.var 0))))))

/-- Church numeral addition `addF := λ(m : NatF). λ(n : NatF). Λα. λ(f : α → α). λ(x : α).
m [α] f (n [α] f x)`. -/
def addF : Term :=
  .lam NatF (.lam NatF (.tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
    (.app (.app (.tapp (.var 3) (.tvar 0)) (.var 1))
          (.app (.app (.tapp (.var 2) (.tvar 0)) (.var 1)) (.var 0)))))))

/-- Church numeral multiplication `mulF := λ(m : NatF). λ(n : NatF). Λα. λ(f : α → α).
m [α] (n [α] f)`. -/
def mulF : Term :=
  .lam NatF (.lam NatF (.tlam (.lam (.arr (.tvar 0) (.tvar 0))
    (.app (.tapp (.var 2) (.tvar 0)) (.app (.tapp (.var 1) (.tvar 0)) (.var 0))))))

/-- Typing derivation for every Church numeral `churchNat k : NatF`. -/
theorem hasType_churchNat (k : Nat) : HasType 0 [] (churchNat k) NatF := by
  refine .tlam (.lam ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩ (.lam (Nat.zero_lt_succ 0) ?_))
  induction k with
  | zero => exact .var rfl (Nat.zero_lt_succ 0)
  | succ m ih => exact .app (.var rfl ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩) ih

/-- Typing derivation for `zeroF : NatF`. -/
theorem hasType_zeroF : HasType 0 [] zeroF NatF := hasType_churchNat 0

/-- Typing derivation for `oneF : NatF`. -/
theorem hasType_oneF : HasType 0 [] oneF NatF := hasType_churchNat 1

/-- Typing derivation for `succF : NatF → NatF`. -/
theorem hasType_succF : HasType 0 [] succF (.arr NatF NatF) := by
  refine .lam tyWF_natF (.tlam (.lam ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
    (.lam (Nat.zero_lt_succ 0) ?_)))
  have hvar2 : HasType 1 [.tvar 0, .arr (.tvar 0) (.tvar 0), NatF] (.var 2) NatF :=
    .var rfl (by simp [TyWF, NatF])
  have htapp := HasType.tapp (σ := .tvar 0) hvar2 (Nat.zero_lt_succ 0)
  exact .app (.var rfl ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩)
    (.app (.app htapp (.var rfl ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩))
          (.var rfl (Nat.zero_lt_succ 0)))

/-- Typing derivation for `addF : NatF → NatF → NatF`. -/
theorem hasType_addF : HasType 0 [] addF (.arr NatF (.arr NatF NatF)) := by
  refine .lam tyWF_natF (.lam tyWF_natF (.tlam (.lam ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
    (.lam (Nat.zero_lt_succ 0) ?_))))
  have hnat1 : TyWF 1 NatF := by simp [TyWF, NatF]
  have hm := HasType.tapp (σ := .tvar 0)
    (.var (i := 3) (Γ := [.tvar 0, .arr (.tvar 0) (.tvar 0), NatF, NatF]) rfl hnat1)
    (Nat.zero_lt_succ 0)
  have hn := HasType.tapp (σ := .tvar 0)
    (.var (i := 2) (Γ := [.tvar 0, .arr (.tvar 0) (.tvar 0), NatF, NatF]) rfl hnat1)
    (Nat.zero_lt_succ 0)
  have hf : HasType 1 [.tvar 0, .arr (.tvar 0) (.tvar 0), NatF, NatF]
      (.var 1) (.arr (.tvar 0) (.tvar 0)) := .var rfl ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  have hx : HasType 1 [.tvar 0, .arr (.tvar 0) (.tvar 0), NatF, NatF]
      (.var 0) (.tvar 0) := .var rfl (Nat.zero_lt_succ 0)
  exact .app (.app hm hf) (.app (.app hn hf) hx)

/-- Typing derivation for `mulF : NatF → NatF → NatF`. -/
theorem hasType_mulF : HasType 0 [] mulF (.arr NatF (.arr NatF NatF)) := by
  refine .lam tyWF_natF (.lam tyWF_natF (.tlam (.lam ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩ ?_)))
  have hnat1 : TyWF 1 NatF := by simp [TyWF, NatF]
  have hm := HasType.tapp (σ := .tvar 0)
    (.var (i := 2) (Γ := [.arr (.tvar 0) (.tvar 0), NatF, NatF]) rfl hnat1)
    (Nat.zero_lt_succ 0)
  have hn := HasType.tapp (σ := .tvar 0)
    (.var (i := 1) (Γ := [.arr (.tvar 0) (.tvar 0), NatF, NatF]) rfl hnat1)
    (Nat.zero_lt_succ 0)
  have hf : HasType 1 [.arr (.tvar 0) (.tvar 0), NatF, NatF]
      (.var 0) (.arr (.tvar 0) (.tvar 0)) := .var rfl ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  exact .app hm (.app hn hf)

/-- Semantic representation predicate for Church numerals: `t` represents `k : Nat` when
`t [A] f x` reduces via `StepStar` to `iterApp k f x` for every type `A` and terms `f, x`. -/
def RepresentsNat (t : Term) (k : Nat) : Prop :=
  ∀ (A : Ty) (f x : Term), StepStar (.app (.app (.tapp t A) f) x) (iterApp k f x)

/-- `churchNat k` represents `k`. -/
theorem churchNat_represents (k : Nat) : RepresentsNat (churchNat k) k := by
  intro A f x
  refine .step (.appL (.appL .tbeta)) ?_
  have h1 : substTyInTerm0 A (.lam (.arr (.tvar 0) (.tvar 0))
      (.lam (.tvar 0) (iterApp k (.var 1) (.var 0)))) =
      .lam (.arr A A) (.lam A (iterApp k (.var 1) (.var 0))) := by
    simp [substTyInTerm0, substTyInTerm, substTy, consEnv, substTyInTerm_iterApp]
  rw [h1]
  refine .step (.appL .beta) ?_
  have h2 : substTerm0 f (.lam A (iterApp k (.var 1) (.var 0))) =
      .lam A (iterApp k (renameTerm Nat.succ f) (.var 0)) := by
    simp [substTerm0, substTerm, substTerm_iterApp, upTermSubst, consEnv]
  rw [h2]
  refine .step .beta ?_
  have h3 : substTerm0 x (iterApp k (renameTerm Nat.succ f) (.var 0)) =
      iterApp k f x := by
    simp only [substTerm0, substTerm_iterApp]
    have h4 : substTerm (consEnv x Term.var) (renameTerm Nat.succ f) = f :=
      substTerm0_renameTerm_succ x f
    rw [h4]
    rfl
  rw [h3]
  exact .refl _

/-- `succF` computes `k + 1` on any term representing `k`. -/
theorem succF_represents {t : Term} {k : Nat} (ht : RepresentsNat t k)
    (hclosedTy : ∀ ξ, substTyInTerm ξ t = t) (hclosedTm : ∀ γ, substTerm γ t = t) :
    RepresentsNat (.app succF t) (k + 1) := by
  intro A f x
  refine .step (.appL (.appL (.tappCong .beta))) ?_
  have h1 : substTerm0 t (.tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
      (.app (.var 1) (.app (.app (.tapp (.var 2) (.tvar 0)) (.var 1)) (.var 0)))))) =
      .tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
        (.app (.var 1) (.app (.app (.tapp t (.tvar 0)) (.var 1)) (.var 0))))) := by
    have hr : renameTyInTerm Nat.succ t = t := by
      rw [← substTyInTerm_tvar_comp]; exact hclosedTy _
    have hr1 : renameTerm Nat.succ t = t := by
      rw [← substTerm_var_comp]; exact hclosedTm _
    simp [substTerm0, substTerm, upTermSubst, consEnv, renameTerm, hr, hr1]
  rw [h1]
  refine .step (.appL (.appL .tbeta)) ?_
  have h2 : substTyInTerm0 A (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
      (.app (.var 1) (.app (.app (.tapp t (.tvar 0)) (.var 1)) (.var 0))))) =
      .lam (.arr A A) (.lam A (.app (.var 1) (.app (.app (.tapp t A) (.var 1)) (.var 0)))) := by
    simp [substTyInTerm0, substTyInTerm, substTy, consEnv, hclosedTy]
  rw [h2]
  refine .step (.appL .beta) ?_
  have h3 : substTerm0 f (.lam A (.app (.var 1) (.app (.app (.tapp t A) (.var 1)) (.var 0)))) =
      .lam A (.app (renameTerm Nat.succ f)
        (.app (.app (.tapp t A) (renameTerm Nat.succ f)) (.var 0))) := by
    simp [substTerm0, substTerm, upTermSubst, consEnv, hclosedTm]
  rw [h3]
  refine .step .beta ?_
  have h4 : substTerm0 x (.app (renameTerm Nat.succ f)
      (.app (.app (.tapp t A) (renameTerm Nat.succ f)) (.var 0))) =
      .app f (.app (.app (.tapp t A) f) x) := by
    simp [substTerm0, substTerm, consEnv, hclosedTm]
    exact substTerm0_renameTerm_succ x f
  rw [h4]
  exact StepStar.appR (ht A f x)

/-- `addF` computes `m + n` on closed terms representing `m` and `n`. -/
theorem addF_represents {t u : Term} {m n : Nat}
    (ht : RepresentsNat t m) (hu : RepresentsNat u n)
    (htTy : ∀ ξ, substTyInTerm ξ t = t) (htTm : ∀ γ, substTerm γ t = t)
    (huTy : ∀ ξ, substTyInTerm ξ u = u) (huTm : ∀ γ, substTerm γ u = u) :
    RepresentsNat (.app (.app addF t) u) (m + n) := by
  intro A f x
  have htr : renameTyInTerm Nat.succ t = t := by rw [← substTyInTerm_tvar_comp]; exact htTy _
  have hur : renameTyInTerm Nat.succ u = u := by rw [← substTyInTerm_tvar_comp]; exact huTy _
  have htm : renameTerm Nat.succ t = t := by rw [← substTerm_var_comp]; exact htTm _
  have hum : renameTerm Nat.succ u = u := by rw [← substTerm_var_comp]; exact huTm _
  refine .step (.appL (.appL (.tappCong (.appL .beta)))) ?_
  have h1 : substTerm0 t (.lam NatF (.tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
      (.app (.app (.tapp (.var 3) (.tvar 0)) (.var 1))
            (.app (.app (.tapp (.var 2) (.tvar 0)) (.var 1)) (.var 0))))))) =
      .lam NatF (.tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
        (.app (.app (.tapp t (.tvar 0)) (.var 1))
              (.app (.app (.tapp (.var 2) (.tvar 0)) (.var 1)) (.var 0)))))) := by
    simp [substTerm0, substTerm, upTermSubst, consEnv, renameTerm, renameTyInTerm, htr, htm]
  rw [h1]
  refine .step (.appL (.appL (.tappCong .beta))) ?_
  have h2 : substTerm0 u (.tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
      (.app (.app (.tapp t (.tvar 0)) (.var 1))
            (.app (.app (.tapp (.var 2) (.tvar 0)) (.var 1)) (.var 0)))))) =
      .tlam (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
        (.app (.app (.tapp t (.tvar 0)) (.var 1))
              (.app (.app (.tapp u (.tvar 0)) (.var 1)) (.var 0))))) := by
    simp [substTerm0, substTerm, upTermSubst, consEnv, renameTerm, htTm, hur, hum]
  rw [h2]
  refine .step (.appL (.appL .tbeta)) ?_
  have h3 : substTyInTerm0 A (.lam (.arr (.tvar 0) (.tvar 0)) (.lam (.tvar 0)
      (.app (.app (.tapp t (.tvar 0)) (.var 1))
            (.app (.app (.tapp u (.tvar 0)) (.var 1)) (.var 0))))) =
      .lam (.arr A A) (.lam A
        (.app (.app (.tapp t A) (.var 1)) (.app (.app (.tapp u A) (.var 1)) (.var 0)))) := by
    simp [substTyInTerm0, substTyInTerm, substTy, consEnv, htTy, huTy]
  rw [h3]
  refine .step (.appL .beta) ?_
  have h4 : substTerm0 f (.lam A
      (.app (.app (.tapp t A) (.var 1)) (.app (.app (.tapp u A) (.var 1)) (.var 0)))) =
      .lam A (.app (.app (.tapp t A) (renameTerm Nat.succ f))
        (.app (.app (.tapp u A) (renameTerm Nat.succ f)) (.var 0))) := by
    simp [substTerm0, substTerm, upTermSubst, consEnv, htTm, huTm]
  rw [h4]
  refine .step .beta ?_
  have h5 : substTerm0 x (.app (.app (.tapp t A) (renameTerm Nat.succ f))
      (.app (.app (.tapp u A) (renameTerm Nat.succ f)) (.var 0))) =
      .app (.app (.tapp t A) f) (.app (.app (.tapp u A) f) x) := by
    simp [substTerm0, substTerm, consEnv, htTm, huTm]
    exact substTerm0_renameTerm_succ x f
  rw [h5]
  rw [iterApp_add]
  exact (StepStar.appR (hu A f x)).trans (ht A f (iterApp n f x))

/-- `mulF` computes `m * n` on closed terms representing `m` and `n`. -/
theorem mulF_represents {t u : Term} {m n : Nat}
    (ht : RepresentsNat t m) (hu : RepresentsNat u n)
    (htTy : ∀ ξ, substTyInTerm ξ t = t) (htTm : ∀ γ, substTerm γ t = t)
    (huTy : ∀ ξ, substTyInTerm ξ u = u) (huTm : ∀ γ, substTerm γ u = u) :
    RepresentsNat (.app (.app mulF t) u) (m * n) := by
  intro A f x
  have htr : renameTyInTerm Nat.succ t = t := by rw [← substTyInTerm_tvar_comp]; exact htTy _
  have hur : renameTyInTerm Nat.succ u = u := by rw [← substTyInTerm_tvar_comp]; exact huTy _
  have htm : renameTerm Nat.succ t = t := by rw [← substTerm_var_comp]; exact htTm _
  have hum : renameTerm Nat.succ u = u := by rw [← substTerm_var_comp]; exact huTm _
  refine .step (.appL (.appL (.tappCong (.appL .beta)))) ?_
  have h1 : substTerm0 t (.lam NatF (.tlam (.lam (.arr (.tvar 0) (.tvar 0))
      (.app (.tapp (.var 2) (.tvar 0)) (.app (.tapp (.var 1) (.tvar 0)) (.var 0)))))) =
      .lam NatF (.tlam (.lam (.arr (.tvar 0) (.tvar 0))
        (.app (.tapp t (.tvar 0)) (.app (.tapp (.var 1) (.tvar 0)) (.var 0))))) := by
    simp [substTerm0, substTerm, upTermSubst, consEnv, renameTerm, renameTyInTerm, htr, htm]
  rw [h1]
  refine .step (.appL (.appL (.tappCong .beta))) ?_
  have h2 : substTerm0 u (.tlam (.lam (.arr (.tvar 0) (.tvar 0))
      (.app (.tapp t (.tvar 0)) (.app (.tapp (.var 1) (.tvar 0)) (.var 0))))) =
      .tlam (.lam (.arr (.tvar 0) (.tvar 0))
        (.app (.tapp t (.tvar 0)) (.app (.tapp u (.tvar 0)) (.var 0)))) := by
    simp [substTerm0, substTerm, upTermSubst, consEnv, htTm, hur, hum]
  rw [h2]
  refine .step (.appL (.appL .tbeta)) ?_
  have h3 : substTyInTerm0 A (.lam (.arr (.tvar 0) (.tvar 0))
      (.app (.tapp t (.tvar 0)) (.app (.tapp u (.tvar 0)) (.var 0)))) =
      .lam (.arr A A) (.app (.tapp t A) (.app (.tapp u A) (.var 0))) := by
    simp [substTyInTerm0, substTyInTerm, substTy, consEnv, htTy, huTy]
  rw [h3]
  refine .step (.appL .beta) ?_
  have h4 : substTerm0 f (.app (.tapp t A) (.app (.tapp u A) (.var 0))) =
      .app (.tapp t A) (.app (.tapp u A) f) := by
    simp [substTerm0, substTerm, consEnv, htTm, huTm]
  rw [h4]
  refine (ht A (.app (.tapp u A) f) x).trans ?_
  clear ht
  induction m with
  | zero => simp [iterApp]; exact .refl x
  | succ k ih =>
      have hstep : StepStar (.app (.app (.tapp u A) f) (iterApp k (.app (.tapp u A) f) x))
          (iterApp (n + k * n) f x) := by
        rw [iterApp_add]
        exact (StepStar.appR ih).trans (hu A f (iterApp (k * n) f x))
      rw [Nat.succ_mul, Nat.add_comm (k * n) n]
      exact hstep

/-- Observe a Church numeral at type `.tvar 0` applied to step variable `var 1` and base `var 0`. -/
def obsNat (t : Term) : Term :=
  .app (.app (.tapp t (.tvar 0)) (.var 1)) (.var 0)

/-- Concrete kernel-verified reduction trace: `idF [BoolF] trueF →* trueF`. -/
theorem witness_idF_eval :
    evalFuel 10 (.app (.tapp idF BoolF) trueF) = trueF := rfl

/-- Concrete kernel-verified reduction trace: `trueF [NatF] zeroF oneF →* zeroF`. -/
theorem witness_trueF_eval :
    evalFuel 10 (.app (.app (.tapp trueF NatF) zeroF) oneF) = zeroF := rfl

/-- Concrete kernel-verified reduction trace: `falseF [NatF] zeroF oneF →* oneF`. -/
theorem witness_falseF_eval :
    evalFuel 10 (.app (.app (.tapp falseF NatF) zeroF) oneF) = oneF := rfl

/-- Concrete kernel-verified reduction trace: `addF 2 3` reduces to `iterApp 5 (.var 1) (.var 0)`. -/
theorem witness_addF_2_3_eval :
    evalFuel 60 (obsNat (.app (.app addF (churchNat 2)) (churchNat 3))) =
      iterApp 5 (.var 1) (.var 0) := rfl

/-- Concrete kernel-verified reduction trace: `mulF 2 3` reduces to `iterApp 6 (.var 1) (.var 0)`. -/
theorem witness_mulF_2_3_eval :
    evalFuel 80 (obsNat (.app (.app mulF (churchNat 2)) (churchNat 3))) =
      iterApp 6 (.var 1) (.var 0) := rfl

/-- Concrete kernel-verified reduction trace: `fstF BoolF NatF (pairF BoolF NatF trueF zeroF) →*
trueF`. -/
theorem witness_fstF_pairF_eval :
    evalFuel 20 (.app (fstF BoolF NatF) (.app (.app (pairF BoolF NatF) trueF) zeroF)) =
      trueF := rfl

/-- Concrete kernel-verified reduction trace: `sndF BoolF NatF (pairF BoolF NatF trueF zeroF) →*
zeroF`. -/
theorem witness_sndF_pairF_eval :
    evalFuel 20 (.app (sndF BoolF NatF) (.app (.app (pairF BoolF NatF) trueF) zeroF)) =
      zeroF := rfl

/-- Concrete kernel-verified reduction trace: `caseF` on `inlF` applies the left branch. -/
theorem witness_caseF_inlF_eval :
    evalFuel 30 (.app (.app (.app (caseF BoolF NatF BoolF)
      (.app (inlF BoolF NatF) trueF)) notF) (.lam NatF trueF)) = falseF := rfl

end PNP.Reynolds74SystemFSyntaxCore
