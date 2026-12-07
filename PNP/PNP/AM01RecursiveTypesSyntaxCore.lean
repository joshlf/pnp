/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Iso-Recursive Call-by-Value Lambda Calculus: Syntax, Semantics, and Typing

This module defines the syntactic and operational foundation for a formalization of
Andrew W. Appel and David McAllester, *"An indexed model of recursive types for foundational
proof-carrying code"*, *ACM Transactions on Programming Languages and Systems* **23**(5):657–683
(September 2001), `doi:10.1145/504709.504712`.

## Context and Prior Art

Appel and McAllester (2001) introduced step-indexed semantic models of recursive types to prove
machine-checked soundness of foundational proof-carrying code (FPCC) without domain theory or
positivity restrictions on recursive types. Their technique was subsequently extended to
impredicative polymorphism, mutable state, and contextual equivalence by Ahmed (2004, 2006) and
Dreyer–Ahmed–Birkedal (2011), and forms a core building block of higher-order separation logic
frameworks such as Iris (Jung et al., 2018) as well as numerous Coq, Agda, and Lean
mechanizations of step-indexed logical relations.

## Contents

1. **Iso-recursive types (`RTy`) and parallel type substitution.** De Bruijn type variables,
   natural numbers, functions, products, sums, and iso-recursive types `μX. τ` with no
   positivity restriction, permitting negative/contravariant recursive types such as
   `μX. X → τ`.
2. **Untyped call-by-value expressions (`RExpr`) and parallel term substitution.** Curry-style
   (type-erased) terms supporting natural number literals, arithmetic (`+`, `*`), natural-number
   case analysis, abstractions, applications, pairs/projections, binary sums/case analysis, and
   iso-recursive `fold`/`unfold`, together with full parallel renaming and substitution algebra.
3. **Values and deterministic small-step CBV operational semantics (`RStep`, `RStepN`).**
   An inductive left-to-right call-by-value small-step relation proved equivalent to an executable
   one-step evaluator `stepFn`, yielding determinism, value irreducibility, decidable stuckness,
   and an exact multi-step fuel evaluator `stepExact` for executable traces.
4. **Syntactic typing (`HasType`).** Standard Curry-style iso-recursive typing rules including
   `fold`/`unfold` via `tySubst0 (.mu τ) τ` and the contravariant recursive type constructor
   `negRecTy`.
-/

namespace PNP.AM01RecursiveTypesSyntaxCore

private theorem congrArg₂ {α β γ : Type _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  cases ha; cases hb; rfl

private theorem congrArg₃ {α β γ δ : Type _} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) : f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  cases ha; cases hb; cases hc; rfl

/-! ## Section 1: Recursive Types and Parallel Type Substitution Algebra -/

/-- Types of the iso-recursive calculus using de Bruijn indices for type variables.
No syntactic positivity constraint is imposed on `mu`, so negative (contravariant) recursive
types such as `μX. X → τ` are well-formed. -/
inductive RTy : Type where
  -- De Bruijn type variable `X_i`.
  | tvar : Nat → RTy
  -- Base natural number type.
  | nat : RTy
  -- Function type `τ₁ → τ₂`.
  | arr : RTy → RTy → RTy
  -- Product type `τ₁ × τ₂`.
  | prod : RTy → RTy → RTy
  -- Disjoint sum type `τ₁ + τ₂`.
  | sum : RTy → RTy → RTy
  -- Iso-recursive type `μX. τ`, binding type variable `0` inside `τ`.
  | mu : RTy → RTy
  deriving DecidableEq, Repr

/-- Lift a de Bruijn variable renaming under a single binder. -/
def upRen (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

/-- Prepend a single target `x` at de Bruijn index `0` while shifting `f` up by one. -/
def substCons {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | n + 1 => f n

/-- Apply a de Bruijn renaming `ξ` to all free type variables of a type. -/
def tyRen (ξ : Nat → Nat) : RTy → RTy
  | .tvar i => .tvar (ξ i)
  | .nat => .nat
  | .arr τ₁ τ₂ => .arr (tyRen ξ τ₁) (tyRen ξ τ₂)
  | .prod τ₁ τ₂ => .prod (tyRen ξ τ₁) (tyRen ξ τ₂)
  | .sum τ₁ τ₂ => .sum (tyRen ξ τ₁) (tyRen ξ τ₂)
  | .mu τ => .mu (tyRen (upRen ξ) τ)

/-- Lift a parallel type substitution under a single `μ`-binder. -/
def upTySubst (σ : Nat → RTy) : Nat → RTy
  | 0 => .tvar 0
  | n + 1 => tyRen Nat.succ (σ n)

/-- Apply a parallel type substitution `σ` to all free type variables of a type. -/
def tySubst (σ : Nat → RTy) : RTy → RTy
  | .tvar i => σ i
  | .nat => .nat
  | .arr τ₁ τ₂ => .arr (tySubst σ τ₁) (tySubst σ τ₂)
  | .prod τ₁ τ₂ => .prod (tySubst σ τ₁) (tySubst σ τ₂)
  | .sum τ₁ τ₂ => .sum (tySubst σ τ₁) (tySubst σ τ₂)
  | .mu τ => .mu (tySubst (upTySubst σ) τ)

/-- Substitute `τ₀` for type variable `0` in `τ`, shifting all larger type variables down by `1`. -/
def tySubst0 (τ₀ τ : RTy) : RTy :=
  tySubst (substCons τ₀ .tvar) τ

/-- Lifting the identity renaming yields the identity renaming. -/
theorem upRen_id (i : Nat) : upRen id i = id i := by
  cases i <;> rfl

/-- Lifting a composition of renamings equals the composition of lifted renamings. -/
theorem upRen_comp (ξ₁ ξ₂ : Nat → Nat) (i : Nat) :
    upRen (fun n => ξ₂ (ξ₁ n)) i = upRen ξ₂ (upRen ξ₁ i) := by
  cases i <;> rfl

/-- Pointwise equal renamings produce identical renamed types. -/
theorem tyRen_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ i, ξ₁ i = ξ₂ i) :
    ∀ τ, tyRen ξ₁ τ = tyRen ξ₂ τ
  | .tvar i => congrArg RTy.tvar (h i)
  | .nat => rfl
  | .arr τ₁ τ₂ => congrArg₂ RTy.arr (tyRen_ext h τ₁) (tyRen_ext h τ₂)
  | .prod τ₁ τ₂ => congrArg₂ RTy.prod (tyRen_ext h τ₁) (tyRen_ext h τ₂)
  | .sum τ₁ τ₂ => congrArg₂ RTy.sum (tyRen_ext h τ₁) (tyRen_ext h τ₂)
  | .mu τ =>
    congrArg RTy.mu (tyRen_ext (fun i => by cases i with | zero => rfl | succ n => exact congrArg Nat.succ (h n)) τ)

/-- Renaming a type by the identity is the identity. -/
theorem tyRen_id : ∀ τ, tyRen id τ = τ
  | .tvar _ => rfl
  | .nat => rfl
  | .arr τ₁ τ₂ => congrArg₂ RTy.arr (tyRen_id τ₁) (tyRen_id τ₂)
  | .prod τ₁ τ₂ => congrArg₂ RTy.prod (tyRen_id τ₁) (tyRen_id τ₂)
  | .sum τ₁ τ₂ => congrArg₂ RTy.sum (tyRen_id τ₁) (tyRen_id τ₂)
  | .mu τ => by
    simp only [tyRen]
    rw [tyRen_ext upRen_id, tyRen_id]

/-- Type renaming respects function composition. -/
theorem tyRen_comp (ξ₁ ξ₂ : Nat → Nat) :
    ∀ τ, tyRen ξ₂ (tyRen ξ₁ τ) = tyRen (fun i => ξ₂ (ξ₁ i)) τ
  | .tvar _ => rfl
  | .nat => rfl
  | .arr τ₁ τ₂ => congrArg₂ RTy.arr (tyRen_comp ξ₁ ξ₂ τ₁) (tyRen_comp ξ₁ ξ₂ τ₂)
  | .prod τ₁ τ₂ => congrArg₂ RTy.prod (tyRen_comp ξ₁ ξ₂ τ₁) (tyRen_comp ξ₁ ξ₂ τ₂)
  | .sum τ₁ τ₂ => congrArg₂ RTy.sum (tyRen_comp ξ₁ ξ₂ τ₁) (tyRen_comp ξ₁ ξ₂ τ₂)
  | .mu τ => by
    simp only [tyRen]
    rw [tyRen_comp (upRen ξ₁) (upRen ξ₂)]
    exact congrArg RTy.mu (tyRen_ext (fun i => (upRen_comp ξ₁ ξ₂ i).symm) τ)

/-- Pointwise equal type substitutions produce identical substituted types. -/
theorem tySubst_ext {σ₁ σ₂ : Nat → RTy} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ τ, tySubst σ₁ τ = tySubst σ₂ τ
  | .tvar i => h i
  | .nat => rfl
  | .arr τ₁ τ₂ => congrArg₂ RTy.arr (tySubst_ext h τ₁) (tySubst_ext h τ₂)
  | .prod τ₁ τ₂ => congrArg₂ RTy.prod (tySubst_ext h τ₁) (tySubst_ext h τ₂)
  | .sum τ₁ τ₂ => congrArg₂ RTy.sum (tySubst_ext h τ₁) (tySubst_ext h τ₂)
  | .mu τ =>
    congrArg RTy.mu (tySubst_ext (fun i => by
      cases i with
      | zero => rfl
      | succ n => exact congrArg (tyRen Nat.succ) (h n)) τ)

/-- Lifting the identity type substitution yields the identity type substitution. -/
theorem upTySubst_tvar (i : Nat) : upTySubst RTy.tvar i = .tvar i := by
  cases i <;> rfl

/-- Applying the identity type substitution leaves every type unchanged. -/
theorem tySubst_tvar : ∀ τ, tySubst RTy.tvar τ = τ
  | .tvar _ => rfl
  | .nat => rfl
  | .arr τ₁ τ₂ => congrArg₂ RTy.arr (tySubst_tvar τ₁) (tySubst_tvar τ₂)
  | .prod τ₁ τ₂ => congrArg₂ RTy.prod (tySubst_tvar τ₁) (tySubst_tvar τ₂)
  | .sum τ₁ τ₂ => congrArg₂ RTy.sum (tySubst_tvar τ₁) (tySubst_tvar τ₂)
  | .mu τ => by
    simp only [tySubst]
    rw [tySubst_ext upTySubst_tvar, tySubst_tvar]

/-- Composition of type substitution after type renaming. -/
theorem tySubst_tyRen (σ : Nat → RTy) (ξ : Nat → Nat) :
    ∀ τ, tySubst σ (tyRen ξ τ) = tySubst (fun i => σ (ξ i)) τ
  | .tvar _ => rfl
  | .nat => rfl
  | .arr τ₁ τ₂ => congrArg₂ RTy.arr (tySubst_tyRen σ ξ τ₁) (tySubst_tyRen σ ξ τ₂)
  | .prod τ₁ τ₂ => congrArg₂ RTy.prod (tySubst_tyRen σ ξ τ₁) (tySubst_tyRen σ ξ τ₂)
  | .sum τ₁ τ₂ => congrArg₂ RTy.sum (tySubst_tyRen σ ξ τ₁) (tySubst_tyRen σ ξ τ₂)
  | .mu τ => by
    simp only [tyRen, tySubst]
    rw [tySubst_tyRen (upTySubst σ) (upRen ξ)]
    refine congrArg RTy.mu (tySubst_ext (fun i => ?_) τ)
    cases i <;> rfl

/-- Substituting for variable `0` in a weakened type cancels the weakening. -/
theorem tySubst0_tyRen_succ (u τ : RTy) : tySubst0 u (tyRen Nat.succ τ) = τ := by
  unfold tySubst0
  rw [tySubst_tyRen]
  exact tySubst_tvar τ

/-- The negative (contravariant) recursive type `μX. X → τ` (with `τ` weakened under the binder).
Its unfolding satisfies `(μX. X → τ)[X := μX. X → τ] = (μX. X → τ) → τ`, encoding untyped
self-application and call-by-value fixed-point combinators inside the simply typed iso-recursive
calculus. -/
def negRecTy (τ : RTy) : RTy :=
  .mu (.arr (.tvar 0) (tyRen Nat.succ τ))

/-- Unfolding `negRecTy τ` yields `negRecTy τ → τ` exactly. -/
theorem tySubst0_negRecTy (τ : RTy) :
    tySubst0 (negRecTy τ) (.arr (.tvar 0) (tyRen Nat.succ τ)) = .arr (negRecTy τ) τ := by
  simp only [tySubst0, tySubst, substCons]
  exact congrArg (RTy.arr (negRecTy τ)) (tySubst0_tyRen_succ (negRecTy τ) τ)

/-! ## Section 2: Expressions and Parallel Term Substitution Algebra -/

/-- Binary natural-number arithmetic operators. -/
inductive NatOp : Type where
  -- Natural-number addition.
  | add : NatOp
  -- Natural-number multiplication.
  | mul : NatOp
  deriving DecidableEq, Repr

/-- Evaluate a binary arithmetic operator on natural numbers. -/
def evalNatOp : NatOp → Nat → Nat → Nat
  | .add, m, n => m + n
  | .mul, m, n => m * n

/-- Type-erased (Curry-style) expressions of the call-by-value iso-recursive lambda calculus
with de Bruijn indices. -/
inductive RExpr : Type where
  -- De Bruijn term variable.
  | var : Nat → RExpr
  -- Natural-number literal.
  | natLit : Nat → RExpr
  -- Binary arithmetic operation `e₁ ⊕ e₂`.
  | binop : NatOp → RExpr → RExpr → RExpr
  -- Natural-number case split: `0 => e₀ | n + 1 => e₁[0 := n]`.
  | natCase : RExpr → RExpr → RExpr → RExpr
  -- Anonymous abstraction `λ. body` binding variable `0`.
  | lam : RExpr → RExpr
  -- Function application `e₁ e₂`.
  | app : RExpr → RExpr → RExpr
  -- Ordered pair `⟨e₁, e₂⟩`.
  | pair : RExpr → RExpr → RExpr
  -- First projection `π₁ e`.
  | fst : RExpr → RExpr
  -- Second projection `π₂ e`.
  | snd : RExpr → RExpr
  -- Left sum injection `inl e`.
  | inl : RExpr → RExpr
  -- Right sum injection `inr e`.
  | inr : RExpr → RExpr
  -- Sum elimination `case e of inl => e₁ | inr => e₂` binding variable `0` in each branch.
  | caseSum : RExpr → RExpr → RExpr → RExpr
  -- Iso-recursive introduction `fold e`.
  | fold : RExpr → RExpr
  -- Iso-recursive elimination `unfold e`.
  | unfold : RExpr → RExpr
  deriving DecidableEq, Repr

/-- Apply a de Bruijn renaming `ξ` to all free term variables of an expression. -/
def exprRen (ξ : Nat → Nat) : RExpr → RExpr
  | .var i => .var (ξ i)
  | .natLit n => .natLit n
  | .binop op e₁ e₂ => .binop op (exprRen ξ e₁) (exprRen ξ e₂)
  | .natCase e e₀ e₁ => .natCase (exprRen ξ e) (exprRen ξ e₀) (exprRen (upRen ξ) e₁)
  | .lam body => .lam (exprRen (upRen ξ) body)
  | .app e₁ e₂ => .app (exprRen ξ e₁) (exprRen ξ e₂)
  | .pair e₁ e₂ => .pair (exprRen ξ e₁) (exprRen ξ e₂)
  | .fst e => .fst (exprRen ξ e)
  | .snd e => .snd (exprRen ξ e)
  | .inl e => .inl (exprRen ξ e)
  | .inr e => .inr (exprRen ξ e)
  | .caseSum e e₁ e₂ =>
    .caseSum (exprRen ξ e) (exprRen (upRen ξ) e₁) (exprRen (upRen ξ) e₂)
  | .fold e => .fold (exprRen ξ e)
  | .unfold e => .unfold (exprRen ξ e)

/-- Lift a parallel term substitution under a single term binder. -/
def upSubst (γ : Nat → RExpr) : Nat → RExpr
  | 0 => .var 0
  | n + 1 => exprRen Nat.succ (γ n)

/-- Apply a parallel term substitution `γ` to all free term variables of an expression. -/
def exprSubst (γ : Nat → RExpr) : RExpr → RExpr
  | .var i => γ i
  | .natLit n => .natLit n
  | .binop op e₁ e₂ => .binop op (exprSubst γ e₁) (exprSubst γ e₂)
  | .natCase e e₀ e₁ => .natCase (exprSubst γ e) (exprSubst γ e₀) (exprSubst (upSubst γ) e₁)
  | .lam body => .lam (exprSubst (upSubst γ) body)
  | .app e₁ e₂ => .app (exprSubst γ e₁) (exprSubst γ e₂)
  | .pair e₁ e₂ => .pair (exprSubst γ e₁) (exprSubst γ e₂)
  | .fst e => .fst (exprSubst γ e)
  | .snd e => .snd (exprSubst γ e)
  | .inl e => .inl (exprSubst γ e)
  | .inr e => .inr (exprSubst γ e)
  | .caseSum e e₁ e₂ =>
    .caseSum (exprSubst γ e) (exprSubst (upSubst γ) e₁) (exprSubst (upSubst γ) e₂)
  | .fold e => .fold (exprSubst γ e)
  | .unfold e => .unfold (exprSubst γ e)

/-- Substitute `v` for term variable `0` in `e`, shifting all higher free variables down by `1`. -/
def subst0 (v e : RExpr) : RExpr :=
  exprSubst (substCons v .var) e

/-- Pointwise equal renamings produce identical renamed expressions. -/
theorem exprRen_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ i, ξ₁ i = ξ₂ i) :
    ∀ e, exprRen ξ₁ e = exprRen ξ₂ e
  | .var i => congrArg RExpr.var (h i)
  | .natLit _ => rfl
  | .binop op e₁ e₂ => congrArg₂ (RExpr.binop op) (exprRen_ext h e₁) (exprRen_ext h e₂)
  | .natCase e e₀ e₁ =>
    congrArg₃ RExpr.natCase (exprRen_ext h e) (exprRen_ext h e₀)
      (exprRen_ext (fun i => by cases i with | zero => rfl | succ n => exact congrArg Nat.succ (h n)) e₁)
  | .lam body =>
    congrArg RExpr.lam
      (exprRen_ext (fun i => by cases i with | zero => rfl | succ n => exact congrArg Nat.succ (h n)) body)
  | .app e₁ e₂ => congrArg₂ RExpr.app (exprRen_ext h e₁) (exprRen_ext h e₂)
  | .pair e₁ e₂ => congrArg₂ RExpr.pair (exprRen_ext h e₁) (exprRen_ext h e₂)
  | .fst e => congrArg RExpr.fst (exprRen_ext h e)
  | .snd e => congrArg RExpr.snd (exprRen_ext h e)
  | .inl e => congrArg RExpr.inl (exprRen_ext h e)
  | .inr e => congrArg RExpr.inr (exprRen_ext h e)
  | .caseSum e e₁ e₂ =>
    have hup : ∀ i, upRen ξ₁ i = upRen ξ₂ i := fun i => by
      cases i with | zero => rfl | succ n => exact congrArg Nat.succ (h n)
    congrArg₃ RExpr.caseSum (exprRen_ext h e) (exprRen_ext hup e₁) (exprRen_ext hup e₂)
  | .fold e => congrArg RExpr.fold (exprRen_ext h e)
  | .unfold e => congrArg RExpr.unfold (exprRen_ext h e)

/-- Renaming an expression by the identity is the identity. -/
theorem exprRen_id : ∀ e, exprRen id e = e
  | .var _ => rfl
  | .natLit _ => rfl
  | .binop op e₁ e₂ => congrArg₂ (RExpr.binop op) (exprRen_id e₁) (exprRen_id e₂)
  | .natCase e e₀ e₁ => by
    simp only [exprRen]
    rw [exprRen_id, exprRen_id, exprRen_ext upRen_id, exprRen_id]
  | .lam body => by
    simp only [exprRen]
    rw [exprRen_ext upRen_id, exprRen_id]
  | .app e₁ e₂ => congrArg₂ RExpr.app (exprRen_id e₁) (exprRen_id e₂)
  | .pair e₁ e₂ => congrArg₂ RExpr.pair (exprRen_id e₁) (exprRen_id e₂)
  | .fst e => congrArg RExpr.fst (exprRen_id e)
  | .snd e => congrArg RExpr.snd (exprRen_id e)
  | .inl e => congrArg RExpr.inl (exprRen_id e)
  | .inr e => congrArg RExpr.inr (exprRen_id e)
  | .caseSum e e₁ e₂ => by
    simp only [exprRen]
    rw [exprRen_id, exprRen_ext upRen_id, exprRen_id, exprRen_ext upRen_id, exprRen_id]
  | .fold e => congrArg RExpr.fold (exprRen_id e)
  | .unfold e => congrArg RExpr.unfold (exprRen_id e)

/-- Expression renaming respects function composition. -/
theorem exprRen_comp (ξ₁ ξ₂ : Nat → Nat) :
    ∀ e, exprRen ξ₂ (exprRen ξ₁ e) = exprRen (fun i => ξ₂ (ξ₁ i)) e
  | .var _ => rfl
  | .natLit _ => rfl
  | .binop op e₁ e₂ =>
    congrArg₂ (RExpr.binop op) (exprRen_comp ξ₁ ξ₂ e₁) (exprRen_comp ξ₁ ξ₂ e₂)
  | .natCase e e₀ e₁ => by
    simp only [exprRen]
    rw [exprRen_comp, exprRen_comp, exprRen_comp]
    exact congrArg (RExpr.natCase _ _) (exprRen_ext (fun i => (upRen_comp ξ₁ ξ₂ i).symm) e₁)
  | .lam body => by
    simp only [exprRen]
    rw [exprRen_comp]
    exact congrArg RExpr.lam (exprRen_ext (fun i => (upRen_comp ξ₁ ξ₂ i).symm) body)
  | .app e₁ e₂ => congrArg₂ RExpr.app (exprRen_comp ξ₁ ξ₂ e₁) (exprRen_comp ξ₁ ξ₂ e₂)
  | .pair e₁ e₂ => congrArg₂ RExpr.pair (exprRen_comp ξ₁ ξ₂ e₁) (exprRen_comp ξ₁ ξ₂ e₂)
  | .fst e => congrArg RExpr.fst (exprRen_comp ξ₁ ξ₂ e)
  | .snd e => congrArg RExpr.snd (exprRen_comp ξ₁ ξ₂ e)
  | .inl e => congrArg RExpr.inl (exprRen_comp ξ₁ ξ₂ e)
  | .inr e => congrArg RExpr.inr (exprRen_comp ξ₁ ξ₂ e)
  | .caseSum e e₁ e₂ => by
    simp only [exprRen]
    rw [exprRen_comp, exprRen_comp, exprRen_comp]
    have hup : ∀ i, upRen ξ₂ (upRen ξ₁ i) = upRen (fun n => ξ₂ (ξ₁ n)) i :=
      fun i => (upRen_comp ξ₁ ξ₂ i).symm
    exact congrArg₂ (RExpr.caseSum _) (exprRen_ext hup e₁) (exprRen_ext hup e₂)
  | .fold e => congrArg RExpr.fold (exprRen_comp ξ₁ ξ₂ e)
  | .unfold e => congrArg RExpr.unfold (exprRen_comp ξ₁ ξ₂ e)

/-- Pointwise equal term substitutions produce identical substituted expressions. -/
theorem exprSubst_ext {γ₁ γ₂ : Nat → RExpr} (h : ∀ i, γ₁ i = γ₂ i) :
    ∀ e, exprSubst γ₁ e = exprSubst γ₂ e
  | .var i => h i
  | .natLit _ => rfl
  | .binop op e₁ e₂ => congrArg₂ (RExpr.binop op) (exprSubst_ext h e₁) (exprSubst_ext h e₂)
  | .natCase e e₀ e₁ =>
    have hup : ∀ i, upSubst γ₁ i = upSubst γ₂ i := fun i => by
      cases i with | zero => rfl | succ n => exact congrArg (exprRen Nat.succ) (h n)
    congrArg₃ RExpr.natCase (exprSubst_ext h e) (exprSubst_ext h e₀) (exprSubst_ext hup e₁)
  | .lam body =>
    have hup : ∀ i, upSubst γ₁ i = upSubst γ₂ i := fun i => by
      cases i with | zero => rfl | succ n => exact congrArg (exprRen Nat.succ) (h n)
    congrArg RExpr.lam (exprSubst_ext hup body)
  | .app e₁ e₂ => congrArg₂ RExpr.app (exprSubst_ext h e₁) (exprSubst_ext h e₂)
  | .pair e₁ e₂ => congrArg₂ RExpr.pair (exprSubst_ext h e₁) (exprSubst_ext h e₂)
  | .fst e => congrArg RExpr.fst (exprSubst_ext h e)
  | .snd e => congrArg RExpr.snd (exprSubst_ext h e)
  | .inl e => congrArg RExpr.inl (exprSubst_ext h e)
  | .inr e => congrArg RExpr.inr (exprSubst_ext h e)
  | .caseSum e e₁ e₂ =>
    have hup : ∀ i, upSubst γ₁ i = upSubst γ₂ i := fun i => by
      cases i with | zero => rfl | succ n => exact congrArg (exprRen Nat.succ) (h n)
    congrArg₃ RExpr.caseSum (exprSubst_ext h e) (exprSubst_ext hup e₁) (exprSubst_ext hup e₂)
  | .fold e => congrArg RExpr.fold (exprSubst_ext h e)
  | .unfold e => congrArg RExpr.unfold (exprSubst_ext h e)

/-- Lifting the identity term substitution yields the identity term substitution. -/
theorem upSubst_var (i : Nat) : upSubst RExpr.var i = .var i := by
  cases i <;> rfl

/-- Applying the identity term substitution leaves every expression unchanged. -/
theorem exprSubst_var : ∀ e, exprSubst RExpr.var e = e
  | .var _ => rfl
  | .natLit _ => rfl
  | .binop op e₁ e₂ => congrArg₂ (RExpr.binop op) (exprSubst_var e₁) (exprSubst_var e₂)
  | .natCase e e₀ e₁ => by
    simp only [exprSubst]
    rw [exprSubst_var, exprSubst_var, exprSubst_ext upSubst_var, exprSubst_var]
  | .lam body => by
    simp only [exprSubst]
    rw [exprSubst_ext upSubst_var, exprSubst_var]
  | .app e₁ e₂ => congrArg₂ RExpr.app (exprSubst_var e₁) (exprSubst_var e₂)
  | .pair e₁ e₂ => congrArg₂ RExpr.pair (exprSubst_var e₁) (exprSubst_var e₂)
  | .fst e => congrArg RExpr.fst (exprSubst_var e)
  | .snd e => congrArg RExpr.snd (exprSubst_var e)
  | .inl e => congrArg RExpr.inl (exprSubst_var e)
  | .inr e => congrArg RExpr.inr (exprSubst_var e)
  | .caseSum e e₁ e₂ => by
    simp only [exprSubst]
    rw [exprSubst_var, exprSubst_ext upSubst_var, exprSubst_var,
      exprSubst_ext upSubst_var, exprSubst_var]
  | .fold e => congrArg RExpr.fold (exprSubst_var e)
  | .unfold e => congrArg RExpr.unfold (exprSubst_var e)

/-- Composition of term substitution after term renaming. -/
theorem exprSubst_exprRen (γ : Nat → RExpr) (ξ : Nat → Nat) :
    ∀ e, exprSubst γ (exprRen ξ e) = exprSubst (fun i => γ (ξ i)) e
  | .var _ => rfl
  | .natLit _ => rfl
  | .binop op e₁ e₂ =>
    congrArg₂ (RExpr.binop op) (exprSubst_exprRen γ ξ e₁) (exprSubst_exprRen γ ξ e₂)
  | .natCase e e₀ e₁ => by
    simp only [exprRen, exprSubst]
    rw [exprSubst_exprRen, exprSubst_exprRen, exprSubst_exprRen]
    refine congrArg (RExpr.natCase _ _) (exprSubst_ext (fun i => ?_) e₁)
    cases i <;> rfl
  | .lam body => by
    simp only [exprRen, exprSubst]
    rw [exprSubst_exprRen]
    refine congrArg RExpr.lam (exprSubst_ext (fun i => ?_) body)
    cases i <;> rfl
  | .app e₁ e₂ => congrArg₂ RExpr.app (exprSubst_exprRen γ ξ e₁) (exprSubst_exprRen γ ξ e₂)
  | .pair e₁ e₂ => congrArg₂ RExpr.pair (exprSubst_exprRen γ ξ e₁) (exprSubst_exprRen γ ξ e₂)
  | .fst e => congrArg RExpr.fst (exprSubst_exprRen γ ξ e)
  | .snd e => congrArg RExpr.snd (exprSubst_exprRen γ ξ e)
  | .inl e => congrArg RExpr.inl (exprSubst_exprRen γ ξ e)
  | .inr e => congrArg RExpr.inr (exprSubst_exprRen γ ξ e)
  | .caseSum e e₁ e₂ => by
    simp only [exprRen, exprSubst]
    rw [exprSubst_exprRen, exprSubst_exprRen, exprSubst_exprRen]
    have hup : ∀ i, upSubst γ (upRen ξ i) = upSubst (fun n => γ (ξ n)) i := fun i => by
      cases i <;> rfl
    exact congrArg₂ (RExpr.caseSum _) (exprSubst_ext hup e₁) (exprSubst_ext hup e₂)
  | .fold e => congrArg RExpr.fold (exprSubst_exprRen γ ξ e)
  | .unfold e => congrArg RExpr.unfold (exprSubst_exprRen γ ξ e)

/-- Composition of term renaming after term substitution. -/
theorem exprRen_exprSubst (ξ : Nat → Nat) (γ : Nat → RExpr) :
    ∀ e, exprRen ξ (exprSubst γ e) = exprSubst (fun i => exprRen ξ (γ i)) e
  | .var _ => rfl
  | .natLit _ => rfl
  | .binop op e₁ e₂ =>
    congrArg₂ (RExpr.binop op) (exprRen_exprSubst ξ γ e₁) (exprRen_exprSubst ξ γ e₂)
  | .natCase e e₀ e₁ => by
    simp only [exprRen, exprSubst]
    rw [exprRen_exprSubst, exprRen_exprSubst, exprRen_exprSubst]
    refine congrArg (RExpr.natCase _ _) (exprSubst_ext (fun i => ?_) e₁)
    cases i with
    | zero => rfl
    | succ n =>
      simp only [upSubst]
      rw [exprRen_comp, exprRen_comp]
      exact exprRen_ext (fun _ => rfl) (γ n)
  | .lam body => by
    simp only [exprRen, exprSubst]
    rw [exprRen_exprSubst]
    refine congrArg RExpr.lam (exprSubst_ext (fun i => ?_) body)
    cases i with
    | zero => rfl
    | succ n =>
      simp only [upSubst]
      rw [exprRen_comp, exprRen_comp]
      exact exprRen_ext (fun _ => rfl) (γ n)
  | .app e₁ e₂ => congrArg₂ RExpr.app (exprRen_exprSubst ξ γ e₁) (exprRen_exprSubst ξ γ e₂)
  | .pair e₁ e₂ => congrArg₂ RExpr.pair (exprRen_exprSubst ξ γ e₁) (exprRen_exprSubst ξ γ e₂)
  | .fst e => congrArg RExpr.fst (exprRen_exprSubst ξ γ e)
  | .snd e => congrArg RExpr.snd (exprRen_exprSubst ξ γ e)
  | .inl e => congrArg RExpr.inl (exprRen_exprSubst ξ γ e)
  | .inr e => congrArg RExpr.inr (exprRen_exprSubst ξ γ e)
  | .caseSum e e₁ e₂ => by
    simp only [exprRen, exprSubst]
    rw [exprRen_exprSubst, exprRen_exprSubst, exprRen_exprSubst]
    have hup : ∀ i, exprRen (upRen ξ) (upSubst γ i) = upSubst (fun n => exprRen ξ (γ n)) i := by
      intro i
      cases i with
      | zero => rfl
      | succ n =>
        simp only [upSubst]
        rw [exprRen_comp, exprRen_comp]
        exact exprRen_ext (fun _ => rfl) (γ n)
    exact congrArg₂ (RExpr.caseSum _) (exprSubst_ext hup e₁) (exprSubst_ext hup e₂)
  | .fold e => congrArg RExpr.fold (exprRen_exprSubst ξ γ e)
  | .unfold e => congrArg RExpr.unfold (exprRen_exprSubst ξ γ e)

/-- Composition of two parallel term substitutions. -/
theorem exprSubst_exprSubst (γ₂ γ₁ : Nat → RExpr) :
    ∀ e, exprSubst γ₂ (exprSubst γ₁ e) = exprSubst (fun i => exprSubst γ₂ (γ₁ i)) e
  | .var _ => rfl
  | .natLit _ => rfl
  | .binop op e₁ e₂ =>
    congrArg₂ (RExpr.binop op) (exprSubst_exprSubst γ₂ γ₁ e₁) (exprSubst_exprSubst γ₂ γ₁ e₂)
  | .natCase e e₀ e₁ => by
    simp only [exprSubst]
    rw [exprSubst_exprSubst, exprSubst_exprSubst, exprSubst_exprSubst]
    refine congrArg (RExpr.natCase _ _) (exprSubst_ext (fun i => ?_) e₁)
    cases i with
    | zero => rfl
    | succ n =>
      simp only [upSubst]
      rw [exprSubst_exprRen, exprRen_exprSubst]
      exact exprSubst_ext (fun _ => rfl) (γ₁ n)
  | .lam body => by
    simp only [exprSubst]
    rw [exprSubst_exprSubst]
    refine congrArg RExpr.lam (exprSubst_ext (fun i => ?_) body)
    cases i with
    | zero => rfl
    | succ n =>
      simp only [upSubst]
      rw [exprSubst_exprRen, exprRen_exprSubst]
      exact exprSubst_ext (fun _ => rfl) (γ₁ n)
  | .app e₁ e₂ => congrArg₂ RExpr.app (exprSubst_exprSubst γ₂ γ₁ e₁) (exprSubst_exprSubst γ₂ γ₁ e₂)
  | .pair e₁ e₂ => congrArg₂ RExpr.pair (exprSubst_exprSubst γ₂ γ₁ e₁) (exprSubst_exprSubst γ₂ γ₁ e₂)
  | .fst e => congrArg RExpr.fst (exprSubst_exprSubst γ₂ γ₁ e)
  | .snd e => congrArg RExpr.snd (exprSubst_exprSubst γ₂ γ₁ e)
  | .inl e => congrArg RExpr.inl (exprSubst_exprSubst γ₂ γ₁ e)
  | .inr e => congrArg RExpr.inr (exprSubst_exprSubst γ₂ γ₁ e)
  | .caseSum e e₁ e₂ => by
    simp only [exprSubst]
    rw [exprSubst_exprSubst, exprSubst_exprSubst, exprSubst_exprSubst]
    have hup : ∀ i, exprSubst (upSubst γ₂) (upSubst γ₁ i) =
        upSubst (fun n => exprSubst γ₂ (γ₁ n)) i := by
      intro i
      cases i with
      | zero => rfl
      | succ n =>
        simp only [upSubst]
        rw [exprSubst_exprRen, exprRen_exprSubst]
        exact exprSubst_ext (fun _ => rfl) (γ₁ n)
    exact congrArg₂ (RExpr.caseSum _) (exprSubst_ext hup e₁) (exprSubst_ext hup e₂)
  | .fold e => congrArg RExpr.fold (exprSubst_exprSubst γ₂ γ₁ e)
  | .unfold e => congrArg RExpr.unfold (exprSubst_exprSubst γ₂ γ₁ e)

/-- Key beta-substitution law: substituting `v` for variable `0` after a lifted parallel
substitution `upSubst γ` equals the extended parallel substitution `substCons v γ`. -/
theorem subst0_exprSubst_upSubst (v : RExpr) (γ : Nat → RExpr) (e : RExpr) :
    subst0 v (exprSubst (upSubst γ) e) = exprSubst (substCons v γ) e := by
  unfold subst0
  rw [exprSubst_exprSubst]
  refine exprSubst_ext (fun i => ?_) e
  cases i with
  | zero => rfl
  | succ n =>
    simp only [upSubst, substCons]
    rw [exprSubst_exprRen]
    exact exprSubst_var (γ n)

/-- Substituting for variable `0` in a weakened expression cancels the weakening. -/
theorem subst0_exprRen_succ (v e : RExpr) : subst0 v (exprRen Nat.succ e) = e := by
  unfold subst0
  rw [exprSubst_exprRen]
  exact exprSubst_var e

/-! ## Section 3: Values and Decidability -/

/-- Call-by-value canonical values: natural literals, abstractions, pairs of values,
sum injections of values, and iso-recursive folds of values. -/
inductive IsVal : RExpr → Prop where
  -- Natural-number literals are values.
  | natLit (n : Nat) : IsVal (.natLit n)
  -- Abstractions are values regardless of their body.
  | lam (body : RExpr) : IsVal (.lam body)
  -- Pairs of values are values.
  | pair {v₁ v₂ : RExpr} : IsVal v₁ → IsVal v₂ → IsVal (.pair v₁ v₂)
  -- Left injections of values are values.
  | inl {v : RExpr} : IsVal v → IsVal (.inl v)
  -- Right injections of values are values.
  | inr {v : RExpr} : IsVal v → IsVal (.inr v)
  -- Iso-recursive folds of values are values.
  | fold {v : RExpr} : IsVal v → IsVal (.fold v)

/-- Boolean decision procedure for `IsVal`. -/
def isValB : RExpr → Bool
  | .natLit _ => true
  | .lam _ => true
  | .pair e₁ e₂ => isValB e₁ && isValB e₂
  | .inl e => isValB e
  | .inr e => isValB e
  | .fold e => isValB e
  | _ => false

/-- `isValB` is sound and complete for `IsVal`. -/
theorem isValB_eq_true_iff : ∀ e, isValB e = true ↔ IsVal e
  | .var _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .natLit n => ⟨fun _ => .natLit n, fun _ => rfl⟩
  | .binop _ _ _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .natCase _ _ _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .lam body => ⟨fun _ => .lam body, fun _ => rfl⟩
  | .app _ _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .pair e₁ e₂ => by
    simp only [isValB, Bool.and_eq_true]
    exact ⟨fun ⟨h₁, h₂⟩ => .pair ((isValB_eq_true_iff e₁).mp h₁) ((isValB_eq_true_iff e₂).mp h₂),
      fun h => by cases h with | pair h₁ h₂ =>
        exact ⟨(isValB_eq_true_iff e₁).mpr h₁, (isValB_eq_true_iff e₂).mpr h₂⟩⟩
  | .fst _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .snd _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .inl e =>
    ⟨fun h => .inl ((isValB_eq_true_iff e).mp h),
      fun h => by cases h with | inl hv => exact (isValB_eq_true_iff e).mpr hv⟩
  | .inr e =>
    ⟨fun h => .inr ((isValB_eq_true_iff e).mp h),
      fun h => by cases h with | inr hv => exact (isValB_eq_true_iff e).mpr hv⟩
  | .caseSum _ _ _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .fold e =>
    ⟨fun h => .fold ((isValB_eq_true_iff e).mp h),
      fun h => by cases h with | fold hv => exact (isValB_eq_true_iff e).mpr hv⟩
  | .unfold _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Decidability of `IsVal` via `isValB`. -/
instance instDecidableIsVal (e : RExpr) : Decidable (IsVal e) :=
  decidable_of_iff (isValB e = true) (isValB_eq_true_iff e)

/-- Parallel term substitution preserves `IsVal`. -/
theorem isVal_exprSubst {γ : Nat → RExpr} {v : RExpr} (hv : IsVal v) :
    IsVal (exprSubst γ v) := by
  induction hv with
  | natLit n => exact .natLit n
  | lam body => exact .lam _
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | fold _ ih => exact .fold ih

/-! ## Section 4: Deterministic Small-Step CBV Operational Semantics -/

/-- Left-to-right call-by-value small-step reduction relation `e ↦ e'`. -/
inductive RStep : RExpr → RExpr → Prop where
  -- Reduce left operand of a binary arithmetic operation.
  | binopL {op e₁ e₁' e₂} : RStep e₁ e₁' → RStep (.binop op e₁ e₂) (.binop op e₁' e₂)
  -- Reduce right operand of a binary arithmetic operation once left is a value.
  | binopR {op v₁ e₂ e₂'} : IsVal v₁ → RStep e₂ e₂' → RStep (.binop op v₁ e₂) (.binop op v₁ e₂')
  -- Evaluate binary arithmetic on two natural-number literals.
  | binopBeta (op : NatOp) (m n : Nat) :
      RStep (.binop op (.natLit m) (.natLit n)) (.natLit (evalNatOp op m n))
  -- Reduce scrutinee of `natCase`.
  | natCaseS {e e' e₀ e₁} : RStep e e' → RStep (.natCase e e₀ e₁) (.natCase e' e₀ e₁)
  -- Branch on `0` in `natCase`.
  | natCaseZero (e₀ e₁ : RExpr) : RStep (.natCase (.natLit 0) e₀ e₁) e₀
  -- Branch on `n + 1` in `natCase`, binding predecessor `n`.
  | natCaseSucc (n : Nat) (e₀ e₁ : RExpr) :
      RStep (.natCase (.natLit (n + 1)) e₀ e₁) (subst0 (.natLit n) e₁)
  -- Reduce function position of application.
  | appL {e₁ e₁' e₂} : RStep e₁ e₁' → RStep (.app e₁ e₂) (.app e₁' e₂)
  -- Reduce argument position of application once function is a value.
  | appR {v₁ e₂ e₂'} : IsVal v₁ → RStep e₂ e₂' → RStep (.app v₁ e₂) (.app v₁ e₂')
  -- Call-by-value beta reduction.
  | appBeta {body v₂} : IsVal v₂ → RStep (.app (.lam body) v₂) (subst0 v₂ body)
  -- Reduce first component of a pair.
  | pairL {e₁ e₁' e₂} : RStep e₁ e₁' → RStep (.pair e₁ e₂) (.pair e₁' e₂)
  -- Reduce second component of a pair once first is a value.
  | pairR {v₁ e₂ e₂'} : IsVal v₁ → RStep e₂ e₂' → RStep (.pair v₁ e₂) (.pair v₁ e₂')
  -- Reduce argument of first projection.
  | fstS {e e'} : RStep e e' → RStep (.fst e) (.fst e')
  -- Project first component of a pair value.
  | fstBeta {v₁ v₂} : IsVal v₁ → IsVal v₂ → RStep (.fst (.pair v₁ v₂)) v₁
  -- Reduce argument of second projection.
  | sndS {e e'} : RStep e e' → RStep (.snd e) (.snd e')
  -- Project second component of a pair value.
  | sndBeta {v₁ v₂} : IsVal v₁ → IsVal v₂ → RStep (.snd (.pair v₁ v₂)) v₂
  -- Reduce payload of `inl`.
  | inlS {e e'} : RStep e e' → RStep (.inl e) (.inl e')
  -- Reduce payload of `inr`.
  | inrS {e e'} : RStep e e' → RStep (.inr e) (.inr e')
  -- Reduce scrutinee of `caseSum`.
  | caseSumS {e e' e₁ e₂} : RStep e e' → RStep (.caseSum e e₁ e₂) (.caseSum e' e₁ e₂)
  -- Branch on `inl v` in `caseSum`.
  | caseSumInl {v e₁ e₂} : IsVal v → RStep (.caseSum (.inl v) e₁ e₂) (subst0 v e₁)
  -- Branch on `inr v` in `caseSum`.
  | caseSumInr {v e₁ e₂} : IsVal v → RStep (.caseSum (.inr v) e₁ e₂) (subst0 v e₂)
  -- Reduce payload of `fold`.
  | foldS {e e'} : RStep e e' → RStep (.fold e) (.fold e')
  -- Reduce scrutinee of `unfold`.
  | unfoldS {e e'} : RStep e e' → RStep (.unfold e) (.unfold e')
  -- Iso-recursive beta reduction `unfold (fold v) ↦ v` consuming one operational step.
  | unfoldBeta {v} : IsVal v → RStep (.unfold (.fold v)) v

/-- An expression is irreducible if it takes no small step. -/
def Irreducible (e : RExpr) : Prop :=
  ∀ e', ¬ RStep e e'

/-- Values never take a reduction step. -/
theorem isVal_irreducible {v : RExpr} (hv : IsVal v) : Irreducible v := by
  intro e' hstep
  induction hv generalizing e' with
  | natLit _ => cases hstep
  | lam _ => cases hstep
  | pair h₁ h₂ ih₁ ih₂ =>
    cases hstep with
    | pairL hs => exact ih₁ _ hs
    | pairR _ hs => exact ih₂ _ hs
  | inl _ ih =>
    cases hstep with
    | inlS hs => exact ih _ hs
  | inr _ ih =>
    cases hstep with
    | inrS hs => exact ih _ hs
  | fold _ ih =>
    cases hstep with
    | foldS hs => exact ih _ hs

/-- Executable deterministic single-step evaluator matching `RStep`. -/
def stepFn : RExpr → Option RExpr
  | .var _ => none
  | .natLit _ => none
  | .binop op e₁ e₂ =>
    if isValB e₁ then
      if isValB e₂ then
        match e₁, e₂ with
        | .natLit m, .natLit n => some (.natLit (evalNatOp op m n))
        | _, _ => none
      else
        (stepFn e₂).map (RExpr.binop op e₁)
    else
      (stepFn e₁).map (fun e₁' => RExpr.binop op e₁' e₂)
  | .natCase e e₀ e₁ =>
    if isValB e then
      match e with
      | .natLit 0 => some e₀
      | .natLit (n + 1) => some (subst0 (.natLit n) e₁)
      | _ => none
    else
      (stepFn e).map (fun e' => RExpr.natCase e' e₀ e₁)
  | .lam _ => none
  | .app e₁ e₂ =>
    if isValB e₁ then
      if isValB e₂ then
        match e₁ with
        | .lam body => some (subst0 e₂ body)
        | _ => none
      else
        (stepFn e₂).map (RExpr.app e₁)
    else
      (stepFn e₁).map (fun e₁' => RExpr.app e₁' e₂)
  | .pair e₁ e₂ =>
    if isValB e₁ then
      if isValB e₂ then
        none
      else
        (stepFn e₂).map (RExpr.pair e₁)
    else
      (stepFn e₁).map (fun e₁' => RExpr.pair e₁' e₂)
  | .fst e =>
    if isValB e then
      match e with
      | .pair v₁ _ => some v₁
      | _ => none
    else
      (stepFn e).map RExpr.fst
  | .snd e =>
    if isValB e then
      match e with
      | .pair _ v₂ => some v₂
      | _ => none
    else
      (stepFn e).map RExpr.snd
  | .inl e =>
    if isValB e then none else (stepFn e).map RExpr.inl
  | .inr e =>
    if isValB e then none else (stepFn e).map RExpr.inr
  | .caseSum e e₁ e₂ =>
    if isValB e then
      match e with
      | .inl v => some (subst0 v e₁)
      | .inr v => some (subst0 v e₂)
      | _ => none
    else
      (stepFn e).map (fun e' => RExpr.caseSum e' e₁ e₂)
  | .fold e =>
    if isValB e then none else (stepFn e).map RExpr.fold
  | .unfold e =>
    if isValB e then
      match e with
      | .fold v => some v
      | _ => none
    else
      (stepFn e).map RExpr.unfold

/-- Soundness of `stepFn`: whenever `stepFn e = some e'`, `RStep e e'` holds. -/
theorem rstep_of_stepFn : ∀ {e e' : RExpr}, stepFn e = some e' → RStep e e'
  | .var _, _, h => by cases h
  | .natLit _, _, h => by cases h
  | .binop op e₁ e₂, e', h => by
    simp only [stepFn] at h
    split at h
    · rename_i hv₁
      have hval₁ : IsVal e₁ := (isValB_eq_true_iff e₁).mp hv₁
      split at h
      · cases e₁ with
        | natLit m =>
          cases e₂ with
          | natLit n =>
            cases h
            exact .binopBeta op m n
          | _ => cases h
        | _ => cases h
      · cases hs : stepFn e₂ with
        | none => rw [hs] at h; cases h
        | some e₂' =>
          rw [hs] at h; cases h
          exact .binopR hval₁ (rstep_of_stepFn hs)
    · cases hs : stepFn e₁ with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .binopL (rstep_of_stepFn hs)
  | .natCase e e₀ e₁, e', h => by
    simp only [stepFn] at h
    split at h
    · cases e with
      | natLit n =>
        cases n with
        | zero => cases h; exact .natCaseZero e₀ e₁
        | succ m => cases h; exact .natCaseSucc m e₀ e₁
      | _ => cases h
    · cases hs : stepFn e with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .natCaseS (rstep_of_stepFn hs)
  | .lam _, _, h => by cases h
  | .app e₁ e₂, e', h => by
    simp only [stepFn] at h
    split at h
    · rename_i hv₁
      have hval₁ : IsVal e₁ := (isValB_eq_true_iff e₁).mp hv₁
      split at h
      · rename_i hv₂
        have hval₂ : IsVal e₂ := (isValB_eq_true_iff e₂).mp hv₂
        cases e₁ with
        | lam body => cases h; exact .appBeta hval₂
        | _ => cases h
      · cases hs : stepFn e₂ with
        | none => rw [hs] at h; cases h
        | some e₂' =>
          rw [hs] at h; cases h
          exact .appR hval₁ (rstep_of_stepFn hs)
    · cases hs : stepFn e₁ with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .appL (rstep_of_stepFn hs)
  | .pair e₁ e₂, e', h => by
    simp only [stepFn] at h
    split at h
    · rename_i hv₁
      have hval₁ : IsVal e₁ := (isValB_eq_true_iff e₁).mp hv₁
      split at h
      · cases h
      · cases hs : stepFn e₂ with
        | none => rw [hs] at h; cases h
        | some e₂' =>
          rw [hs] at h; cases h
          exact .pairR hval₁ (rstep_of_stepFn hs)
    · cases hs : stepFn e₁ with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .pairL (rstep_of_stepFn hs)
  | .fst e, e', h => by
    simp only [stepFn] at h
    split at h
    · rename_i hv
      have hval : IsVal e := (isValB_eq_true_iff e).mp hv
      cases e with
      | pair v₁ v₂ =>
        cases h
        cases hval with
        | pair hv₁ hv₂ => exact .fstBeta hv₁ hv₂
      | _ => cases h
    · cases hs : stepFn e with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .fstS (rstep_of_stepFn hs)
  | .snd e, e', h => by
    simp only [stepFn] at h
    split at h
    · rename_i hv
      have hval : IsVal e := (isValB_eq_true_iff e).mp hv
      cases e with
      | pair v₁ v₂ =>
        cases h
        cases hval with
        | pair hv₁ hv₂ => exact .sndBeta hv₁ hv₂
      | _ => cases h
    · cases hs : stepFn e with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .sndS (rstep_of_stepFn hs)
  | .inl e, e', h => by
    simp only [stepFn] at h
    split at h
    · cases h
    · cases hs : stepFn e with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .inlS (rstep_of_stepFn hs)
  | .inr e, e', h => by
    simp only [stepFn] at h
    split at h
    · cases h
    · cases hs : stepFn e with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .inrS (rstep_of_stepFn hs)
  | .caseSum e e₁ e₂, e', h => by
    simp only [stepFn] at h
    split at h
    · rename_i hv
      have hval : IsVal e := (isValB_eq_true_iff e).mp hv
      cases e with
      | inl v =>
        cases h
        cases hval with | inl hv' => exact .caseSumInl hv'
      | inr v =>
        cases h
        cases hval with | inr hv' => exact .caseSumInr hv'
      | _ => cases h
    · cases hs : stepFn e with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .caseSumS (rstep_of_stepFn hs)
  | .fold e, e', h => by
    simp only [stepFn] at h
    split at h
    · cases h
    · cases hs : stepFn e with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .foldS (rstep_of_stepFn hs)
  | .unfold e, e', h => by
    simp only [stepFn] at h
    split at h
    · rename_i hv
      have hval : IsVal e := (isValB_eq_true_iff e).mp hv
      cases e with
      | fold v =>
        cases h
        cases hval with | fold hv' => exact .unfoldBeta hv'
      | _ => cases h
    · cases hs : stepFn e with
      | none => rw [hs] at h; cases h
      | some e₁' =>
        rw [hs] at h; cases h
        exact .unfoldS (rstep_of_stepFn hs)

/-- Helper: a stepping expression has `isValB e = false`. -/
theorem isValB_eq_false_of_rstep {e e' : RExpr} (h : RStep e e') : isValB e = false := by
  cases hb : isValB e with
  | false => rfl
  | true => exact False.elim (isVal_irreducible ((isValB_eq_true_iff e).mp hb) e' h)

/-- Completeness of `stepFn`: every small step `RStep e e'` is computed by `stepFn e = some e'`. -/
theorem stepFn_of_rstep {e e' : RExpr} (h : RStep e e') : stepFn e = some e' := by
  induction h with
  | binopL hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | binopR hv₁ hs ih =>
    simp only [stepFn, (isValB_eq_true_iff _).mpr hv₁, isValB_eq_false_of_rstep hs, ih]; rfl
  | binopBeta op m n => rfl
  | natCaseS hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | natCaseZero e₀ e₁ => rfl
  | natCaseSucc n e₀ e₁ => rfl
  | appL hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | appR hv₁ hs ih =>
    simp only [stepFn, (isValB_eq_true_iff _).mpr hv₁, isValB_eq_false_of_rstep hs, ih]; rfl
  | appBeta hv₂ =>
    simp only [stepFn, isValB, (isValB_eq_true_iff _).mpr hv₂]; rfl
  | pairL hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | pairR hv₁ hs ih =>
    simp only [stepFn, (isValB_eq_true_iff _).mpr hv₁, isValB_eq_false_of_rstep hs, ih]; rfl
  | fstS hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | fstBeta hv₁ hv₂ =>
    simp only [stepFn, isValB, (isValB_eq_true_iff _).mpr hv₁, (isValB_eq_true_iff _).mpr hv₂]; rfl
  | sndS hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | sndBeta hv₁ hv₂ =>
    simp only [stepFn, isValB, (isValB_eq_true_iff _).mpr hv₁, (isValB_eq_true_iff _).mpr hv₂]; rfl
  | inlS hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | inrS hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | caseSumS hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | caseSumInl hv =>
    simp only [stepFn, isValB, (isValB_eq_true_iff _).mpr hv]; rfl
  | caseSumInr hv =>
    simp only [stepFn, isValB, (isValB_eq_true_iff _).mpr hv]; rfl
  | foldS hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | unfoldS hs ih =>
    simp only [stepFn, isValB_eq_false_of_rstep hs, ih]; rfl
  | unfoldBeta hv =>
    simp only [stepFn, isValB, (isValB_eq_true_iff _).mpr hv]; rfl

/-- Exact equivalence between the relational semantics `RStep` and the executable stepper `stepFn`. -/
theorem rstep_iff_stepFn (e e' : RExpr) : RStep e e' ↔ stepFn e = some e' :=
  ⟨stepFn_of_rstep, rstep_of_stepFn⟩

/-- Small-step CBV reduction is deterministic. -/
theorem rstep_det {e e₁ e₂ : RExpr} (h₁ : RStep e e₁) (h₂ : RStep e e₂) : e₁ = e₂ := by
  have hs₁ := stepFn_of_rstep h₁
  have hs₂ := stepFn_of_rstep h₂
  rw [hs₁] at hs₂
  exact Option.some.inj hs₂

/-- An expression is irreducible iff `stepFn e = none`. -/
theorem irreducible_iff_stepFn_none (e : RExpr) : Irreducible e ↔ stepFn e = none := by
  constructor
  · intro hirr
    cases h : stepFn e with
    | none => rfl
    | some e' => exact False.elim (hirr e' (rstep_of_stepFn h))
  · intro hnone e' hstep
    rw [stepFn_of_rstep hstep] at hnone
    cases hnone

/-- Decidability of `Irreducible` via `stepFn`. -/
instance instDecidableIrreducible (e : RExpr) : Decidable (Irreducible e) :=
  decidable_of_iff (stepFn e = none) (irreducible_iff_stepFn_none e).symm

/-- An expression is stuck if it is neither a value nor able to take a reduction step. -/
def IsStuck (e : RExpr) : Prop :=
  ¬ IsVal e ∧ Irreducible e

/-- Boolean test for stuck expressions. -/
def isStuckB (e : RExpr) : Bool :=
  !isValB e && (stepFn e).isNone

/-- `isStuckB` is sound and complete for `IsStuck`. -/
theorem isStuckB_eq_true_iff (e : RExpr) : isStuckB e = true ↔ IsStuck e := by
  unfold isStuckB IsStuck
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    irreducible_iff_stepFn_none]
  constructor
  · intro ⟨h₁, h₂⟩
    exact ⟨fun hv => (by rw [(isValB_eq_true_iff e).mpr hv] at h₁; cases h₁), h₂⟩
  · intro ⟨h₁, h₂⟩
    refine ⟨?_, h₂⟩
    cases hb : isValB e with
    | false => rfl
    | true => exact False.elim (h₁ ((isValB_eq_true_iff e).mp hb))

/-- Exact step-counted multi-step reduction `e ↦^k e'`. -/
inductive RStepN : Nat → RExpr → RExpr → Prop where
  -- Zero reduction steps.
  | refl (e : RExpr) : RStepN 0 e e
  -- One step followed by `k` further steps.
  | step {k : Nat} {e₁ e₂ e₃ : RExpr} : RStep e₁ e₂ → RStepN k e₂ e₃ → RStepN (k + 1) e₁ e₃

/-- Transitivity of step-counted multi-step reduction. -/
theorem rstepN_trans {j k : Nat} {e₁ e₂ e₃ : RExpr}
    (h₁ : RStepN j e₁ e₂) (h₂ : RStepN k e₂ e₃) : RStepN (j + k) e₁ e₃ := by
  induction h₁ with
  | refl _ =>
    simpa [Nat.zero_add] using h₂
  | step hs _ ih =>
    simpa [Nat.succ_add] using RStepN.step hs (ih h₂)

/-- Multi-step reduction is deterministic at any fixed step count `k`. -/
theorem rstepN_det {k : Nat} {e e₁ e₂ : RExpr}
    (h₁ : RStepN k e e₁) (h₂ : RStepN k e e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | refl _ =>
    cases h₂
    rfl
  | step hs₁ _ ih =>
    cases h₂ with
    | step hs₂ hr₂ =>
      cases rstep_det hs₁ hs₂
      exact ih hr₂

/-- A value can only multi-step in `0` steps, and only to itself. -/
theorem rstepN_val_inv {k : Nat} {v e' : RExpr} (hv : IsVal v) (h : RStepN k v e') :
    k = 0 ∧ e' = v := by
  cases h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step hs _ => exact False.elim (isVal_irreducible hv _ hs)

/-- Executable exact-count stepper returning `some e'` iff `RStepN k e e'`. -/
def stepExact : Nat → RExpr → Option RExpr
  | 0, e => some e
  | k + 1, e => (stepFn e).bind (stepExact k)

/-- `stepExact k e = some e'` holds iff `RStepN k e e'`. -/
theorem stepExact_some_iff_rstepN : ∀ (k : Nat) (e e' : RExpr),
    stepExact k e = some e' ↔ RStepN k e e'
  | 0, e, e' => by
    simp only [stepExact, Option.some.injEq]
    exact ⟨fun h => h ▸ RStepN.refl e, fun h => by cases h; rfl⟩
  | k + 1, e, e' => by
    simp only [stepExact]
    constructor
    · intro h
      cases hs : stepFn e with
      | none => rw [hs] at h; cases h
      | some mid =>
        rw [hs] at h
        exact RStepN.step (rstep_of_stepFn hs) ((stepExact_some_iff_rstepN k mid e').mp h)
    · intro h
      cases h with
      | step hs hr =>
        rw [stepFn_of_rstep hs]
        exact (stepExact_some_iff_rstepN k _ e').mpr hr

/-- Fuel-bounded executable evaluator that stops early as soon as `stepFn` returns `none`. -/
def stepN : Nat → RExpr → RExpr
  | 0, e => e
  | fuel + 1, e =>
    match stepFn e with
    | none => e
    | some e' => stepN fuel e'

/-- Every result of `stepN fuel e` is reachable in some `k ≤ fuel` exact steps. -/
theorem stepN_reaches : ∀ (fuel : Nat) (e : RExpr),
    ∃ k ≤ fuel, RStepN k e (stepN fuel e)
  | 0, e => ⟨0, Nat.le_refl 0, RStepN.refl e⟩
  | fuel + 1, e => by
    simp only [stepN]
    cases hs : stepFn e with
    | none => exact ⟨0, Nat.zero_le _, RStepN.refl e⟩
    | some mid =>
      rcases stepN_reaches fuel mid with ⟨k, hk, hrun⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, RStepN.step (rstep_of_stepFn hs) hrun⟩

/-- If `stepN fuel e` produces a value `v`, then `e` evaluates to `v` in at most `fuel` steps. -/
theorem rstepN_of_stepN_val {fuel : Nat} {e v : RExpr}
    (heq : stepN fuel e = v) (hv : isValB v = true) :
    ∃ k ≤ fuel, RStepN k e v ∧ IsVal v := by
  rcases stepN_reaches fuel e with ⟨k, hk, hrun⟩
  rw [heq] at hrun
  exact ⟨k, hk, hrun, (isValB_eq_true_iff v).mp hv⟩

/-- Operational type safety (progress for all reachable states): an expression `e` is safe iff
no finite reduction sequence ever reaches a stuck state. -/
def Safe (e : RExpr) : Prop :=
  ∀ k e', RStepN k e e' → IsVal e' ∨ ∃ e'', RStep e' e''

/-- Safety is equivalent to never reaching a stuck expression. -/
theorem safe_iff_no_stuck (e : RExpr) : Safe e ↔ ∀ k e', RStepN k e e' → ¬ IsStuck e' := by
  constructor
  · intro hsafe k e' hrun ⟨hnv, hirr⟩
    rcases hsafe k e' hrun with hv | ⟨e'', hstep⟩
    · exact hnv hv
    · exact hirr e'' hstep
  · intro hns k e' hrun
    by_cases hv : IsVal e'
    · exact Or.inl hv
    · cases hs : stepFn e' with
      | some e'' => exact Or.inr ⟨e'', rstep_of_stepFn hs⟩
      | none =>
        exact False.elim (hns k e' hrun ⟨hv, (irreducible_iff_stepFn_none e').mpr hs⟩)

/-! ## Section 5: Syntactic Typing with Iso-Recursive Types -/

/-- Typing context mapping de Bruijn variable indices to types via list indexing. -/
abbrev TyCtx := List RTy

/-- Syntactic Curry-style typing judgment `Γ ⊢ e : τ` for the CBV iso-recursive calculus.
The `tFold` and `tUnfold` rules permit arbitrary recursive types `μX. τ` without any
positivity restriction on `X` in `τ`. -/
inductive HasType : TyCtx → RExpr → RTy → Prop where
  -- Variable lookup `Γ[i]? = some τ`.
  | tVar {Γ : TyCtx} {i : Nat} {τ : RTy} : Γ[i]? = some τ → HasType Γ (.var i) τ
  -- Natural-number literals have type `nat`.
  | tNatLit (Γ : TyCtx) (n : Nat) : HasType Γ (.natLit n) .nat
  -- Binary arithmetic on `nat`.
  | tBinop {Γ : TyCtx} {op : NatOp} {e₁ e₂ : RExpr} :
      HasType Γ e₁ .nat → HasType Γ e₂ .nat → HasType Γ (.binop op e₁ e₂) .nat
  -- Natural-number case analysis binding the predecessor of type `nat` in the nonzero branch.
  | tNatCase {Γ : TyCtx} {e e₀ e₁ : RExpr} {τ : RTy} :
      HasType Γ e .nat → HasType Γ e₀ τ → HasType (.nat :: Γ) e₁ τ →
      HasType Γ (.natCase e e₀ e₁) τ
  -- Function abstraction.
  | tLam {Γ : TyCtx} {body : RExpr} {τ₁ τ₂ : RTy} :
      HasType (τ₁ :: Γ) body τ₂ → HasType Γ (.lam body) (.arr τ₁ τ₂)
  -- Function application.
  | tApp {Γ : TyCtx} {e₁ e₂ : RExpr} {τ₁ τ₂ : RTy} :
      HasType Γ e₁ (.arr τ₁ τ₂) → HasType Γ e₂ τ₁ → HasType Γ (.app e₁ e₂) τ₂
  -- Pair introduction.
  | tPair {Γ : TyCtx} {e₁ e₂ : RExpr} {τ₁ τ₂ : RTy} :
      HasType Γ e₁ τ₁ → HasType Γ e₂ τ₂ → HasType Γ (.pair e₁ e₂) (.prod τ₁ τ₂)
  -- First projection.
  | tFst {Γ : TyCtx} {e : RExpr} {τ₁ τ₂ : RTy} :
      HasType Γ e (.prod τ₁ τ₂) → HasType Γ (.fst e) τ₁
  -- Second projection.
  | tSnd {Γ : TyCtx} {e : RExpr} {τ₁ τ₂ : RTy} :
      HasType Γ e (.prod τ₁ τ₂) → HasType Γ (.snd e) τ₂
  -- Left sum injection.
  | tInl {Γ : TyCtx} {e : RExpr} {τ₁ τ₂ : RTy} :
      HasType Γ e τ₁ → HasType Γ (.inl e) (.sum τ₁ τ₂)
  -- Right sum injection.
  | tInr {Γ : TyCtx} {e : RExpr} {τ₁ τ₂ : RTy} :
      HasType Γ e τ₂ → HasType Γ (.inr e) (.sum τ₁ τ₂)
  -- Sum case elimination.
  | tCaseSum {Γ : TyCtx} {e e₁ e₂ : RExpr} {τ₁ τ₂ τ : RTy} :
      HasType Γ e (.sum τ₁ τ₂) → HasType (τ₁ :: Γ) e₁ τ → HasType (τ₂ :: Γ) e₂ τ →
      HasType Γ (.caseSum e e₁ e₂) τ
  -- Iso-recursive introduction `fold : τ[X := μX. τ] → μX. τ`.
  | tFold {Γ : TyCtx} {e : RExpr} {τ : RTy} :
      HasType Γ e (tySubst0 (.mu τ) τ) → HasType Γ (.fold e) (.mu τ)
  -- Iso-recursive elimination `unfold : μX. τ → τ[X := μX. τ]`.
  | tUnfold {Γ : TyCtx} {e : RExpr} {τ : RTy} :
      HasType Γ e (.mu τ) → HasType Γ (.unfold e) (tySubst0 (.mu τ) τ)

end PNP.AM01RecursiveTypesSyntaxCore
