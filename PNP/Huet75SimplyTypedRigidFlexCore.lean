/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union

/-!
# Simply-Typed Lambda-Calculus in Eta-Long Beta-Normal Form (Huet 1975 Core)

This module formalizes the syntax, hereditary substitution, and rigid/flexible head structure for
Gérard P. Huet, *"A unification algorithm for typed λ-calculus"*, *Theoretical Computer Science*
**1**(1):27–57 (June 1975), `doi:10.1016/0304-3975(75)90011-0`.

## Mathematical Architecture

1. **Simple Types (`STy B`):** Base types `b : B` and function arrows `α → β`, with unique
   decomposition into argument types `argTys`, return base type `retBase`, type size `tySize`,
   type order `order`, and context-arrow constructors `pushArgs` / `ctxArr`.
2. **Canonical `η`-Long `β`-Normal Forms (`Head`, `Term`, `Spine`):** Intrinsically typed
   lambda-terms where arrow-typed terms are forced to be abstractions (`Term.lam`) and base-typed
   terms are forced to be fully applied atomic heads (`Term.app h sp`). Heads partition cleanly
   into **rigid heads** (signature constants `Head.const` and bound variables `Head.bvar`) and
   **flexible heads** (typed existential/unification meta-variables `Head.mvar`).
3. **Hereditary `β`-Normalization (`hApp`, `appTerm`, `substAt`):** Defined by pure structural
   recursion on types (`STy B`) and terms/spines, guaranteeing kernel reduction without needing
   external normalization axioms. We establish renaming commutation, weakening cancellation,
   `η`-expansion identities (`appTerm_etaHead`, `etaBuild_appTerm_rename`), bound-variable
   substitution commutation (`substAt_appTerm`, `substAt_comm`), and meta-variable substitution
   composition (`applySubst_id`, `applySubst_comp`, `applySubst_mvarCtxTerm`).
4. **Disagreement Systems and Huet's Flex–Flex Trivial Solvability Lemma:** Every finite system of
   purely flexible–flexible equations is unconditionally unifiable, proved both via ground
   constant functions `λx₁…xₙ. c_b` (`flexFlex_unifiable_const`, given base constants) and via a
   fresh base meta-variable `λx₁…xₙ. H_b` (`flexFlex_unifiable_unconditional`, requiring no
   signature constants at all).

## Prior Art and Scope

* **Prior art:** Huet (1973, undecidability of third-order unification), Huet (1975, TCS,
  `doi:10.1016/0304-3975(75)90011-0`), Snyder & Gallier (1989, higher-order unification
  transformations), Miller (1991, higher-order patterns), Dowek (2001, *Higher-Order Unification
  and Matching*), Watkins–Cervesato–Pfenning–Walker (2003, hereditary substitution), and prior
  mechanizations including Vukmirović–Blanchette–Heule (Isabelle/HOL) and the Coq Library of
  Undecidability Proofs (Spies–Forster).
* **Scope:** This module develops the simply-typed `η`-long `β`-normal calculus, hereditary
  substitution laws, and flexible–flexible solvability. Pre-unification search (`SIMPL`/`MATCH`)
  and soundness/completeness/sharpness theorems are formalized in companion modules.
-/

namespace PNP.Huet75SimplyTypedRigidFlexCore

/-! ## Section 1: Simple Types -/

/-- Simple types generated from a collection `B` of base types via function arrows. -/
inductive STy (B : Type) : Type where
  -- An atomic base type `b : B`.
  | base (b : B) : STy B
  -- A function type `dom → cod`.
  | arr (dom cod : STy B) : STy B
  deriving DecidableEq, Repr

namespace STy

variable {B : Type}

/-- The return (target) base type at the right end of an arrow chain. -/
def retBase : STy B → B
  | .base b => b
  | .arr _ cod => retBase cod

/-- The list of argument types of a simple type, from outermost to innermost. -/
def argTys : STy B → List (STy B)
  | .base _ => []
  | .arr dom cod => dom :: argTys cod

/-- Reconstruct a simple type from its argument list and return base type. -/
def mkArr : List (STy B) → B → STy B
  | [], b => .base b
  | α :: args, b => .arr α (mkArr args b)

/-- Every simple type equals `mkArr` applied to its `argTys` and `retBase`. -/
theorem mkArr_argTys_retBase (τ : STy B) : mkArr (argTys τ) (retBase τ) = τ := by
  induction τ with
  | base b => rfl
  | arr α β _ ih => exact congrArg (STy.arr α) ih

/-- Structural size of a simple type, strictly decreasing on both `dom` and `cod`. -/
def tySize : STy B → Nat
  | .base _ => 1
  | .arr α β => tySize α + tySize β + 1

/-- Every simple type has strictly positive `tySize`. -/
theorem tySize_pos (τ : STy B) : 0 < tySize τ := by
  cases τ <;> simp [tySize]

/-- The domain of an arrow type has strictly smaller `tySize`. -/
theorem tySize_dom_lt (α β : STy B) : tySize α < tySize (.arr α β) := by
  have h := tySize_pos β
  simp [tySize]
  omega

/-- The codomain of an arrow type has strictly smaller `tySize`. -/
theorem tySize_cod_lt (α β : STy B) : tySize β < tySize (.arr α β) := by
  have h := tySize_pos α
  simp [tySize]
  omega

/-- Order of a simple type (`base` has order `1`; `α → β` has order `max (order α + 1) (order β)`). -/
def order : STy B → Nat
  | .base _ => 1
  | .arr α β => max (order α + 1) (order β)

/-- Push the argument types of `σ` onto a bound-variable context `Γ` (innermost argument at head). -/
def pushArgs : STy B → List (STy B) → List (STy B)
  | .base _, Γ => Γ
  | .arr α β, Γ => pushArgs β (α :: Γ)

/-- Prefix every type in a de Bruijn context `Γ` (outermost first) as an arrow onto `τ`. -/
def ctxArr : List (STy B) → STy B → STy B
  | [], τ => τ
  | α :: Γ, τ => ctxArr Γ (.arr α τ)

/-- `retBase` of `ctxArr Γ τ` equals `retBase τ`. -/
theorem retBase_ctxArr (Γ : List (STy B)) (τ : STy B) :
    retBase (ctxArr Γ τ) = retBase τ := by
  induction Γ generalizing τ with
  | nil => rfl
  | cons α Γ ih => exact ih (.arr α τ)

/-- Number of arguments (arity) of a simple type. -/
def arity : STy B → Nat
  | .base _ => 0
  | .arr _ β => arity β + 1

end STy

/-! ## Section 2: Meta-Variables, Bound Variables, Renamings, and Context Insertions -/

/-- A typed existential (unification) meta-variable carrying its numeric identifier and simple type. -/
structure MVar (B : Type) : Type where
  -- Unique numeric identifier of the meta-variable.
  id : Nat
  -- Simple type of the meta-variable.
  ty : STy B
  deriving DecidableEq, Repr

/-- Intrinsically typed de Bruijn index into a bound-variable context `Γ`. -/
inductive BVar {B : Type} : List (STy B) → STy B → Type where
  -- Index `0`, referring to the head of the context.
  | here {Γ : List (STy B)} {τ : STy B} : BVar (τ :: Γ) τ
  -- Index `n + 1`, referring to a variable deeper in the context.
  | there {Γ : List (STy B)} {α τ : STy B} (v : BVar Γ τ) : BVar (α :: Γ) τ
  deriving Repr

namespace BVar

variable {B : Type}

/-- Underlying natural-number de Bruijn index of a bound variable. -/
def toNat : {Γ : List (STy B)} → {τ : STy B} → BVar Γ τ → Nat
  | _, _, .here => 0
  | _, _, .there v => v.toNat + 1

/-- Decidable equality for `BVar Γ τ` at a fixed type `τ`. -/
def decEq : {Γ : List (STy B)} → {τ : STy B} → (v₁ v₂ : BVar Γ τ) → Decidable (v₁ = v₂)
  | _, _, .here, .here => isTrue rfl
  | _, _, .here, .there _ => isFalse (fun h => by cases h)
  | _, _, .there _, .here => isFalse (fun h => by cases h)
  | _, _, .there v₁, .there v₂ =>
      match decEq v₁ v₂ with
      | isTrue h => isTrue (congrArg BVar.there h)
      | isFalse h => isFalse (fun h' => by cases h'; exact h rfl)

instance {Γ : List (STy B)} {τ : STy B} : DecidableEq (BVar Γ τ) := decEq

/-- Two bound variables in the same context with equal de Bruijn indices have equal types and values. -/
theorem eq_sigma_of_toNat_eq : {Γ : List (STy B)} → {τ₁ τ₂ : STy B} →
    (v₁ : BVar Γ τ₁) → (v₂ : BVar Γ τ₂) → v₁.toNat = v₂.toNat →
    (⟨τ₁, v₁⟩ : Sigma (BVar Γ)) = ⟨τ₂, v₂⟩
  | _, _, _, .here, .here, _ => rfl
  | _, _, _, .here, .there _, h => by simp [toNat] at h
  | _, _, _, .there _, .here, h => by simp [toNat] at h
  | _, _, _, .there v₁, .there v₂, h => by
      have h' : v₁.toNat = v₂.toNat := by simp [toNat] at h; exact h
      have ih := eq_sigma_of_toNat_eq v₁ v₂ h'
      cases ih
      rfl

/-- List all typed bound variables `(τ, v)` present in context `Γ`. -/
def allVars : (Γ : List (STy B)) → List (Sigma (BVar Γ))
  | [] => []
  | τ :: Γ => ⟨τ, .here⟩ :: (allVars Γ).map (fun ⟨σ, v⟩ => ⟨σ, .there v⟩)

/-- Every typed bound variable `v : BVar Γ τ` appears in `allVars Γ`. -/
theorem mem_allVars : {Γ : List (STy B)} → {τ : STy B} →
    (v : BVar Γ τ) → (⟨τ, v⟩ : Sigma (BVar Γ)) ∈ allVars Γ
  | _ :: _, _, .here => List.Mem.head _
  | _ :: _, _, .there v => List.Mem.tail _ (List.mem_map.mpr ⟨⟨_, v⟩, mem_allVars v, rfl⟩)

end BVar

/-- A type-preserving bound-variable renaming from context `Γ` to context `Δ`. -/
abbrev Ren {B : Type} (Γ Δ : List (STy B)) : Type :=
  ∀ {τ : STy B}, BVar Γ τ → BVar Δ τ

namespace Ren

variable {B : Type}

/-- The identity renaming on `Γ`. -/
def id {Γ : List (STy B)} : Ren Γ Γ := fun v => v

/-- Weakening renaming shifting every variable in `Γ` by one binder `α`. -/
def shift {Γ : List (STy B)} {α : STy B} : Ren Γ (α :: Γ) := fun v => .there v

/-- Composition of renamings (`comp ρ₂ ρ₁` applies `ρ₁` then `ρ₂`). -/
def comp {Γ Δ Ξ : List (STy B)} (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) : Ren Γ Ξ :=
  fun v => ρ₂ (ρ₁ v)

/-- Lift a renaming `ρ : Ren Γ Δ` under a single `λ`-binder of type `α`. -/
def lift {Γ Δ : List (STy B)} {α : STy B} (ρ : Ren Γ Δ) : Ren (α :: Γ) (α :: Δ)
  | _, .here => .here
  | _, .there v => .there (ρ v)

/-- The unique renaming from the empty context `[]` into any context `Γ`. -/
def empty {Γ : List (STy B)} : Ren [] Γ := fun v => nomatch v

/-- Replace index `0` with a target variable `w : BVar Γ α` and shift remaining variables down. -/
def replaceTop {Γ : List (STy B)} {α : STy B} (w : BVar Γ α) : Ren (α :: Γ) Γ
  | _, .here => w
  | _, .there v => v

/-- Lifting the identity renaming yields the identity renaming pointwise. -/
theorem lift_id {Γ : List (STy B)} {α τ : STy B} (v : BVar (α :: Γ) τ) :
    lift (α := α) (id (Γ := Γ)) v = v := by
  cases v <;> rfl

/-- Lifting distributes over renaming composition pointwise. -/
theorem lift_comp {Γ Δ Ξ : List (STy B)} {α τ : STy B}
    (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) (v : BVar (α :: Γ) τ) :
    lift (α := α) (comp ρ₂ ρ₁) v = comp (lift ρ₂) (lift ρ₁) v := by
  cases v <;> rfl

/-- Composing `replaceTop (ρ .here)` after `lift (comp ρ shift)` recovers `ρ` pointwise. -/
theorem replaceTop_lift_comp_shift {Γ Δ : List (STy B)} {α τ : STy B}
    (ρ : Ren (α :: Γ) Δ) (v : BVar (α :: Γ) τ) :
    replaceTop (ρ .here) (lift (comp ρ shift) v) = ρ v := by
  cases v <;> rfl

end Ren

/-- Proof-relevant witness that context `Δ` is obtained by inserting type `α` into `Γ`. -/
inductive Insert {B : Type} (α : STy B) : List (STy B) → List (STy B) → Type where
  -- Insertion at the head of `Γ`.
  | here {Γ : List (STy B)} : Insert α Γ (α :: Γ)
  -- Insertion below a shared head binder `β`.
  | there {Γ Δ : List (STy B)} {β : STy B} (ins : Insert α Γ Δ) :
      Insert α (β :: Γ) (β :: Δ)

/-- Discriminated outcome of testing a variable in `Δ` against an inserted slot `α`. -/
inductive InsertCase {B : Type} (α : STy B) (Γ : List (STy B)) : STy B → Type where
  -- The variable hits the inserted slot of type `α`.
  | same : InsertCase α Γ α
  -- The variable lies elsewhere and projects cleanly to a variable in `Γ`.
  | other {τ : STy B} (v : BVar Γ τ) : InsertCase α Γ τ

namespace Insert

variable {B : Type}

/-- The bound variable pointing to the inserted slot in `Δ`. -/
def var {α : STy B} : {Γ Δ : List (STy B)} → Insert α Γ Δ → BVar Δ α
  | _, _, .here => .here
  | _, _, .there ins => .there ins.var

/-- The weakening renaming skipping the inserted slot. -/
def weaken {α : STy B} : {Γ Δ : List (STy B)} → Insert α Γ Δ → Ren Γ Δ
  | _, _, .here, _, v => .there v
  | _, _, .there _, _, .here => .here
  | _, _, .there ins, _, .there v => .there (ins.weaken v)

/-- Split any variable `v : BVar Δ τ` into either `.same` (the inserted slot) or `.other u`. -/
def split {α : STy B} : {Γ Δ : List (STy B)} →
    Insert α Γ Δ → {τ : STy B} → BVar Δ τ → InsertCase α Γ τ
  | _, _, .here, _, .here => .same
  | _, _, .here, _, .there v => .other v
  | _, _, .there _, _, .here => .other .here
  | _, _, .there ins, _, .there v =>
      match ins.split v with
      | .same => .same
      | .other u => .other (.there u)

/-- The renaming replacing the inserted slot by `w : BVar Γ α` and keeping all other variables. -/
def replace {α : STy B} {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) (w : BVar Γ α) : Ren Δ Γ :=
  fun v => match ins.split v with
    | .same => w
    | .other u => u

/-- Splitting `ins.var` always returns `.same`. -/
theorem split_var {α : STy B} : {Γ Δ : List (STy B)} → (ins : Insert α Γ Δ) →
    ins.split ins.var = .same
  | _, _, .here => rfl
  | _, _, .there ins => by simp [var, split, split_var ins]

/-- Splitting a weakened variable `ins.weaken v` always returns `.other v`. -/
theorem split_weaken {α : STy B} : {Γ Δ : List (STy B)} → (ins : Insert α Γ Δ) →
    {τ : STy B} → (v : BVar Γ τ) → ins.split (ins.weaken v) = .other v
  | _, _, .here, _, _ => rfl
  | _, _, .there _, _, .here => rfl
  | _, _, .there ins, _, .there v => by simp [weaken, split, split_weaken ins v]

/-- If `ins.split v = .same`, then `v` equals `ins.var`. -/
theorem eq_var_of_split_same {α : STy B} : {Γ Δ : List (STy B)} → (ins : Insert α Γ Δ) →
    (v : BVar Δ α) → ins.split v = .same → v = ins.var
  | _, _, .here, .here, _ => rfl
  | _, _, .here, .there _, h => by simp [split] at h
  | _, _, .there _, .here, h => by simp [split] at h
  | _, _, .there ins, .there v, h => by
      simp only [split] at h
      cases hs : ins.split v with
      | same => exact congrArg BVar.there (eq_var_of_split_same ins v hs)
      | other _ => simp [hs] at h

/-- If `ins.split v = .other u`, then `v` equals `ins.weaken u`. -/
theorem eq_weaken_of_split_other {α : STy B} : {Γ Δ : List (STy B)} → (ins : Insert α Γ Δ) →
    {τ : STy B} → (v : BVar Δ τ) → (u : BVar Γ τ) →
    ins.split v = .other u → v = ins.weaken u
  | _, _, .here, _, .here, _, h => by simp [split] at h
  | _, _, .here, _, .there _, _, h => by
      simp [split] at h
      subst h
      rfl
  | _, _, .there _, _, .here, _, h => by
      simp [split] at h
      subst h
      rfl
  | _, _, .there ins, _, .there v, u, h => by
      simp only [split] at h
      cases hs : ins.split v with
      | same => simp [hs] at h
      | other u' =>
          simp [hs] at h
          subst h
          exact congrArg BVar.there (eq_weaken_of_split_other ins v u' hs)

/-- Lifting `ins.replace w` equals `(Insert.there ins).replace (.there w)` pointwise. -/
theorem lift_replace {α β : STy B} {Γ Δ : List (STy B)} (ins : Insert α Γ Δ)
    (w : BVar Γ α) {τ : STy B} (v : BVar (β :: Δ) τ) :
    Ren.lift (α := β) (ins.replace w) v = (Insert.there (β := β) ins).replace (.there w) v := by
  cases v with
  | here => rfl
  | there v =>
      simp only [Ren.lift, replace, split]
      cases ins.split v <;> rfl

/-- `Insert.here.replace w` coincides with `Ren.replaceTop w` pointwise. -/
theorem here_replace_eq_replaceTop {α : STy B} {Γ : List (STy B)}
    (w : BVar Γ α) {τ : STy B} (v : BVar (α :: Γ) τ) :
    (Insert.here (α := α) (Γ := Γ)).replace w v = Ren.replaceTop w v := by
  cases v <;> rfl

end Insert

/-- Commuting diamond of two context insertions `α` and `β` into `Γ` yielding the same context `Ξ`. -/
inductive SwapIns {B : Type} (α β : STy B) :
    {Γ Δ Γ' Ξ : List (STy B)} →
    Insert α Γ Δ → Insert β Δ Ξ → Insert β Γ Γ' → Insert α Γ' Ξ → Type where
  -- `β` sits at the top of `Ξ` while `α` is inserted inside `Γ`.
  | topBeta {Γ Δ : List (STy B)} (ins₁ : Insert α Γ Δ) :
      SwapIns α β ins₁ .here .here (.there ins₁)
  -- `α` sits at the top of `Ξ` while `β` is inserted inside `Γ`.
  | topAlpha {Γ Γ' : List (STy B)} (ins₂' : Insert β Γ Γ') :
      SwapIns α β .here (.there ins₂') ins₂' .here
  -- Both insertions sit beneath a shared binder `γ`.
  | there {Γ Δ Γ' Ξ : List (STy B)} {γ : STy B}
      {ins₁ : Insert α Γ Δ} {ins₂ : Insert β Δ Ξ}
      {ins₂' : Insert β Γ Γ'} {ins₁' : Insert α Γ' Ξ}
      (sw : SwapIns α β ins₁ ins₂ ins₂' ins₁') :
      SwapIns α β (.there (β := γ) ins₁) (.there (β := γ) ins₂)
                  (.there (β := γ) ins₂') (.there (β := γ) ins₁')

/-- Three-way outcome of splitting a variable in `Ξ` against a `SwapIns α β` diamond. -/
inductive SwapCase {B : Type} (α β : STy B) (Γ : List (STy B)) : STy B → Type where
  -- The variable hits the `β` slot.
  | isBeta : SwapCase α β Γ β
  -- The variable hits the `α` slot.
  | isAlpha : SwapCase α β Γ α
  -- The variable hits neither slot and projects to `u : BVar Γ τ`.
  | isOther {τ : STy B} (u : BVar Γ τ) : SwapCase α β Γ τ

namespace SwapIns

variable {B : Type}

/-- Classify any variable `v : BVar Ξ τ` against a `SwapIns` diamond. -/
def classify {α β : STy B} : {Γ Δ Γ' Ξ : List (STy B)} →
    {ins₁ : Insert α Γ Δ} → {ins₂ : Insert β Δ Ξ} →
    {ins₂' : Insert β Γ Γ'} → {ins₁' : Insert α Γ' Ξ} →
    SwapIns α β ins₁ ins₂ ins₂' ins₁' → {τ : STy B} → BVar Ξ τ → SwapCase α β Γ τ
  | _, _, _, _, _, _, _, _, .topBeta _, _, .here => .isBeta
  | _, _, _, _, _, _, _, _, .topBeta ins₁, _, .there v =>
      match ins₁.split v with
      | .same => .isAlpha
      | .other u => .isOther u
  | _, _, _, _, _, _, _, _, .topAlpha _, _, .here => .isAlpha
  | _, _, _, _, _, _, _, _, .topAlpha ins₂', _, .there v =>
      match ins₂'.split v with
      | .same => .isBeta
      | .other u => .isOther u
  | _, _, _, _, _, _, _, _, .there _, _, .here => .isOther .here
  | _, _, _, _, _, _, _, _, .there sw, _, .there v =>
      match sw.classify v with
      | .isBeta => .isBeta
      | .isAlpha => .isAlpha
      | .isOther u => .isOther (.there u)

/-- Simultaneous characterization of `ins₂.split v` and `ins₁'.split v` in terms of `sw.classify v`. -/
theorem split_eq {α β : STy B} : {Γ Δ Γ' Ξ : List (STy B)} →
    {ins₁ : Insert α Γ Δ} → {ins₂ : Insert β Δ Ξ} →
    {ins₂' : Insert β Γ Γ'} → {ins₁' : Insert α Γ' Ξ} →
    (sw : SwapIns α β ins₁ ins₂ ins₂' ins₁') → {τ : STy B} → (v : BVar Ξ τ) →
    (ins₂.split v =
      match sw.classify v with
      | .isBeta => .same
      | .isAlpha => .other ins₁.var
      | .isOther u => .other (ins₁.weaken u)) ∧
    (ins₁'.split v =
      match sw.classify v with
      | .isBeta => .other ins₂'.var
      | .isAlpha => .same
      | .isOther u => .other (ins₂'.weaken u))
  | _, _, _, _, _, _, _, _, .topBeta _, _, .here => ⟨rfl, rfl⟩
  | _, _, _, _, ins₁, _, _, _, .topBeta _, _, .there v => by
      simp only [classify, Insert.split]
      cases h : ins₁.split v with
      | same =>
          exact ⟨congrArg InsertCase.other (Insert.eq_var_of_split_same ins₁ v h), rfl⟩
      | other u =>
          exact ⟨congrArg InsertCase.other (Insert.eq_weaken_of_split_other ins₁ v u h), rfl⟩
  | _, _, _, _, _, _, _, _, .topAlpha _, _, .here => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, ins₂', _, .topAlpha _, _, .there v => by
      simp only [classify, Insert.split]
      cases h : ins₂'.split v with
      | same =>
          exact ⟨rfl, congrArg InsertCase.other (Insert.eq_var_of_split_same ins₂' v h)⟩
      | other u =>
          exact ⟨rfl, congrArg InsertCase.other (Insert.eq_weaken_of_split_other ins₂' v u h)⟩
  | _, _, _, _, _, _, _, _, .there _, _, .here => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, _, .there sw, _, .there v => by
      have ⟨h1, h2⟩ := split_eq sw v
      simp only [classify, Insert.split, h1, h2]
      cases sw.classify v <;> exact ⟨rfl, rfl⟩

end SwapIns

/-! ## Section 3: Rigid/Flexible Heads and Eta-Long Beta-Normal Forms -/

/-- Head symbol of an atomic `η`-long `β`-normal term in bound-variable context `Γ`. -/
inductive Head {B C : Type} (constTy : C → STy B) (Γ : List (STy B)) : STy B → Type where
  -- Rigid signature constant `c : C` of type `constTy c`.
  | const (c : C) : Head constTy Γ (constTy c)
  -- Rigid bound variable `v : BVar Γ τ`.
  | bvar {τ : STy B} (v : BVar Γ τ) : Head constTy Γ τ
  -- Flexible existential/unification meta-variable `m : MVar B`.
  | mvar (m : MVar B) : Head constTy Γ m.ty

namespace Head

variable {B C : Type} {constTy : C → STy B}

/-- Boolean predicate identifying rigid heads (constants and bound variables). -/
def isRigid {Γ : List (STy B)} {σ : STy B} : Head constTy Γ σ → Bool
  | .const _ => true
  | .bvar _ => true
  | .mvar _ => false

/-- Boolean predicate identifying flexible heads (meta-variables). -/
def isFlex {Γ : List (STy B)} {σ : STy B} (h : Head constTy Γ σ) : Bool := !h.isRigid

/-- Non-indexed rigid head key (`some (inl c)` for constants, `some (inr v.toNat)` for bound
    variables, `none` for meta-variables). -/
def toRigidKey {Γ : List (STy B)} {σ : STy B} : Head constTy Γ σ → Option (Sum C Nat)
  | .const c => some (.inl c)
  | .bvar v => some (.inr v.toNat)
  | .mvar _ => none

/-- Apply a bound-variable renaming `ρ : Ren Γ Δ` to a head symbol. -/
def rename {Γ Δ : List (STy B)} {σ : STy B} (ρ : Ren Γ Δ) :
    Head constTy Γ σ → Head constTy Δ σ
  | .const c => .const c
  | .bvar v => .bvar (ρ v)
  | .mvar m => .mvar m

/-- Renaming a head by the identity renaming is the identity. -/
theorem rename_id {Γ : List (STy B)} {σ : STy B} (h : Head constTy Γ σ) :
    h.rename Ren.id = h := by
  cases h <;> rfl

/-- Renaming a head distributes over renaming composition. -/
theorem rename_comp {Γ Δ Ξ : List (STy B)} {σ : STy B}
    (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) (h : Head constTy Γ σ) :
    (h.rename ρ₁).rename ρ₂ = h.rename (Ren.comp ρ₂ ρ₁) := by
  cases h <;> rfl

/-- Pointwise-equal renamings act identically on heads. -/
theorem rename_ext {Γ Δ : List (STy B)} {σ : STy B} (ρ₁ ρ₂ : Ren Γ Δ)
    (heq : ∀ {τ} (v : BVar Γ τ), ρ₁ v = ρ₂ v) (h : Head constTy Γ σ) :
    h.rename ρ₁ = h.rename ρ₂ := by
  cases h with
  | const c => rfl
  | bvar v => exact congrArg Head.bvar (heq v)
  | mvar m => rfl

/-- Renaming a head preserves rigidity. -/
theorem isRigid_rename {Γ Δ : List (STy B)} {σ : STy B} (ρ : Ren Γ Δ)
    (h : Head constTy Γ σ) : (h.rename ρ).isRigid = h.isRigid := by
  cases h <;> rfl

/-- Free meta-variable singleton (or empty set) of a head. -/
def fvars [DecidableEq B] {Γ : List (STy B)} {σ : STy B} : Head constTy Γ σ → Finset (MVar B)
  | .const _ => ∅
  | .bvar _ => ∅
  | .mvar m => {m}

/-- Renaming a head leaves its free meta-variables unchanged. -/
theorem fvars_rename [DecidableEq B] {Γ Δ : List (STy B)} {σ : STy B}
    (ρ : Ren Γ Δ) (h : Head constTy Γ σ) : (h.rename ρ).fvars = h.fvars := by
  cases h <;> rfl

end Head

/-- Inductive relation witnessing that two heads are BOTH rigid and identical (forcing equal types). -/
inductive SameRigidHead {B C : Type} {constTy : C → STy B} {Γ : List (STy B)} :
    {σ₁ σ₂ : STy B} → Head constTy Γ σ₁ → Head constTy Γ σ₂ → Prop where
  -- Identical signature constant `c`.
  | const (c : C) : SameRigidHead (.const c) (.const c)
  -- Identical bound variable `v`.
  | bvar {σ : STy B} (v : BVar Γ σ) : SameRigidHead (.bvar v) (.bvar v)

/-- Matching rigid heads have equal non-indexed rigid keys and are rigid. -/
theorem SameRigidHead.toRigidKey_eq {B C : Type} {constTy : C → STy B} {Γ : List (STy B)}
    {σ₁ σ₂ : STy B} {h₁ : Head constTy Γ σ₁} {h₂ : Head constTy Γ σ₂}
    (h : SameRigidHead h₁ h₂) : h₁.toRigidKey = h₂.toRigidKey ∧ h₁.isRigid = true := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- `SameRigidHead` is decidable whenever constant equality is decidable. -/
def decSameRigidHead {B C : Type} [DecidableEq C] {constTy : C → STy B} {Γ : List (STy B)}
    {σ₁ σ₂ : STy B} (h₁ : Head constTy Γ σ₁) (h₂ : Head constTy Γ σ₂) :
    Decidable (SameRigidHead h₁ h₂) :=
  match h₁, h₂ with
  | .const c₁, .const c₂ =>
      if hc : c₁ = c₂ then by subst hc; exact isTrue (.const c₁)
      else isFalse (fun h => by
        have hk := (SameRigidHead.toRigidKey_eq h).1
        simp [Head.toRigidKey] at hk
        exact hc hk)
  | .bvar v₁, .bvar v₂ =>
      if hv : v₁.toNat = v₂.toNat then by
        have hsig := BVar.eq_sigma_of_toNat_eq v₁ v₂ hv
        cases hsig
        exact isTrue (.bvar _)
      else isFalse (fun h => by
        have hk := (SameRigidHead.toRigidKey_eq h).1
        simp [Head.toRigidKey] at hk
        exact hv hk)
  | .const _, .bvar _ => isFalse (fun h => by
      have hk := (SameRigidHead.toRigidKey_eq h).1
      simp [Head.toRigidKey] at hk)
  | .const _, .mvar _ => isFalse (fun h => by
      have hk := (SameRigidHead.toRigidKey_eq h).1
      simp [Head.toRigidKey] at hk)
  | .bvar _, .const _ => isFalse (fun h => by
      have hk := (SameRigidHead.toRigidKey_eq h).1
      simp [Head.toRigidKey] at hk)
  | .bvar _, .mvar _ => isFalse (fun h => by
      have hk := (SameRigidHead.toRigidKey_eq h).1
      simp [Head.toRigidKey] at hk)
  | .mvar _, _ => isFalse (fun h => by
      have hr := (SameRigidHead.toRigidKey_eq h).2
      simp [Head.isRigid] at hr)

mutual
  /-- Intrinsically typed `η`-long `β`-normal simply-typed `λ`-term in context `Γ` of type `τ`. -/
  inductive Term {B C : Type} (constTy : C → STy B) : List (STy B) → STy B → Type where
    -- Lambda abstraction (the unique form of arrow-typed `η`-long terms).
    | lam {Γ : List (STy B)} {α β : STy B} (body : Term constTy (α :: Γ) β) :
        Term constTy Γ (.arr α β)
    -- Atomic base-type head applied to a full argument spine.
    | app {Γ : List (STy B)} {σ : STy B} {b : B} (h : Head constTy Γ σ)
        (sp : Spine constTy Γ σ b) : Term constTy Γ (.base b)

  /-- Full argument spine consuming head type `σ` down to base type `b`. -/
  inductive Spine {B C : Type} (constTy : C → STy B) : List (STy B) → STy B → B → Type where
    -- Empty spine at base type `b`.
    | nil {Γ : List (STy B)} {b : B} : Spine constTy Γ (.base b) b
    -- Spine cons supplying one argument `arg : Term constTy Γ α`.
    | cons {Γ : List (STy B)} {α β : STy B} {b : B} (arg : Term constTy Γ α)
        (rest : Spine constTy Γ β b) : Spine constTy Γ (.arr α β) b
end

section MeasuresAndRenamings

variable {B C : Type} {constTy : C → STy B}

/-- Any spine `Spine constTy Γ σ b` forces `STy.retBase σ = b`. -/
theorem Spine.retBase_eq {Γ : List (STy B)} {σ : STy B} {b : B} :
    Spine constTy Γ σ b → STy.retBase σ = b
  | .nil => rfl
  | .cons _ rest => rest.retBase_eq

mutual
  /-- Number of atomic `.app` nodes (head applications) in a term; invariant under `λ`-wrapping. -/
  def Term.appCount {Γ : List (STy B)} {τ : STy B} : Term constTy Γ τ → Nat
    | .lam body => body.appCount
    | .app _ sp => 1 + sp.appCount

  /-- Sum of `appCount` across all arguments in a spine. -/
  def Spine.appCount {Γ : List (STy B)} {σ : STy B} {b : B} : Spine constTy Γ σ b → Nat
    | .nil => 0
    | .cons arg rest => arg.appCount + rest.appCount
end

/-- Every `η`-long `β`-normal term contains at least one atomic head application. -/
theorem Term.appCount_pos {Γ : List (STy B)} {τ : STy B} : (t : Term constTy Γ τ) → 0 < t.appCount
  | .lam body => body.appCount_pos
  | .app _ _ => by unfold Term.appCount; omega

mutual
  /-- Total syntactic size of a term (counting both `.lam` and `.app` constructors). -/
  def Term.termSize {Γ : List (STy B)} {τ : STy B} : Term constTy Γ τ → Nat
    | .lam body => 1 + body.termSize
    | .app _ sp => 1 + sp.spineSize

  /-- Total syntactic size of all arguments in a spine. -/
  def Spine.spineSize {Γ : List (STy B)} {σ : STy B} {b : B} : Spine constTy Γ σ b → Nat
    | .nil => 0
    | .cons arg rest => arg.termSize + rest.spineSize
end

mutual
  /-- Strictly decreasing structural measure for mutual well-founded recursion on terms. -/
  def Term.wfSize {Γ : List (STy B)} {τ : STy B} : Term constTy Γ τ → Nat
    | .lam body => 1 + body.wfSize
    | .app _ sp => 1 + sp.wfSize

  /-- Strictly decreasing structural measure for mutual well-founded recursion on spines. -/
  def Spine.wfSize {Γ : List (STy B)} {σ : STy B} {b : B} : Spine constTy Γ σ b → Nat
    | .nil => 0
    | .cons arg rest => 1 + arg.wfSize + rest.wfSize
end

mutual
  /-- Finite set of meta-variables occurring in a term. -/
  def Term.fvars [DecidableEq B] {Γ : List (STy B)} {τ : STy B} :
      Term constTy Γ τ → Finset (MVar B)
    | .lam body => body.fvars
    | .app h sp => h.fvars ∪ sp.fvars

  /-- Finite set of meta-variables occurring in a spine. -/
  def Spine.fvars [DecidableEq B] {Γ : List (STy B)} {σ : STy B} {b : B} :
      Spine constTy Γ σ b → Finset (MVar B)
    | .nil => ∅
    | .cons arg rest => arg.fvars ∪ rest.fvars
end

mutual
  /-- Apply a bound-variable renaming `ρ : Ren Γ Δ` to a term. -/
  def rename {Γ Δ : List (STy B)} {τ : STy B} (ρ : Ren Γ Δ) :
      Term constTy Γ τ → Term constTy Δ τ
    | .lam body => .lam (rename (Ren.lift ρ) body)
    | .app h sp => .app (h.rename ρ) (renameSpine ρ sp)

  /-- Apply a bound-variable renaming `ρ : Ren Γ Δ` to a spine. -/
  def renameSpine {Γ Δ : List (STy B)} {σ : STy B} {b : B} (ρ : Ren Γ Δ) :
      Spine constTy Γ σ b → Spine constTy Δ σ b
    | .nil => .nil
    | .cons arg rest => .cons (rename ρ arg) (renameSpine ρ rest)
end

/-- Weaken a closed term into any bound-variable context `Γ`. -/
def weakenEmpty {Γ : List (STy B)} {τ : STy B} (t : Term constTy [] τ) : Term constTy Γ τ :=
  rename Ren.empty t

mutual
  /-- Pointwise-equal renamings act identically on terms. -/
  theorem rename_ext {Γ Δ : List (STy B)} {τ : STy B} (ρ₁ ρ₂ : Ren Γ Δ)
      (heq : ∀ {σ} (v : BVar Γ σ), ρ₁ v = ρ₂ v) :
      (t : Term constTy Γ τ) → rename ρ₁ t = rename ρ₂ t
    | .lam body =>
        congrArg Term.lam (rename_ext (Ren.lift ρ₁) (Ren.lift ρ₂) (fun v => by
          cases v with
          | here => rfl
          | there v => exact congrArg BVar.there (heq v)) body)
    | .app h sp =>
        congrArg₂ Term.app (Head.rename_ext ρ₁ ρ₂ heq h) (renameSpine_ext ρ₁ ρ₂ heq sp)

  /-- Pointwise-equal renamings act identically on spines. -/
  theorem renameSpine_ext {Γ Δ : List (STy B)} {σ : STy B} {b : B} (ρ₁ ρ₂ : Ren Γ Δ)
      (heq : ∀ {τ} (v : BVar Γ τ), ρ₁ v = ρ₂ v) :
      (sp : Spine constTy Γ σ b) → renameSpine ρ₁ sp = renameSpine ρ₂ sp
    | .nil => rfl
    | .cons arg rest =>
        congrArg₂ Spine.cons (rename_ext ρ₁ ρ₂ heq arg) (renameSpine_ext ρ₁ ρ₂ heq rest)
end

mutual
  /-- Renaming a term by the identity renaming is the identity. -/
  theorem rename_id {Γ : List (STy B)} {τ : STy B} :
      (t : Term constTy Γ τ) → rename Ren.id t = t
    | .lam body =>
        congrArg Term.lam (by
          rw [rename_ext (Ren.lift Ren.id) Ren.id (fun v => Ren.lift_id v) body]
          exact rename_id body)
    | .app h sp => congrArg₂ Term.app (Head.rename_id h) (renameSpine_id sp)

  /-- Renaming a spine by the identity renaming is the identity. -/
  theorem renameSpine_id {Γ : List (STy B)} {σ : STy B} {b : B} :
      (sp : Spine constTy Γ σ b) → renameSpine Ren.id sp = sp
    | .nil => rfl
    | .cons arg rest => congrArg₂ Spine.cons (rename_id arg) (renameSpine_id rest)
end

mutual
  /-- Renaming a term distributes over renaming composition. -/
  theorem rename_comp {Γ Δ Ξ : List (STy B)} {τ : STy B}
      (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) :
      (t : Term constTy Γ τ) → rename ρ₂ (rename ρ₁ t) = rename (Ren.comp ρ₂ ρ₁) t
    | .lam body =>
        congrArg Term.lam (by
          rw [rename_comp (Ren.lift ρ₂) (Ren.lift ρ₁) body]
          exact rename_ext _ _ (fun v => (Ren.lift_comp ρ₂ ρ₁ v).symm) body)
    | .app h sp =>
        congrArg₂ Term.app (Head.rename_comp ρ₂ ρ₁ h) (renameSpine_comp ρ₂ ρ₁ sp)

  /-- Renaming a spine distributes over renaming composition. -/
  theorem renameSpine_comp {Γ Δ Ξ : List (STy B)} {σ : STy B} {b : B}
      (ρ₂ : Ren Δ Ξ) (ρ₁ : Ren Γ Δ) :
      (sp : Spine constTy Γ σ b) →
      renameSpine ρ₂ (renameSpine ρ₁ sp) = renameSpine (Ren.comp ρ₂ ρ₁) sp
    | .nil => rfl
    | .cons arg rest =>
        congrArg₂ Spine.cons (rename_comp ρ₂ ρ₁ arg) (renameSpine_comp ρ₂ ρ₁ rest)
end

/-- Any renaming applied to a weakened closed term yields the weakened closed term in the target context. -/
theorem rename_weakenEmpty {Γ Δ : List (STy B)} {τ : STy B}
    (ρ : Ren Γ Δ) (t : Term constTy [] τ) :
    rename ρ (weakenEmpty t) = weakenEmpty t := by
  unfold weakenEmpty
  rw [rename_comp]
  exact rename_ext _ _ (fun {_} v => by cases v) t

/-- Weakening a closed term into the empty context is the identity. -/
theorem weakenEmpty_nil {τ : STy B} (t : Term constTy [] τ) :
    weakenEmpty (Γ := []) t = t := by
  unfold weakenEmpty
  rw [rename_ext Ren.empty Ren.id (fun {_} v => by cases v) t]
  exact rename_id t

mutual
  /-- Renaming preserves `Term.appCount`. -/
  theorem appCount_rename {Γ Δ : List (STy B)} {τ : STy B} (ρ : Ren Γ Δ) :
      (t : Term constTy Γ τ) → (rename ρ t).appCount = t.appCount
    | .lam body => appCount_rename (Ren.lift ρ) body
    | .app _ sp => congrArg (1 + ·) (appCount_renameSpine ρ sp)

  /-- Renaming preserves `Spine.appCount`. -/
  theorem appCount_renameSpine {Γ Δ : List (STy B)} {σ : STy B} {b : B} (ρ : Ren Γ Δ) :
      (sp : Spine constTy Γ σ b) → (renameSpine ρ sp).appCount = sp.appCount
    | .nil => rfl
    | .cons arg rest =>
        congrArg₂ (· + ·) (appCount_rename ρ arg) (appCount_renameSpine ρ rest)
end

mutual
  /-- Renaming preserves `Term.fvars`. -/
  theorem fvars_rename [DecidableEq B] {Γ Δ : List (STy B)} {τ : STy B} (ρ : Ren Γ Δ) :
      (t : Term constTy Γ τ) → (rename ρ t).fvars = t.fvars
    | .lam body => fvars_rename (Ren.lift ρ) body
    | .app h sp => congrArg₂ (· ∪ ·) (Head.fvars_rename ρ h) (fvars_renameSpine ρ sp)

  /-- Renaming preserves `Spine.fvars`. -/
  theorem fvars_renameSpine [DecidableEq B] {Γ Δ : List (STy B)} {σ : STy B} {b : B}
      (ρ : Ren Γ Δ) :
      (sp : Spine constTy Γ σ b) → (renameSpine ρ sp).fvars = sp.fvars
    | .nil => rfl
    | .cons arg rest =>
        congrArg₂ (· ∪ ·) (fvars_rename ρ arg) (fvars_renameSpine ρ rest)
end

end MeasuresAndRenamings

/-! ## Section 4: Context Wrapping, Peeling, and Structural Eta-Expansion -/

section WrappingAndEta

variable {B C : Type} {constTy : C → STy B}

/-- Wrap a base-type body in `pushArgs σ Γ` with the exact `λ`-prefix required for type `σ`. -/
def wrapLams {σ : STy B} {Γ : List (STy B)} :
    Term constTy (STy.pushArgs σ Γ) (.base (STy.retBase σ)) → Term constTy Γ σ :=
  match σ with
  | .base _ => fun body => body
  | .arr _ β => fun body => .lam (wrapLams (σ := β) body)

/-- Peel all leading `λ`-abstractions off an `η`-long term of type `σ` down to its atomic body. -/
def peelLams {σ : STy B} {Γ : List (STy B)} :
    Term constTy Γ σ → Term constTy (STy.pushArgs σ Γ) (.base (STy.retBase σ)) :=
  match σ with
  | .base _ => fun t => t
  | .arr _ β => fun t => match t with | .lam body => peelLams (σ := β) body

/-- `wrapLams` is a left inverse to `peelLams`. -/
theorem wrapLams_peelLams {σ : STy B} : {Γ : List (STy B)} → (t : Term constTy Γ σ) →
    wrapLams (peelLams t) = t := by
  induction σ with
  | base _ => intro Γ t; rfl
  | arr _ β _ ih =>
      intro Γ t
      cases t with
      | lam body => exact congrArg Term.lam (ih body)

/-- `peelLams` is a left inverse to `wrapLams`. -/
theorem peelLams_wrapLams {σ : STy B} : {Γ : List (STy B)} →
    (body : Term constTy (STy.pushArgs σ Γ) (.base (STy.retBase σ))) →
    peelLams (wrapLams body) = body := by
  induction σ with
  | base _ => intro Γ body; rfl
  | arr _ β _ ih => intro Γ body; exact ih body

/-- `wrapLams` preserves `appCount`. -/
theorem appCount_wrapLams {σ : STy B} : {Γ : List (STy B)} →
    (body : Term constTy (STy.pushArgs σ Γ) (.base (STy.retBase σ))) →
    (wrapLams body).appCount = body.appCount := by
  induction σ with
  | base _ => intro Γ body; rfl
  | arr _ β _ ih => intro Γ body; exact ih body

/-- `peelLams` preserves `appCount`. -/
theorem appCount_peelLams {σ : STy B} : {Γ : List (STy B)} → (t : Term constTy Γ σ) →
    (peelLams t).appCount = t.appCount := by
  induction σ with
  | base _ => intro Γ t; rfl
  | arr _ β _ ih =>
      intro Γ t
      cases t with
      | lam body => exact ih body

/-- `wrapLams` preserves `fvars`. -/
theorem fvars_wrapLams [DecidableEq B] {σ : STy B} : {Γ : List (STy B)} →
    (body : Term constTy (STy.pushArgs σ Γ) (.base (STy.retBase σ))) →
    (wrapLams body).fvars = body.fvars := by
  induction σ with
  | base _ => intro Γ body; rfl
  | arr _ β _ ih => intro Γ body; exact ih body

/-- `peelLams` preserves `fvars`. -/
theorem fvars_peelLams [DecidableEq B] {σ : STy B} : {Γ : List (STy B)} →
    (t : Term constTy Γ σ) → (peelLams t).fvars = t.fvars := by
  induction σ with
  | base _ => intro Γ t; rfl
  | arr _ β _ ih =>
      intro Γ t
      cases t with
      | lam body => exact ih body

/-- Peeling leading `λ`-abstractions never increases `termSize`. -/
theorem termSize_peelLams_le {σ : STy B} : {Γ : List (STy B)} →
    (t : Term constTy Γ σ) → (peelLams t).termSize ≤ t.termSize := by
  induction σ with
  | base _ => intro Γ t; exact Nat.le_refl _
  | arr _ β _ ih =>
      intro Γ t
      cases t with
      | lam body =>
          change (peelLams body).termSize ≤ 1 + body.termSize
          have h := ih body
          omega

/-- Close a term in context `Γ` of type `τ` into a closed term of type `STy.ctxArr Γ τ`. -/
def wrapCtx {Γ : List (STy B)} {τ : STy B} :
    Term constTy Γ τ → Term constTy [] (STy.ctxArr Γ τ) :=
  match Γ with
  | [] => fun t => t
  | _ :: Γ' => fun t => wrapCtx (Γ := Γ') (.lam t)

/-- Unwrap a closed term of type `STy.ctxArr Γ τ` back into context `Γ`. -/
def peelCtx {Γ : List (STy B)} {τ : STy B} :
    Term constTy [] (STy.ctxArr Γ τ) → Term constTy Γ τ :=
  match Γ with
  | [] => fun t => t
  | _ :: Γ' => fun t => match peelCtx (Γ := Γ') t with | .lam body => body

/-- `peelCtx` is a left inverse to `wrapCtx`. -/
theorem peelCtx_wrapCtx {Γ : List (STy B)} : {τ : STy B} → (t : Term constTy Γ τ) →
    peelCtx (wrapCtx t) = t := by
  induction Γ with
  | nil => intro τ t; rfl
  | cons _ Γ' ih =>
      intro τ t
      simp only [wrapCtx, peelCtx]
      rw [ih (.lam t)]
      rfl

/-- `wrapCtx` is a left inverse to `peelCtx`. -/
theorem wrapCtx_peelCtx {Γ : List (STy B)} : {τ : STy B} →
    (t : Term constTy [] (STy.ctxArr Γ τ)) → wrapCtx (peelCtx t) = t := by
  induction Γ with
  | nil => intro τ t; rfl
  | cons _ Γ' ih =>
      intro τ t
      simp only [peelCtx]
      have h := ih (t := t)
      cases hpc : peelCtx (Γ := Γ') t with
      | lam body =>
          rw [hpc] at h
          exact h

/-- `wrapCtx` preserves `appCount`. -/
theorem appCount_wrapCtx {Γ : List (STy B)} : {τ : STy B} → (t : Term constTy Γ τ) →
    (wrapCtx t).appCount = t.appCount := by
  induction Γ with
  | nil => intro τ t; rfl
  | cons _ Γ' ih => intro τ t; exact ih (.lam t)

/-- `wrapCtx` preserves `fvars`. -/
theorem fvars_wrapCtx [DecidableEq B] {Γ : List (STy B)} : {τ : STy B} →
    (t : Term constTy Γ τ) → (wrapCtx t).fvars = t.fvars := by
  induction Γ with
  | nil => intro τ t; rfl
  | cons _ Γ' ih => intro τ t; exact ih (.lam t)

/-- Structurally build an `η`-long term of type `γ` in context `Δ` from a continuation that
    consumes an arbitrary context extension `ρ : Ren Δ Δ'` and full spine of type `γ`. -/
def etaBuild {Δ : List (STy B)} : {γ : STy B} →
    (∀ {Δ'}, Ren Δ Δ' → Spine constTy Δ' γ (STy.retBase γ) →
      Term constTy Δ' (.base (STy.retBase γ))) →
    Term constTy Δ γ
  | .base _, f => f Ren.id .nil
  | .arr α β, f =>
      .lam (etaBuild (γ := β) (fun ρ sp =>
        f (Ren.comp ρ Ren.shift)
          (.cons (etaBuild (γ := α) (fun ρ' sp' => .app (.bvar (ρ' (ρ .here))) sp')) sp)))

/-- Structural `η`-expansion of any head symbol `h : Head constTy Γ τ` into a full `η`-long term. -/
def etaHead {Γ : List (STy B)} {τ : STy B} (h : Head constTy Γ τ) : Term constTy Γ τ :=
  etaBuild (fun ρ sp => .app (h.rename ρ) sp)

/-- Extensionality for `etaBuild`. -/
theorem etaBuild_congr {Δ : List (STy B)} : {γ : STy B} →
    {f g : ∀ {Δ'}, Ren Δ Δ' → Spine constTy Δ' γ (STy.retBase γ) →
      Term constTy Δ' (.base (STy.retBase γ))} →
    (∀ {Δ'} (ρ : Ren Δ Δ') sp, f ρ sp = g ρ sp) →
    etaBuild f = etaBuild g
  | .base _, _, _, h => h Ren.id .nil
  | .arr _ β, _, _, h =>
      congrArg Term.lam (etaBuild_congr (γ := β) (fun ρ _ => h (Ren.comp ρ Ren.shift) _))

/-- Naturality of `etaBuild` under bound-variable renaming `ρ₀ : Ren Δ Ξ`. -/
theorem rename_etaBuild {Δ Ξ : List (STy B)} : {γ : STy B} →
    (ρ₀ : Ren Δ Ξ) →
    (f : ∀ {Δ'}, Ren Δ Δ' → Spine constTy Δ' γ (STy.retBase γ) →
      Term constTy Δ' (.base (STy.retBase γ))) →
    (hnat : ∀ {Δ₁ Δ₂} (ρ₁ : Ren Δ Δ₁) (ρ₂ : Ren Δ₁ Δ₂) sp,
      rename ρ₂ (f ρ₁ sp) = f (Ren.comp ρ₂ ρ₁) (renameSpine ρ₂ sp)) →
    rename ρ₀ (etaBuild f) = etaBuild (fun ρ sp => f (Ren.comp ρ ρ₀) sp)
  | .base _, ρ₀, f, hnat => by
      change rename ρ₀ (f Ren.id .nil) = f (Ren.comp Ren.id ρ₀) .nil
      exact hnat Ren.id ρ₀ .nil
  | .arr α β, ρ₀, f, hnat => by
      simp only [etaBuild, rename]
      apply congrArg Term.lam
      have hstep := rename_etaBuild (γ := β) (Ren.lift ρ₀)
        (fun ρ sp => f (Ren.comp ρ Ren.shift)
          (.cons (etaBuild (γ := α) (fun ρ' sp' => .app (.bvar (ρ' (ρ .here))) sp')) sp))
        (fun ρ₁ ρ₂ sp => by
          have h1 := hnat (Ren.comp ρ₁ Ren.shift) ρ₂
            (.cons (etaBuild (γ := α) (fun ρ' sp' => .app (.bvar (ρ' (ρ₁ .here))) sp')) sp)
          have harg :
              rename ρ₂ (etaBuild (γ := α) (fun ρ' sp' => .app (.bvar (ρ' (ρ₁ .here))) sp')) =
              etaBuild (γ := α) (fun ρ' sp' => .app (.bvar (ρ' ((Ren.comp ρ₂ ρ₁) .here))) sp') :=
            rename_etaBuild (γ := α) ρ₂ _ (fun _ _ _ => rfl)
          refine h1.trans ?_
          change f (Ren.comp ρ₂ (Ren.comp ρ₁ Ren.shift))
            (.cons (rename ρ₂ (etaBuild (γ := α) (fun ρ' sp' => .app (.bvar (ρ' (ρ₁ .here))) sp')))
              (renameSpine ρ₂ sp)) = _
          rw [harg]
          rfl)
      rw [hstep]
      apply etaBuild_congr
      intro Δ' ρ sp
      rfl

/-- Renaming an `η`-expanded head equals `η`-expanding the renamed head. -/
theorem rename_etaHead {Γ Δ : List (STy B)} {τ : STy B}
    (ρ : Ren Γ Δ) (h : Head constTy Γ τ) :
    rename ρ (etaHead h) = etaHead (h.rename ρ) := by
  unfold etaHead
  rw [rename_etaBuild ρ _ (fun ρ₁ ρ₂ sp => by
    simp only [rename, Head.rename_comp])]
  apply etaBuild_congr
  intro Δ' ρ' sp
  simp [Head.rename_comp]

/-- Prefix `η`-expanded images of all variables in `Γ` (under `ρ : Ren Γ Δ`) onto a spine `tail`. -/
def ctxSpine {Γ Δ : List (STy B)} {τ : STy B} {b : B} :
    Ren Γ Δ → Spine constTy Δ τ b → Spine constTy Δ (STy.ctxArr Γ τ) b :=
  match Γ with
  | [] => fun _ tail => tail
  | _ :: Γ' => fun ρ tail =>
      ctxSpine (Γ := Γ') (Ren.comp ρ Ren.shift) (.cons (etaHead (.bvar (ρ .here))) tail)

/-- Renaming distributes over `ctxSpine`. -/
theorem renameSpine_ctxSpine {Γ : List (STy B)} : {Δ Ξ : List (STy B)} → {τ : STy B} → {b : B} →
    (ρ₂ : Ren Δ Ξ) → (ρ₁ : Ren Γ Δ) → (tail : Spine constTy Δ τ b) →
    renameSpine ρ₂ (ctxSpine ρ₁ tail) = ctxSpine (Ren.comp ρ₂ ρ₁) (renameSpine ρ₂ tail) := by
  induction Γ with
  | nil => intro Δ Ξ τ b ρ₂ ρ₁ tail; rfl
  | cons _ Γ' ih =>
      intro Δ Ξ τ b ρ₂ ρ₁ tail
      change renameSpine ρ₂ (ctxSpine (Γ := Γ') (Ren.comp ρ₁ Ren.shift)
        (.cons (etaHead (.bvar (ρ₁ .here))) tail)) = _
      rw [ih ρ₂ (Ren.comp ρ₁ Ren.shift) (.cons (etaHead (.bvar (ρ₁ .here))) tail)]
      simp only [renameSpine, rename_etaHead, Head.rename]
      rfl

/-- Build the `η`-long application `H_id(η(y₁), …, η(y_p))` of a fresh meta-variable of type
    `STy.ctxArr Γ γ` to all bound variables in context `Γ`. -/
def mvarCtxTerm (id : Nat) (Γ : List (STy B)) (γ : STy B) : Term constTy Γ γ :=
  etaBuild (fun ρ sp => .app (.mvar ⟨id, STy.ctxArr Γ γ⟩) (ctxSpine ρ sp))

/-- Every `η`-expanded bound variable contains zero free meta-variables. -/
theorem fvars_etaHead_bvar [DecidableEq B] {Γ : List (STy B)} : {τ : STy B} →
    (v : BVar Γ τ) → (etaHead (constTy := constTy) (.bvar v)).fvars = ∅ := by
  intro τ v
  have hgen : ∀ {Δ : List (STy B)} {γ : STy B}
      (f : ∀ {Δ'}, Ren Δ Δ' → Spine constTy Δ' γ (STy.retBase γ) →
        Term constTy Δ' (.base (STy.retBase γ))),
      (∀ {Δ'} (ρ : Ren Δ Δ') sp, sp.fvars = ∅ → (f ρ sp).fvars = ∅) →
      (etaBuild f).fvars = ∅ := by
    intro Δ γ
    induction γ generalizing Δ with
    | base b =>
        intro f hf
        exact hf Ren.id .nil rfl
    | arr α β ihα ihβ =>
        intro f hf
        simp only [etaBuild, Term.fvars]
        apply ihβ
        intro Δ' ρ sp hsp
        apply hf
        change (etaBuild (γ := α) (fun ρ' sp' => .app (.bvar (ρ' (ρ .here))) sp')).fvars ∪
          sp.fvars = ∅
        rw [hsp, Finset.union_empty]
        exact ihα _ (fun _ _ hsp' => by
          change Head.fvars (.bvar _) ∪ _ = ∅
          rw [Head.fvars, hsp', Finset.empty_union])
  exact hgen _ (fun _ _ hsp => by
    change Head.fvars (.bvar _) ∪ _ = ∅
    rw [Head.fvars, hsp, Finset.empty_union])

/-- Free meta-variables of `ctxSpine ρ sp` equal those of `sp`. -/
theorem fvars_ctxSpine [DecidableEq B] {Γ : List (STy B)} :
    {Δ : List (STy B)} → {τ : STy B} → {b : B} →
    (ρ : Ren Γ Δ) → (sp : Spine constTy Δ τ b) →
    (ctxSpine (constTy := constTy) ρ sp).fvars = sp.fvars := by
  induction Γ with
  | nil => intro Δ τ b ρ sp; rfl
  | cons _ Γ' ih =>
      intro Δ τ b ρ sp
      change (ctxSpine (Γ := Γ') (Ren.comp ρ Ren.shift)
        (.cons (etaHead (.bvar (ρ .here))) sp)).fvars = sp.fvars
      rw [ih (Ren.comp ρ Ren.shift) (.cons (etaHead (.bvar (ρ .here))) sp)]
      change (etaHead (.bvar (ρ .here))).fvars ∪ sp.fvars = sp.fvars
      rw [fvars_etaHead_bvar, Finset.empty_union]

/-- Free meta-variables of `mvarCtxTerm id Γ γ` equal `{⟨id, ctxArr Γ γ⟩}`. -/
theorem fvars_mvarCtxTerm [DecidableEq B] (id : Nat) (Γ : List (STy B)) (γ : STy B) :
    (mvarCtxTerm (constTy := constTy) id Γ γ).fvars = {⟨id, STy.ctxArr Γ γ⟩} := by
  have hgen : ∀ {Δ : List (STy B)} {τ : STy B} (S : Finset (MVar B))
      (f : ∀ {Δ'}, Ren Δ Δ' → Spine constTy Δ' τ (STy.retBase τ) →
        Term constTy Δ' (.base (STy.retBase τ))),
      (∀ {Δ'} (ρ : Ren Δ Δ') sp, sp.fvars = ∅ → (f ρ sp).fvars = S) →
      (etaBuild f).fvars = S := by
    intro Δ τ
    induction τ generalizing Δ with
    | base b =>
        intro S f hf
        exact hf Ren.id .nil rfl
    | arr α β _ ihβ =>
        intro S f hf
        simp only [etaBuild, Term.fvars]
        apply ihβ
        intro Δ' ρ sp hsp
        apply hf
        change (etaHead (constTy := constTy) (.bvar (ρ .here))).fvars ∪ sp.fvars = ∅
        rw [fvars_etaHead_bvar, hsp, Finset.empty_union]
  unfold mvarCtxTerm
  exact hgen {⟨id, STy.ctxArr Γ γ⟩}
    (fun ρ sp => .app (.mvar ⟨id, STy.ctxArr Γ γ⟩) (ctxSpine ρ sp)) (fun ρ sp hsp => by
      change ({⟨id, STy.ctxArr Γ γ⟩} : Finset (MVar B)) ∪ (ctxSpine ρ sp).fvars = _
      rw [fvars_ctxSpine, hsp, Finset.union_empty])

/-- Free meta-variables of `etaHead h` equal `h.fvars`. -/
theorem fvars_etaHead [DecidableEq B] {Γ : List (STy B)} {τ : STy B} (h : Head constTy Γ τ) :
    (etaHead h).fvars = h.fvars := by
  have hgen : ∀ {Δ : List (STy B)} {γ : STy B} (S : Finset (MVar B))
      (f : ∀ {Δ'}, Ren Δ Δ' → Spine constTy Δ' γ (STy.retBase γ) →
        Term constTy Δ' (.base (STy.retBase γ))),
      (∀ {Δ'} (ρ : Ren Δ Δ') sp, sp.fvars = ∅ → (f ρ sp).fvars = S) →
      (etaBuild f).fvars = S := by
    intro Δ γ
    induction γ generalizing Δ with
    | base b =>
        intro S f hf
        exact hf Ren.id .nil rfl
    | arr α β _ ihβ =>
        intro S f hf
        simp only [etaBuild, Term.fvars]
        apply ihβ
        intro Δ' ρ sp hsp
        apply hf
        change (etaHead (constTy := constTy) (.bvar (ρ .here))).fvars ∪ sp.fvars = ∅
        rw [fvars_etaHead_bvar, hsp, Finset.empty_union]
  unfold etaHead
  exact hgen h.fvars _ (fun ρ sp hsp => by
    change (h.rename ρ).fvars ∪ sp.fvars = _
    rw [Head.fvars_rename, hsp, Finset.union_empty])

end WrappingAndEta

/-! ## Section 5: Hereditary Beta-Normalization -/

section HereditarySubst

variable {B C : Type} {constTy : C → STy B}

/-- Packaged hereditary application function at a fixed argument type `α`. -/
structure HAppPack (constTy : C → STy B) (α : STy B) : Type where
  -- Apply an `η`-long term of type `α` to a full spine down to any base type `b`.
  app : ∀ {Γ : List (STy B)} {b : B},
    Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b)

mutual
  /-- Substitute `arg : Term constTy Γ α` for an inserted bound variable `ins : Insert α Γ Δ`
      in a term `t : Term constTy Δ τ`, using `appα` to reduce newly created redexes at type `α`. -/
  def substWith {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {τ : STy B} :
      Term constTy Δ τ → Term constTy Γ α → Term constTy Γ τ
    | .lam body, arg =>
        .lam (substWith appα (.there ins) body (rename Ren.shift arg))
    | .app (.const c) sp, arg =>
        .app (.const c) (substWithSpine appα ins sp arg)
    | .app (.mvar m) sp, arg =>
        .app (.mvar m) (substWithSpine appα ins sp arg)
    | .app (.bvar v) sp, arg =>
        match ins.split v with
        | .same => appα arg (substWithSpine appα ins sp arg)
        | .other u => .app (.bvar u) (substWithSpine appα ins sp arg)

  /-- Substitute `arg : Term constTy Γ α` for an inserted bound variable across a spine. -/
  def substWithSpine {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {σ : STy B} {b : B} :
      Spine constTy Δ σ b → Term constTy Γ α → Spine constTy Γ σ b
    | .nil, _ => .nil
    | .cons a rest, arg =>
        .cons (substWith appα ins a arg) (substWithSpine appα ins rest arg)
end

/-- Hereditary application defined by pure structural recursion on the simple type `σ : STy B`. -/
def hApp (constTy : C → STy B) : (σ : STy B) → HAppPack constTy σ
  | .base _ => ⟨fun u sp => match sp with | .nil => u⟩
  | .arr α β =>
      let pα := hApp constTy α
      let pβ := hApp constTy β
      ⟨fun u sp =>
        match u, sp with
        | .lam body, .cons arg rest => pβ.app (substWith pα.app .here body arg) rest⟩

/-- Hereditary application of an `η`-long term `u : Term constTy Γ σ` to a spine `sp`. -/
def appTerm {Γ : List (STy B)} {σ : STy B} {b : B}
    (u : Term constTy Γ σ) (sp : Spine constTy Γ σ b) : Term constTy Γ (.base b) :=
  (hApp constTy σ).app u sp

/-- Hereditary substitution of `arg : Term constTy Γ α` for an inserted bound variable in a term. -/
def substAt {α : STy B} {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {τ : STy B}
    (t : Term constTy Δ τ) (arg : Term constTy Γ α) : Term constTy Γ τ :=
  substWith (hApp constTy α).app ins t arg

/-- Hereditary substitution of `arg : Term constTy Γ α` for an inserted bound variable in a spine. -/
def substAtSpine {α : STy B} {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {σ : STy B} {b : B}
    (sp : Spine constTy Δ σ b) (arg : Term constTy Γ α) : Spine constTy Γ σ b :=
  substWithSpine (hApp constTy α).app ins sp arg

/-- Base-type hereditary application is the identity. -/
theorem appTerm_base {Γ : List (STy B)} {b : B} (u : Term constTy Γ (.base b)) :
    appTerm u .nil = u := rfl

/-- Arrow-type hereditary application substitutes the first argument and continues on the rest. -/
theorem appTerm_arr {Γ : List (STy B)} {α β : STy B} {b : B}
    (body : Term constTy (α :: Γ) β) (arg : Term constTy Γ α) (rest : Spine constTy Γ β b) :
    appTerm (.lam body) (.cons arg rest) = appTerm (substAt .here body arg) rest := rfl

/-- Reduction of `substWith` on a bound variable hitting the inserted slot (`ins.split v = .same`). -/
theorem substWith_bvar_same {α : STy B}
    (appα : ∀ {Γ : List (STy B)} {b : B},
      Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
    {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {b : B}
    (v : BVar Δ α) (hv : ins.split v = .same)
    (sp : Spine constTy Δ α b) (arg : Term constTy Γ α) :
    substWith appα ins (.app (.bvar v) sp) arg = appα arg (substWithSpine appα ins sp arg) := by
  unfold substWith
  rw [hv]

/-- Reduction of `substWith` on a bound variable missing the inserted slot (`ins.split v = .other u`). -/
theorem substWith_bvar_other {α : STy B}
    (appα : ∀ {Γ : List (STy B)} {b : B},
      Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
    {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {σ : STy B} {b : B}
    (v : BVar Δ σ) (u : BVar Γ σ) (hv : ins.split v = .other u)
    (sp : Spine constTy Δ σ b) (arg : Term constTy Γ α) :
    substWith appα ins (.app (.bvar v) sp) arg =
      .app (.bvar u) (substWithSpine appα ins sp arg) := by
  unfold substWith
  rw [hv]

/-- Map a bound-variable renaming across an `InsertCase` outcome. -/
def InsertCase.map {α : STy B} {Γ Γ' : List (STy B)} (ρ : Ren Γ Γ') {τ : STy B} :
    InsertCase α Γ τ → InsertCase α Γ' τ
  | .same => .same
  | .other u => .other (ρ u)

/-- Helper lemma lifting a `split`-compatible renaming pair under a binder `γ`. -/
theorem hsplit_lift {α γ : STy B} {Γ Δ Γ' Δ' : List (STy B)}
    {ins : Insert α Γ Δ} {ins' : Insert α Γ' Δ'}
    {ρ₁ : Ren Γ Γ'} {ρ₂ : Ren Δ Δ'}
    (hsplit : ∀ {σ} (v : BVar Δ σ), ins'.split (ρ₂ v) = (ins.split v).map ρ₁)
    {σ : STy B} (v : BVar (γ :: Δ) σ) :
    (Insert.there (β := γ) ins').split (Ren.lift ρ₂ v) =
      ((Insert.there (β := γ) ins).split v).map (Ren.lift ρ₁) := by
  cases v with
  | here => rfl
  | there v =>
      simp only [Ren.lift, Insert.split, hsplit v]
      cases ins.split v <;> rfl

mutual
  /-- Helper proving `rename` commutes with `substWith` for any pair of renamings compatible with
      `Insert.split`. -/
  theorem rename_substWith {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      (happ : ∀ {Γ Γ' : List (STy B)} {b : B} (ρ : Ren Γ Γ')
        (u : Term constTy Γ α) (sp : Spine constTy Γ α b),
        rename ρ (appα u sp) = appα (rename ρ u) (renameSpine ρ sp))
      {Δ : List (STy B)} {τ : STy B} :
      (t : Term constTy Δ τ) →
      ∀ {Γ Γ' Δ' : List (STy B)} (ins : Insert α Γ Δ) (ins' : Insert α Γ' Δ')
        (ρ₁ : Ren Γ Γ') (ρ₂ : Ren Δ Δ')
        (_ : ∀ {σ} (v : BVar Δ σ), ins'.split (ρ₂ v) = (ins.split v).map ρ₁)
        (arg : Term constTy Γ α),
      rename ρ₁ (substWith appα ins t arg) =
        substWith appα ins' (rename ρ₂ t) (rename ρ₁ arg)
    | .lam (α := γ) body => fun ins ins' ρ₁ ρ₂ hsplit arg => by
        simp only [substWith, rename]
        apply congrArg Term.lam
        rw [rename_substWith appα happ body
          (Insert.there (β := γ) ins) (Insert.there (β := γ) ins')
          (Ren.lift ρ₁) (Ren.lift ρ₂) (fun v => hsplit_lift hsplit v)
          (rename Ren.shift arg)]
        have harg :
            rename (Ren.lift (α := γ) ρ₁) (rename (Ren.shift (α := γ)) arg) =
            rename (Ren.shift (α := γ)) (rename ρ₁ arg) := by
          rw [rename_comp, rename_comp]
          rfl
        rw [harg]
    | .app (.const c) sp => fun ins ins' ρ₁ ρ₂ hsplit arg =>
        congrArg (Term.app (.const c))
          (rename_substWithSpine appα happ sp ins ins' ρ₁ ρ₂ hsplit arg)
    | .app (.mvar m) sp => fun ins ins' ρ₁ ρ₂ hsplit arg =>
        congrArg (Term.app (.mvar m))
          (rename_substWithSpine appα happ sp ins ins' ρ₁ ρ₂ hsplit arg)
    | .app (.bvar v) sp => fun ins ins' ρ₁ ρ₂ hsplit arg => by
        have ihsp := rename_substWithSpine appα happ sp ins ins' ρ₁ ρ₂ hsplit arg
        have hs := hsplit v
        cases hc : ins.split v with
        | same =>
            rw [hc] at hs
            simp only [InsertCase.map] at hs
            simp only [rename, Head.rename]
            rw [substWith_bvar_same appα ins v hc, substWith_bvar_same appα ins' (ρ₂ v) hs,
                happ, ihsp]
        | other u =>
            rw [hc] at hs
            simp only [InsertCase.map] at hs
            simp only [rename, Head.rename]
            rw [substWith_bvar_other appα ins v u hc,
                substWith_bvar_other appα ins' (ρ₂ v) (ρ₁ u) hs]
            simp only [rename, Head.rename]
            exact congrArg (Term.app (.bvar (ρ₁ u))) ihsp
  termination_by t => t.wfSize
  decreasing_by all_goals simp [Term.wfSize]

  /-- Spine counterpart of `rename_substWith`. -/
  theorem rename_substWithSpine {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      (happ : ∀ {Γ Γ' : List (STy B)} {b : B} (ρ : Ren Γ Γ')
        (u : Term constTy Γ α) (sp : Spine constTy Γ α b),
        rename ρ (appα u sp) = appα (rename ρ u) (renameSpine ρ sp))
      {Δ : List (STy B)} {σ : STy B} {b : B} :
      (sp : Spine constTy Δ σ b) →
      ∀ {Γ Γ' Δ' : List (STy B)} (ins : Insert α Γ Δ) (ins' : Insert α Γ' Δ')
        (ρ₁ : Ren Γ Γ') (ρ₂ : Ren Δ Δ')
        (_ : ∀ {σ₀} (v : BVar Δ σ₀), ins'.split (ρ₂ v) = (ins.split v).map ρ₁)
        (arg : Term constTy Γ α),
      renameSpine ρ₁ (substWithSpine appα ins sp arg) =
        substWithSpine appα ins' (renameSpine ρ₂ sp) (rename ρ₁ arg)
    | .nil => fun _ _ _ _ _ _ => rfl
    | .cons a rest => fun ins ins' ρ₁ ρ₂ hsplit arg =>
        congrArg₂ Spine.cons (rename_substWith appα happ a ins ins' ρ₁ ρ₂ hsplit arg)
          (rename_substWithSpine appα happ rest ins ins' ρ₁ ρ₂ hsplit arg)
  termination_by sp => sp.wfSize
  decreasing_by all_goals (simp [Spine.wfSize]; omega)
end

/-- Renaming commutes with hereditary application `appTerm`. -/
theorem rename_appTerm {σ : STy B} : {Γ Δ : List (STy B)} → {b : B} →
    (ρ : Ren Γ Δ) → (u : Term constTy Γ σ) → (sp : Spine constTy Γ σ b) →
    rename ρ (appTerm u sp) = appTerm (rename ρ u) (renameSpine ρ sp) := by
  induction σ with
  | base b =>
      intro Γ Δ b' ρ u sp
      cases sp
      rfl
  | arr α β ihα ihβ =>
      intro Γ Δ b ρ u sp
      cases u with
      | lam body =>
          cases sp with
          | cons arg rest =>
              simp only [appTerm_arr, rename, renameSpine]
              rw [ihβ ρ]
              have hsub := rename_substWith (hApp constTy α).app
                (fun ρ' u' sp' => ihα ρ' u' sp') body .here .here
                ρ (Ren.lift ρ) (fun v => by cases v <;> rfl) arg
              exact congrArg (fun x => appTerm x (renameSpine ρ rest)) hsub

/-- General renaming commutation for `substAt`. -/
theorem rename_substAt {α : STy B} {Γ Δ Γ' Δ' : List (STy B)}
    {ins : Insert α Γ Δ} {ins' : Insert α Γ' Δ'}
    (ρ₁ : Ren Γ Γ') (ρ₂ : Ren Δ Δ')
    (hsplit : ∀ {σ} (v : BVar Δ σ), ins'.split (ρ₂ v) = (ins.split v).map ρ₁)
    {τ : STy B} (t : Term constTy Δ τ) (arg : Term constTy Γ α) :
    rename ρ₁ (substAt ins t arg) = substAt ins' (rename ρ₂ t) (rename ρ₁ arg) :=
  rename_substWith (hApp constTy α).app (fun ρ u sp => rename_appTerm ρ u sp) t ins ins' ρ₁ ρ₂ hsplit arg

/-- Shifting by one binder commutes with `substAt` (shifting `ins` to `.there ins`). -/
theorem rename_shift_substAt {α γ : STy B} {Γ Δ : List (STy B)}
    (ins : Insert α Γ Δ) {τ : STy B} (t : Term constTy Δ τ) (arg : Term constTy Γ α) :
    rename (Ren.shift (α := γ)) (substAt ins t arg) =
      substAt (.there ins) (rename Ren.shift t) (rename Ren.shift arg) :=
  rename_substAt Ren.shift Ren.shift (fun v => by
    simp only [Ren.shift, Insert.split]
    cases ins.split v <;> rfl) t arg

mutual
  /-- Substituting for a variable introduced by weakening (`ins.weaken`) is the identity on terms. -/
  theorem substWith_weaken {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      {Γ : List (STy B)} {τ : STy B} :
      (t : Term constTy Γ τ) →
      ∀ {Δ : List (STy B)} (ins : Insert α Γ Δ) (arg : Term constTy Γ α),
      substWith appα ins (rename ins.weaken t) arg = t
    | .lam body => fun ins arg => by
        simp only [rename, substWith]
        apply congrArg Term.lam
        have hlift : rename (Ren.lift ins.weaken) body =
            rename (Insert.there ins).weaken body :=
          rename_ext _ _ (fun v => by cases v <;> rfl) body
        rw [hlift]
        exact substWith_weaken appα body (.there ins) (rename Ren.shift arg)
    | .app (.const c) sp => fun ins arg =>
        congrArg (Term.app (.const c)) (substWithSpine_weaken appα sp ins arg)
    | .app (.mvar m) sp => fun ins arg =>
        congrArg (Term.app (.mvar m)) (substWithSpine_weaken appα sp ins arg)
    | .app (.bvar v) sp => fun ins arg => by
        simp only [rename, Head.rename]
        rw [substWith_bvar_other appα ins (ins.weaken v) v (Insert.split_weaken ins v)]
        exact congrArg (Term.app (.bvar v)) (substWithSpine_weaken appα sp ins arg)

  /-- Spine counterpart of `substWith_weaken`. -/
  theorem substWithSpine_weaken {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      {Γ : List (STy B)} {σ : STy B} {b : B} :
      (sp : Spine constTy Γ σ b) →
      ∀ {Δ : List (STy B)} (ins : Insert α Γ Δ) (arg : Term constTy Γ α),
      substWithSpine appα ins (renameSpine ins.weaken sp) arg = sp
    | .nil => fun _ _ => rfl
    | .cons a rest => fun ins arg =>
        congrArg₂ Spine.cons (substWith_weaken appα a ins arg)
          (substWithSpine_weaken appα rest ins arg)
end

/-- Substituting for a weakened-away slot is the identity on terms. -/
theorem substAt_weaken {α : STy B} {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {τ : STy B}
    (t : Term constTy Γ τ) (arg : Term constTy Γ α) :
    substAt ins (rename ins.weaken t) arg = t :=
  substWith_weaken (hApp constTy α).app t ins arg

/-- Substituting into a weakened closed term leaves it unchanged. -/
theorem substAt_weakenEmpty {α : STy B} {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {τ : STy B}
    (t : Term constTy [] τ) (arg : Term constTy Γ α) :
    substAt ins (weakenEmpty t) arg = weakenEmpty t := by
  have h : weakenEmpty (Γ := Δ) t = rename ins.weaken (weakenEmpty (Γ := Γ) t) := by
    rw [rename_weakenEmpty]
  rw [h]
  exact substAt_weaken ins (weakenEmpty t) arg

mutual
  /-- Helper proving bound-variable substitution commutation across a `SwapIns` diamond given
      commutation of `substAt` with `appTerm` at both types `(α, β)` and `(β, α)`. -/
  theorem substAt_comm_of_app {α β : STy B}
      (happ1 : ∀ {Γ Δ : List (STy B)} {b : B} (ins : Insert α Γ Δ)
        (u : Term constTy Δ β) (sp : Spine constTy Δ β b) (arg : Term constTy Γ α),
        substAt ins (appTerm u sp) arg = appTerm (substAt ins u arg) (substAtSpine ins sp arg))
      (happ2 : ∀ {Γ Δ : List (STy B)} {b : B} (ins : Insert β Γ Δ)
        (u : Term constTy Δ α) (sp : Spine constTy Δ α b) (arg : Term constTy Γ β),
        substAt ins (appTerm u sp) arg = appTerm (substAt ins u arg) (substAtSpine ins sp arg))
      {Γ Δ Γ' Ξ : List (STy B)} {ins₁ : Insert α Γ Δ} {ins₂ : Insert β Δ Ξ}
      {ins₂' : Insert β Γ Γ'} {ins₁' : Insert α Γ' Ξ}
      (sw : SwapIns α β ins₁ ins₂ ins₂' ins₁') {τ : STy B} :
      (t : Term constTy Ξ τ) → (arg₂ : Term constTy Δ β) → (arg₁ : Term constTy Γ α) →
      substAt ins₁ (substAt ins₂ t arg₂) arg₁ =
        substAt ins₂' (substAt ins₁' t (rename ins₂'.weaken arg₁)) (substAt ins₁ arg₂ arg₁)
    | .lam (α := γ) body, arg₂, arg₁ => by
        simp only [substAt, substWith]
        apply congrArg Term.lam
        have ih := substAt_comm_of_app happ1 happ2 (SwapIns.there (γ := γ) sw) body
          (rename (Ren.shift (α := γ)) arg₂) (rename (Ren.shift (α := γ)) arg₁)
        simp only [substAt] at ih
        rw [ih]
        have h1 : rename (Insert.there (β := γ) ins₂').weaken (rename (Ren.shift (α := γ)) arg₁) =
            rename (Ren.shift (α := γ)) (rename ins₂'.weaken arg₁) := by
          rw [rename_comp, rename_comp]
          exact rename_ext _ _ (fun _ => rfl) arg₁
        have h2 : substWith (hApp constTy α).app (Insert.there (β := γ) ins₁)
            (rename (Ren.shift (α := γ)) arg₂) (rename (Ren.shift (α := γ)) arg₁) =
            rename (Ren.shift (α := γ)) (substWith (hApp constTy α).app ins₁ arg₂ arg₁) :=
          (rename_shift_substAt (γ := γ) ins₁ arg₂ arg₁).symm
        rw [h1, h2]
    | .app (.const c) sp, arg₂, arg₁ =>
        congrArg (Term.app (.const c))
          (substAtSpine_comm_of_app happ1 happ2 sw sp arg₂ arg₁)
    | .app (.mvar m) sp, arg₂, arg₁ =>
        congrArg (Term.app (.mvar m))
          (substAtSpine_comm_of_app happ1 happ2 sw sp arg₂ arg₁)
    | .app (.bvar v) sp, arg₂, arg₁ => by
        have ihsp := substAtSpine_comm_of_app happ1 happ2 sw sp arg₂ arg₁
        have ⟨hsp2, hsp1'⟩ := sw.split_eq v
        cases hc : sw.classify v with
        | isBeta =>
            rw [hc] at hsp2 hsp1'
            change substAt ins₁ (substWith (hApp constTy β).app ins₂ (.app (.bvar v) sp) arg₂) arg₁ =
              substAt ins₂'
                (substWith (hApp constTy α).app ins₁' (.app (.bvar v) sp) (rename ins₂'.weaken arg₁))
                (substAt ins₁ arg₂ arg₁)
            rw [substWith_bvar_same _ ins₂ v hsp2,
                substWith_bvar_other _ ins₁' v ins₂'.var hsp1']
            change substAt ins₁ (appTerm arg₂ (substAtSpine ins₂ sp arg₂)) arg₁ =
              substWith (hApp constTy β).app ins₂'
                (.app (.bvar ins₂'.var) (substAtSpine ins₁' sp (rename ins₂'.weaken arg₁)))
                (substAt ins₁ arg₂ arg₁)
            rw [happ1 ins₁ arg₂ (substAtSpine ins₂ sp arg₂) arg₁,
                substWith_bvar_same _ ins₂' ins₂'.var (Insert.split_var ins₂')]
            exact congrArg (appTerm (substAt ins₁ arg₂ arg₁)) ihsp
        | isAlpha =>
            rw [hc] at hsp2 hsp1'
            change substAt ins₁ (substWith (hApp constTy β).app ins₂ (.app (.bvar v) sp) arg₂) arg₁ =
              substAt ins₂'
                (substWith (hApp constTy α).app ins₁' (.app (.bvar v) sp) (rename ins₂'.weaken arg₁))
                (substAt ins₁ arg₂ arg₁)
            rw [substWith_bvar_other _ ins₂ v ins₁.var hsp2,
                substWith_bvar_same _ ins₁' v hsp1']
            change substWith (hApp constTy α).app ins₁
                (.app (.bvar ins₁.var) (substAtSpine ins₂ sp arg₂)) arg₁ =
              substAt ins₂'
                (appTerm (rename ins₂'.weaken arg₁) (substAtSpine ins₁' sp (rename ins₂'.weaken arg₁)))
                (substAt ins₁ arg₂ arg₁)
            rw [substWith_bvar_same _ ins₁ ins₁.var (Insert.split_var ins₁),
                happ2 ins₂' (rename ins₂'.weaken arg₁)
                  (substAtSpine ins₁' sp (rename ins₂'.weaken arg₁)) (substAt ins₁ arg₂ arg₁),
                substAt_weaken ins₂' arg₁ (substAt ins₁ arg₂ arg₁)]
            exact congrArg (appTerm arg₁) ihsp
        | isOther u =>
            rw [hc] at hsp2 hsp1'
            change substAt ins₁ (substWith (hApp constTy β).app ins₂ (.app (.bvar v) sp) arg₂) arg₁ =
              substAt ins₂'
                (substWith (hApp constTy α).app ins₁' (.app (.bvar v) sp) (rename ins₂'.weaken arg₁))
                (substAt ins₁ arg₂ arg₁)
            rw [substWith_bvar_other _ ins₂ v (ins₁.weaken u) hsp2,
                substWith_bvar_other _ ins₁' v (ins₂'.weaken u) hsp1']
            change substWith (hApp constTy α).app ins₁
                (.app (.bvar (ins₁.weaken u)) (substAtSpine ins₂ sp arg₂)) arg₁ =
              substWith (hApp constTy β).app ins₂'
                (.app (.bvar (ins₂'.weaken u)) (substAtSpine ins₁' sp (rename ins₂'.weaken arg₁)))
                (substAt ins₁ arg₂ arg₁)
            rw [substWith_bvar_other _ ins₁ (ins₁.weaken u) u (Insert.split_weaken ins₁ u),
                substWith_bvar_other _ ins₂' (ins₂'.weaken u) u (Insert.split_weaken ins₂' u)]
            exact congrArg (Term.app (.bvar u)) ihsp
  termination_by t _ _ => t.wfSize
  decreasing_by all_goals simp [Term.wfSize]

  /-- Spine counterpart of `substAt_comm_of_app`. -/
  theorem substAtSpine_comm_of_app {α β : STy B}
      (happ1 : ∀ {Γ Δ : List (STy B)} {b : B} (ins : Insert α Γ Δ)
        (u : Term constTy Δ β) (sp : Spine constTy Δ β b) (arg : Term constTy Γ α),
        substAt ins (appTerm u sp) arg = appTerm (substAt ins u arg) (substAtSpine ins sp arg))
      (happ2 : ∀ {Γ Δ : List (STy B)} {b : B} (ins : Insert β Γ Δ)
        (u : Term constTy Δ α) (sp : Spine constTy Δ α b) (arg : Term constTy Γ β),
        substAt ins (appTerm u sp) arg = appTerm (substAt ins u arg) (substAtSpine ins sp arg))
      {Γ Δ Γ' Ξ : List (STy B)} {ins₁ : Insert α Γ Δ} {ins₂ : Insert β Δ Ξ}
      {ins₂' : Insert β Γ Γ'} {ins₁' : Insert α Γ' Ξ}
      (sw : SwapIns α β ins₁ ins₂ ins₂' ins₁') {s : STy B} {b : B} :
      (sp : Spine constTy Ξ s b) → (arg₂ : Term constTy Δ β) → (arg₁ : Term constTy Γ α) →
      substAtSpine ins₁ (substAtSpine ins₂ sp arg₂) arg₁ =
        substAtSpine ins₂' (substAtSpine ins₁' sp (rename ins₂'.weaken arg₁))
          (substAt ins₁ arg₂ arg₁)
    | .nil, _, _ => rfl
    | .cons a rest, arg₂, arg₁ =>
        congrArg₂ Spine.cons
          (substAt_comm_of_app happ1 happ2 sw a arg₂ arg₁)
          (substAtSpine_comm_of_app happ1 happ2 sw rest arg₂ arg₁)
  termination_by sp _ _ => sp.wfSize
  decreasing_by all_goals (simp [Spine.wfSize]; omega)
end

/-- `substAt` commutes with `appTerm` for all simple types `α` and `σ` (proved by strong
    induction on `STy.tySize α + STy.tySize σ`). -/
theorem substAt_appTerm_aux : ∀ (n : Nat) (α σ : STy B),
    STy.tySize α + STy.tySize σ ≤ n →
    ∀ {Γ Δ : List (STy B)} {b : B} (ins : Insert α Γ Δ)
      (u : Term constTy Δ σ) (sp : Spine constTy Δ σ b) (arg : Term constTy Γ α),
      substAt ins (appTerm u sp) arg = appTerm (substAt ins u arg) (substAtSpine ins sp arg) := by
  intro n
  induction n with
  | zero =>
      intro α σ hle
      have hα := STy.tySize_pos α
      omega
  | succ k ih =>
      intro α σ hle Γ Δ b ins u sp arg
      cases σ with
      | base b₀ =>
          cases sp
          rfl
      | arr δ₁ δ₂ =>
          cases u with
          | lam body =>
              cases sp with
              | cons a rest =>
                  simp only [appTerm_arr, substAt, substWith, substAtSpine, substWithSpine]
                  have hδ₁ := STy.tySize_pos δ₁
                  have hδ₂ := STy.tySize_pos δ₂
                  have hsz : STy.tySize (.arr δ₁ δ₂) = STy.tySize δ₁ + STy.tySize δ₂ + 1 := rfl
                  have hle2 : STy.tySize α + STy.tySize δ₂ ≤ k := by omega
                  have hle1 : STy.tySize α + STy.tySize δ₁ ≤ k := by omega
                  have hle1' : STy.tySize δ₁ + STy.tySize α ≤ k := by omega
                  have hstep := ih α δ₂ hle2 ins (substAt .here body a) rest arg
                  simp only [substAt, substAtSpine] at hstep
                  rw [hstep]
                  have hcomm := substAt_comm_of_app
                    (fun ins' u' sp' arg' => ih α δ₁ hle1 ins' u' sp' arg')
                    (fun ins' u' sp' arg' => ih δ₁ α hle1' ins' u' sp' arg')
                    (SwapIns.topBeta ins) body a arg
                  simp only [substAt] at hcomm
                  have hwk : rename (Insert.here (α := δ₁)).weaken arg = rename Ren.shift arg := rfl
                  rw [hwk] at hcomm
                  exact congrArg (fun x => appTerm x (substWithSpine (hApp constTy α).app ins rest arg))
                    hcomm

/-- Bound-variable hereditary substitution commutes with hereditary application `appTerm`. -/
theorem substAt_appTerm {α σ : STy B} {Γ Δ : List (STy B)} {b : B}
    (ins : Insert α Γ Δ) (u : Term constTy Δ σ) (sp : Spine constTy Δ σ b)
    (arg : Term constTy Γ α) :
    substAt ins (appTerm u sp) arg = appTerm (substAt ins u arg) (substAtSpine ins sp arg) :=
  substAt_appTerm_aux (STy.tySize α + STy.tySize σ) α σ (Nat.le_refl _) ins u sp arg

/-- General bound-variable substitution commutation lemma across any `SwapIns` diamond. -/
theorem substAt_comm {α β : STy B} {Γ Δ Γ' Ξ : List (STy B)}
    {ins₁ : Insert α Γ Δ} {ins₂ : Insert β Δ Ξ}
    {ins₂' : Insert β Γ Γ'} {ins₁' : Insert α Γ' Ξ}
    (sw : SwapIns α β ins₁ ins₂ ins₂' ins₁') {τ : STy B}
    (t : Term constTy Ξ τ) (arg₂ : Term constTy Δ β) (arg₁ : Term constTy Γ α) :
    substAt ins₁ (substAt ins₂ t arg₂) arg₁ =
      substAt ins₂' (substAt ins₁' t (rename ins₂'.weaken arg₁)) (substAt ins₁ arg₂ arg₁) :=
  substAt_comm_of_app (fun ins u sp a => substAt_appTerm ins u sp a)
    (fun ins u sp a => substAt_appTerm ins u sp a) sw t arg₂ arg₁

mutual
  /-- Helper: substituting `etaHead (.bvar w)` into a term acts as the renaming `ins.replace w`. -/
  theorem substWith_etaBVar {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      (heta : ∀ {Γ : List (STy B)} {b : B} (h : Head constTy Γ α) (sp : Spine constTy Γ α b),
        appα (etaHead h) sp = .app h sp)
      {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {τ : STy B} :
      (t : Term constTy Δ τ) → (w : BVar Γ α) →
      substWith appα ins t (etaHead (.bvar w)) = rename (ins.replace w) t
    | .lam body, w => by
        simp only [substWith, rename]
        apply congrArg Term.lam
        rw [rename_etaHead]
        simp only [Head.rename, Ren.shift]
        rw [substWith_etaBVar appα heta (.there ins) body (.there w)]
        exact rename_ext _ _ (fun v => (Insert.lift_replace ins w v).symm) body
    | .app (.const c) sp, w =>
        congrArg (Term.app (.const c)) (substWithSpine_etaBVar appα heta ins sp w)
    | .app (.mvar m) sp, w =>
        congrArg (Term.app (.mvar m)) (substWithSpine_etaBVar appα heta ins sp w)
    | .app (.bvar v) sp, w => by
        have ihsp := substWithSpine_etaBVar appα heta ins sp w
        simp only [rename, Head.rename, Insert.replace]
        cases hc : ins.split v with
        | same =>
            rw [substWith_bvar_same appα ins v hc, heta (.bvar w), ihsp]
        | other u =>
            rw [substWith_bvar_other appα ins v u hc]
            exact congrArg (Term.app (.bvar u)) ihsp
  termination_by t _ => t.wfSize
  decreasing_by all_goals simp [Term.wfSize]

  /-- Spine counterpart of `substWith_etaBVar`. -/
  theorem substWithSpine_etaBVar {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      (heta : ∀ {Γ : List (STy B)} {b : B} (h : Head constTy Γ α) (sp : Spine constTy Γ α b),
        appα (etaHead h) sp = .app h sp)
      {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {σ : STy B} {b : B} :
      (sp : Spine constTy Δ σ b) → (w : BVar Γ α) →
      substWithSpine appα ins sp (etaHead (.bvar w)) = renameSpine (ins.replace w) sp
    | .nil, _ => rfl
    | .cons a rest, w =>
        congrArg₂ Spine.cons (substWith_etaBVar appα heta ins a w)
          (substWithSpine_etaBVar appα heta ins rest w)
  termination_by sp _ => sp.wfSize
  decreasing_by all_goals (simp [Spine.wfSize]; omega)
end

/-- Push `substAt` through an `etaBuild` continuation whenever the continuation commutes with
    `substAt` on aligned renamings. -/
theorem substAt_etaBuild {α : STy B} : {γ : STy B} → {Δ₁ Δ₂ : List (STy B)} →
    (ins : Insert α Δ₁ Δ₂) →
    (g : ∀ {Δ'}, Ren Δ₁ Δ' → Spine constTy Δ' γ (STy.retBase γ) →
      Term constTy Δ' (.base (STy.retBase γ))) →
    (g' : ∀ {Δ'}, Ren Δ₂ Δ' → Spine constTy Δ' γ (STy.retBase γ) →
      Term constTy Δ' (.base (STy.retBase γ))) →
    (a : Term constTy Δ₁ α) →
    (hg : ∀ {Ξ₁ Ξ₂ : List (STy B)} (ins' : Insert α Ξ₁ Ξ₂)
      (ρ₁ : Ren Δ₁ Ξ₁) (ρ₂ : Ren Δ₂ Ξ₂)
      (_ : ∀ {τ} (v : BVar Δ₁ τ), ρ₂ (ins.weaken v) = ins'.weaken (ρ₁ v))
      (_ : ρ₂ ins.var = ins'.var)
      (sp' : Spine constTy Ξ₂ γ (STy.retBase γ)),
      substAt ins' (g' ρ₂ sp') (rename ρ₁ a) = g ρ₁ (substAtSpine ins' sp' (rename ρ₁ a))) →
    substAt ins (etaBuild g') a = etaBuild g
  | .base _, _, _, ins, g, g', a, hg => by
      simp only [etaBuild]
      have h := hg ins Ren.id Ren.id (fun _ => rfl) rfl .nil
      rw [rename_id] at h
      exact h
  | .arr δ₁ δ₂, _, _, ins, g, g', a, hg => by
      simp only [etaBuild, substAt, substWith]
      apply congrArg Term.lam
      exact substAt_etaBuild (γ := δ₂) (.there ins) _ _ (rename Ren.shift a)
        (fun ins' ρ₁ ρ₂ hwk hvr sp' => by
          have ha' : rename ρ₁ (rename Ren.shift a) = rename (Ren.comp ρ₁ Ren.shift) a :=
            rename_comp ρ₁ Ren.shift a
          rw [ha']
          have h1 := hg ins' (Ren.comp ρ₁ Ren.shift) (Ren.comp ρ₂ Ren.shift)
            (fun v => hwk (.there v)) hvr
            (.cons (etaBuild (γ := δ₁) (fun ρ' sp'' => .app (.bvar (ρ' (ρ₂ .here))) sp'')) sp')
          refine h1.trans ?_
          have hwk0 : ρ₂ .here = ins'.weaken (ρ₁ .here) := hwk .here
          have hEq :
              etaBuild (constTy := constTy) (γ := δ₁)
                (fun ρ' sp'' => .app (.bvar (ρ' (ρ₂ .here))) sp'') =
              rename ins'.weaken
                (etaBuild (constTy := constTy) (γ := δ₁)
                  (fun ρ' sp'' => .app (.bvar (ρ' (ρ₁ .here))) sp'')) := by
            rw [rename_etaBuild ins'.weaken _ (fun _ _ _ => rfl)]
            apply etaBuild_congr
            intro Δ' ρ' sp''
            simp [Ren.comp, hwk0]
          change g (Ren.comp ρ₁ Ren.shift)
            (.cons (substWith (hApp constTy α).app ins'
              (etaBuild (γ := δ₁) (fun ρ' sp'' => .app (.bvar (ρ' (ρ₂ .here))) sp''))
              (rename (Ren.comp ρ₁ Ren.shift) a))
              (substAtSpine ins' sp' (rename (Ren.comp ρ₁ Ren.shift) a))) = _
          rw [hEq, substWith_weaken (hApp constTy α).app _ ins' _]
          rfl)

/-- Substituting `arg` into `etaHead (.bvar ins.var)` unfolds to `etaBuild` of `appTerm`. -/
theorem substAt_etaHead_var_eq_etaBuild {α : STy B} {Γ Δ : List (STy B)}
    (ins : Insert α Γ Δ) (arg : Term constTy Γ α) :
    substAt ins (etaHead (.bvar ins.var)) arg =
      etaBuild (fun ρ sp => appTerm (rename ρ arg) sp) := by
  unfold etaHead
  refine substAt_etaBuild ins _ _ arg (fun ins' ρ₁ ρ₂ _ hvr sp' => ?_)
  simp only [Head.rename, substAt, substWith, hvr, Insert.split_var]
  rfl

/-- Simultaneous proof by induction on `σ : STy B` of both `η`-expansion cancellation
    (`appTerm (etaBuild f) sp = f Ren.id sp`) and `η`-uniqueness
    (`etaBuild (fun ρ sp => appTerm (rename ρ e) sp) = e`). -/
theorem etaBuild_appTerm_pair (σ : STy B) :
    (∀ {Γ : List (STy B)} {b : B} (hb : STy.retBase σ = b)
      (f : ∀ {Δ'}, Ren Γ Δ' → Spine constTy Δ' σ (STy.retBase σ) →
        Term constTy Δ' (.base (STy.retBase σ)))
      (_ : ∀ {α : STy B} {Δ₁ Δ₂ : List (STy B)} (ins : Insert α Δ₁ Δ₂)
        (ρ : Ren Γ Δ₁) (sp' : Spine constTy Δ₂ σ (STy.retBase σ)) (arg : Term constTy Δ₁ α),
        substAt ins (f (Ren.comp ins.weaken ρ) sp') arg = f ρ (substAtSpine ins sp' arg))
      (sp : Spine constTy Γ σ b),
      appTerm (etaBuild f) sp = hb ▸ f Ren.id (hb.symm ▸ sp)) ∧
    (∀ {Γ : List (STy B)} (e : Term constTy Γ σ),
      etaBuild (fun ρ sp => appTerm (rename ρ e) sp) = e) := by
  induction σ with
  | base b₀ =>
      refine ⟨?_, ?_⟩
      · intro Γ b hb f _ sp
        cases hb
        cases sp
        rfl
      · intro Γ e
        simp only [etaBuild]
        exact rename_id e
  | arr α β ihα ihβ =>
      rcases ihα with ⟨hcoreα, hetaα⟩
      rcases ihβ with ⟨hcoreβ, hetaβ⟩
      have hηα : ∀ {Ξ : List (STy B)} {b₀ : B}
          (h₀ : Head constTy Ξ α) (sp₀ : Spine constTy Ξ α b₀),
          appTerm (etaHead h₀) sp₀ = .app h₀ sp₀ := by
        intro Ξ b₀ h₀ sp₀
        have hrb : STy.retBase α = b₀ := sp₀.retBase_eq
        have h := hcoreα hrb (fun ρ sp' => .app (h₀.rename ρ) sp') (fun ins ρ sp' a => by
          cases h₀ with
          | const c => rfl
          | mvar m => rfl
          | bvar v =>
              exact substWith_bvar_other _ ins (ins.weaken (ρ v)) (ρ v)
                (Insert.split_weaken ins (ρ v)) sp' a) sp₀
        cases hrb
        simpa [etaHead, Head.rename_id] using h
      refine ⟨?_, ?_⟩
      · intro Γ b hb f hsub sp
        cases sp with
        | cons arg rest =>
            simp only [etaBuild, appTerm_arr]
            have hpush :
                substAt .here
                  (etaBuild (Δ := α :: Γ) (γ := β) (fun ρ sp' =>
                    f (Ren.comp ρ Ren.shift)
                      (.cons (etaBuild (γ := α) (fun ρ' sp'' =>
                        .app (.bvar (ρ' (ρ .here))) sp'')) sp')))
                  arg =
                etaBuild (Δ := Γ) (γ := β) (fun ρ sp' => f ρ (.cons (rename ρ arg) sp')) := by
              refine substAt_etaBuild .here _ _ arg (fun ins' ρ₁ ρ₂ hwk hvr sp' => ?_)
              have hcomp : (fun {τ} => Ren.comp ρ₂ Ren.shift (τ := τ)) =
                  (fun {τ} => Ren.comp ins'.weaken ρ₁ (τ := τ)) := by
                funext τ v
                exact hwk v
              have hsub' := hsub ins' ρ₁
                (.cons (etaBuild (γ := α) (fun ρ' sp'' => .app (.bvar (ρ' (ρ₂ .here))) sp'')) sp')
                (rename ρ₁ arg)
              have hsub'' :
                  substAt ins' (f (Ren.comp ρ₂ Ren.shift)
                    (.cons (etaBuild (γ := α) (fun ρ' sp'' => .app (.bvar (ρ' (ρ₂ .here))) sp'')) sp'))
                    (rename ρ₁ arg) =
                  f ρ₁ (substAtSpine ins'
                    (.cons (etaBuild (γ := α) (fun ρ' sp'' => .app (.bvar (ρ' (ρ₂ .here))) sp'')) sp')
                    (rename ρ₁ arg)) := by
                rw [hcomp]
                exact hsub'
              refine hsub''.trans ?_
              have hvar :
                  substWith (hApp constTy α).app ins'
                    (etaBuild (constTy := constTy) (γ := α)
                      (fun ρ' sp'' => .app (.bvar (ρ' (ρ₂ .here))) sp''))
                    (rename ρ₁ arg) =
                  rename ρ₁ arg := by
                have hEq :
                    etaBuild (constTy := constTy) (γ := α)
                      (fun ρ' sp'' => .app (.bvar (ρ' (ρ₂ .here))) sp'') =
                    etaHead (.bvar ins'.var) := by
                  unfold etaHead
                  apply etaBuild_congr
                  intro Δ' ρ' sp''
                  change ρ₂ BVar.here = ins'.var at hvr
                  rw [hvr]
                  rfl
                rw [hEq]
                change substAt ins' (etaHead (.bvar ins'.var)) (rename ρ₁ arg) = rename ρ₁ arg
                rw [substAt_etaHead_var_eq_etaBuild, hetaα]
              change f ρ₁ (.cons (substWith (hApp constTy α).app ins'
                (etaBuild (constTy := constTy) (γ := α)
                  (fun ρ' sp'' => .app (.bvar (ρ' (ρ₂ .here))) sp''))
                (rename ρ₁ arg)) (substAtSpine ins' sp' (rename ρ₁ arg))) = _
              rw [hvar]
              rfl
            rw [hpush]
            have hres := hcoreβ hb (fun ρ sp' => f ρ (.cons (rename ρ arg) sp'))
              (fun ins ρ sp' a => by
                refine (hsub ins ρ (.cons (rename (Ren.comp ins.weaken ρ) arg) sp') a).trans ?_
                have hargw :
                    substWith (hApp constTy _).app ins (rename (Ren.comp ins.weaken ρ) arg) a =
                    rename ρ arg := by
                  rw [← rename_comp]
                  exact substWith_weaken (hApp constTy _).app (rename ρ arg) ins a
                change f ρ (.cons (substWith (hApp constTy _).app ins
                  (rename (Ren.comp ins.weaken ρ) arg) a) (substAtSpine ins sp' a)) = _
                rw [hargw]
                rfl) rest
            cases hb
            simpa [rename_id] using hres
      · intro Γ e
        cases e with
        | lam body =>
            simp only [etaBuild]
            apply congrArg Term.lam
            have hbody :
                etaBuild (Δ := α :: Γ) (γ := β) (fun ρ sp =>
                  appTerm (rename (Ren.comp ρ Ren.shift) (.lam body))
                    (.cons (etaBuild (γ := α) (fun ρ' sp' =>
                      .app (.bvar (ρ' (ρ .here))) sp')) sp)) =
                etaBuild (Δ := α :: Γ) (γ := β) (fun ρ sp => appTerm (rename ρ body) sp) := by
              apply etaBuild_congr
              intro Δ' ρ sp
              simp only [rename, appTerm_arr]
              have hsub :
                  substAt .here (rename (Ren.lift (Ren.comp ρ Ren.shift)) body)
                    (etaHead (.bvar (ρ .here))) =
                  rename ρ body := by
                change substWith (hApp constTy α).app .here
                  (rename (Ren.lift (Ren.comp ρ Ren.shift)) body) (etaHead (.bvar (ρ .here))) = _
                rw [substWith_etaBVar (hApp constTy α).app hηα .here _ (ρ .here)]
                rw [rename_comp]
                exact rename_ext _ _ (fun v => by
                  rw [Ren.comp, Insert.here_replace_eq_replaceTop]
                  exact Ren.replaceTop_lift_comp_shift ρ v) body
              exact congrArg (fun x => appTerm x sp) hsub
            exact hbody.trans (hetaβ body)

/-- Applying an `η`-expanded head `etaHead h` to a full spine `sp` reduces back to `.app h sp`. -/
theorem appTerm_etaHead {σ : STy B} {Γ : List (STy B)} {b : B}
    (h : Head constTy Γ σ) (sp : Spine constTy Γ σ b) :
    appTerm (etaHead h) sp = .app h sp := by
  have hrb : STy.retBase σ = b := sp.retBase_eq
  have hcore := (etaBuild_appTerm_pair (constTy := constTy) σ).1 hrb
    (fun ρ sp' => .app (h.rename ρ) sp') (fun ins ρ sp' a => by
      cases h with
      | const c => rfl
      | mvar m => rfl
      | bvar v =>
          exact substWith_bvar_other _ ins (ins.weaken (ρ v)) (ρ v)
            (Insert.split_weaken ins (ρ v)) sp' a) sp
  cases hrb
  simpa [etaHead, Head.rename_id] using hcore

/-- `η`-uniqueness: reconstructing `e` by `etaBuild` of `appTerm (rename ρ e)` recovers `e`. -/
theorem etaBuild_appTerm_rename {σ : STy B} {Γ : List (STy B)} (e : Term constTy Γ σ) :
    etaBuild (fun ρ sp => appTerm (rename ρ e) sp) = e :=
  (etaBuild_appTerm_pair (constTy := constTy) σ).2 e

/-- Substituting `etaHead (.bvar w)` into a term acts as the renaming `ins.replace w`. -/
theorem substAt_etaBVar {α : STy B} {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {τ : STy B}
    (t : Term constTy Δ τ) (w : BVar Γ α) :
    substAt ins t (etaHead (.bvar w)) = rename (ins.replace w) t :=
  substWith_etaBVar (hApp constTy α).app (fun h sp => appTerm_etaHead h sp) ins t w

/-- Applying a closed context-wrapped term `wrapCtx e` to `ctxSpine ρ sp` reduces to
    `appTerm (rename ρ e) sp`. -/
theorem appTerm_weakenEmpty_wrapCtx_ctxSpine {Γ : List (STy B)} :
    {Δ : List (STy B)} → {τ : STy B} → {b : B} →
    (e : Term constTy Γ τ) → (ρ : Ren Γ Δ) → (sp : Spine constTy Δ τ b) →
    appTerm (weakenEmpty (wrapCtx e)) (ctxSpine ρ sp) = appTerm (rename ρ e) sp := by
  induction Γ with
  | nil =>
      intro Δ τ b e ρ sp
      simp only [wrapCtx, ctxSpine, weakenEmpty]
      exact congrArg (fun x => appTerm x sp) (rename_ext Ren.empty ρ (fun {_} v => by cases v) e)
  | cons _ Γ' ih =>
      intro Δ τ b e ρ sp
      change appTerm (weakenEmpty (wrapCtx (Γ := Γ') (.lam e)))
        (ctxSpine (Γ := Γ') (Ren.comp ρ Ren.shift) (.cons (etaHead (.bvar (ρ .here))) sp)) = _
      rw [ih (.lam e) (Ren.comp ρ Ren.shift) (.cons (etaHead (.bvar (ρ .here))) sp)]
      simp only [rename, appTerm_arr]
      rw [substAt_etaBVar .here (rename (Ren.lift (Ren.comp ρ Ren.shift)) e) (ρ .here)]
      rw [rename_comp]
      have hr :
          rename (Ren.comp (Insert.here.replace (ρ .here)) (Ren.lift (Ren.comp ρ Ren.shift))) e =
          rename ρ e :=
        rename_ext _ _ (fun v => by
          rw [Ren.comp, Insert.here_replace_eq_replaceTop]
          exact Ren.replaceTop_lift_comp_shift ρ v) e
      rw [hr]

mutual
  /-- Helper bounding free meta-variables of `substWith`. -/
  theorem fvars_substWith_subset [DecidableEq B] {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      (happ : ∀ {Γ : List (STy B)} {b : B} (u : Term constTy Γ α) (sp : Spine constTy Γ α b),
        (appα u sp).fvars ⊆ u.fvars ∪ sp.fvars)
      {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {τ : STy B} :
      (t : Term constTy Δ τ) → (arg : Term constTy Γ α) →
      (substWith appα ins t arg).fvars ⊆ t.fvars ∪ arg.fvars
    | .lam body, arg => by
        simp only [substWith, Term.fvars]
        have ih := fvars_substWith_subset appα happ (.there ins) body (rename Ren.shift arg)
        simpa [fvars_rename] using ih
    | .app (.const c) sp, arg => by
        simp only [substWith, Term.fvars, Head.fvars, Finset.empty_union]
        exact fvars_substWithSpine_subset appα happ ins sp arg
    | .app (.mvar m) sp, arg => by
        simp only [substWith, Term.fvars]
        intro x hx
        rcases Finset.mem_union.mp hx with hm | hsp
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
        · have hsub := fvars_substWithSpine_subset appα happ ins sp arg hsp
          rcases Finset.mem_union.mp hsub with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
          · exact Finset.mem_union_right _ h2
    | .app (.bvar v) sp, arg => by
        have ihsp := fvars_substWithSpine_subset appα happ ins sp arg
        cases hc : ins.split v with
        | same =>
            rw [substWith_bvar_same appα ins v hc]
            intro x hx
            have h1 := happ arg (substWithSpine appα ins sp arg) hx
            rcases Finset.mem_union.mp h1 with ha | hsp
            · exact Finset.mem_union_right _ ha
            · have h2 := ihsp hsp
              rcases Finset.mem_union.mp h2 with hsp' | ha'
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hsp')
              · exact Finset.mem_union_right _ ha'
        | other u =>
            rw [substWith_bvar_other appα ins v u hc]
            intro x hx
            change x ∈ Head.fvars (.bvar u) ∪ (substWithSpine appα ins sp arg).fvars at hx
            rw [Head.fvars, Finset.empty_union] at hx
            have h2 := ihsp hx
            rcases Finset.mem_union.mp h2 with hsp' | ha'
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hsp')
            · exact Finset.mem_union_right _ ha'
  termination_by t _ => t.wfSize
  decreasing_by all_goals simp [Term.wfSize]

  /-- Spine counterpart of `fvars_substWith_subset`. -/
  theorem fvars_substWithSpine_subset [DecidableEq B] {α : STy B}
      (appα : ∀ {Γ : List (STy B)} {b : B},
        Term constTy Γ α → Spine constTy Γ α b → Term constTy Γ (.base b))
      (happ : ∀ {Γ : List (STy B)} {b : B} (u : Term constTy Γ α) (sp : Spine constTy Γ α b),
        (appα u sp).fvars ⊆ u.fvars ∪ sp.fvars)
      {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {σ : STy B} {b : B} :
      (sp : Spine constTy Δ σ b) → (arg : Term constTy Γ α) →
      (substWithSpine appα ins sp arg).fvars ⊆ sp.fvars ∪ arg.fvars
    | .nil, _ => by simp [substWithSpine, Spine.fvars]
    | .cons a rest, arg => by
        simp only [substWithSpine, Spine.fvars]
        intro x hx
        rcases Finset.mem_union.mp hx with ha | hr
        · have h1 := fvars_substWith_subset appα happ ins a arg ha
          rcases Finset.mem_union.mp h1 with h1a | h1arg
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1a)
          · exact Finset.mem_union_right _ h1arg
        · have h2 := fvars_substWithSpine_subset appα happ ins rest arg hr
          rcases Finset.mem_union.mp h2 with h2r | h2arg
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2r)
          · exact Finset.mem_union_right _ h2arg
  termination_by sp _ => sp.wfSize
  decreasing_by all_goals (simp [Spine.wfSize]; omega)
end

/-- Hereditary application cannot introduce meta-variables beyond those in its term and spine. -/
theorem fvars_appTerm_subset [DecidableEq B] {σ : STy B} : {Γ : List (STy B)} → {b : B} →
    (u : Term constTy Γ σ) → (sp : Spine constTy Γ σ b) →
    (appTerm u sp).fvars ⊆ u.fvars ∪ sp.fvars := by
  induction σ with
  | base b =>
      intro Γ b' u sp
      cases sp
      simp [appTerm_base, Spine.fvars]
  | arr α β ihα ihβ =>
      intro Γ b u sp
      cases u with
      | lam body =>
          cases sp with
          | cons arg rest =>
              simp only [appTerm_arr, Term.fvars, Spine.fvars]
              intro x hx
              have h1 := ihβ (substAt .here body arg) rest hx
              rcases Finset.mem_union.mp h1 with hsub | hr
              · have h2 := fvars_substWith_subset (hApp constTy α).app
                  (fun u' sp' => ihα u' sp') .here body arg hsub
                rcases Finset.mem_union.mp h2 with hb | ha
                · exact Finset.mem_union_left _ hb
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ hr)

/-- Substituting under `substAt` preserves a constant head at the body of `peelLams`. -/
theorem peelLams_substAt_const {α : STy B} : {σ : STy B} → {Γ Δ : List (STy B)} →
    (ins : Insert α Γ Δ) → (t : Term constTy Δ σ) → (arg : Term constTy Γ α) →
    (c : C) → (sp₀ : Spine constTy (STy.pushArgs σ Δ) (constTy c) (STy.retBase σ)) →
    peelLams t = .app (.const c) sp₀ →
    ∃ sp', peelLams (substAt ins t arg) = .app (.const c) sp'
  | .base _, _, _, ins, t, arg, c, sp₀, ht => by
      simp only [peelLams] at ht
      subst ht
      exact ⟨substAtSpine ins sp₀ arg, rfl⟩
  | .arr _ β, _, _, ins, .lam body, arg, c, sp₀, ht =>
      peelLams_substAt_const (σ := β) (.there ins) body (rename Ren.shift arg) c sp₀ ht

/-- Substituting under `substAt` preserves a meta-variable head at the body of `peelLams`. -/
theorem peelLams_substAt_mvar {α : STy B} : {σ : STy B} → {Γ Δ : List (STy B)} →
    (ins : Insert α Γ Δ) → (t : Term constTy Δ σ) → (arg : Term constTy Γ α) →
    (m : MVar B) → (sp₀ : Spine constTy (STy.pushArgs σ Δ) m.ty (STy.retBase σ)) →
    peelLams t = .app (.mvar m) sp₀ →
    ∃ sp', peelLams (substAt ins t arg) = .app (.mvar m) sp'
  | .base _, _, _, ins, t, arg, m, sp₀, ht => by
      simp only [peelLams] at ht
      subst ht
      exact ⟨substAtSpine ins sp₀ arg, rfl⟩
  | .arr _ β, _, _, ins, .lam body, arg, m, sp₀, ht =>
      peelLams_substAt_mvar (σ := β) (.there ins) body (rename Ren.shift arg) m sp₀ ht

/-- Applying a term whose atomic body has constant head `c` always produces a term with head `c`. -/
theorem appTerm_head_const {σ : STy B} : {Γ : List (STy B)} → {b : B} →
    (u : Term constTy Γ σ) → (sp : Spine constTy Γ σ b) →
    (c : C) → (sp₀ : Spine constTy (STy.pushArgs σ Γ) (constTy c) (STy.retBase σ)) →
    peelLams u = .app (.const c) sp₀ →
    ∃ sp', appTerm u sp = .app (.const c) sp' := by
  induction σ with
  | base b₀ =>
      intro Γ b u sp c sp₀ hu
      cases sp
      simp only [peelLams] at hu
      exact ⟨sp₀, hu⟩
  | arr α β _ ihβ =>
      intro Γ b u sp c sp₀ hu
      cases u with
      | lam body =>
          cases sp with
          | cons arg rest =>
              rcases peelLams_substAt_const .here body arg c sp₀ hu with ⟨sp₁, hsp₁⟩
              exact ihβ (substAt .here body arg) rest c sp₁ hsp₁

/-- Applying a term whose atomic body has flexible head `m` always produces a term with head `m`. -/
theorem appTerm_head_mvar {σ : STy B} : {Γ : List (STy B)} → {b : B} →
    (u : Term constTy Γ σ) → (sp : Spine constTy Γ σ b) →
    (m : MVar B) → (sp₀ : Spine constTy (STy.pushArgs σ Γ) m.ty (STy.retBase σ)) →
    peelLams u = .app (.mvar m) sp₀ →
    ∃ sp', appTerm u sp = .app (.mvar m) sp' := by
  induction σ with
  | base b₀ =>
      intro Γ b u sp m sp₀ hu
      cases sp
      simp only [peelLams] at hu
      exact ⟨sp₀, hu⟩
  | arr α β _ ihβ =>
      intro Γ b u sp m sp₀ hu
      cases u with
      | lam body =>
          cases sp with
          | cons arg rest =>
              rcases peelLams_substAt_mvar .here body arg m sp₀ hu with ⟨sp₁, hsp₁⟩
              exact ihβ (substAt .here body arg) rest m sp₁ hsp₁

/-- `peelLams` of a weakened closed term preserves a constant head `c`. -/
theorem peelLams_weakenEmpty_head_const : {σ : STy B} → {Γ : List (STy B)} →
    (u : Term constTy [] σ) → (c : C) →
    (sp₀ : Spine constTy (STy.pushArgs σ []) (constTy c) (STy.retBase σ)) →
    peelLams u = .app (.const c) sp₀ →
    ∃ sp', peelLams (weakenEmpty (Γ := Γ) u) = .app (.const c) sp' := by
  have hgen : ∀ {σ : STy B} {Δ₁ Δ₂ : List (STy B)} (ρ : Ren Δ₁ Δ₂)
      (u : Term constTy Δ₁ σ) (c : C)
      (sp₀ : Spine constTy (STy.pushArgs σ Δ₁) (constTy c) (STy.retBase σ)),
      peelLams u = .app (.const c) sp₀ →
      ∃ sp', peelLams (rename ρ u) = .app (.const c) sp' := by
    intro σ
    induction σ with
    | base b =>
        intro Δ₁ Δ₂ ρ u c sp₀ hu
        simp only [peelLams] at hu
        subst hu
        exact ⟨renameSpine ρ sp₀, rfl⟩
    | arr α β _ ihβ =>
        intro Δ₁ Δ₂ ρ u c sp₀ hu
        cases u with
        | lam body =>
            exact ihβ (Ren.lift ρ) body c sp₀ hu
  intro σ Γ u c sp₀ hu
  exact hgen Ren.empty u c sp₀ hu

/-- `peelLams` of a weakened closed term preserves a flexible meta-variable head `m`. -/
theorem peelLams_weakenEmpty_head_mvar : {σ : STy B} → {Γ : List (STy B)} →
    (u : Term constTy [] σ) → (m : MVar B) →
    (sp₀ : Spine constTy (STy.pushArgs σ []) m.ty (STy.retBase σ)) →
    peelLams u = .app (.mvar m) sp₀ →
    ∃ sp', peelLams (weakenEmpty (Γ := Γ) u) = .app (.mvar m) sp' := by
  have hgen : ∀ {σ : STy B} {Δ₁ Δ₂ : List (STy B)} (ρ : Ren Δ₁ Δ₂)
      (u : Term constTy Δ₁ σ) (m : MVar B)
      (sp₀ : Spine constTy (STy.pushArgs σ Δ₁) m.ty (STy.retBase σ)),
      peelLams u = .app (.mvar m) sp₀ →
      ∃ sp', peelLams (rename ρ u) = .app (.mvar m) sp' := by
    intro σ
    induction σ with
    | base b =>
        intro Δ₁ Δ₂ ρ u m sp₀ hu
        simp only [peelLams] at hu
        subst hu
        exact ⟨renameSpine ρ sp₀, rfl⟩
    | arr α β _ ihβ =>
        intro Δ₁ Δ₂ ρ u m sp₀ hu
        cases u with
        | lam body =>
            exact ihβ (Ren.lift ρ) body m sp₀ hu
  intro σ Γ u m sp₀ hu
  exact hgen Ren.empty u m sp₀ hu

end HereditarySubst

/-! ## Section 6: Higher-Order Substitutions and Composition Laws -/

section MetaSubst

variable {B C : Type} {constTy : C → STy B}

/-- A well-typed higher-order substitution mapping each meta-variable `m` to a closed `η`-long
    `β`-normal term of type `m.ty`. -/
abbrev Subst {B C : Type} (constTy : C → STy B) : Type :=
  (m : MVar B) → Term constTy [] m.ty

namespace Subst

/-- The identity higher-order substitution mapping every meta-variable `m` to `etaHead (.mvar m)`. -/
def id (constTy : C → STy B) : Subst constTy :=
  fun m => etaHead (.mvar m)

/-- Update a single meta-variable `m` to a closed term `t : Term constTy [] m.ty` (leaving all
    other meta-variables at `Subst.id`). -/
def single [DecidableEq B] (m : MVar B) (t : Term constTy [] m.ty) : Subst constTy :=
  fun x => if h : x = m then h ▸ t else etaHead (.mvar x)

/-- Override a single meta-variable `m` inside an existing substitution `σ`. -/
def update [DecidableEq B] (σ : Subst constTy) (m : MVar B) (t : Term constTy [] m.ty) :
    Subst constTy :=
  fun x => if h : x = m then h ▸ t else σ x

end Subst

mutual
  /-- Apply a higher-order substitution `σ : Subst constTy` to a term via hereditary normalization. -/
  def applySubst (σ : Subst constTy) {Γ : List (STy B)} {τ : STy B} :
      Term constTy Γ τ → Term constTy Γ τ
    | .lam body => .lam (applySubst σ body)
    | .app (.const c) sp => .app (.const c) (applySubstSpine σ sp)
    | .app (.bvar v) sp => .app (.bvar v) (applySubstSpine σ sp)
    | .app (.mvar m) sp => appTerm (weakenEmpty (σ m)) (applySubstSpine σ sp)

  /-- Apply a higher-order substitution `σ : Subst constTy` across a spine. -/
  def applySubstSpine (σ : Subst constTy) {Γ : List (STy B)} {s : STy B} {b : B} :
      Spine constTy Γ s b → Spine constTy Γ s b
    | .nil => .nil
    | .cons arg rest => .cons (applySubst σ arg) (applySubstSpine σ rest)
end

/-- Composition of higher-order substitutions: `(Subst.comp θ σ) m = applySubst θ (σ m)`. -/
def Subst.comp (θ σ : Subst constTy) : Subst constTy :=
  fun m => applySubst θ (σ m)

mutual
  /-- Higher-order substitution commutes with bound-variable renaming on terms. -/
  theorem applySubst_rename (σ : Subst constTy) {Γ Δ : List (STy B)} {τ : STy B} (ρ : Ren Γ Δ) :
      (t : Term constTy Γ τ) → applySubst σ (rename ρ t) = rename ρ (applySubst σ t)
    | .lam body => congrArg Term.lam (applySubst_rename σ (Ren.lift ρ) body)
    | .app (.const c) sp => congrArg (Term.app (.const c)) (applySubstSpine_rename σ ρ sp)
    | .app (.bvar v) sp => congrArg (Term.app (.bvar (ρ v))) (applySubstSpine_rename σ ρ sp)
    | .app (.mvar m) sp => by
        simp only [rename, Head.rename, applySubst]
        rw [rename_appTerm, rename_weakenEmpty, applySubstSpine_rename σ ρ sp]

  /-- Spine counterpart of `applySubst_rename`. -/
  theorem applySubstSpine_rename (σ : Subst constTy) {Γ Δ : List (STy B)} {s : STy B} {b : B}
      (ρ : Ren Γ Δ) :
      (sp : Spine constTy Γ s b) →
      applySubstSpine σ (renameSpine ρ sp) = renameSpine ρ (applySubstSpine σ sp)
    | .nil => rfl
    | .cons arg rest =>
        congrArg₂ Spine.cons (applySubst_rename σ ρ arg) (applySubstSpine_rename σ ρ rest)
end

/-- Higher-order substitution commutes with `weakenEmpty`. -/
theorem applySubst_weakenEmpty (σ : Subst constTy) {Γ : List (STy B)} {τ : STy B}
    (t : Term constTy [] τ) :
    applySubst σ (weakenEmpty (Γ := Γ) t) = weakenEmpty (applySubst σ t) :=
  applySubst_rename σ Ren.empty t

/-- Higher-order substitution commutes with `wrapLams`. -/
theorem applySubst_wrapLams (σ : Subst constTy) : {s : STy B} → {Γ : List (STy B)} →
    (body : Term constTy (STy.pushArgs s Γ) (.base (STy.retBase s))) →
    applySubst σ (wrapLams body) = wrapLams (applySubst σ body)
  | .base _, _, _ => rfl
  | .arr _ β, _, body => congrArg Term.lam (applySubst_wrapLams (s := β) σ body)

/-- Higher-order substitution commutes with `peelLams`. -/
theorem applySubst_peelLams (σ : Subst constTy) : {s : STy B} → {Γ : List (STy B)} →
    (t : Term constTy Γ s) →
    applySubst σ (peelLams t) = peelLams (applySubst σ t)
  | .base _, _, _ => rfl
  | .arr _ β, _, .lam body => applySubst_peelLams (s := β) σ body

/-- Higher-order substitution commutes with `wrapCtx`. -/
theorem applySubst_wrapCtx (σ : Subst constTy) : {Γ : List (STy B)} → {τ : STy B} →
    (t : Term constTy Γ τ) →
    applySubst σ (wrapCtx t) = wrapCtx (applySubst σ t)
  | [], _, _ => rfl
  | _ :: _, _, t => applySubst_wrapCtx σ (.lam t)

mutual
  /-- Helper: higher-order substitution commutes with `substWith` given commutation with `appα`. -/
  theorem applySubst_substWith (θ : Subst constTy) {α : STy B}
      (happ : ∀ {Γ : List (STy B)} {b : B} (u : Term constTy Γ α) (sp : Spine constTy Γ α b),
        applySubst θ (appTerm u sp) = appTerm (applySubst θ u) (applySubstSpine θ sp))
      {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {τ : STy B} :
      (t : Term constTy Δ τ) → (arg : Term constTy Γ α) →
      applySubst θ (substAt ins t arg) = substAt ins (applySubst θ t) (applySubst θ arg)
    | .lam body, arg => by
        simp only [substAt, substWith, applySubst]
        apply congrArg Term.lam
        have ih := applySubst_substWith θ happ (.there ins) body (rename Ren.shift arg)
        simp only [substAt] at ih
        rw [ih, applySubst_rename]
    | .app (.const c) sp, arg =>
        congrArg (Term.app (.const c)) (applySubstSpine_substWithSpine θ happ ins sp arg)
    | .app (.mvar m) sp, arg => by
        simp only [substAt, substWith, applySubst]
        have h1 := substAt_appTerm ins (weakenEmpty (θ m)) (applySubstSpine θ sp) (applySubst θ arg)
        simp only [substAt, substAtSpine] at h1
        rw [h1]
        have hw := substAt_weakenEmpty ins (θ m) (applySubst θ arg)
        simp only [substAt] at hw
        rw [hw]
        exact congrArg (appTerm (weakenEmpty (θ m)))
          (applySubstSpine_substWithSpine θ happ ins sp arg)
    | .app (.bvar v) sp, arg => by
        have ihsp := applySubstSpine_substWithSpine θ happ ins sp arg
        cases hc : ins.split v with
        | same =>
            change applySubst θ (substWith (hApp constTy α).app ins (.app (.bvar v) sp) arg) =
              substWith (hApp constTy α).app ins
                (.app (.bvar v) (applySubstSpine θ sp)) (applySubst θ arg)
            rw [substWith_bvar_same _ ins v hc, substWith_bvar_same _ ins v hc]
            have h1 := happ arg (substAtSpine ins sp arg)
            exact h1.trans (congrArg (appTerm (applySubst θ arg)) ihsp)
        | other u =>
            change applySubst θ (substWith (hApp constTy α).app ins (.app (.bvar v) sp) arg) =
              substWith (hApp constTy α).app ins
                (.app (.bvar v) (applySubstSpine θ sp)) (applySubst θ arg)
            rw [substWith_bvar_other _ ins v u hc, substWith_bvar_other _ ins v u hc]
            exact congrArg (Term.app (.bvar u)) ihsp
  termination_by t _ => t.wfSize
  decreasing_by all_goals simp [Term.wfSize]

  /-- Spine counterpart of `applySubst_substWith`. -/
  theorem applySubstSpine_substWithSpine (θ : Subst constTy) {α : STy B}
      (happ : ∀ {Γ : List (STy B)} {b : B} (u : Term constTy Γ α) (sp : Spine constTy Γ α b),
        applySubst θ (appTerm u sp) = appTerm (applySubst θ u) (applySubstSpine θ sp))
      {Γ Δ : List (STy B)} (ins : Insert α Γ Δ) {s : STy B} {b : B} :
      (sp : Spine constTy Δ s b) → (arg : Term constTy Γ α) →
      applySubstSpine θ (substAtSpine ins sp arg) =
        substAtSpine ins (applySubstSpine θ sp) (applySubst θ arg)
    | .nil, _ => rfl
    | .cons a rest, arg =>
        congrArg₂ Spine.cons (applySubst_substWith θ happ ins a arg)
          (applySubstSpine_substWithSpine θ happ ins rest arg)
  termination_by sp _ => sp.wfSize
  decreasing_by all_goals (simp [Spine.wfSize]; omega)
end

/-- Higher-order substitution commutes with hereditary application `appTerm`. -/
theorem applySubst_appTerm (θ : Subst constTy) {σ : STy B} : {Γ : List (STy B)} → {b : B} →
    (u : Term constTy Γ σ) → (sp : Spine constTy Γ σ b) →
    applySubst θ (appTerm u sp) = appTerm (applySubst θ u) (applySubstSpine θ sp) := by
  induction σ with
  | base b =>
      intro Γ b' u sp
      cases sp
      rfl
  | arr α β ihα ihβ =>
      intro Γ b u sp
      cases u with
      | lam body =>
          cases sp with
          | cons arg rest =>
              simp only [appTerm_arr, applySubst, applySubstSpine]
              rw [ihβ]
              exact congrArg (fun x => appTerm x (applySubstSpine θ rest))
                (applySubst_substWith θ (fun u' sp' => ihα u' sp') .here body arg)

/-- Higher-order substitution commutes with `substAt`. -/
theorem applySubst_substAt (θ : Subst constTy) {α : STy B} {Γ Δ : List (STy B)}
    (ins : Insert α Γ Δ) {τ : STy B} (t : Term constTy Δ τ) (arg : Term constTy Γ α) :
    applySubst θ (substAt ins t arg) = substAt ins (applySubst θ t) (applySubst θ arg) :=
  applySubst_substWith θ (fun u sp => applySubst_appTerm θ u sp) ins t arg

mutual
  /-- Applying the identity substitution `Subst.id` leaves every term unchanged. -/
  theorem applySubst_id {Γ : List (STy B)} {τ : STy B} :
      (t : Term constTy Γ τ) → applySubst (Subst.id constTy) t = t
    | .lam body => congrArg Term.lam (applySubst_id body)
    | .app (.const c) sp => congrArg (Term.app (.const c)) (applySubstSpine_id sp)
    | .app (.bvar v) sp => congrArg (Term.app (.bvar v)) (applySubstSpine_id sp)
    | .app (.mvar m) sp => by
        simp only [applySubst, Subst.id, weakenEmpty, rename_etaHead, Head.rename]
        rw [appTerm_etaHead, applySubstSpine_id sp]

  /-- Spine counterpart of `applySubst_id`. -/
  theorem applySubstSpine_id {Γ : List (STy B)} {s : STy B} {b : B} :
      (sp : Spine constTy Γ s b) → applySubstSpine (Subst.id constTy) sp = sp
    | .nil => rfl
    | .cons arg rest => congrArg₂ Spine.cons (applySubst_id arg) (applySubstSpine_id rest)
end

mutual
  /-- Higher-order substitution composition law: `applySubst θ (applySubst σ t) = applySubst (θ ∘ σ) t`. -/
  theorem applySubst_comp (θ σ : Subst constTy) {Γ : List (STy B)} {τ : STy B} :
      (t : Term constTy Γ τ) → applySubst θ (applySubst σ t) = applySubst (Subst.comp θ σ) t
    | .lam body => congrArg Term.lam (applySubst_comp θ σ body)
    | .app (.const c) sp => congrArg (Term.app (.const c)) (applySubstSpine_comp θ σ sp)
    | .app (.bvar v) sp => congrArg (Term.app (.bvar v)) (applySubstSpine_comp θ σ sp)
    | .app (.mvar m) sp => by
        simp only [applySubst, Subst.comp]
        rw [applySubst_appTerm, applySubst_weakenEmpty, applySubstSpine_comp θ σ sp]

  /-- Spine counterpart of `applySubst_comp`. -/
  theorem applySubstSpine_comp (θ σ : Subst constTy) {Γ : List (STy B)} {s : STy B} {b : B} :
      (sp : Spine constTy Γ s b) →
      applySubstSpine θ (applySubstSpine σ sp) = applySubstSpine (Subst.comp θ σ) sp
    | .nil => rfl
    | .cons arg rest =>
        congrArg₂ Spine.cons (applySubst_comp θ σ arg) (applySubstSpine_comp θ σ rest)
end

mutual
  /-- Two substitutions agreeing on all free meta-variables of `t` yield equal results on `t`. -/
  theorem applySubst_congr [DecidableEq B] {σ₁ σ₂ : Subst constTy} {Γ : List (STy B)} {τ : STy B} :
      (t : Term constTy Γ τ) → (∀ m ∈ t.fvars, σ₁ m = σ₂ m) →
      applySubst σ₁ t = applySubst σ₂ t
    | .lam body, h => congrArg Term.lam (applySubst_congr body h)
    | .app (.const c) sp, h =>
        congrArg (Term.app (.const c)) (applySubstSpine_congr sp (by
          intro m hm
          exact h m (Finset.mem_union_right _ hm)))
    | .app (.bvar v) sp, h =>
        congrArg (Term.app (.bvar v)) (applySubstSpine_congr sp (by
          intro m hm
          exact h m (Finset.mem_union_right _ hm)))
    | .app (.mvar m) sp, h => by
        simp only [applySubst]
        have hm : σ₁ m = σ₂ m :=
          h m (Finset.mem_union_left _ (Finset.mem_singleton_self m))
        rw [hm]
        exact congrArg (appTerm (weakenEmpty (σ₂ m))) (applySubstSpine_congr sp (by
          intro x hx
          exact h x (Finset.mem_union_right _ hx)))

  /-- Spine counterpart of `applySubst_congr`. -/
  theorem applySubstSpine_congr [DecidableEq B] {σ₁ σ₂ : Subst constTy}
      {Γ : List (STy B)} {s : STy B} {b : B} :
      (sp : Spine constTy Γ s b) → (∀ m ∈ sp.fvars, σ₁ m = σ₂ m) →
      applySubstSpine σ₁ sp = applySubstSpine σ₂ sp
    | .nil, _ => rfl
    | .cons arg rest, h =>
        congrArg₂ Spine.cons
          (applySubst_congr arg (fun m hm => h m (Finset.mem_union_left _ hm)))
          (applySubstSpine_congr rest (fun m hm => h m (Finset.mem_union_right _ hm)))
end

/-- Applying any substitution `θ` to an `η`-expanded bound variable leaves it unchanged. -/
theorem applySubst_etaHead_bvar (θ : Subst constTy) {Γ : List (STy B)} {τ : STy B}
    (v : BVar Γ τ) :
    applySubst θ (etaHead (constTy := constTy) (.bvar v)) = etaHead (.bvar v) := by
  classical
  calc
    applySubst θ (etaHead (.bvar v)) = applySubst (Subst.id constTy) (etaHead (.bvar v)) :=
      applySubst_congr _ (fun m hm => by simp [fvars_etaHead_bvar] at hm)
    _ = etaHead (.bvar v) := applySubst_id _

/-- Applying any substitution `θ` distributes through `ctxSpine`. -/
theorem applySubstSpine_ctxSpine (θ : Subst constTy) {Γ : List (STy B)} :
    {Δ : List (STy B)} → {τ : STy B} → {b : B} →
    (ρ : Ren Γ Δ) → (sp : Spine constTy Δ τ b) →
    applySubstSpine θ (ctxSpine ρ sp) = ctxSpine ρ (applySubstSpine θ sp) := by
  induction Γ with
  | nil => intro Δ τ b ρ sp; rfl
  | cons _ Γ' ih =>
      intro Δ τ b ρ sp
      change applySubstSpine θ (ctxSpine (Γ := Γ') (Ren.comp ρ Ren.shift)
        (.cons (etaHead (.bvar (ρ .here))) sp)) = _
      rw [ih (Ren.comp ρ Ren.shift) (.cons (etaHead (.bvar (ρ .here))) sp)]
      simp only [applySubstSpine, applySubst_etaHead_bvar]
      rfl

/-- Push `applySubst θ` through an `etaBuild` continuation. -/
theorem applySubst_etaBuild (θ : Subst constTy) {Δ : List (STy B)} : {γ : STy B} →
    (f g : ∀ {Δ'}, Ren Δ Δ' → Spine constTy Δ' γ (STy.retBase γ) →
      Term constTy Δ' (.base (STy.retBase γ))) →
    (hfg : ∀ {Δ'} (ρ : Ren Δ Δ') sp, applySubst θ (f ρ sp) = g ρ (applySubstSpine θ sp)) →
    applySubst θ (etaBuild f) = etaBuild g
  | .base _, f, g, hfg => by
      simp only [etaBuild]
      exact hfg Ren.id .nil
  | .arr α β, f, g, hfg => by
      simp only [etaBuild, applySubst]
      apply congrArg Term.lam
      refine applySubst_etaBuild θ (γ := β) _ _ (fun ρ sp => ?_)
      have h1 := hfg (Ren.comp ρ Ren.shift)
        (.cons (etaBuild (γ := α) (fun ρ' sp' => .app (.bvar (ρ' (ρ .here))) sp')) sp)
      refine h1.trans ?_
      have harg :
          applySubst θ (etaBuild (constTy := constTy) (γ := α)
            (fun ρ' sp' => .app (.bvar (ρ' (ρ .here))) sp')) =
          etaBuild (constTy := constTy) (γ := α)
            (fun ρ' sp' => .app (.bvar (ρ' (ρ .here))) sp') :=
        applySubst_etaHead_bvar θ (ρ .here)
      change g (Ren.comp ρ Ren.shift)
        (.cons (applySubst θ (etaBuild (γ := α)
          (fun ρ' sp' => .app (.bvar (ρ' (ρ .here))) sp'))) (applySubstSpine θ sp)) = _
      rw [harg]
      rfl

/-- Fundamental lifting identity for Huet's Imitation/Projection fresh meta-variables:
    if `θ ⟨id, ctxArr Γ γ⟩ = wrapCtx e`, then `applySubst θ (mvarCtxTerm id Γ γ) = e`. -/
theorem applySubst_mvarCtxTerm (θ : Subst constTy) (id : Nat) (Γ : List (STy B)) (γ : STy B)
    (e : Term constTy Γ γ) (hθ : θ ⟨id, STy.ctxArr Γ γ⟩ = wrapCtx e) :
    applySubst θ (mvarCtxTerm id Γ γ) = e := by
  unfold mvarCtxTerm
  rw [applySubst_etaBuild θ _ (fun ρ sp => appTerm (rename ρ e) sp) (fun ρ sp => by
    simp only [applySubst, hθ, applySubstSpine_ctxSpine]
    exact appTerm_weakenEmpty_wrapCtx_ctxSpine e ρ (applySubstSpine θ sp))]
  exact etaBuild_appTerm_rename e

mutual
  /-- Free meta-variables of `applySubst σ t` are contained in `t.fvars.biUnion (fun m => (σ m).fvars)`. -/
  theorem fvars_applySubst_subset [DecidableEq B] (σ : Subst constTy)
      {Γ : List (STy B)} {τ : STy B} :
      (t : Term constTy Γ τ) →
      (applySubst σ t).fvars ⊆ t.fvars.biUnion (fun m => (σ m).fvars)
    | .lam body => fvars_applySubst_subset σ body
    | .app (.const c) sp => by
        simp only [applySubst, Term.fvars, Head.fvars, Finset.empty_union]
        exact fvars_applySubstSpine_subset σ sp
    | .app (.bvar v) sp => by
        simp only [applySubst, Term.fvars, Head.fvars, Finset.empty_union]
        exact fvars_applySubstSpine_subset σ sp
    | .app (.mvar m) sp => by
        simp only [applySubst, Term.fvars, Head.fvars]
        intro x hx
        have h1 := fvars_appTerm_subset (weakenEmpty (σ m)) (applySubstSpine σ sp) hx
        rcases Finset.mem_union.mp h1 with hm | hsp
        · rw [weakenEmpty, fvars_rename] at hm
          exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_union_left _ (Finset.mem_singleton_self m), hm⟩
        · have h2 := fvars_applySubstSpine_subset σ sp hsp
          rcases Finset.mem_biUnion.mp h2 with ⟨y, hy, hxy⟩
          exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_union_right _ hy, hxy⟩

  /-- Spine counterpart of `fvars_applySubst_subset`. -/
  theorem fvars_applySubstSpine_subset [DecidableEq B] (σ : Subst constTy)
      {Γ : List (STy B)} {s : STy B} {b : B} :
      (sp : Spine constTy Γ s b) →
      (applySubstSpine σ sp).fvars ⊆ sp.fvars.biUnion (fun m => (σ m).fvars)
    | .nil => by simp [applySubstSpine, Spine.fvars]
    | .cons arg rest => by
        simp only [applySubstSpine, Spine.fvars]
        intro x hx
        rcases Finset.mem_union.mp hx with ha | hr
        · have h1 := fvars_applySubst_subset σ arg ha
          rcases Finset.mem_biUnion.mp h1 with ⟨y, hy, hxy⟩
          exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_union_left _ hy, hxy⟩
        · have h2 := fvars_applySubstSpine_subset σ rest hr
          rcases Finset.mem_biUnion.mp h2 with ⟨y, hy, hxy⟩
          exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_union_right _ hy, hxy⟩
end

/-- Applying a single-variable substitution `Subst.single m u` leaves all free meta-variables
    inside `(t.fvars.erase m) ∪ u.fvars`. -/
theorem fvars_applySubst_single_subset [DecidableEq B] (m : MVar B) (u : Term constTy [] m.ty)
    {Γ : List (STy B)} {τ : STy B} (t : Term constTy Γ τ) :
    (applySubst (Subst.single m u) t).fvars ⊆ t.fvars.erase m ∪ u.fvars := by
  intro x hx
  have h1 := fvars_applySubst_subset (Subst.single m u) t hx
  rcases Finset.mem_biUnion.mp h1 with ⟨y, hy, hxy⟩
  unfold Subst.single at hxy
  by_cases hym : y = m
  · subst hym
    simp only [dite_true] at hxy
    exact Finset.mem_union_right _ hxy
  · simp only [hym, dite_false] at hxy
    rw [fvars_etaHead, Head.fvars] at hxy
    have hxy' : x = y := Finset.mem_singleton.mp hxy
    subst hxy'
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hym, hy⟩)

end MetaSubst

/-! ## Section 7: Disagreement Systems, Unifiers, and Flex–Flex Trivial Solvability -/

section DisagreementAndFlexFlex

variable {B C : Type} {constTy : C → STy B}

/-- A closed higher-order unification equation `lhs =?= rhs` at an arbitrary simple type `ty`. -/
structure EqPair {B C : Type} (constTy : C → STy B) : Type where
  -- Common simple type of both sides.
  ty : STy B
  -- Left-hand closed `η`-long `β`-normal term.
  lhs : Term constTy [] ty
  -- Right-hand closed `η`-long `β`-normal term.
  rhs : Term constTy [] ty

/-- A scoped base-type disagreement pair `Γ ⊢ lhs =?= rhs : base` obtained by peeling shared
    leading `λ`-binders. -/
structure BaseEq {B C : Type} (constTy : C → STy B) : Type where
  -- Shared bound-variable prefix context `Γ`.
  ctx : List (STy B)
  -- Common atomic base type `base : B`.
  base : B
  -- Left-hand atomic term in context `ctx`.
  lhs : Term constTy ctx (.base base)
  -- Right-hand atomic term in context `ctx`.
  rhs : Term constTy ctx (.base base)

/-- Convert a closed `EqPair` into its canonical binder-peeled `BaseEq`. -/
def EqPair.toBaseEq (e : EqPair constTy) : BaseEq constTy :=
  ⟨STy.pushArgs e.ty [], STy.retBase e.ty, peelLams e.lhs, peelLams e.rhs⟩

/-- Convert a `BaseEq` back into a closed `EqPair` by `λ`-abstracting its context `ctx`. -/
def BaseEq.toEqPair (e : BaseEq constTy) : EqPair constTy :=
  ⟨STy.ctxArr e.ctx (.base e.base), wrapCtx e.lhs, wrapCtx e.rhs⟩

/-- A finite disagreement system (list of scoped base-type equations). -/
abbrev DisagreementSet {B C : Type} (constTy : C → STy B) : Type :=
  List (BaseEq constTy)

/-- A higher-order substitution `σ` unifies a disagreement system `E` if it equates both sides of
    every equation in `E` under hereditary `β`-normalization. -/
def IsUnifier (σ : Subst constTy) (E : DisagreementSet constTy) : Prop :=
  ∀ eq ∈ E, applySubst σ eq.lhs = applySubst σ eq.rhs

/-- A higher-order substitution `σ` unifies a list of closed `EqPair`s. -/
def IsUnifierPairs (σ : Subst constTy) (P : List (EqPair constTy)) : Prop :=
  ∀ e ∈ P, applySubst σ e.lhs = applySubst σ e.rhs

/-- Unifying closed `EqPair`s is equivalent to unifying their binder-peeled `BaseEq`s. -/
theorem isUnifierPairs_iff_toBaseEq (σ : Subst constTy) (P : List (EqPair constTy)) :
    IsUnifierPairs σ P ↔ IsUnifier σ (P.map EqPair.toBaseEq) := by
  constructor
  · intro h eq heq
    rcases List.mem_map.mp heq with ⟨e, he, rfl⟩
    simp only [EqPair.toBaseEq, applySubst_peelLams]
    exact congrArg peelLams (h e he)
  · intro h e he
    have hpeel := h e.toBaseEq (List.mem_map.mpr ⟨e, he, rfl⟩)
    simp only [EqPair.toBaseEq, applySubst_peelLams] at hpeel
    have hwrap := congrArg wrapLams hpeel
    simpa [wrapLams_peelLams] using hwrap

/-- Free meta-variables occurring in a single `BaseEq`. -/
def BaseEq.fvars [DecidableEq B] (eq : BaseEq constTy) : Finset (MVar B) :=
  eq.lhs.fvars ∪ eq.rhs.fvars

/-- Free meta-variables occurring anywhere in a disagreement system `E`. -/
def fvarsEqs [DecidableEq B] : DisagreementSet constTy → Finset (MVar B)
  | [] => ∅
  | eq :: rest => eq.fvars ∪ fvarsEqs rest

/-- Membership in `fvarsEqs E` is equivalent to membership in some equation's `fvars`. -/
theorem mem_fvarsEqs [DecidableEq B] {E : DisagreementSet constTy} {m : MVar B} :
    m ∈ fvarsEqs E ↔ ∃ eq ∈ E, m ∈ eq.fvars := by
  induction E with
  | nil => simp [fvarsEqs]
  | cons eq rest ih =>
      simp only [fvarsEqs, Finset.mem_union, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨eq', hmem, hm⟩)
        · exact ⟨eq, Or.inl rfl, h⟩
        · exact ⟨eq', Or.inr hmem, hm⟩
      · rintro ⟨eq', rfl | hmem, hm⟩
        · exact Or.inl hm
        · exact Or.inr ⟨eq', hmem, hm⟩

/-- Total syntactic size of a disagreement system `E`. -/
def eqsSize : DisagreementSet constTy → Nat
  | [] => 0
  | eq :: rest => eq.lhs.termSize + eq.rhs.termSize + eqsSize rest

/-- `eqsSize` is additive over list append. -/
theorem eqsSize_append (E₁ E₂ : DisagreementSet constTy) :
    eqsSize (E₁ ++ E₂) = eqsSize E₁ + eqsSize E₂ := by
  induction E₁ with
  | nil => simp [eqsSize]
  | cons eq rest ih => simp [eqsSize, ih]; omega

/-- Apply a substitution `σ` to every equation in a disagreement system `E`. -/
def applySubstEqs (σ : Subst constTy) (E : DisagreementSet constTy) : DisagreementSet constTy :=
  E.map (fun eq => ⟨eq.ctx, eq.base, applySubst σ eq.lhs, applySubst σ eq.rhs⟩)

/-- `θ` unifies `applySubstEqs σ E` if and only if `Subst.comp θ σ` unifies `E`. -/
theorem isUnifier_applySubstEqs_iff (θ σ : Subst constTy) (E : DisagreementSet constTy) :
    IsUnifier θ (applySubstEqs σ E) ↔ IsUnifier (Subst.comp θ σ) E := by
  constructor
  · intro h eq heq
    have h1 := h ⟨eq.ctx, eq.base, applySubst σ eq.lhs, applySubst σ eq.rhs⟩
      (List.mem_map.mpr ⟨eq, heq, rfl⟩)
    simpa [applySubst_comp] using h1
  · intro h eq' heq'
    rcases List.mem_map.mp heq' with ⟨eq, heq, rfl⟩
    simpa [applySubst_comp] using h eq heq

/-- Instantiation preorder on a set `V` of meta-variables: `σ` is at least as general as `τ` on `V`. -/
def MoreGeneralOn (V : Finset (MVar B)) (σ τ : Subst constTy) : Prop :=
  ∃ ρ : Subst constTy, ∀ m ∈ V, applySubst ρ (σ m) = τ m

/-- `MoreGeneralOn` is reflexive. -/
theorem MoreGeneralOn.refl (V : Finset (MVar B)) (σ : Subst constTy) :
    MoreGeneralOn V σ σ :=
  ⟨Subst.id constTy, fun m _ => applySubst_id (σ m)⟩

/-- `MoreGeneralOn` is transitive. -/
theorem MoreGeneralOn.trans {V : Finset (MVar B)} {σ₁ σ₂ σ₃ : Subst constTy}
    (h₁₂ : MoreGeneralOn V σ₁ σ₂) (h₂₃ : MoreGeneralOn V σ₂ σ₃) :
    MoreGeneralOn V σ₁ σ₃ := by
  rcases h₁₂ with ⟨ρ₁, h₁⟩
  rcases h₂₃ with ⟨ρ₂, h₂⟩
  refine ⟨Subst.comp ρ₂ ρ₁, fun m hm => ?_⟩
  rw [← applySubst_comp, h₁ m hm, h₂ m hm]

/-- Predicate stating that a base-type term has a flexible (meta-variable) head. -/
def Term.isFlexHead {Γ : List (STy B)} {b : B} : Term constTy Γ (.base b) → Bool
  | .app h _ => h.isFlex

/-- Predicate stating that a base-type equation is flexible–flexible (both heads are meta-variables). -/
def IsFlexFlexEq (eq : BaseEq constTy) : Prop :=
  eq.lhs.isFlexHead = true ∧ eq.rhs.isFlexHead = true

/-- Predicate stating that every equation in a disagreement system `E` is flexible–flexible. -/
def IsFlexFlex (E : DisagreementSet constTy) : Prop :=
  ∀ eq ∈ E, IsFlexFlexEq eq

/-- Build the constant function `λx₁…xₙ. c` of any type `τ` returning a closed base term `c`. -/
def constFuncTerm {τ : STy B} (c : Term constTy [] (.base (STy.retBase τ))) :
    Term constTy [] τ :=
  wrapLams (weakenEmpty c)

/-- Applying a weakened constant function `constFuncTerm c` to ANY spine yields `weakenEmpty c`. -/
theorem appTerm_weakenEmpty_constFuncTerm : {σ : STy B} → {Γ : List (STy B)} → {b : B} →
    (hb : STy.retBase σ = b) →
    (c : Term constTy [] (.base b)) →
    (sp : Spine constTy Γ σ b) →
    appTerm (weakenEmpty (constFuncTerm (hb.symm ▸ c))) sp = weakenEmpty c := by
  have hwrap_ren : ∀ (s : STy B) {Δ₁ Δ₂ : List (STy B)} (ρ : Ren Δ₁ Δ₂)
      (d : Term constTy [] (.base (STy.retBase s))),
      rename ρ (wrapLams (Γ := Δ₁) (σ := s) (weakenEmpty d)) =
        wrapLams (Γ := Δ₂) (σ := s) (weakenEmpty d) := by
    intro s
    induction s with
    | base _ =>
        intro Δ₁ Δ₂ ρ d
        exact rename_weakenEmpty ρ d
    | arr _ s₂ _ ihs₂ =>
        intro Δ₁ Δ₂ ρ d
        exact congrArg Term.lam (ihs₂ (Ren.lift ρ) d)
  have hgen : ∀ (σ : STy B) {Γ : List (STy B)} {b : B}
      (hb : STy.retBase σ = b)
      (c : Term constTy [] (.base b))
      (sp : Spine constTy Γ σ b),
      appTerm (wrapLams (Γ := Γ) (σ := σ) (weakenEmpty (hb.symm ▸ c))) sp = weakenEmpty c := by
    intro σ
    induction σ with
    | base b₀ =>
        intro Γ b hb c sp
        cases hb
        cases sp
        rfl
    | arr α β _ ihβ =>
        intro Γ b hb c sp
        cases sp with
        | cons arg rest =>
            change appTerm (substAt .here
              (wrapLams (Γ := α :: Γ) (σ := β) (weakenEmpty (hb.symm ▸ c))) arg) rest =
              weakenEmpty c
            have hwk : wrapLams (Γ := α :: Γ) (σ := β) (weakenEmpty (hb.symm ▸ c)) =
                rename (Insert.here (α := α)).weaken
                  (wrapLams (Γ := Γ) (σ := β) (weakenEmpty (hb.symm ▸ c))) :=
              (hwrap_ren β Insert.here.weaken (hb.symm ▸ c)).symm
            rw [hwk, substAt_weaken]
            exact ihβ hb c rest
  intro σ Γ b hb c sp
  have hwrap_wk : weakenEmpty (Γ := Γ) (constFuncTerm (hb.symm ▸ c)) =
      wrapLams (Γ := Γ) (σ := σ) (weakenEmpty (hb.symm ▸ c)) :=
    hwrap_ren σ Ren.empty (hb.symm ▸ c)
  rw [hwrap_wk]
  exact hgen σ hb c sp

/-- Ground constant-function substitution mapping every meta-variable `F : α₁ → … → αₙ → b` to
    `λx₁…xₙ. baseConst b`. -/
def flexFlexConstSubst (baseConst : ∀ b : B, { c : C // constTy c = .base b }) : Subst constTy :=
  fun m =>
    let k := baseConst (STy.retBase m.ty)
    constFuncTerm (.app (k.2 ▸ Head.const k.1) .nil)

/-- **Huet's Flexible–Flexible Trivial Solvability Lemma (Ground Constant Form):**
    Given a constant `c_b : b` for each base type `b : B`, every finite system of purely
    flexible–flexible equations `F(ū) =?= G(v̄)` is unconditionally unifiable by instantiating
    every meta-variable `F : α₁ → … → αₙ → b` to `λx₁…xₙ. c_b`. -/
theorem flexFlex_unifiable_const
    (baseConst : ∀ b : B, { c : C // constTy c = .base b })
    (E : DisagreementSet constTy) (hff : IsFlexFlex E) :
    IsUnifier (flexFlexConstSubst baseConst) E := by
  intro eq heq
  rcases hff eq heq with ⟨hl, hr⟩
  rcases eq with ⟨ctx, b, lhs, rhs⟩
  cases lhs with
  | app h₁ sp₁ =>
      cases rhs with
      | app h₂ sp₂ =>
          cases h₁ with
          | const _ => simp [Term.isFlexHead, Head.isFlex, Head.isRigid] at hl
          | bvar _ => simp [Term.isFlexHead, Head.isFlex, Head.isRigid] at hl
          | mvar m₁ =>
              cases h₂ with
              | const _ => simp [Term.isFlexHead, Head.isFlex, Head.isRigid] at hr
              | bvar _ => simp [Term.isFlexHead, Head.isFlex, Head.isRigid] at hr
              | mvar m₂ =>
                  simp only [applySubst, flexFlexConstSubst]
                  have hb₁ : STy.retBase m₁.ty = b := sp₁.retBase_eq
                  have hb₂ : STy.retBase m₂.ty = b := sp₂.retBase_eq
                  let cb : Term constTy [] (.base b) :=
                    Term.app ((baseConst b).2 ▸ Head.const (baseConst b).1) .nil
                  have hc₁ : constFuncTerm (τ := m₁.ty)
                      (Term.app ((baseConst (STy.retBase m₁.ty)).2 ▸
                        Head.const (baseConst (STy.retBase m₁.ty)).1) .nil) =
                      constFuncTerm (τ := m₁.ty) (hb₁.symm ▸ cb) := by
                    cases hb₁; rfl
                  have hc₂ : constFuncTerm (τ := m₂.ty)
                      (Term.app ((baseConst (STy.retBase m₂.ty)).2 ▸
                        Head.const (baseConst (STy.retBase m₂.ty)).1) .nil) =
                      constFuncTerm (τ := m₂.ty) (hb₂.symm ▸ cb) := by
                    cases hb₂; rfl
                  rw [hc₁, hc₂,
                      appTerm_weakenEmpty_constFuncTerm hb₁ cb _,
                      appTerm_weakenEmpty_constFuncTerm hb₂ cb _]

/-- Constant-function substitution mapping every meta-variable `F : α₁ → … → αₙ → b` to
    `λx₁…xₙ. H_{freshId, b}` (requires zero signature constants!). -/
def flexFlexMVarSubst (freshId : Nat) : Subst constTy :=
  fun m => constFuncTerm (.app (.mvar ⟨freshId, .base (STy.retBase m.ty)⟩) .nil)

/-- **Huet's Flexible–Flexible Trivial Solvability Lemma (Unconditional Signature-Free Form):**
    Even over an empty constant signature, every finite system of purely flexible–flexible
    equations is unconditionally unifiable by mapping every meta-variable `F : α₁ → … → αₙ → b`
    to the constant function `λx₁…xₙ. H_b`. -/
theorem flexFlex_unifiable_unconditional (freshId : Nat)
    (E : DisagreementSet constTy) (hff : IsFlexFlex E) :
    IsUnifier (flexFlexMVarSubst freshId) E := by
  intro eq heq
  rcases hff eq heq with ⟨hl, hr⟩
  rcases eq with ⟨ctx, b, lhs, rhs⟩
  cases lhs with
  | app h₁ sp₁ =>
      cases rhs with
      | app h₂ sp₂ =>
          cases h₁ with
          | const _ => simp [Term.isFlexHead, Head.isFlex, Head.isRigid] at hl
          | bvar _ => simp [Term.isFlexHead, Head.isFlex, Head.isRigid] at hl
          | mvar m₁ =>
              cases h₂ with
              | const _ => simp [Term.isFlexHead, Head.isFlex, Head.isRigid] at hr
              | bvar _ => simp [Term.isFlexHead, Head.isFlex, Head.isRigid] at hr
              | mvar m₂ =>
                  simp only [applySubst, flexFlexMVarSubst]
                  have hb₁ : STy.retBase m₁.ty = b := sp₁.retBase_eq
                  have hb₂ : STy.retBase m₂.ty = b := sp₂.retBase_eq
                  let mb : Term constTy [] (.base b) :=
                    Term.app (Head.mvar ⟨freshId, .base b⟩) .nil
                  have hc₁ : constFuncTerm (τ := m₁.ty)
                      (Term.app (Head.mvar ⟨freshId, .base (STy.retBase m₁.ty)⟩) .nil) =
                      constFuncTerm (τ := m₁.ty) (hb₁.symm ▸ mb) := by
                    cases hb₁; rfl
                  have hc₂ : constFuncTerm (τ := m₂.ty)
                      (Term.app (Head.mvar ⟨freshId, .base (STy.retBase m₂.ty)⟩) .nil) =
                      constFuncTerm (τ := m₂.ty) (hb₂.symm ▸ mb) := by
                    cases hb₂; rfl
                  rw [hc₁, hc₂,
                      appTerm_weakenEmpty_constFuncTerm hb₁ mb _,
                      appTerm_weakenEmpty_constFuncTerm hb₂ mb _]

end DisagreementAndFlexFlex

end PNP.Huet75SimplyTypedRigidFlexCore
