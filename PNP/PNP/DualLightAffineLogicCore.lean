/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Dual Light Affine Logic (`DLAL`): Dual-Context Syntax, Typing, and Subject Reduction

This module formalizes the core dual-context term calculus, typing discipline, pure untyped
lambda-calculus erasure, and small-step reduction semantics of **Dual Light Affine Logic (`DLAL`)**
following Baillot & Terui (*LICS 2004* / *Information & Computation* 207(1):41-62, 2009,
*"Light types for polynomial time computation in lambda calculus"*).

## Architectural Overview

1. **Stratified `DLALType` Grammar (`Section 1`):**
   Types are built from type variables `tvar`, linear implications `A ⊸ B` (`lolli`), intuitionistic
   non-linear implications `A ⇒ B` (`imp`), paragraph modalities `§A` (`para`), and impredicative
   universal quantification `∀α. A` (`forallTy`). Derived encodings recover `1`, `A ⊗ B`, `!A`,
   finite alphabets `FinDLAL n`, and Church binary/unary types without primitive product or sum terms.
2. **Dual-Context `DLALTerm` & Pure λ-Erasure (`Section 2`):**
   Terms carry two orthogonal de Bruijn namespaces: an intuitionistic zone `Γ` (`lamImp`, `appImp`,
   and `.inl k` captures inside `para`) and an affine linear zone `Δ` (`var`, `lamLin`, `appLin`,
   and `.inr u` arguments inside `para`). Direct erasure `toPureLam` maps `DLALTerm` to untyped
   de Bruijn lambda terms `PureLam`, collapsing type abstractions and paragraph boundaries so that
   `betaForall` and `betaParaPara` are pure syntactic identities while `betaLin` and `betaImp` map
   to ordinary β-reduction. A lightweight `MarkedLam` retains explicit `§`-box markers for
   stratified term inspection.
3. **Renaming, Linear/Intuitionistic Substitution, & Box Merging (`Section 3`):**
   Establishes choice-free algebraic identities for type substitution `tySubstTerm`, linear
   renaming `renLin` and substitution `substLin`, intuitionistic renaming `renImp` and
   substitution `substImp`, and paragraph box flattening `paraMergeLin`.
4. **Dual-Context Affine Typing (`Section 4`):**
   `HasDLALType Γ Δ t A` enforces affine single-use invariants (`occLin k t ≤ 1`) in `Δ` and
   unrestricted intuitionistic sharing/weakening in `Γ` via `hasDLALType_renImp`, while blocking
   depth-0 dereliction from `Γ`.
5. **Cut Elimination (`DLALStep`), Subject Reduction, & Depth Stratification (`Section 5`):**
   Defines the 4 reduction rules (`betaForall`, `betaLin`, `betaImp`, `betaParaPara`) with zero
   commuting conversions, proving exact type preservation (`dlalStep_preserves_typing`), box-depth
   non-increase (`dlalStep_preserves_boxDepth`), and pure λ-simulation (`toPureLam_steps`).

## Connections & Prior Art

Substructural dual-context light logic builds on Girard's Light Linear Logic (*IC* 1998),
Asperti-Roversi's Intuitionistic Light Affine Logic (*TOCL* 2002), Lafont's Soft Linear Logic
(*TCS* 2004), Girard-Scedrov-Scott's Bounded Linear Logic (*TCS* 1992), Hofmann's LFPL
(*LICS* 1999 / *IC* 2003), and Baillot-Terui's `DLAL` (*LICS* 2004 / *I&C* 2009). In mechanized
proof theory, this formalization follows the concrete de Bruijn style of Heraud & Nowak
(*ITP* 2011, Coq `bellantonicook`) and Laurent's Coq `Yalla` linear-logic library.
-/

set_option autoImplicit false

namespace PNP.DualLightAffineLogic

/-! ## Section 1: Stratified `DLALType` Syntax & Type Substitution -/

/-- Second-order types of Dual Light Affine Logic (`DLAL`):
`tvar` (type variable), `lolli` (`A ⊸ B`), `imp` (`A ⇒ B`), `para` (`§A`), and `forallTy`
(`∀α. A`). -/
inductive DLALType : Type
  | tvar (idx : Nat)
  | lolli (dom cod : DLALType)
  | imp (dom cod : DLALType)
  | para (inner : DLALType)
  | forallTy (body : DLALType)
  deriving DecidableEq, Repr

/-- Iterated paragraph modality `§^d A`. -/
def paraIter : Nat → DLALType → DLALType
  | 0, A => A
  | d + 1, A => .para (paraIter d A)

/-- Impredicative multiplicative unit `1 := ∀α. α ⊸ α`. -/
def oneDLALTy : DLALType :=
  .forallTy (.lolli (.tvar 0) (.tvar 0))

/-- Lift a type-variable renaming across `c` `∀`-binders. -/
def liftTyRen (c : Nat) (ξ : Nat → Nat) (x : Nat) : Nat :=
  if x < c then x else ξ (x - c) + c

/-- Rename free type variables in `A` according to `ξ`. -/
def renTy (ξ : Nat → Nat) : DLALType → DLALType
  | .tvar i => .tvar (ξ i)
  | .lolli A B => .lolli (renTy ξ A) (renTy ξ B)
  | .imp A B => .imp (renTy ξ A) (renTy ξ B)
  | .para A => .para (renTy ξ A)
  | .forallTy A => .forallTy (renTy (liftTyRen 1 ξ) A)

/-- Shift all free type variables up by `1` (used when entering `∀`). -/
def tyShift (A : DLALType) : DLALType :=
  renTy Nat.succ A

/-- Impredicative multiplicative tensor `A ⊗ B := ∀α. (A ⊸ B ⊸ α) ⊸ α`. -/
def tensorDLALTy (A B : DLALType) : DLALType :=
  .forallTy (.lolli (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0))) (.tvar 0))

/-- Impredicative exponential `!A := ∀β. (A ⇒ β) ⊸ β`. -/
def bangDLALTy (A : DLALType) : DLALType :=
  .forallTy (.lolli (.imp (tyShift A) (.tvar 0)) (.tvar 0))

private def lolliChainTy (A : DLALType) : Nat → DLALType
  | 0 => A
  | n + 1 => .lolli A (lolliChainTy A n)

/-- Impredicative `n`-ary linear Church selector `FinDLAL n := ∀α. α ⊸ ... ⊸ α` (`n` arguments),
inhabiting finite values in affine logic via weakening. -/
def finDLALTy (n : Nat) : DLALType :=
  .forallTy (lolliChainTy (.tvar 0) n)

/-- 3-symbol tape alphabet type `SymDLAL := FinDLAL 3`. -/
def symDLALTy : DLALType :=
  finDLALTy 3

/-- Lift a type substitution `σ` under one `∀`-binder. -/
def liftTySubst (σ : Nat → DLALType) : Nat → DLALType
  | 0 => .tvar 0
  | n + 1 => tyShift (σ n)

/-- Capture-avoiding parallel type substitution `substTy σ A`. -/
def substTy (σ : Nat → DLALType) : DLALType → DLALType
  | .tvar i => σ i
  | .lolli A B => .lolli (substTy σ A) (substTy σ B)
  | .imp A B => .imp (substTy σ A) (substTy σ B)
  | .para A => .para (substTy σ A)
  | .forallTy A => .forallTy (substTy (liftTySubst σ) A)

/-- Instantiate the top bound type variable of `A` with `B`: `A[B/0]`. -/
def substTyTop (B A : DLALType) : DLALType :=
  substTy (fun | 0 => B | n + 1 => .tvar n) A

private theorem congrArg2 {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

/-- Identity simplification for `liftTyRen`. -/
@[simp] theorem liftTyRen_id (c : Nat) : liftTyRen c id = id := by
  funext x
  simp only [liftTyRen, id_eq]
  split <;> omega

/-- Extensionality for `renTy`. -/
theorem renTy_congr {ξ₁ ξ₂ : Nat → Nat} (h : ∀ x, ξ₁ x = ξ₂ x) :
    ∀ A : DLALType, renTy ξ₁ A = renTy ξ₂ A
  | .tvar i => congrArg DLALType.tvar (h i)
  | .lolli A B => congrArg2 DLALType.lolli (renTy_congr h A) (renTy_congr h B)
  | .imp A B => congrArg2 DLALType.imp (renTy_congr h A) (renTy_congr h B)
  | .para A => congrArg DLALType.para (renTy_congr h A)
  | .forallTy A =>
      congrArg DLALType.forallTy
        (renTy_congr (fun x => by simp only [liftTyRen]; split <;> simp [h]) A)

/-- Identity renaming leaves every `DLALType` invariant. -/
@[simp] theorem renTy_id : ∀ A : DLALType, renTy id A = A
  | .tvar _ => rfl
  | .lolli A B => by simp [renTy, renTy_id A, renTy_id B]
  | .imp A B => by simp [renTy, renTy_id A, renTy_id B]
  | .para A => by simp [renTy, renTy_id A]
  | .forallTy A => by simp [renTy, liftTyRen_id, renTy_id A]

/-- Composition law for `renTy`. -/
theorem renTy_comp (ξ₁ ξ₂ : Nat → Nat) :
    ∀ A : DLALType, renTy ξ₁ (renTy ξ₂ A) = renTy (fun x => ξ₁ (ξ₂ x)) A
  | .tvar _ => rfl
  | .lolli A B => by simp [renTy, renTy_comp ξ₁ ξ₂ A, renTy_comp ξ₁ ξ₂ B]
  | .imp A B => by simp [renTy, renTy_comp ξ₁ ξ₂ A, renTy_comp ξ₁ ξ₂ B]
  | .para A => by simp [renTy, renTy_comp ξ₁ ξ₂ A]
  | .forallTy A => by
      simp only [renTy]
      rw [renTy_comp]
      refine congrArg DLALType.forallTy (renTy_congr (fun x => ?_) A)
      simp only [liftTyRen]
      by_cases hx : x < 1
      · simp [hx]
      · have h1 : ¬ (ξ₂ (x - 1) + 1 < 1) := by omega
        simp [hx, h1]

/-- Extensionality for `substTy`. -/
theorem substTy_congr {σ₁ σ₂ : Nat → DLALType} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ A : DLALType, substTy σ₁ A = substTy σ₂ A
  | .tvar i => h i
  | .lolli A B => congrArg2 DLALType.lolli (substTy_congr h A) (substTy_congr h B)
  | .imp A B => congrArg2 DLALType.imp (substTy_congr h A) (substTy_congr h B)
  | .para A => congrArg DLALType.para (substTy_congr h A)
  | .forallTy A =>
      congrArg DLALType.forallTy
        (substTy_congr (σ₁ := liftTySubst σ₁) (σ₂ := liftTySubst σ₂)
          (fun x => by cases x with | zero => rfl | succ n => exact congrArg tyShift (h n)) A)

/-- Variable-identity substitution leaves every `DLALType` invariant. -/
@[simp] theorem substTy_id : ∀ A : DLALType, substTy DLALType.tvar A = A
  | .tvar _ => rfl
  | .lolli A B => by simp [substTy, substTy_id A, substTy_id B]
  | .imp A B => by simp [substTy, substTy_id A, substTy_id B]
  | .para A => by simp [substTy, substTy_id A]
  | .forallTy A => by
      refine congrArg DLALType.forallTy ?_
      have hlift : substTy (liftTySubst DLALType.tvar) A = substTy DLALType.tvar A :=
        substTy_congr (fun x => by cases x <;> rfl) A
      exact hlift.trans (substTy_id A)

/-- Expressing `renTy` as a type-variable `substTy`. -/
theorem renTy_eq_substTy (ξ : Nat → Nat) :
    ∀ A : DLALType, renTy ξ A = substTy (fun x => .tvar (ξ x)) A
  | .tvar _ => rfl
  | .lolli A B => by simp [renTy, substTy, renTy_eq_substTy ξ A, renTy_eq_substTy ξ B]
  | .imp A B => by simp [renTy, substTy, renTy_eq_substTy ξ A, renTy_eq_substTy ξ B]
  | .para A => by simp [renTy, substTy, renTy_eq_substTy ξ A]
  | .forallTy A => by
      refine congrArg DLALType.forallTy ?_
      refine (renTy_eq_substTy (liftTyRen 1 ξ) A).trans
        (substTy_congr (σ₁ := fun x => .tvar (liftTyRen 1 ξ x))
          (σ₂ := liftTySubst (fun x => .tvar (ξ x))) (fun x => ?_) A)
      cases x with
      | zero => rfl
      | succ n => simp [liftTyRen, liftTySubst, tyShift, renTy]

/-- Composition of `substTy` after `renTy`. -/
theorem substTy_renTy (σ : Nat → DLALType) (ξ : Nat → Nat) :
    ∀ A : DLALType, substTy σ (renTy ξ A) = substTy (fun x => σ (ξ x)) A
  | .tvar _ => rfl
  | .lolli A B => by simp [renTy, substTy, substTy_renTy σ ξ A, substTy_renTy σ ξ B]
  | .imp A B => by simp [renTy, substTy, substTy_renTy σ ξ A, substTy_renTy σ ξ B]
  | .para A => by simp [renTy, substTy, substTy_renTy σ ξ A]
  | .forallTy A => by
      refine congrArg DLALType.forallTy ?_
      refine (substTy_renTy (liftTySubst σ) (liftTyRen 1 ξ) A).trans
        (substTy_congr (σ₂ := liftTySubst (fun x => σ (ξ x))) (fun x => ?_) A)
      cases x with
      | zero => rfl
      | succ n => simp [liftTyRen, liftTySubst]

/-- Composition of `renTy` after `substTy`. -/
theorem renTy_substTy (ξ : Nat → Nat) (σ : Nat → DLALType) :
    ∀ A : DLALType, renTy ξ (substTy σ A) = substTy (fun x => renTy ξ (σ x)) A
  | .tvar _ => rfl
  | .lolli A B => by simp [renTy, substTy, renTy_substTy ξ σ A, renTy_substTy ξ σ B]
  | .imp A B => by simp [renTy, substTy, renTy_substTy ξ σ A, renTy_substTy ξ σ B]
  | .para A => by simp [renTy, substTy, renTy_substTy ξ σ A]
  | .forallTy A => by
      refine congrArg DLALType.forallTy ?_
      refine (renTy_substTy (liftTyRen 1 ξ) (liftTySubst σ) A).trans
        (substTy_congr (σ₂ := liftTySubst (fun x => renTy ξ (σ x))) (fun x => ?_) A)
      cases x with
      | zero => rfl
      | succ n =>
          simp only [liftTySubst, tyShift, renTy_comp]
          exact renTy_congr (fun y => by simp [liftTyRen]) (σ n)

/-- Parallel composition law for `substTy`. -/
theorem substTy_comp (σ₁ σ₂ : Nat → DLALType) :
    ∀ A : DLALType, substTy σ₁ (substTy σ₂ A) = substTy (fun x => substTy σ₁ (σ₂ x)) A
  | .tvar _ => rfl
  | .lolli A B => by simp [substTy, substTy_comp σ₁ σ₂ A, substTy_comp σ₁ σ₂ B]
  | .imp A B => by simp [substTy, substTy_comp σ₁ σ₂ A, substTy_comp σ₁ σ₂ B]
  | .para A => by simp [substTy, substTy_comp σ₁ σ₂ A]
  | .forallTy A => by
      refine congrArg DLALType.forallTy ?_
      refine (substTy_comp (liftTySubst σ₁) (liftTySubst σ₂) A).trans
        (substTy_congr (σ₂ := liftTySubst (fun x => substTy σ₁ (σ₂ x))) (fun x => ?_) A)
      cases x with
      | zero => rfl
      | succ n => simp [liftTySubst, tyShift, substTy_renTy, renTy_substTy]

/-- Canceling `tyShift` by top instantiation `substTyTop`. -/
theorem substTyTop_tyShift (B A : DLALType) :
    substTyTop B (tyShift A) = A := by
  unfold substTyTop tyShift
  rw [substTy_renTy]
  exact substTy_id A

/-- Distributing `substTy σ` over `substTyTop B A`. -/
theorem substTy_substTyTop (σ : Nat → DLALType) (B A : DLALType) :
    substTy σ (substTyTop B A) = substTyTop (substTy σ B) (substTy (liftTySubst σ) A) := by
  unfold substTyTop
  rw [substTy_comp, substTy_comp]
  refine substTy_congr (fun x => ?_) A
  cases x with
  | zero => rfl
  | succ n =>
      simp only [liftTySubst, tyShift, substTy_renTy]
      exact ((substTy_congr (fun _ => rfl) (σ n)).trans (substTy_id (σ n))).symm

/-- Distributing `renTy ξ` over `substTyTop B A`. -/
theorem renTy_substTyTop (ξ : Nat → Nat) (B A : DLALType) :
    renTy ξ (substTyTop B A) = substTyTop (renTy ξ B) (renTy (liftTyRen 1 ξ) A) := by
  rw [renTy_eq_substTy, substTy_substTyTop]
  refine congrArg2 substTyTop (renTy_eq_substTy ξ B).symm ?_
  rw [renTy_eq_substTy]
  exact substTy_congr (fun x => by cases x <;> simp [liftTySubst, liftTyRen, tyShift, renTy]) A

/-- Type renaming commutes with `paraIter`. -/
@[simp] theorem renTy_paraIter (ξ : Nat → Nat) :
    ∀ d A, renTy ξ (paraIter d A) = paraIter d (renTy ξ A)
  | 0, _ => rfl
  | d + 1, A => congrArg DLALType.para (renTy_paraIter ξ d A)

/-- Type substitution commutes with `paraIter`. -/
@[simp] theorem substTy_paraIter (σ : Nat → DLALType) :
    ∀ d A, substTy σ (paraIter d A) = paraIter d (substTy σ A)
  | 0, _ => rfl
  | d + 1, A => congrArg DLALType.para (substTy_paraIter σ d A)

/-- Type renaming commutes with `lolliChainTy`. -/
@[simp] theorem renTy_lolliChain (ξ : Nat → Nat) (A : DLALType) :
    ∀ n, renTy ξ (lolliChainTy A n) = lolliChainTy (renTy ξ A) n
  | 0 => rfl
  | n + 1 => congrArg2 DLALType.lolli rfl (renTy_lolliChain ξ A n)

/-- `finDLALTy` is closed under type renaming. -/
@[simp] theorem renTy_finDLALTy (ξ : Nat → Nat) (n : Nat) :
    renTy ξ (finDLALTy n) = finDLALTy n := by
  simp [finDLALTy, renTy, liftTyRen]

/-- Type substitution commutes with `lolliChainTy`. -/
@[simp] theorem substTy_lolliChain (σ : Nat → DLALType) (A : DLALType) :
    ∀ n, substTy σ (lolliChainTy A n) = lolliChainTy (substTy σ A) n
  | 0 => rfl
  | n + 1 => congrArg2 DLALType.lolli rfl (substTy_lolliChain σ A n)

/-- `finDLALTy` is closed under type substitution. -/
@[simp] theorem substTy_finDLALTy (σ : Nat → DLALType) (n : Nat) :
    substTy σ (finDLALTy n) = finDLALTy n := by
  simp [finDLALTy, substTy, liftTySubst]

/-- `symDLALTy` is closed under type renaming. -/
@[simp] theorem renTy_symDLALTy (ξ : Nat → Nat) : renTy ξ symDLALTy = symDLALTy :=
  renTy_finDLALTy ξ 3

/-- `symDLALTy` is closed under type substitution. -/
@[simp] theorem substTy_symDLALTy (σ : Nat → DLALType) : substTy σ symDLALTy = symDLALTy :=
  substTy_finDLALTy σ 3

/-- `oneDLALTy` is closed under type renaming. -/
@[simp] theorem renTy_oneDLALTy (ξ : Nat → Nat) : renTy ξ oneDLALTy = oneDLALTy := by
  simp [oneDLALTy, renTy, liftTyRen]

/-- `oneDLALTy` is closed under type substitution. -/
@[simp] theorem substTy_oneDLALTy (σ : Nat → DLALType) : substTy σ oneDLALTy = oneDLALTy := by
  simp [oneDLALTy, substTy, liftTySubst]

/-! ## Section 2: `DLALTerm` AST, Measures, Scopes, & Pure λ-Erasure -/

/-- Terms of Dual Light Affine Logic (`DLAL`) with two orthogonal de Bruijn zones:
linear/affine variables (`var idx`) and intuitionistic variables (`lamImp`, `appImp`, `.inl k` in
`para`). -/
inductive DLALTerm : Type
  | var (idx : Nat)
  | lamLin (ty : DLALType) (body : DLALTerm)
  | appLin (fn arg : DLALTerm)
  | lamImp (ty : DLALType) (body : DLALTerm)
  | appImp (fn : DLALTerm) (impSrc : Option Nat) (arg : DLALTerm)
  | para (args : List (Sum Nat DLALTerm)) (body : DLALTerm)
  | tLam (body : DLALTerm)
  | tApp (fn : DLALTerm) (argTy : DLALType)
  deriving Repr

section TermInduct
set_option linter.defProp false in
mutual
  private def dlalIndGo {P : DLALTerm → Prop} {Pargs : List (Sum Nat DLALTerm) → Prop}
      (hvar : ∀ i, P (.var i)) (hlamLin : ∀ A b, P b → P (.lamLin A b))
      (happLin : ∀ f a, P f → P a → P (.appLin f a)) (hlamImp : ∀ A b, P b → P (.lamImp A b))
      (happImp : ∀ f impSrc a, P f → P a → P (.appImp f impSrc a))
      (hpara : ∀ args b, Pargs args → P b → P (.para args b))
      (htLam : ∀ b, P b → P (.tLam b)) (htApp : ∀ f B, P f → P (.tApp f B))
      (hnil : Pargs []) (hconsInl : ∀ k as, Pargs as → Pargs (.inl k :: as))
      (hconsInr : ∀ u as, P u → Pargs as → Pargs (.inr u :: as)) :
      ∀ t : DLALTerm, P t
    | .var i => hvar i
    | .lamLin A b => hlamLin A b (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp
        hnil hconsInl hconsInr b)
    | .appLin f a => happLin f a
        (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr f)
        (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr a)
    | .lamImp A b => hlamImp A b (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp
        hnil hconsInl hconsInr b)
    | .appImp f impSrc a => happImp f impSrc a
        (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr f)
        (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr a)
    | .para args b => hpara args b
        (dlalIndGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr args)
        (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr b)
    | .tLam b => htLam b (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp
        hnil hconsInl hconsInr b)
    | .tApp f B => htApp f B (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp
        hnil hconsInl hconsInr f)

  private def dlalIndGoArgs {P : DLALTerm → Prop} {Pargs : List (Sum Nat DLALTerm) → Prop}
      (hvar : ∀ i, P (.var i)) (hlamLin : ∀ A b, P b → P (.lamLin A b))
      (happLin : ∀ f a, P f → P a → P (.appLin f a)) (hlamImp : ∀ A b, P b → P (.lamImp A b))
      (happImp : ∀ f impSrc a, P f → P a → P (.appImp f impSrc a))
      (hpara : ∀ args b, Pargs args → P b → P (.para args b))
      (htLam : ∀ b, P b → P (.tLam b)) (htApp : ∀ f B, P f → P (.tApp f B))
      (hnil : Pargs []) (hconsInl : ∀ k as, Pargs as → Pargs (.inl k :: as))
      (hconsInr : ∀ u as, P u → Pargs as → Pargs (.inr u :: as)) :
      ∀ as : List (Sum Nat DLALTerm), Pargs as
    | [] => hnil
    | .inl k :: as => hconsInl k as
        (dlalIndGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr as)
    | .inr u :: as => hconsInr u as
        (dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr u)
        (dlalIndGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr as)
end
end TermInduct

/-- Mutual structural induction principle for `DLALTerm` and `List (Sum Nat DLALTerm)`. -/
theorem dlalTerm_inductWithArgs
    {P : DLALTerm → Prop} {Pargs : List (Sum Nat DLALTerm) → Prop}
    (hvar : ∀ i, P (.var i))
    (hlamLin : ∀ A b, P b → P (.lamLin A b))
    (happLin : ∀ f a, P f → P a → P (.appLin f a))
    (hlamImp : ∀ A b, P b → P (.lamImp A b))
    (happImp : ∀ f impSrc a, P f → P a → P (.appImp f impSrc a))
    (hpara : ∀ args b, Pargs args → P b → P (.para args b))
    (htLam : ∀ b, P b → P (.tLam b))
    (htApp : ∀ f B, P f → P (.tApp f B))
    (hnil : Pargs [])
    (hconsInl : ∀ k as, Pargs as → Pargs (.inl k :: as))
    (hconsInr : ∀ u as, P u → Pargs as → Pargs (.inr u :: as)) :
    (∀ t, P t) ∧ (∀ as, Pargs as) :=
  ⟨dlalIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr,
   dlalIndGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr⟩

mutual
  /-- Boolean syntactic equality on `DLALTerm`. -/
  def beqTerm : DLALTerm → DLALTerm → Bool
    | .var i₁, .var i₂ => i₁ == i₂
    | .lamLin A₁ b₁, .lamLin A₂ b₂ => decide (A₁ = A₂) && beqTerm b₁ b₂
    | .appLin f₁ a₁, .appLin f₂ a₂ => beqTerm f₁ f₂ && beqTerm a₁ a₂
    | .lamImp A₁ b₁, .lamImp A₂ b₂ => decide (A₁ = A₂) && beqTerm b₁ b₂
    | .appImp f₁ s₁ a₁, .appImp f₂ s₂ a₂ =>
        decide (s₁ = s₂) && beqTerm f₁ f₂ && beqTerm a₁ a₂
    | .para as₁ b₁, .para as₂ b₂ => beqArgs as₁ as₂ && beqTerm b₁ b₂
    | .tLam b₁, .tLam b₂ => beqTerm b₁ b₂
    | .tApp f₁ B₁, .tApp f₂ B₂ => decide (B₁ = B₂) && beqTerm f₁ f₂
    | _, _ => false

  /-- Boolean equality on `List (Sum Nat DLALTerm)`. -/
  def beqArgs : List (Sum Nat DLALTerm) → List (Sum Nat DLALTerm) → Bool
    | [], [] => true
    | .inl k₁ :: as₁, .inl k₂ :: as₂ => (k₁ == k₂) && beqArgs as₁ as₂
    | .inr u₁ :: as₁, .inr u₂ :: as₂ => beqTerm u₁ u₂ && beqArgs as₁ as₂
    | _, _ => false
end

private theorem beqTerm_refl_all :
    (∀ t, beqTerm t t = true) ∧ (∀ as, beqArgs as as = true) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros
  · simp [beqTerm]
  · simp [beqTerm, *]
  · simp [beqTerm, *]
  · simp [beqTerm, *]
  · simp [beqTerm, *]
  · simp [beqTerm, *]
  · simp [beqTerm, *]
  · simp [beqTerm, *]
  · rfl
  · simp [beqArgs, *]
  · simp [beqArgs, *]

private theorem beqTerm_sound_all :
    (∀ t₁ t₂, beqTerm t₁ t₂ = true → t₁ = t₂) ∧
    (∀ as₁ as₂, beqArgs as₁ as₂ = true → as₁ = as₂) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i t₂ h; cases t₂ <;> simp_all [beqTerm]
  · intro A₁ b₁ ih t₂ h; cases t₂ with
    | lamLin A₂ b₂ =>
        simp only [beqTerm, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1, ih b₂ h.2]
    | _ => simp [beqTerm] at h
  · intro f₁ a₁ ihf iha t₂ h; cases t₂ with
    | appLin f₂ a₂ =>
        simp only [beqTerm, Bool.and_eq_true] at h
        rw [ihf f₂ h.1, iha a₂ h.2]
    | _ => simp [beqTerm] at h
  · intro A₁ b₁ ih t₂ h; cases t₂ with
    | lamImp A₂ b₂ =>
        simp only [beqTerm, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1, ih b₂ h.2]
    | _ => simp [beqTerm] at h
  · intro f₁ s₁ a₁ ihf iha t₂ h; cases t₂ with
    | appImp f₂ s₂ a₂ =>
        simp only [beqTerm, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1.1, ihf f₂ h.1.2, iha a₂ h.2]
    | _ => simp [beqTerm] at h
  · intro as₁ b₁ ihas ihb t₂ h; cases t₂ with
    | para as₂ b₂ =>
        simp only [beqTerm, Bool.and_eq_true] at h
        rw [ihas as₂ h.1, ihb b₂ h.2]
    | _ => simp [beqTerm] at h
  · intro b₁ ih t₂ h; cases t₂ with
    | tLam b₂ => exact congrArg DLALTerm.tLam (ih b₂ h)
    | _ => simp [beqTerm] at h
  · intro f₁ B₁ ih t₂ h; cases t₂ with
    | tApp f₂ B₂ =>
        simp only [beqTerm, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1, ih f₂ h.2]
    | _ => simp [beqTerm] at h
  · intro as₂ h; cases as₂ <;> simp [beqArgs] at h ⊢
  · intro k₁ as₁ ihas as₂ h; cases as₂ with
    | cons x as₂ => cases x with
      | inl k₂ =>
          simp only [beqArgs, Bool.and_eq_true, beq_iff_eq] at h
          rw [h.1, ihas as₂ h.2]
      | inr _ => simp [beqArgs] at h
    | nil => simp [beqArgs] at h
  · intro u₁ as₁ ihu ihas as₂ h; cases as₂ with
    | cons x as₂ => cases x with
      | inl _ => simp [beqArgs] at h
      | inr u₂ =>
          simp only [beqArgs, Bool.and_eq_true] at h
          rw [ihu u₂ h.1, ihas as₂ h.2]
    | nil => simp [beqArgs] at h

instance : DecidableEq DLALTerm := fun t₁ t₂ =>
  if h : beqTerm t₁ t₂ = true then isTrue (beqTerm_sound_all.1 t₁ t₂ h)
  else isFalse fun heq => by subst heq; exact h (beqTerm_refl_all.1 t₁)

/-- `BEq` equality compatibility for `DLALTerm`. -/
@[simp] theorem beqTerm_eq_true (t₁ t₂ : DLALTerm) : beqTerm t₁ t₂ = true ↔ t₁ = t₂ :=
  ⟨beqTerm_sound_all.1 t₁ t₂, fun h => h ▸ beqTerm_refl_all.1 t₁⟩

mutual
  /-- Full syntactic AST size of `t` (counting `1` per constructor and `1` per `para` `.inl` slot). -/
  def fullSize : DLALTerm → Nat
    | .var _ => 1
    | .lamLin _ b => 1 + fullSize b
    | .appLin f a => 1 + fullSize f + fullSize a
    | .lamImp _ b => 1 + fullSize b
    | .appImp f _ a => 1 + fullSize f + fullSize a
    | .para args b => 1 + fullSizeArgs args + fullSize b
    | .tLam b => 1 + fullSize b
    | .tApp f _ => 1 + fullSize f

  /-- Full syntactic size contribution of a `para` argument list. -/
  def fullSizeArgs : List (Sum Nat DLALTerm) → Nat
    | [] => 0
    | .inl _ :: as => 1 + fullSizeArgs as
    | .inr u :: as => fullSize u + fullSizeArgs as
end

/-- `fullSize` is always at least `1`. -/
@[simp] theorem fullSize_pos (t : DLALTerm) : 1 ≤ fullSize t := by
  cases t <;> simp [fullSize] <;> omega

/-- Append additivity of `fullSizeArgs`. -/
@[simp] theorem fullSizeArgs_append (as₁ as₂ : List (Sum Nat DLALTerm)) :
    fullSizeArgs (as₁ ++ as₂) = fullSizeArgs as₁ + fullSizeArgs as₂ := by
  induction as₁ with
  | nil => simp [fullSizeArgs]
  | cons x as₁ ih => cases x <;> simp [fullSizeArgs, ih] <;> omega

mutual
  /-- Depth-`0` size of `t`: counts outermost non-modal constructors and `para` `.inr` spines,
  excluding `appImp` arguments and `para` bodies (which live at depth `≥ 1`). -/
  def size0 : DLALTerm → Nat
    | .var _ => 1
    | .lamLin _ b => 1 + size0 b
    | .appLin f a => 1 + size0 f + size0 a
    | .lamImp _ b => 1 + size0 b
    | .appImp f _ _ => 1 + size0 f
    | .para args _ => 1 + size0Args args
    | .tLam b => 1 + size0 b
    | .tApp f _ => 1 + size0 f

  /-- Depth-`0` size of `para` argument spines (counting `0` for intuitionistic captures). -/
  def size0Args : List (Sum Nat DLALTerm) → Nat
    | [] => 0
    | .inl _ :: as => size0Args as
    | .inr u :: as => size0 u + size0Args as
end

/-- `size0` is always at least `1`. -/
@[simp] theorem size0_pos (t : DLALTerm) : 1 ≤ size0 t := by
  cases t <;> simp [size0] <;> omega

/-- Depth-`0` size is bounded above by full syntactic size. -/
@[simp] theorem size0_le_fullSize : ∀ t : DLALTerm, size0 t ≤ fullSize t :=
  (dlalTerm_inductWithArgs (P := fun t => size0 t ≤ fullSize t)
    (Pargs := fun as => size0Args as ≤ fullSizeArgs as)
    (fun _ => Nat.le_refl _)
    (fun _ _ ih => by simp [size0, fullSize]; omega)
    (fun _ _ ihf iha => by simp [size0, fullSize]; omega)
    (fun _ _ ih => by simp [size0, fullSize]; omega)
    (fun _ _ _ ihf _ => by simp [size0, fullSize]; omega)
    (fun _ _ iha _ => by simp [size0, fullSize]; omega)
    (fun _ ih => by simp [size0, fullSize]; omega)
    (fun _ _ ih => by simp [size0, fullSize]; omega)
    (Nat.le_refl _) (fun _ _ ih => by simp [size0Args, fullSizeArgs]; omega)
    (fun _ _ ihu iha => by simp [size0Args, fullSizeArgs]; omega)).1

/-- Append additivity of `size0Args`. -/
@[simp] theorem size0Args_append (as₁ as₂ : List (Sum Nat DLALTerm)) :
    size0Args (as₁ ++ as₂) = size0Args as₁ + size0Args as₂ := by
  induction as₁ with
  | nil => simp [size0Args]
  | cons x as₁ ih => cases x <;> simp [size0Args, ih] <;> omega

mutual
  /-- Modal stratification depth `boxDepth t`: `appImp` arguments and `para` bodies both increment
  depth by `1` (`!`-argument promotion and `§`-box promotion). -/
  def boxDepth : DLALTerm → Nat
    | .var _ => 0
    | .lamLin _ b => boxDepth b
    | .appLin f a => max (boxDepth f) (boxDepth a)
    | .lamImp _ b => boxDepth b
    | .appImp f _ a => max (boxDepth f) (boxDepth a + 1)
    | .para args b => max (boxDepthArgs args) (boxDepth b + 1)
    | .tLam b => boxDepth b
    | .tApp f _ => boxDepth f

  /-- Modal depth across `para` argument lists. -/
  def boxDepthArgs : List (Sum Nat DLALTerm) → Nat
    | [] => 0
    | .inl _ :: as => boxDepthArgs as
    | .inr u :: as => max (boxDepth u) (boxDepthArgs as)
end

/-- `boxDepthArgs` distributes over list append via `max`. -/
@[simp] theorem boxDepthArgs_append (as₁ as₂ : List (Sum Nat DLALTerm)) :
    boxDepthArgs (as₁ ++ as₂) = max (boxDepthArgs as₁) (boxDepthArgs as₂) := by
  induction as₁ with
  | nil => simp [boxDepthArgs]
  | cons x as₁ ih =>
      cases x with
      | inl _ => simp [boxDepthArgs, ih]
      | inr u => simp [boxDepthArgs, ih, Nat.max_assoc]

mutual
  /-- Linear variable occurrence count at de Bruijn index `x` (only at the current depth, not
  crossing sealed `appImp` arguments or `para` bodies). -/
  def occLin (x : Nat) : DLALTerm → Nat
    | .var i => if x == i then 1 else 0
    | .lamLin _ b => occLin (x + 1) b
    | .appLin f a => occLin x f + occLin x a
    | .lamImp _ b => occLin x b
    | .appImp f _ _ => occLin x f
    | .para args _ => occLinArgs x args
    | .tLam b => occLin x b
    | .tApp f _ => occLin x f

  /-- Linear variable occurrence count across `para` argument lists. -/
  def occLinArgs (x : Nat) : List (Sum Nat DLALTerm) → Nat
    | [] => 0
    | .inl _ :: as => occLinArgs x as
    | .inr u :: as => occLin x u + occLinArgs x as
end

/-- Append additivity of `occLinArgs`. -/
@[simp] theorem occLinArgs_append (x : Nat) (as₁ as₂ : List (Sum Nat DLALTerm)) :
    occLinArgs x (as₁ ++ as₂) = occLinArgs x as₁ + occLinArgs x as₂ := by
  induction as₁ with
  | nil => simp [occLinArgs]
  | cons e as₁ ih => cases e <;> simp [occLinArgs, ih] <;> omega

mutual
  /-- Boolean check that every free linear variable of `t` has index `< k` (recursively sealed
  inside `appImp` args at `k=0/1` and `para` bodies at `args.length`). -/
  def linScoped (k : Nat) : DLALTerm → Bool
    | .var i => decide (i < k)
    | .lamLin _ b => linScoped (k + 1) b
    | .appLin f a => linScoped k f && linScoped k a
    | .lamImp _ b => linScoped k b
    | .appImp f impSrc a => linScoped k f && linScoped (if impSrc.isSome then 1 else 0) a
    | .para args b => linScopedArgs k args && linScoped args.length b
    | .tLam b => linScoped k b
    | .tApp f _ => linScoped k f

  /-- Linear scope check for `para` argument lists. -/
  def linScopedArgs (k : Nat) : List (Sum Nat DLALTerm) → Bool
    | [] => true
    | .inl _ :: as => linScopedArgs k as
    | .inr u :: as => linScoped k u && linScopedArgs k as
end

/-- `linScopedArgs` distributes over list append via `&&`. -/
@[simp] theorem linScopedArgs_append (k : Nat) (as₁ as₂ : List (Sum Nat DLALTerm)) :
    linScopedArgs k (as₁ ++ as₂) = (linScopedArgs k as₁ && linScopedArgs k as₂) := by
  induction as₁ with
  | nil => simp [linScopedArgs]
  | cons e as₁ ih =>
      cases e with
      | inl _ => simp [linScopedArgs, ih]
      | inr u => simp [linScopedArgs, ih, Bool.and_assoc]

mutual
  /-- Boolean check that every free intuitionistic variable of `t` has index `< k` (recursively
  requiring `appImp` args and `para` bodies to have no free intuitionistic variables `impScoped 0`). -/
  def impScoped (k : Nat) : DLALTerm → Bool
    | .var _ => true
    | .lamLin _ b => impScoped k b
    | .appLin f a => impScoped k f && impScoped k a
    | .lamImp _ b => impScoped (k + 1) b
    | .appImp f impSrc a =>
        impScoped k f &&
        (match impSrc with | none => true | some j => decide (j < k)) &&
        impScoped 0 a
    | .para args b => impScopedArgs k args && impScoped 0 b
    | .tLam b => impScoped k b
    | .tApp f _ => impScoped k f

  /-- Intuitionistic scope check for `para` argument lists. -/
  def impScopedArgs (k : Nat) : List (Sum Nat DLALTerm) → Bool
    | [] => true
    | .inl j :: as => decide (j < k) && impScopedArgs k as
    | .inr u :: as => impScoped k u && impScopedArgs k as
end

/-- `impScopedArgs` distributes over list append via `&&`. -/
@[simp] theorem impScopedArgs_append (k : Nat) (as₁ as₂ : List (Sum Nat DLALTerm)) :
    impScopedArgs k (as₁ ++ as₂) = (impScopedArgs k as₁ && impScopedArgs k as₂) := by
  induction as₁ with
  | nil => simp [impScopedArgs]
  | cons e as₁ ih =>
      cases e with
      | inl _ => simp [impScopedArgs, ih, Bool.and_assoc]
      | inr u => simp [impScopedArgs, ih, Bool.and_assoc]

/-- Pure untyped de Bruijn lambda terms (`x | λx. M | M N`) used as the erasure target of `DLAL`. -/
inductive PureLam : Type
  | var (idx : Nat)
  | lam (body : PureLam)
  | app (fn arg : PureLam)
  deriving DecidableEq, Repr

/-- Pure lambda terms augmented with explicit `§` paragraph box markers
(`M, N ::= x | λx.M | MN | §[...]`). -/
inductive MarkedLam : Type
  | var (idx : Nat)
  | lamLin (body : MarkedLam)
  | appLin (fn arg : MarkedLam)
  | lamImp (body : MarkedLam)
  | appImp (fn : MarkedLam) (impSrc : Option Nat) (arg : MarkedLam)
  | para (args : List (Sum Nat MarkedLam)) (body : MarkedLam)
  deriving Repr

mutual
  /-- Erase type annotations from `DLALTerm` while retaining explicit `§` box markers. -/
  def toMarkedLam : DLALTerm → MarkedLam
    | .var i => .var i
    | .lamLin _ b => .lamLin (toMarkedLam b)
    | .appLin f a => .appLin (toMarkedLam f) (toMarkedLam a)
    | .lamImp _ b => .lamImp (toMarkedLam b)
    | .appImp f s a => .appImp (toMarkedLam f) s (toMarkedLam a)
    | .para args b => .para (toMarkedArgs args) (toMarkedLam b)
    | .tLam b => toMarkedLam b
    | .tApp f _ => toMarkedLam f

  /-- Erase type annotations from `para` argument lists. -/
  def toMarkedArgs : List (Sum Nat DLALTerm) → List (Sum Nat MarkedLam)
    | [] => []
    | .inl k :: as => .inl k :: toMarkedArgs as
    | .inr u :: as => .inr (toMarkedLam u) :: toMarkedArgs as
end

/-- Lift a pure de Bruijn renaming under `c` binders. -/
def PureLam.liftRen (c : Nat) (ρ : Nat → Nat) (x : Nat) : Nat :=
  if x < c then x else ρ (x - c) + c

/-- Rename free variables in `PureLam`. -/
def PureLam.ren (ρ : Nat → Nat) : PureLam → PureLam
  | .var i => .var (ρ i)
  | .lam b => .lam (b.ren (PureLam.liftRen 1 ρ))
  | .app f a => .app (f.ren ρ) (a.ren ρ)

/-- Lift a pure de Bruijn substitution under `k` binders. -/
def PureLam.liftSubst (k : Nat) (σ : Nat → PureLam) (x : Nat) : PureLam :=
  if x < k then .var x else (σ (x - k)).ren (· + k)

/-- Simultaneous capture-avoiding substitution on `PureLam`. -/
def PureLam.subst (σ : Nat → PureLam) : PureLam → PureLam
  | .var i => σ i
  | .lam b => .lam (b.subst (PureLam.liftSubst 1 σ))
  | .app f a => .app (f.subst σ) (a.subst σ)

/-- Top-level single-variable substitution `b[a/0]` on `PureLam`. -/
def PureLam.subst0 (a b : PureLam) : PureLam :=
  b.subst (fun | 0 => a | n + 1 => .var n)

/-- One-step full β-reduction on `PureLam`. -/
inductive PureBeta : PureLam → PureLam → Prop
  | beta (b a : PureLam) : PureBeta (.app (.lam b) a) (PureLam.subst0 a b)
  | lam {b b' : PureLam} : PureBeta b b' → PureBeta (.lam b) (.lam b')
  | appL {f f' a : PureLam} : PureBeta f f' → PureBeta (.app f a) (.app f' a)
  | appR {f a a' : PureLam} : PureBeta a a' → PureBeta (.app f a) (.app f a')

/-- Reflexive-transitive closure of a step relation. -/
inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (x : α) : Star R x x
  | head {x y z : α} : R x y → Star R y z → Star R x z

/-- Transitivity of `Star`. -/
theorem Star.trans {α : Type} {R : α → α → Prop} {x y z : α}
    (h1 : Star R x y) (h2 : Star R y z) : Star R x z := by
  induction h1 with
  | refl => exact h2
  | head h _ ih => exact .head h (ih h2)

/-- Single step inside `Star`. -/
theorem Star.single {α : Type} {R : α → α → Prop} {x y : α} (h : R x y) : Star R x y :=
  .head h (.refl y)

/-- Multi-step β-reduction on `PureLam`. -/
abbrev PureBetaSteps := Star PureBeta

mutual
  /-- Pure untyped λ-calculus erasure `toPureLamEnv γEnv δEnv t`, translating dual contexts into a
  single untyped de Bruijn environment by substituting `para` frames directly. -/
  def toPureLamEnv (γEnv δEnv : Nat → PureLam) : DLALTerm → PureLam
    | .var i => δEnv i
    | .lamLin _ b =>
        .lam (toPureLamEnv (fun x => (γEnv x).ren Nat.succ)
          (fun | 0 => .var 0 | n + 1 => (δEnv n).ren Nat.succ) b)
    | .appLin f a => .app (toPureLamEnv γEnv δEnv f) (toPureLamEnv γEnv δEnv a)
    | .lamImp _ b =>
        .lam (toPureLamEnv (fun | 0 => .var 0 | n + 1 => (γEnv n).ren Nat.succ)
          (fun x => (δEnv x).ren Nat.succ) b)
    | .appImp f impSrc a =>
        .app (toPureLamEnv γEnv δEnv f)
          (toPureLamEnv PureLam.var
            (fun | 0 => match impSrc with | none => .var 0 | some k => γEnv k
                 | n + 1 => .var n) a)
    | .para args b => toPureLamEnv PureLam.var (fun i => toPureParaLookup γEnv δEnv args i) b
    | .tLam b => toPureLamEnv γEnv δEnv b
    | .tApp f _ => toPureLamEnv γEnv δEnv f

  /-- Lookup helper mapping a `para`-body linear index `i` to the corresponding `PureLam`
  argument. -/
  def toPureParaLookup (γEnv δEnv : Nat → PureLam) :
      List (Sum Nat DLALTerm) → Nat → PureLam
    | [], i => .var i
    | .inl k :: _, 0 => γEnv k
    | .inr u :: _, 0 => toPureLamEnv γEnv δEnv u
    | _ :: as, i + 1 => toPureParaLookup γEnv δEnv as i
end

/-- Closed/canonical pure untyped λ-erasure `toPureLam t` mapping `DLAL` terms to `PureLam`. -/
def toPureLam (t : DLALTerm) : PureLam :=
  toPureLamEnv PureLam.var PureLam.var t

/-! ## Section 3: Linear, Intuitionistic, & Type Substitutions -/

/-- Lift a variable renaming across `c` bound slots. -/
def liftRen (c : Nat) (ρ : Nat → Nat) (x : Nat) : Nat :=
  if x < c then x else ρ (x - c) + c

/-- Lifting a renaming across `0` slots is the identity. -/
@[simp] theorem liftRen_zero (ρ : Nat → Nat) : liftRen 0 ρ = ρ := by
  funext x; simp [liftRen]

/-- Lifting the identity renaming leaves `id` unchanged. -/
@[simp] theorem liftRen_id (c : Nat) : liftRen c id = id := by
  funext x; simp only [liftRen, id_eq]; split <;> omega

/-- Nested `liftRen` collapses by adding binder counts. -/
theorem liftRen_add (a b : Nat) (ρ : Nat → Nat) :
    liftRen a (liftRen b ρ) = liftRen (a + b) ρ := by
  funext x
  simp only [liftRen]
  by_cases ha : x < a
  · simp [ha, show x < a + b by omega]
  · by_cases hb : x - a < b
    · simp [ha, hb, show x < a + b by omega]; omega
    · have hc : ¬ x < a + b := by omega
      have heq : x - a - b = x - (a + b) := by omega
      simp [ha, hb, hc, heq]; omega

mutual
  /-- Rename linear variables (`Δ`) in `t` at the current modal depth (`para` bodies and `appImp`
  arguments are sealed and unaffected). -/
  def renLin (ρ : Nat → Nat) : DLALTerm → DLALTerm
    | .var i => .var (ρ i)
    | .lamLin A b => .lamLin A (renLin (liftRen 1 ρ) b)
    | .appLin f a => .appLin (renLin ρ f) (renLin ρ a)
    | .lamImp A b => .lamImp A (renLin ρ b)
    | .appImp f impSrc a => .appImp (renLin ρ f) impSrc a
    | .para args b => .para (renLinArgs ρ args) b
    | .tLam b => .tLam (renLin ρ b)
    | .tApp f B => .tApp (renLin ρ f) B

  /-- Rename linear variables across `para` argument lists. -/
  def renLinArgs (ρ : Nat → Nat) : List (Sum Nat DLALTerm) → List (Sum Nat DLALTerm)
    | [] => []
    | .inl k :: as => .inl k :: renLinArgs ρ as
    | .inr u :: as => .inr (renLin ρ u) :: renLinArgs ρ as
end

mutual
  /-- Rename intuitionistic variables (`Γ`) in `t` at the current modal depth (`appImp`
  `impSrc` and `para` `.inl` captures). -/
  def renImp (ρ : Nat → Nat) : DLALTerm → DLALTerm
    | .var i => .var i
    | .lamLin A b => .lamLin A (renImp ρ b)
    | .appLin f a => .appLin (renImp ρ f) (renImp ρ a)
    | .lamImp A b => .lamImp A (renImp (liftRen 1 ρ) b)
    | .appImp f impSrc a => .appImp (renImp ρ f) (impSrc.map ρ) a
    | .para args b => .para (renImpArgs ρ args) b
    | .tLam b => .tLam (renImp ρ b)
    | .tApp f B => .tApp (renImp ρ f) B

  /-- Rename intuitionistic captures across `para` argument lists. -/
  def renImpArgs (ρ : Nat → Nat) : List (Sum Nat DLALTerm) → List (Sum Nat DLALTerm)
    | [] => []
    | .inl k :: as => .inl (ρ k) :: renImpArgs ρ as
    | .inr u :: as => .inr (renImp ρ u) :: renImpArgs ρ as
end

mutual
  /-- Rename free type variables inside `t`. -/
  def tyRenameTerm (ξ : Nat → Nat) : DLALTerm → DLALTerm
    | .var i => .var i
    | .lamLin A b => .lamLin (renTy ξ A) (tyRenameTerm ξ b)
    | .appLin f a => .appLin (tyRenameTerm ξ f) (tyRenameTerm ξ a)
    | .lamImp A b => .lamImp (renTy ξ A) (tyRenameTerm ξ b)
    | .appImp f impSrc a => .appImp (tyRenameTerm ξ f) impSrc (tyRenameTerm ξ a)
    | .para args b => .para (tyRenameTermArgs ξ args) (tyRenameTerm ξ b)
    | .tLam b => .tLam (tyRenameTerm (liftTyRen 1 ξ) b)
    | .tApp f B => .tApp (tyRenameTerm ξ f) (renTy ξ B)

  /-- Rename free type variables across `para` argument lists. -/
  def tyRenameTermArgs (ξ : Nat → Nat) : List (Sum Nat DLALTerm) → List (Sum Nat DLALTerm)
    | [] => []
    | .inl k :: as => .inl k :: tyRenameTermArgs ξ as
    | .inr u :: as => .inr (tyRenameTerm ξ u) :: tyRenameTermArgs ξ as
end

/-- Shift all free type variables in `t` up by `1`. -/
def tyShiftTerm (t : DLALTerm) : DLALTerm :=
  tyRenameTerm Nat.succ t

mutual
  /-- Parallel type substitution inside `t`. -/
  def tySubstTerm (σ : Nat → DLALType) : DLALTerm → DLALTerm
    | .var i => .var i
    | .lamLin A b => .lamLin (substTy σ A) (tySubstTerm σ b)
    | .appLin f a => .appLin (tySubstTerm σ f) (tySubstTerm σ a)
    | .lamImp A b => .lamImp (substTy σ A) (tySubstTerm σ b)
    | .appImp f impSrc a => .appImp (tySubstTerm σ f) impSrc (tySubstTerm σ a)
    | .para args b => .para (tySubstTermArgs σ args) (tySubstTerm σ b)
    | .tLam b => .tLam (tySubstTerm (liftTySubst σ) b)
    | .tApp f B => .tApp (tySubstTerm σ f) (substTy σ B)

  /-- Parallel type substitution across `para` argument lists. -/
  def tySubstTermArgs (σ : Nat → DLALType) : List (Sum Nat DLALTerm) → List (Sum Nat DLALTerm)
    | [] => []
    | .inl k :: as => .inl k :: tySubstTermArgs σ as
    | .inr u :: as => .inr (tySubstTerm σ u) :: tySubstTermArgs σ as
end

/-- Top-level type instantiation `t[B/0]`. -/
def tySubstTermTop (B : DLALType) (t : DLALTerm) : DLALTerm :=
  tySubstTerm (fun | 0 => B | n + 1 => .tvar n) t

/-- Lift a linear term substitution `σ` under `k` linear binders (`lamLin`). -/
def liftLinSubst (k : Nat) (σ : Nat → DLALTerm) (x : Nat) : DLALTerm :=
  if x < k then .var x else renLin (· + k) (σ (x - k))

/-- Shift intuitionistic indices inside a linear substitution `σ` when entering `lamImp`. -/
def shiftImpInLinSubst (σ : Nat → DLALTerm) (x : Nat) : DLALTerm :=
  renImp Nat.succ (σ x)

mutual
  /-- Simultaneous capture-avoiding linear substitution `substLin σ t` (`Δ`-vars only). -/
  def substLin (σ : Nat → DLALTerm) : DLALTerm → DLALTerm
    | .var i => σ i
    | .lamLin A b => .lamLin A (substLin (liftLinSubst 1 σ) b)
    | .appLin f a => .appLin (substLin σ f) (substLin σ a)
    | .lamImp A b => .lamImp A (substLin (shiftImpInLinSubst σ) b)
    | .appImp f impSrc a => .appImp (substLin σ f) impSrc a
    | .para args b => .para (substLinArgs σ args) b
    | .tLam b => .tLam (substLin (fun x => tyShiftTerm (σ x)) b)
    | .tApp f B => .tApp (substLin σ f) B

  /-- Simultaneous linear substitution across `para` argument lists. -/
  def substLinArgs (σ : Nat → DLALTerm) : List (Sum Nat DLALTerm) → List (Sum Nat DLALTerm)
    | [] => []
    | .inl k :: as => .inl k :: substLinArgs σ as
    | .inr u :: as => .inr (substLin σ u) :: substLinArgs σ as
end

/-- Top-level single-variable linear substitution `b[a/0]`. -/
def substLin0 (a b : DLALTerm) : DLALTerm :=
  substLin (fun | 0 => a | n + 1 => .var n) b

mutual
  /-- Single-slot intuitionistic substitution `substImp k impSrc arg t`: substitutes `arg` (which
  depends at most on linear `var 0` representing `Γ[impSrc]`) for intuitionistic index `k` in `t`,
  shifting intuitionistic indices `> k` down by `1`. -/
  def substImp (k : Nat) (impSrc : Option Nat) (arg : DLALTerm) : DLALTerm → DLALTerm
    | .var i => .var i
    | .lamLin A b => .lamLin A (substImp k impSrc arg b)
    | .appLin f a => .appLin (substImp k impSrc arg f) (substImp k impSrc arg a)
    | .lamImp A b => .lamImp A (substImp (k + 1) (impSrc.map Nat.succ) arg b)
    | .appImp f src a =>
        let f' := substImp k impSrc arg f
        match src with
        | none => .appImp f' none a
        | some j =>
            if j = k then
              .appImp f' impSrc (substLin0 arg a)
            else
              .appImp f' (some (if j < k then j else j - 1)) a
    | .para args b =>
        let (args', σ) := substImpPara k impSrc arg args
        .para args' (substLin σ b)
    | .tLam b => .tLam (substImp k impSrc (tyShiftTerm arg) b)
    | .tApp f B => .tApp (substImp k impSrc arg f) B

  /-- Combined `para` argument-list pass for `substImp`, returning updated `args'` and the linear
  body substitution `σ`. -/
  def substImpPara (k : Nat) (impSrc : Option Nat) (arg : DLALTerm) :
      List (Sum Nat DLALTerm) → List (Sum Nat DLALTerm) × (Nat → DLALTerm)
    | [] => ([], fun i => .var i)
    | .inl j :: as =>
        let (as', σ) := substImpPara k impSrc arg as
        if j = k then
          match impSrc with
          | none =>
              (as', fun | 0 => arg | i + 1 => σ i)
          | some dst =>
              (.inl dst :: as',
               fun | 0 => arg | i + 1 => renLin Nat.succ (σ i))
        else
          let j' := if j < k then j else j - 1
          (.inl j' :: as',
           fun | 0 => .var 0 | i + 1 => renLin Nat.succ (σ i))
    | .inr u :: as =>
        let (as', σ) := substImpPara k impSrc arg as
        (.inr (substImp k impSrc arg u) :: as',
         fun | 0 => .var 0 | i + 1 => renLin Nat.succ (σ i))
end

/-- Top-level intuitionistic substitution `substImp0 impSrc arg body`. -/
def substImp0 (impSrc : Option Nat) (arg body : DLALTerm) : DLALTerm :=
  substImp 0 impSrc arg body

/-- Linear body substitution for `betaParaPara`: given `preLen = as₁.length`, `uLen = args_u.length`,
and inner body `b_u` (whose linear indices `0 .. uLen - 1` refer to `args_u`), replace index
`preLen` inside outer `b` with `b_u` shifted by `+ preLen`, leave `0 .. preLen - 1` intact, and
shift `> preLen` by `+ (uLen - 1)` (i.e., `i ↦ i - 1 + uLen`). -/
def paraMergeSubst (preLen uLen : Nat) (b_u : DLALTerm) (i : Nat) : DLALTerm :=
  if i < preLen then .var i
  else if i = preLen then renLin (· + preLen) b_u
  else .var (i - 1 + uLen)

/-- Apply `paraMergeSubst preLen uLen b_u` to outer `para` body `b`. -/
def paraMergeLin (preLen uLen : Nat) (b_u b : DLALTerm) : DLALTerm :=
  substLin (paraMergeSubst preLen uLen b_u) b

/-! ### Algebraic Identities for Renaming & Substitution -/

/-- Extensionality for `renLin` and `renLinArgs`. -/
theorem renLin_congr_all :
    (∀ t ρ₁ ρ₂, (∀ x, ρ₁ x = ρ₂ x) → renLin ρ₁ t = renLin ρ₂ t) ∧
    (∀ as ρ₁ ρ₂, (∀ x, ρ₁ x = ρ₂ x) → renLinArgs ρ₁ as = renLinArgs ρ₂ as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i ρ₁ ρ₂ h; exact congrArg DLALTerm.var (h i)
  · intro A b ih ρ₁ ρ₂ h; refine congrArg (DLALTerm.lamLin A) (ih _ _ fun x => ?_)
    simp only [liftRen]; split <;> simp [h]
  · intro f a ihf iha ρ₁ ρ₂ h
    exact congrArg2 DLALTerm.appLin (ihf ρ₁ ρ₂ h) (iha ρ₁ ρ₂ h)
  · intro A b ih ρ₁ ρ₂ h; exact congrArg (DLALTerm.lamImp A) (ih ρ₁ ρ₂ h)
  · intro f s a ihf _ ρ₁ ρ₂ h; exact congrArg (fun f' => DLALTerm.appImp f' s a) (ihf ρ₁ ρ₂ h)
  · intro as b ihas _ ρ₁ ρ₂ h; exact congrArg (fun as' => DLALTerm.para as' b) (ihas ρ₁ ρ₂ h)
  · intro b ih ρ₁ ρ₂ h; exact congrArg DLALTerm.tLam (ih ρ₁ ρ₂ h)
  · intro f B ih ρ₁ ρ₂ h; exact congrArg (fun f' => DLALTerm.tApp f' B) (ih ρ₁ ρ₂ h)
  · intro _ _ _; rfl
  · intro k as ihas ρ₁ ρ₂ h; exact congrArg (Sum.inl k :: ·) (ihas ρ₁ ρ₂ h)
  · intro u as ihu ihas ρ₁ ρ₂ h
    exact congrArg2 (fun u' as' => Sum.inr u' :: as') (ihu ρ₁ ρ₂ h) (ihas ρ₁ ρ₂ h)

/-- Identity linear renaming leaves terms and argument lists invariant. -/
theorem renLin_id_all :
    (∀ t, renLin id t = t) ∧ (∀ as, renLinArgs id as = as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros
  · rfl
  · simp [renLin, *]
  · simp [renLin, *]
  · simp [renLin, *]
  · simp [renLin, *]
  · simp [renLin, *]
  · simp [renLin, *]
  · simp [renLin, *]
  · rfl
  · simp [renLinArgs, *]
  · simp [renLinArgs, *]

/-- Composition law for `renLin` and `renLinArgs`. -/
theorem renLin_comp_all :
    (∀ t ρ₁ ρ₂, renLin ρ₁ (renLin ρ₂ t) = renLin (fun x => ρ₁ (ρ₂ x)) t) ∧
    (∀ as ρ₁ ρ₂, renLinArgs ρ₁ (renLinArgs ρ₂ as) = renLinArgs (fun x => ρ₁ (ρ₂ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro A b ih ρ₁ ρ₂
    refine congrArg (DLALTerm.lamLin A) ((ih _ _).trans (renLin_congr_all.1 b _ _ fun x => ?_))
    simp only [liftRen]
    by_cases hx : x < 1
    · simp [hx]
    · have h1 : ¬ (ρ₂ (x - 1) + 1 < 1) := by omega
      simp [hx, h1]
  · intro _ _ ihf iha ρ₁ ρ₂; simp [renLin, ihf ρ₁ ρ₂, iha ρ₁ ρ₂]
  · intro _ _ ih ρ₁ ρ₂; simp [renLin, ih ρ₁ ρ₂]
  · intro _ _ _ ihf _ ρ₁ ρ₂; simp [renLin, ihf ρ₁ ρ₂]
  · intro _ _ ihas _ ρ₁ ρ₂; simp [renLin, ihas ρ₁ ρ₂]
  · intro _ ih ρ₁ ρ₂; simp [renLin, ih ρ₁ ρ₂]
  · intro _ _ ih ρ₁ ρ₂; simp [renLin, ih ρ₁ ρ₂]
  · intro _ _; rfl
  · intro _ _ ihas ρ₁ ρ₂; simp [renLinArgs, ihas ρ₁ ρ₂]
  · intro _ _ ihu ihas ρ₁ ρ₂; simp [renLinArgs, ihu ρ₁ ρ₂, ihas ρ₁ ρ₂]

/-- Extensionality for `renImp` and `renImpArgs`. -/
theorem renImp_congr_all :
    (∀ t ρ₁ ρ₂, (∀ x, ρ₁ x = ρ₂ x) → renImp ρ₁ t = renImp ρ₂ t) ∧
    (∀ as ρ₁ ρ₂, (∀ x, ρ₁ x = ρ₂ x) → renImpArgs ρ₁ as = renImpArgs ρ₂ as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; rfl
  · intro A b ih ρ₁ ρ₂ h; exact congrArg (DLALTerm.lamLin A) (ih ρ₁ ρ₂ h)
  · intro _ _ ihf iha ρ₁ ρ₂ h
    exact congrArg2 DLALTerm.appLin (ihf ρ₁ ρ₂ h) (iha ρ₁ ρ₂ h)
  · intro A b ih ρ₁ ρ₂ h; refine congrArg (DLALTerm.lamImp A) (ih _ _ fun x => ?_)
    simp only [liftRen]; split <;> simp [h]
  · intro f s a ihf _ ρ₁ ρ₂ h
    have hs : Option.map ρ₁ s = Option.map ρ₂ s := by cases s <;> simp [h]
    simp only [renImp, ihf ρ₁ ρ₂ h, hs]
  · intro _ _ ihas _ ρ₁ ρ₂ h; exact congrArg (fun as' => DLALTerm.para as' _) (ihas ρ₁ ρ₂ h)
  · intro _ ih ρ₁ ρ₂ h; exact congrArg DLALTerm.tLam (ih ρ₁ ρ₂ h)
  · intro _ B ih ρ₁ ρ₂ h; exact congrArg (fun f' => DLALTerm.tApp f' B) (ih ρ₁ ρ₂ h)
  · intro _ _ _; rfl
  · intro k _ ihas ρ₁ ρ₂ h; simp only [renImpArgs, h k, ihas ρ₁ ρ₂ h]
  · intro _ _ ihu ihas ρ₁ ρ₂ h; simp only [renImpArgs, ihu ρ₁ ρ₂ h, ihas ρ₁ ρ₂ h]

/-- Identity intuitionistic renaming leaves terms and argument lists invariant. -/
theorem renImp_id_all :
    (∀ t, renImp id t = t) ∧ (∀ as, renImpArgs id as = as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros
  · rfl
  · simp [renImp, *]
  · simp [renImp, *]
  · simp [renImp, *]
  · simp [renImp, *]
  · simp [renImp, *]
  · simp [renImp, *]
  · simp [renImp, *]
  · rfl
  · simp [renImpArgs, *]
  · simp [renImpArgs, *]

/-- Extensionality for `tySubstTerm` and `tySubstTermArgs`. -/
theorem tySubstTerm_congr_all :
    (∀ t σ₁ σ₂, (∀ x, σ₁ x = σ₂ x) → tySubstTerm σ₁ t = tySubstTerm σ₂ t) ∧
    (∀ as σ₁ σ₂, (∀ x, σ₁ x = σ₂ x) → tySubstTermArgs σ₁ as = tySubstTermArgs σ₂ as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; rfl
  · intro A b ih σ₁ σ₂ h; simp [tySubstTerm, substTy_congr h A, ih σ₁ σ₂ h]
  · intro f a ihf iha σ₁ σ₂ h; simp [tySubstTerm, ihf σ₁ σ₂ h, iha σ₁ σ₂ h]
  · intro A b ih σ₁ σ₂ h; simp [tySubstTerm, substTy_congr h A, ih σ₁ σ₂ h]
  · intro f s a ihf iha σ₁ σ₂ h; simp [tySubstTerm, ihf σ₁ σ₂ h, iha σ₁ σ₂ h]
  · intro as b ihas ihb σ₁ σ₂ h; simp [tySubstTerm, ihas σ₁ σ₂ h, ihb σ₁ σ₂ h]
  · intro b ih σ₁ σ₂ h
    exact congrArg DLALTerm.tLam
      (ih (liftTySubst σ₁) (liftTySubst σ₂)
        (fun x => by cases x with | zero => rfl | succ n => exact congrArg tyShift (h n)))
  · intro f B ih σ₁ σ₂ h; simp [tySubstTerm, ih σ₁ σ₂ h, substTy_congr h B]
  · intro _ _ _; rfl
  · intro k as ihas σ₁ σ₂ h; simp [tySubstTermArgs, ihas σ₁ σ₂ h]
  · intro u as ihu ihas σ₁ σ₂ h; simp [tySubstTermArgs, ihu σ₁ σ₂ h, ihas σ₁ σ₂ h]

/-- Variable-identity type substitution leaves terms invariant. -/
theorem tySubstTerm_id_all :
    (∀ t, tySubstTerm DLALType.tvar t = t) ∧ (∀ as, tySubstTermArgs DLALType.tvar as = as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros
  · rfl
  · simp [tySubstTerm, *]
  · simp [tySubstTerm, *]
  · simp [tySubstTerm, *]
  · simp [tySubstTerm, *]
  · simp [tySubstTerm, *]
  · rename_i b ih
    refine congrArg DLALTerm.tLam ?_
    have hlift := tySubstTerm_congr_all.1 b (liftTySubst DLALType.tvar) DLALType.tvar
      (fun x => by cases x <;> rfl)
    exact hlift.trans ih
  · simp [tySubstTerm, *]
  · rfl
  · simp [tySubstTermArgs, *]
  · simp [tySubstTermArgs, *]

/-- Extensionality for `substLin` and `substLinArgs`. -/
theorem substLin_congr_all :
    (∀ t σ₁ σ₂, (∀ x, σ₁ x = σ₂ x) → substLin σ₁ t = substLin σ₂ t) ∧
    (∀ as σ₁ σ₂, (∀ x, σ₁ x = σ₂ x) → substLinArgs σ₁ as = substLinArgs σ₂ as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i σ₁ σ₂ h; exact h i
  · intro A b ih σ₁ σ₂ h
    refine congrArg (DLALTerm.lamLin A) (ih _ _ fun x => ?_)
    simp only [liftLinSubst]; split <;> simp [h]
  · intro f a ihf iha σ₁ σ₂ h
    exact congrArg2 DLALTerm.appLin (ihf σ₁ σ₂ h) (iha σ₁ σ₂ h)
  · intro A b ih σ₁ σ₂ h
    exact congrArg (DLALTerm.lamImp A) (ih _ _ fun x => congrArg (renImp Nat.succ) (h x))
  · intro f s a ihf _ σ₁ σ₂ h; exact congrArg (fun f' => DLALTerm.appImp f' s a) (ihf σ₁ σ₂ h)
  · intro as b ihas _ σ₁ σ₂ h; exact congrArg (fun as' => DLALTerm.para as' b) (ihas σ₁ σ₂ h)
  · intro b ih σ₁ σ₂ h
    exact congrArg DLALTerm.tLam (ih _ _ fun x => congrArg tyShiftTerm (h x))
  · intro f B ih σ₁ σ₂ h; exact congrArg (fun f' => DLALTerm.tApp f' B) (ih σ₁ σ₂ h)
  · intro _ _ _; rfl
  · intro k as ihas σ₁ σ₂ h; exact congrArg (Sum.inl k :: ·) (ihas σ₁ σ₂ h)
  · intro u as ihu ihas σ₁ σ₂ h
    exact congrArg2 (fun u' as' => Sum.inr u' :: as') (ihu σ₁ σ₂ h) (ihas σ₁ σ₂ h)

/-- Variable-identity linear substitution leaves terms invariant. -/
theorem substLin_id_all :
    (∀ t, substLin DLALTerm.var t = t) ∧ (∀ as, substLinArgs DLALTerm.var as = as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros
  · rfl
  · refine congrArg (DLALTerm.lamLin _) ?_
    refine (substLin_congr_all.1 _ (liftLinSubst 1 DLALTerm.var) DLALTerm.var fun x => ?_).trans
      (by assumption)
    cases x <;> rfl
  · simp [substLin, *]
  · refine congrArg (DLALTerm.lamImp _) ?_
    refine (substLin_congr_all.1 _ (shiftImpInLinSubst DLALTerm.var) DLALTerm.var
      fun _ => rfl).trans (by assumption)
  · simp [substLin, *]
  · simp [substLin, *]
  · refine congrArg DLALTerm.tLam ?_
    refine (substLin_congr_all.1 _ (fun x => tyShiftTerm (DLALTerm.var x)) DLALTerm.var
      fun _ => rfl).trans (by assumption)
  · simp [substLin, *]
  · rfl
  · simp [substLinArgs, *]
  · simp [substLinArgs, *]

/-- Expressing `tyRenameTerm` as a `tySubstTerm` renaming. -/
theorem tyRenameTerm_eq_tySubstTerm_all :
    (∀ t ξ, tyRenameTerm ξ t = tySubstTerm (fun x => .tvar (ξ x)) t) ∧
    (∀ as ξ, tyRenameTermArgs ξ as = tySubstTermArgs (fun x => .tvar (ξ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; rfl
  · intro A b ih ξ; simp [tyRenameTerm, tySubstTerm, renTy_eq_substTy, ih ξ]
  · intro f a ihf iha ξ; simp [tyRenameTerm, tySubstTerm, ihf ξ, iha ξ]
  · intro A b ih ξ; simp [tyRenameTerm, tySubstTerm, renTy_eq_substTy, ih ξ]
  · intro f s a ihf iha ξ; simp [tyRenameTerm, tySubstTerm, ihf ξ, iha ξ]
  · intro as b ihas ihb ξ; simp [tyRenameTerm, tySubstTerm, ihas ξ, ihb ξ]
  · intro b ih ξ
    refine congrArg DLALTerm.tLam ((ih (liftTyRen 1 ξ)).trans (tySubstTerm_congr_all.1 b _ _ fun x => ?_))
    cases x <;> simp [liftTyRen, liftTySubst, tyShift, renTy]
  · intro f B ih ξ; simp [tyRenameTerm, tySubstTerm, renTy_eq_substTy, ih ξ]
  · intro _; rfl
  · intro k as ihas ξ; simp [tyRenameTermArgs, tySubstTermArgs, ihas ξ]
  · intro u as ihu ihas ξ; simp [tyRenameTermArgs, tySubstTermArgs, ihu ξ, ihas ξ]

/-! ### Scope, Occurrence, Depth, & Pure λ-Erasure Preservation -/

/-- `linScoped` is monotone in its scope bound. -/
theorem linScoped_mono : ∀ {k₁ k₂ : Nat} (t : DLALTerm),
    k₁ ≤ k₂ → linScoped k₁ t = true → linScoped k₂ t = true := by
  suffices h :
      (∀ t k₁ k₂, k₁ ≤ k₂ → linScoped k₁ t = true → linScoped k₂ t = true) ∧
      (∀ as k₁ k₂, k₁ ≤ k₂ → linScopedArgs k₁ as = true → linScopedArgs k₂ as = true) from
    fun _ _ _ hk ht => h.1 _ _ _ hk ht
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _ _ hk h; simp only [linScoped, decide_eq_true_eq] at h ⊢; omega
  · intro _ _ ih k₁ k₂ hk h; exact ih (k₁ + 1) (k₂ + 1) (Nat.succ_le_succ hk) h
  · intro _ _ ihf iha k₁ k₂ hk h
    simp only [linScoped, Bool.and_eq_true] at h ⊢; exact ⟨ihf k₁ k₂ hk h.1, iha k₁ k₂ hk h.2⟩
  · intro _ _ ih k₁ k₂ hk h; exact ih k₁ k₂ hk h
  · intro _ _ _ ihf _ k₁ k₂ hk h
    simp only [linScoped, Bool.and_eq_true] at h ⊢; exact ⟨ihf k₁ k₂ hk h.1, h.2⟩
  · intro _ _ ihas _ k₁ k₂ hk h
    simp only [linScoped, Bool.and_eq_true] at h ⊢; exact ⟨ihas k₁ k₂ hk h.1, h.2⟩
  · intro _ ih k₁ k₂ hk h; exact ih k₁ k₂ hk h
  · intro _ _ ih k₁ k₂ hk h; exact ih k₁ k₂ hk h
  · intro _ _ _ h; exact h
  · intro _ _ ihas k₁ k₂ hk h; exact ihas k₁ k₂ hk h
  · intro _ _ ihu ihas k₁ k₂ hk h
    simp only [linScopedArgs, Bool.and_eq_true] at h ⊢
    exact ⟨ihu k₁ k₂ hk h.1, ihas k₁ k₂ hk h.2⟩

/-- `impScoped` is monotone in its scope bound. -/
theorem impScoped_mono : ∀ {k₁ k₂ : Nat} (t : DLALTerm),
    k₁ ≤ k₂ → impScoped k₁ t = true → impScoped k₂ t = true := by
  suffices h :
      (∀ t k₁ k₂, k₁ ≤ k₂ → impScoped k₁ t = true → impScoped k₂ t = true) ∧
      (∀ as k₁ k₂, k₁ ≤ k₂ → impScopedArgs k₁ as = true → impScopedArgs k₂ as = true) from
    fun _ _ _ hk ht => h.1 _ _ _ hk ht
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ h; exact h
  · intro _ _ ih k₁ k₂ hk h; exact ih k₁ k₂ hk h
  · intro _ _ ihf iha k₁ k₂ hk h
    simp only [impScoped, Bool.and_eq_true] at h ⊢; exact ⟨ihf k₁ k₂ hk h.1, iha k₁ k₂ hk h.2⟩
  · intro _ _ ih k₁ k₂ hk h; exact ih (k₁ + 1) (k₂ + 1) (Nat.succ_le_succ hk) h
  · intro _ impSrc _ ihf _ k₁ k₂ hk h
    simp only [impScoped, Bool.and_eq_true] at h ⊢
    refine ⟨⟨ihf k₁ k₂ hk h.1.1, ?_⟩, h.2⟩
    cases impSrc with
    | none => exact rfl
    | some j => simp only [decide_eq_true_eq] at h ⊢; omega
  · intro _ _ ihas _ k₁ k₂ hk h
    simp only [impScoped, Bool.and_eq_true] at h ⊢; exact ⟨ihas k₁ k₂ hk h.1, h.2⟩
  · intro _ ih k₁ k₂ hk h; exact ih k₁ k₂ hk h
  · intro _ _ ih k₁ k₂ hk h; exact ih k₁ k₂ hk h
  · intro _ _ _ h; exact h
  · intro _ _ ihas k₁ k₂ hk h
    simp only [impScopedArgs, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, ihas k₁ k₂ hk h.2⟩
  · intro _ _ ihu ihas k₁ k₂ hk h
    simp only [impScopedArgs, Bool.and_eq_true] at h ⊢
    exact ⟨ihu k₁ k₂ hk h.1, ihas k₁ k₂ hk h.2⟩

/-- Out-of-scope linear variables have occurrence count `0`. -/
theorem occLin_eq_zero_of_linScoped : ∀ (t : DLALTerm) (k x : Nat),
    linScoped k t = true → k ≤ x → occLin x t = 0 := by
  suffices h :
      (∀ t k x, linScoped k t = true → k ≤ x → occLin x t = 0) ∧
      (∀ as k x, linScopedArgs k as = true → k ≤ x → occLinArgs x as = 0) from h.1
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k x hk hx; simp only [linScoped, decide_eq_true_eq] at hk; simp [occLin, show x ≠ i by omega]
  · intro _ _ ih k x hk hx; exact ih (k + 1) (x + 1) hk (Nat.succ_le_succ hx)
  · intro _ _ ihf iha k x hk hx
    simp only [linScoped, Bool.and_eq_true] at hk; simp [occLin, ihf k x hk.1 hx, iha k x hk.2 hx]
  · intro _ _ ih k x hk hx; exact ih k x hk hx
  · intro _ _ _ ihf _ k x hk hx
    simp only [linScoped, Bool.and_eq_true] at hk; exact ihf k x hk.1 hx
  · intro _ _ ihas _ k x hk hx
    simp only [linScoped, Bool.and_eq_true] at hk; exact ihas k x hk.1 hx
  · intro _ ih k x hk hx; exact ih k x hk hx
  · intro _ _ ih k x hk hx; exact ih k x hk hx
  · intro _ _ _ _; rfl
  · intro _ _ ihas k x hk hx; exact ihas k x hk hx
  · intro _ _ ihu ihas k x hk hx
    simp only [linScopedArgs, Bool.and_eq_true] at hk
    simp [occLinArgs, ihu k x hk.1 hx, ihas k x hk.2 hx]

/-- `renLin` is a no-op when `ρ` fixes all indices `< k` and `linScoped k t = true`. -/
theorem renLin_eq_of_linScoped : ∀ (t : DLALTerm) (k : Nat) (ρ : Nat → Nat),
    linScoped k t = true → (∀ x, x < k → ρ x = x) → renLin ρ t = t := by
  suffices h :
      (∀ t k ρ, linScoped k t = true → (∀ x, x < k → ρ x = x) → renLin ρ t = t) ∧
      (∀ as k ρ, linScopedArgs k as = true → (∀ x, x < k → ρ x = x) → renLinArgs ρ as = as) from h.1
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k ρ hk hρ; simp only [linScoped, decide_eq_true_eq] at hk; exact congrArg DLALTerm.var (hρ i hk)
  · intro A b ih k ρ hk hρ
    refine congrArg (DLALTerm.lamLin A) (ih (k + 1) (liftRen 1 ρ) hk fun x hx => ?_)
    cases x with | zero => rfl | succ n => simp [liftRen, hρ n (by omega)]
  · intro _ _ ihf iha k ρ hk hρ
    simp only [linScoped, Bool.and_eq_true] at hk; simp [renLin, ihf k ρ hk.1 hρ, iha k ρ hk.2 hρ]
  · intro A b ih k ρ hk hρ; exact congrArg (DLALTerm.lamImp A) (ih k ρ hk hρ)
  · intro _ _ _ ihf _ k ρ hk hρ
    simp only [linScoped, Bool.and_eq_true] at hk; simp [renLin, ihf k ρ hk.1 hρ]
  · intro _ _ ihas _ k ρ hk hρ
    simp only [linScoped, Bool.and_eq_true] at hk; simp [renLin, ihas k ρ hk.1 hρ]
  · intro _ ih k ρ hk hρ; exact congrArg DLALTerm.tLam (ih k ρ hk hρ)
  · intro _ B ih k ρ hk hρ; exact congrArg (fun f' => DLALTerm.tApp f' B) (ih k ρ hk hρ)
  · intro _ _ _ _; rfl
  · intro k' as ihas k ρ hk hρ; exact congrArg (Sum.inl k' :: ·) (ihas k ρ hk hρ)
  · intro _ _ ihu ihas k ρ hk hρ
    simp only [linScopedArgs, Bool.and_eq_true] at hk; simp [renLinArgs, ihu k ρ hk.1 hρ, ihas k ρ hk.2 hρ]

/-- Closed linear terms are invariant under arbitrary `renLin`. -/
theorem renLin_zero {t : DLALTerm} (h : linScoped 0 t = true) (ρ : Nat → Nat) :
    renLin ρ t = t :=
  renLin_eq_of_linScoped t 0 ρ h (fun _ hx => by omega)

/-- `substLin` is a no-op when `σ` fixes all indices `< k` and `linScoped k t = true`. -/
theorem substLin_eq_of_linScoped : ∀ (t : DLALTerm) (k : Nat) (σ : Nat → DLALTerm),
    linScoped k t = true → (∀ x, x < k → σ x = .var x) → substLin σ t = t := by
  suffices h :
      (∀ t k σ, linScoped k t = true → (∀ x, x < k → σ x = .var x) → substLin σ t = t) ∧
      (∀ as k σ, linScopedArgs k as = true → (∀ x, x < k → σ x = .var x) → substLinArgs σ as = as) from h.1
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k σ hk hσ; simp only [linScoped, decide_eq_true_eq] at hk; exact hσ i hk
  · intro A b ih k σ hk hσ
    refine congrArg (DLALTerm.lamLin A) (ih (k + 1) (liftLinSubst 1 σ) hk fun x hx => ?_)
    cases x with | zero => rfl | succ n => simp [liftLinSubst, hσ n (by omega), renLin]
  · intro _ _ ihf iha k σ hk hσ
    simp only [linScoped, Bool.and_eq_true] at hk; simp [substLin, ihf k σ hk.1 hσ, iha k σ hk.2 hσ]
  · intro A b ih k σ hk hσ
    refine congrArg (DLALTerm.lamImp A) (ih k (shiftImpInLinSubst σ) hk fun x hx => ?_)
    simp [shiftImpInLinSubst, hσ x hx, renImp]
  · intro _ _ _ ihf _ k σ hk hσ
    simp only [linScoped, Bool.and_eq_true] at hk; simp [substLin, ihf k σ hk.1 hσ]
  · intro _ _ ihas _ k σ hk hσ
    simp only [linScoped, Bool.and_eq_true] at hk; simp [substLin, ihas k σ hk.1 hσ]
  · intro _ ih k σ hk hσ
    refine congrArg DLALTerm.tLam (ih k (fun x => tyShiftTerm (σ x)) hk fun x hx => ?_)
    simp [hσ x hx, tyShiftTerm, tyRenameTerm]
  · intro _ B ih k σ hk hσ; exact congrArg (fun f' => DLALTerm.tApp f' B) (ih k σ hk hσ)
  · intro _ _ _ _; rfl
  · intro k' as ihas k σ hk hσ; exact congrArg (Sum.inl k' :: ·) (ihas k σ hk hσ)
  · intro _ _ ihu ihas k σ hk hσ
    simp only [linScopedArgs, Bool.and_eq_true] at hk; simp [substLinArgs, ihu k σ hk.1 hσ, ihas k σ hk.2 hσ]

/-- Closed linear terms are invariant under arbitrary `substLin`. -/
theorem substLin_zero {t : DLALTerm} (h : linScoped 0 t = true) (σ : Nat → DLALTerm) :
    substLin σ t = t :=
  substLin_eq_of_linScoped t 0 σ h (fun _ hx => by omega)

/-- `renImp` is a no-op when `ρ` fixes all indices `< k` and `impScoped k t = true`. -/
theorem renImp_eq_of_impScoped : ∀ (t : DLALTerm) (k : Nat) (ρ : Nat → Nat),
    impScoped k t = true → (∀ x, x < k → ρ x = x) → renImp ρ t = t := by
  suffices h :
      (∀ t k ρ, impScoped k t = true → (∀ x, x < k → ρ x = x) → renImp ρ t = t) ∧
      (∀ as k ρ, impScopedArgs k as = true → (∀ x, x < k → ρ x = x) → renImpArgs ρ as = as) from h.1
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _; rfl
  · intro A b ih k ρ hk hρ; exact congrArg (DLALTerm.lamLin A) (ih k ρ hk hρ)
  · intro _ _ ihf iha k ρ hk hρ
    simp only [impScoped, Bool.and_eq_true] at hk; simp [renImp, ihf k ρ hk.1 hρ, iha k ρ hk.2 hρ]
  · intro A b ih k ρ hk hρ
    refine congrArg (DLALTerm.lamImp A) (ih (k + 1) (liftRen 1 ρ) hk fun x hx => ?_)
    cases x with | zero => rfl | succ n => simp [liftRen, hρ n (by omega)]
  · intro _ s _ ihf _ k ρ hk hρ
    simp only [impScoped, Bool.and_eq_true] at hk
    have hs : Option.map ρ s = s := by
      cases s with
      | none => rfl
      | some j => simp only [decide_eq_true_eq] at hk; simp [hρ j hk.1.2]
    simp [renImp, ihf k ρ hk.1.1 hρ, hs]
  · intro _ _ ihas _ k ρ hk hρ
    simp only [impScoped, Bool.and_eq_true] at hk; simp [renImp, ihas k ρ hk.1 hρ]
  · intro _ ih k ρ hk hρ; exact congrArg DLALTerm.tLam (ih k ρ hk hρ)
  · intro _ B ih k ρ hk hρ; exact congrArg (fun f' => DLALTerm.tApp f' B) (ih k ρ hk hρ)
  · intro _ _ _ _; rfl
  · intro j as ihas k ρ hk hρ
    simp only [impScopedArgs, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp [renImpArgs, hρ j hk.1, ihas k ρ hk.2 hρ]
  · intro _ _ ihu ihas k ρ hk hρ
    simp only [impScopedArgs, Bool.and_eq_true] at hk; simp [renImpArgs, ihu k ρ hk.1 hρ, ihas k ρ hk.2 hρ]

/-- Closed intuitionistic terms are invariant under arbitrary `renImp`. -/
theorem renImp_zero {t : DLALTerm} (h : impScoped 0 t = true) (ρ : Nat → Nat) :
    renImp ρ t = t :=
  renImp_eq_of_impScoped t 0 ρ h (fun _ hx => by omega)

/-- `renLin` preserves `boxDepth`. -/
theorem boxDepth_renLin_all :
    (∀ t ρ, boxDepth (renLin ρ t) = boxDepth t) ∧
    (∀ as ρ, boxDepthArgs (renLinArgs ρ as) = boxDepthArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros; simp [renLin, renLinArgs, boxDepth, boxDepthArgs, *]

/-- `renImp` preserves `boxDepth`. -/
theorem boxDepth_renImp_all :
    (∀ t ρ, boxDepth (renImp ρ t) = boxDepth t) ∧
    (∀ as ρ, boxDepthArgs (renImpArgs ρ as) = boxDepthArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros; simp [renImp, renImpArgs, boxDepth, boxDepthArgs, *]

/-- `tyRenameTerm` preserves `boxDepth`. -/
theorem boxDepth_tyRenameTerm_all :
    (∀ t ξ, boxDepth (tyRenameTerm ξ t) = boxDepth t) ∧
    (∀ as ξ, boxDepthArgs (tyRenameTermArgs ξ as) = boxDepthArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros; simp [tyRenameTerm, tyRenameTermArgs, boxDepth, boxDepthArgs, *]

/-- `tySubstTerm` preserves `boxDepth`. -/
theorem boxDepth_tySubstTerm_all :
    (∀ t σ, boxDepth (tySubstTerm σ t) = boxDepth t) ∧
    (∀ as σ, boxDepthArgs (tySubstTermArgs σ as) = boxDepthArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros; simp [tySubstTerm, tySubstTermArgs, boxDepth, boxDepthArgs, *]

/-- `substLin` preserves the depth bound `max (boxDepth t) M` when every substituted term has
`boxDepth ≤ M`. -/
theorem boxDepth_substLin_le (M : Nat) :
    (∀ t σ, (∀ x, boxDepth (σ x) ≤ M) → boxDepth (substLin σ t) ≤ max (boxDepth t) M) ∧
    (∀ as σ, (∀ x, boxDepth (σ x) ≤ M) →
      boxDepthArgs (substLinArgs σ as) ≤ max (boxDepthArgs as) M) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i σ hσ; exact Nat.le_trans (hσ i) (Nat.le_max_right _ _)
  · intro _ _ ih σ hσ
    refine ih _ fun x => ?_
    cases x with | zero => exact Nat.zero_le _ | succ n => simpa [liftLinSubst, boxDepth_renLin_all.1] using hσ n
  · intro f a ihf iha σ hσ; have hf := ihf σ hσ; have ha := iha σ hσ; simp only [substLin, boxDepth]; omega
  · intro _ _ ih σ hσ; exact ih _ fun x => by simpa [shiftImpInLinSubst, boxDepth_renImp_all.1] using hσ x
  · intro f _ a ihf _ σ hσ; have hf := ihf σ hσ; simp only [substLin, boxDepth]; omega
  · intro as b ihas _ σ hσ; have has := ihas σ hσ; simp only [substLin, boxDepth]; omega
  · intro _ ih σ hσ; exact ih _ fun x => by simpa [tyShiftTerm, boxDepth_tyRenameTerm_all.1] using hσ x
  · intro _ _ ih σ hσ; exact ih σ hσ
  · intro _ _; exact Nat.zero_le _
  · intro _ _ ihas σ hσ; exact ihas σ hσ
  · intro _ _ ihu ihas σ hσ; have hu := ihu σ hσ; have has := ihas σ hσ; simp only [substLinArgs, boxDepthArgs]; omega

private theorem boxDepth_substImpPara (k : Nat) (impSrc : Option Nat) (arg : DLALTerm) :
    ∀ as,
      boxDepthArgs (substImpPara k impSrc arg as).1 ≤ max (boxDepthArgs as) (boxDepth arg + 1) ∧
      ∀ x, boxDepth ((substImpPara k impSrc arg as).2 x) ≤ boxDepth arg
  | [] => ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | .inl j :: as => by
      have ih := boxDepth_substImpPara k impSrc arg as
      simp only [substImpPara]
      split
      · cases impSrc with
        | none =>
            refine ⟨ih.1, fun x => ?_⟩
            cases x with | zero => exact Nat.le_refl _ | succ n => exact ih.2 n
        | some _ =>
            refine ⟨ih.1, fun x => ?_⟩
            cases x with
            | zero => exact Nat.le_refl _
            | succ n => simpa [boxDepth_renLin_all.1] using ih.2 n
      · refine ⟨ih.1, fun x => ?_⟩
        cases x with
        | zero => exact Nat.zero_le _
        | succ n => simpa [boxDepth_renLin_all.1] using ih.2 n
  | .inr u :: as => by
      have ih := boxDepth_substImpPara k impSrc arg as
      simp only [substImpPara, boxDepthArgs]
      have hu := boxDepth_substImp_le k impSrc arg u
      refine ⟨by omega, fun x => ?_⟩
      cases x with
      | zero => exact Nat.zero_le _
      | succ n => simpa [boxDepth_renLin_all.1] using ih.2 n
where
  -- `substImp` increases `boxDepth` to at most `max (boxDepth t) (boxDepth arg + 1)`.
  boxDepth_substImp_le (k : Nat) (impSrc : Option Nat) (arg : DLALTerm) :
      ∀ t, boxDepth (substImp k impSrc arg t) ≤ max (boxDepth t) (boxDepth arg + 1)
    | .var _ => Nat.zero_le _
    | .lamLin _ b => boxDepth_substImp_le k impSrc arg b
    | .appLin f a => by
        have hf := boxDepth_substImp_le k impSrc arg f
        have ha := boxDepth_substImp_le k impSrc arg a
        simp only [substImp, boxDepth]; omega
    | .lamImp _ b => boxDepth_substImp_le (k + 1) (impSrc.map Nat.succ) arg b
    | .appImp f src a => by
        have hf := boxDepth_substImp_le k impSrc arg f
        cases src with
        | none => simp only [substImp, boxDepth]; omega
        | some j =>
            simp only [substImp]
            split
            · have ha := (boxDepth_substLin_le (boxDepth arg)).1 a
                (fun | 0 => arg | n + 1 => .var n)
                (fun x => by cases x <;> simp [boxDepth])
              simp only [boxDepth, substLin0]; omega
            · simp only [boxDepth]; omega
    | .para args b => by
        have hp := boxDepth_substImpPara k impSrc arg args
        have hb := (boxDepth_substLin_le (boxDepth arg)).1 b _ hp.2
        simp only [substImp, boxDepth]; omega
    | .tLam b => by
        simpa [substImp, boxDepth, tyShiftTerm, boxDepth_tyRenameTerm_all.1] using
          boxDepth_substImp_le k impSrc (tyShiftTerm arg) b
    | .tApp f _ => boxDepth_substImp_le k impSrc arg f

/-- Depth bound for top-level `substImp0`. -/
theorem boxDepth_substImp0_le (impSrc : Option Nat) (arg b : DLALTerm) :
    boxDepth (substImp0 impSrc arg b) ≤ max (boxDepth b) (boxDepth arg + 1) :=
  boxDepth_substImpPara.boxDepth_substImp_le 0 impSrc arg b

@[simp] private theorem renLinArgs_len (ρ : Nat → Nat) :
    ∀ as, (renLinArgs ρ as).length = as.length
  | [] => rfl
  | .inl _ :: as => congrArg Nat.succ (renLinArgs_len ρ as)
  | .inr _ :: as => congrArg Nat.succ (renLinArgs_len ρ as)

@[simp] private theorem renImpArgs_len (ρ : Nat → Nat) :
    ∀ as, (renImpArgs ρ as).length = as.length
  | [] => rfl
  | .inl _ :: as => congrArg Nat.succ (renImpArgs_len ρ as)
  | .inr _ :: as => congrArg Nat.succ (renImpArgs_len ρ as)

@[simp] private theorem tyRenameTermArgs_len (ξ : Nat → Nat) :
    ∀ as, (tyRenameTermArgs ξ as).length = as.length
  | [] => rfl
  | .inl _ :: as => congrArg Nat.succ (tyRenameTermArgs_len ξ as)
  | .inr _ :: as => congrArg Nat.succ (tyRenameTermArgs_len ξ as)

@[simp] private theorem tySubstTermArgs_len (σ : Nat → DLALType) :
    ∀ as, (tySubstTermArgs σ as).length = as.length
  | [] => rfl
  | .inl _ :: as => congrArg Nat.succ (tySubstTermArgs_len σ as)
  | .inr _ :: as => congrArg Nat.succ (tySubstTermArgs_len σ as)

@[simp] private theorem substLinArgs_len (σ : Nat → DLALTerm) :
    ∀ as, (substLinArgs σ as).length = as.length
  | [] => rfl
  | .inl _ :: as => congrArg Nat.succ (substLinArgs_len σ as)
  | .inr _ :: as => congrArg Nat.succ (substLinArgs_len σ as)

/-- `linScoped` is preserved under `renLin` whenever `∀ x < k₁, ρ x < k₂`. -/
theorem linScoped_renLin :
    (∀ t k₁ k₂ ρ, (∀ x, x < k₁ → ρ x < k₂) → linScoped k₁ t = true → linScoped k₂ (renLin ρ t) = true) ∧
    (∀ as k₁ k₂ ρ, (∀ x, x < k₁ → ρ x < k₂) →
      linScopedArgs k₁ as = true → linScopedArgs k₂ (renLinArgs ρ as) = true) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k₁ k₂ ρ hρ hk; simp only [linScoped, renLin, decide_eq_true_eq] at hk ⊢; exact hρ i hk
  · intro _ b ih k₁ k₂ ρ hρ hk
    refine ih (k₁ + 1) (k₂ + 1) (liftRen 1 ρ) (fun x hx => ?_) hk
    cases x with
    | zero => simp [liftRen]
    | succ n =>
        simp only [liftRen, show ¬ n + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact Nat.succ_lt_succ (hρ n (Nat.lt_of_succ_lt_succ hx))
  · intro _ _ ihf iha k₁ k₂ ρ hρ hk
    simp only [linScoped, renLin, Bool.and_eq_true] at hk ⊢; exact ⟨ihf k₁ k₂ ρ hρ hk.1, iha k₁ k₂ ρ hρ hk.2⟩
  · intro _ _ ih k₁ k₂ ρ hρ hk; exact ih k₁ k₂ ρ hρ hk
  · intro _ _ _ ihf _ k₁ k₂ ρ hρ hk
    simp only [linScoped, renLin, Bool.and_eq_true] at hk ⊢; exact ⟨ihf k₁ k₂ ρ hρ hk.1, hk.2⟩
  · intro _ _ ihas _ k₁ k₂ ρ hρ hk
    simp only [linScoped, renLin, Bool.and_eq_true, renLinArgs_len] at hk ⊢
    exact ⟨ihas k₁ k₂ ρ hρ hk.1, hk.2⟩
  · intro _ ih k₁ k₂ ρ hρ hk; exact ih k₁ k₂ ρ hρ hk
  · intro _ _ ih k₁ k₂ ρ hρ hk; exact ih k₁ k₂ ρ hρ hk
  · intro _ _ _ _ h; exact h
  · intro _ _ ihas k₁ k₂ ρ hρ hk; exact ihas k₁ k₂ ρ hρ hk
  · intro _ _ ihu ihas k₁ k₂ ρ hρ hk
    simp only [linScopedArgs, renLinArgs, Bool.and_eq_true] at hk ⊢
    exact ⟨ihu k₁ k₂ ρ hρ hk.1, ihas k₁ k₂ ρ hρ hk.2⟩

/-- `linScoped` is preserved under `renImp`. -/
theorem linScoped_renImp :
    (∀ t k ρ, linScoped k t = true → linScoped k (renImp ρ t) = true) ∧
    (∀ as k ρ, linScopedArgs k as = true → linScopedArgs k (renImpArgs ρ as) = true) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ h; exact h
  · intro _ _ ih k ρ h; exact ih (k + 1) ρ h
  · intro _ _ ihf iha k ρ h
    simp only [linScoped, renImp, Bool.and_eq_true] at h ⊢; exact ⟨ihf k ρ h.1, iha k ρ h.2⟩
  · intro _ _ ih k ρ h; exact ih k (liftRen 1 ρ) h
  · intro _ impSrc _ ihf _ k ρ h
    simp only [linScoped, renImp, Bool.and_eq_true] at h ⊢
    refine ⟨ihf k ρ h.1, ?_⟩
    cases impSrc <;> exact h.2
  · intro as _ ihas _ k ρ h
    simp only [linScoped, renImp, Bool.and_eq_true, renImpArgs_len] at h ⊢
    exact ⟨ihas k ρ h.1, h.2⟩
  · intro _ ih k ρ h; exact ih k ρ h
  · intro _ _ ih k ρ h; exact ih k ρ h
  · intro _ _ h; exact h
  · intro _ _ ihas k ρ h; exact ihas k ρ h
  · intro _ _ ihu ihas k ρ h
    simp only [linScopedArgs, renImpArgs, Bool.and_eq_true] at h ⊢; exact ⟨ihu k ρ h.1, ihas k ρ h.2⟩

/-- `linScoped` is invariant under `tyRenameTerm`. -/
theorem linScoped_tyRenameTerm :
    (∀ t k ξ, linScoped k t = true → linScoped k (tyRenameTerm ξ t) = true) ∧
    (∀ as k ξ, linScopedArgs k as = true → linScopedArgs k (tyRenameTermArgs ξ as) = true) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ h; exact h
  · intro _ _ ih k ξ h; exact ih (k + 1) ξ h
  · intro _ _ ihf iha k ξ h
    simp only [linScoped, tyRenameTerm, Bool.and_eq_true] at h ⊢; exact ⟨ihf k ξ h.1, iha k ξ h.2⟩
  · intro _ _ ih k ξ h; exact ih k ξ h
  · intro _ _ _ ihf iha k ξ h
    simp only [linScoped, tyRenameTerm, Bool.and_eq_true] at h ⊢; exact ⟨ihf k ξ h.1, iha _ ξ h.2⟩
  · intro as _ ihas ihb k ξ h
    simp only [linScoped, tyRenameTerm, Bool.and_eq_true, tyRenameTermArgs_len] at h ⊢
    exact ⟨ihas k ξ h.1, ihb as.length ξ h.2⟩
  · intro _ ih k ξ h; exact ih k (liftTyRen 1 ξ) h
  · intro _ _ ih k ξ h; exact ih k ξ h
  · intro _ _ h; exact h
  · intro _ _ ihas k ξ h; exact ihas k ξ h
  · intro _ _ ihu ihas k ξ h
    simp only [linScopedArgs, tyRenameTermArgs, Bool.and_eq_true] at h ⊢
    exact ⟨ihu k ξ h.1, ihas k ξ h.2⟩

/-- `linScoped` is preserved under `tySubstTerm`. -/
theorem linScoped_tySubstTerm :
    (∀ t k σ, linScoped k t = true → linScoped k (tySubstTerm σ t) = true) ∧
    (∀ as k σ, linScopedArgs k as = true → linScopedArgs k (tySubstTermArgs σ as) = true) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ h; exact h
  · intro _ _ ih k σ h; exact ih (k + 1) σ h
  · intro _ _ ihf iha k σ h
    simp only [linScoped, tySubstTerm, Bool.and_eq_true] at h ⊢; exact ⟨ihf k σ h.1, iha k σ h.2⟩
  · intro _ _ ih k σ h; exact ih k σ h
  · intro _ _ _ ihf iha k σ h
    simp only [linScoped, tySubstTerm, Bool.and_eq_true] at h ⊢; exact ⟨ihf k σ h.1, iha _ σ h.2⟩
  · intro as _ ihas ihb k σ h
    simp only [linScoped, tySubstTerm, Bool.and_eq_true, tySubstTermArgs_len] at h ⊢
    exact ⟨ihas k σ h.1, ihb as.length σ h.2⟩
  · intro _ ih k σ h; exact ih k (liftTySubst σ) h
  · intro _ _ ih k σ h; exact ih k σ h
  · intro _ _ h; exact h
  · intro _ _ ihas k σ h; exact ihas k σ h
  · intro _ _ ihu ihas k σ h
    simp only [linScopedArgs, tySubstTermArgs, Bool.and_eq_true] at h ⊢
    exact ⟨ihu k σ h.1, ihas k σ h.2⟩

/-- `linScoped` is preserved under `substLin`. -/
theorem linScoped_substLin :
    (∀ t k₁ k₂ σ, (∀ x, x < k₁ → linScoped k₂ (σ x) = true) →
      linScoped k₁ t = true → linScoped k₂ (substLin σ t) = true) ∧
    (∀ as k₁ k₂ σ, (∀ x, x < k₁ → linScoped k₂ (σ x) = true) →
      linScopedArgs k₁ as = true → linScopedArgs k₂ (substLinArgs σ as) = true) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k₁ k₂ σ hσ hk; simp only [linScoped, decide_eq_true_eq] at hk; exact hσ i hk
  · intro _ _ ih k₁ k₂ σ hσ hk
    refine ih (k₁ + 1) (k₂ + 1) (liftLinSubst 1 σ) (fun x hx => ?_) hk
    cases x with
    | zero => rfl
    | succ n =>
        simp only [liftLinSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact linScoped_renLin.1 _ k₂ (k₂ + 1) (· + 1) (fun _ hy => Nat.succ_lt_succ hy) (hσ n (by omega))
  · intro _ _ ihf iha k₁ k₂ σ hσ hk
    simp only [linScoped, substLin, Bool.and_eq_true] at hk ⊢
    exact ⟨ihf k₁ k₂ σ hσ hk.1, iha k₁ k₂ σ hσ hk.2⟩
  · intro _ _ ih k₁ k₂ σ hσ hk
    exact ih k₁ k₂ (shiftImpInLinSubst σ) (fun x hx => linScoped_renImp.1 _ _ _ (hσ x hx)) hk
  · intro _ _ _ ihf _ k₁ k₂ σ hσ hk
    simp only [linScoped, substLin, Bool.and_eq_true] at hk ⊢; exact ⟨ihf k₁ k₂ σ hσ hk.1, hk.2⟩
  · intro as _ ihas _ k₁ k₂ σ hσ hk
    simp only [linScoped, substLin, Bool.and_eq_true, substLinArgs_len] at hk ⊢
    exact ⟨ihas k₁ k₂ σ hσ hk.1, hk.2⟩
  · intro _ ih k₁ k₂ σ hσ hk
    exact ih k₁ k₂ _ (fun x hx => linScoped_tyRenameTerm.1 _ _ _ (hσ x hx)) hk
  · intro _ _ ih k₁ k₂ σ hσ hk; exact ih k₁ k₂ σ hσ hk
  · intro _ _ _ _ h; exact h
  · intro _ _ ihas k₁ k₂ σ hσ hk; exact ihas k₁ k₂ σ hσ hk
  · intro _ _ ihu ihas k₁ k₂ σ hσ hk
    simp only [linScopedArgs, substLinArgs, Bool.and_eq_true] at hk ⊢
    exact ⟨ihu k₁ k₂ σ hσ hk.1, ihas k₁ k₂ σ hσ hk.2⟩

/-- Lifting `PureLam.ren` under `k` pure λ-binders. -/
theorem PureLam.liftRen_add (a b : Nat) (ρ : Nat → Nat) :
    PureLam.liftRen a (PureLam.liftRen b ρ) = PureLam.liftRen (a + b) ρ := by
  funext x
  simp only [PureLam.liftRen]
  by_cases ha : x < a
  · simp [ha, show x < a + b by omega]
  · by_cases hb : x - a < b
    · simp [ha, hb, show x < a + b by omega]; omega
    · have hc : ¬ x < a + b := by omega
      have heq : x - a - b = x - (a + b) := by omega
      simp [ha, hb, hc, heq]; omega

/-- Extensionality for `PureLam.ren`. -/
theorem PureLam.ren_congr {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) :
    ∀ t : PureLam, t.ren ρ₁ = t.ren ρ₂
  | .var i => congrArg PureLam.var (h i)
  | .lam b => congrArg PureLam.lam (b.ren_congr (fun x => by simp only [PureLam.liftRen]; split <;> simp [h]))
  | .app f a => congrArg2 PureLam.app (f.ren_congr h) (a.ren_congr h)

/-- Identity renaming on `PureLam`. -/
@[simp] theorem PureLam.ren_id : ∀ t : PureLam, t.ren id = t
  | .var _ => rfl
  | .lam b => congrArg PureLam.lam
      ((b.ren_congr (fun x => by simp only [PureLam.liftRen, id_eq]; split <;> omega)).trans b.ren_id)
  | .app f a => congrArg2 PureLam.app f.ren_id a.ren_id

/-- Composition law for `PureLam.ren`. -/
theorem PureLam.ren_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ t : PureLam, (t.ren ρ₂).ren ρ₁ = t.ren (fun x => ρ₁ (ρ₂ x))
  | .var _ => rfl
  | .lam b => by
      refine congrArg PureLam.lam ((b.ren_comp _ _).trans (b.ren_congr fun x => ?_))
      simp only [PureLam.liftRen]
      by_cases hx : x < 1
      · simp [hx]
      · have h1 : ¬ (ρ₂ (x - 1) + 1 < 1) := by omega
        simp [hx, h1]
  | .app f a => congrArg2 PureLam.app (f.ren_comp ρ₁ ρ₂) (a.ren_comp ρ₁ ρ₂)

/-- Extensionality for `PureLam.subst`. -/
theorem PureLam.subst_congr {σ₁ σ₂ : Nat → PureLam} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ t : PureLam, t.subst σ₁ = t.subst σ₂
  | .var i => h i
  | .lam b => congrArg PureLam.lam (b.subst_congr (fun x => by
      cases x with | zero => rfl | succ n => simp [PureLam.liftSubst, h n]))
  | .app f a => congrArg2 PureLam.app (f.subst_congr h) (a.subst_congr h)

/-- Composition of `PureLam.subst` after `PureLam.ren`. -/
theorem PureLam.subst_ren (σ : Nat → PureLam) (ρ : Nat → Nat) :
    ∀ t : PureLam, (t.ren ρ).subst σ = t.subst (fun x => σ (ρ x))
  | .var _ => rfl
  | .lam b => by
      refine congrArg PureLam.lam ((b.subst_ren _ _).trans (b.subst_congr fun x => ?_))
      cases x <;> simp [PureLam.liftRen, PureLam.liftSubst]
  | .app f a => congrArg2 PureLam.app (f.subst_ren σ ρ) (a.subst_ren σ ρ)

/-- Composition of `PureLam.ren` after `PureLam.subst`. -/
theorem PureLam.ren_subst (ρ : Nat → Nat) (σ : Nat → PureLam) :
    ∀ t : PureLam, (t.subst σ).ren ρ = t.subst (fun x => (σ x).ren ρ)
  | .var _ => rfl
  | .lam b => by
      refine congrArg PureLam.lam ((b.ren_subst _ _).trans (b.subst_congr fun x => ?_))
      cases x with
      | zero => rfl
      | succ n =>
          simp only [PureLam.liftSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte,
            Nat.add_sub_cancel, PureLam.ren_comp]
          exact (σ n).ren_congr fun y => by simp [PureLam.liftRen]
  | .app f a => congrArg2 PureLam.app (f.ren_subst ρ σ) (a.ren_subst ρ σ)

/-- Congruence of `PureBeta` under `PureLam.ren`. -/
theorem pureBeta_ren {t t' : PureLam} (ρ : Nat → Nat) (h : PureBeta t t') :
    PureBeta (t.ren ρ) (t'.ren ρ) := by
  induction h generalizing ρ with
  | beta b a =>
      simp only [PureLam.ren, PureLam.subst0, PureLam.ren_subst]
      have hcongr : (b.ren (PureLam.liftRen 1 ρ)).subst (fun | 0 => a.ren ρ | n + 1 => .var n) =
          b.subst (fun x => (match x with | 0 => a | n + 1 => .var n).ren ρ) := by
        rw [PureLam.subst_ren]
        exact b.subst_congr fun x => by cases x <;> simp [PureLam.liftRen, PureLam.ren]
      rw [← hcongr]
      exact PureBeta.beta _ _
  | lam _ ih => exact .lam (ih (PureLam.liftRen 1 ρ))
  | appL _ ih => exact .appL (ih ρ)
  | appR _ ih => exact .appR (ih ρ)

/-- Congruence of `PureBetaSteps` under `PureLam.ren`. -/
theorem pureBetaSteps_ren {t t' : PureLam} (ρ : Nat → Nat) (h : PureBetaSteps t t') :
    PureBetaSteps (t.ren ρ) (t'.ren ρ) := by
  induction h with
  | refl => exact .refl _
  | head hs _ ih => exact .head (pureBeta_ren ρ hs) ih

/-- Congruence of `PureBetaSteps` under `.lam`. -/
theorem pureBetaSteps_lam {b b' : PureLam} (h : PureBetaSteps b b') :
    PureBetaSteps (.lam b) (.lam b') := by
  induction h with
  | refl => exact .refl _
  | head hs _ ih => exact .head (.lam hs) ih

/-- Congruence of `PureBetaSteps` on the left of `.app`. -/
theorem pureBetaSteps_appL {f f' a : PureLam} (h : PureBetaSteps f f') :
    PureBetaSteps (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl _
  | head hs _ ih => exact .head (.appL hs) ih

/-- Congruence of `PureBetaSteps` on the right of `.app`. -/
theorem pureBetaSteps_appR {f a a' : PureLam} (h : PureBetaSteps a a') :
    PureBetaSteps (.app f a) (.app f a') := by
  induction h with
  | refl => exact .refl _
  | head hs _ ih => exact .head (.appR hs) ih

/-- Congruence of `PureBetaSteps` on both sides of `.app`. -/
theorem pureBetaSteps_app {f f' a a' : PureLam}
    (hf : PureBetaSteps f f') (ha : PureBetaSteps a a') :
    PureBetaSteps (.app f a) (.app f' a') :=
  (pureBetaSteps_appL hf).trans (pureBetaSteps_appR ha)

/-- `toPureLamEnv` agrees across environments matching on all in-scope indices. -/
theorem toPureLamEnv_congr_scoped :
    ∀ (t : DLALTerm) (m k : Nat) (γ₁ γ₂ δ₁ δ₂ : Nat → PureLam),
      impScoped m t = true → linScoped k t = true →
      (∀ i, i < m → γ₁ i = γ₂ i) → (∀ i, i < k → δ₁ i = δ₂ i) →
      toPureLamEnv γ₁ δ₁ t = toPureLamEnv γ₂ δ₂ t := by
  suffices h :
      (∀ t m k γ₁ γ₂ δ₁ δ₂, impScoped m t = true → linScoped k t = true →
        (∀ i, i < m → γ₁ i = γ₂ i) → (∀ i, i < k → δ₁ i = δ₂ i) →
        toPureLamEnv γ₁ δ₁ t = toPureLamEnv γ₂ δ₂ t) ∧
      (∀ as m k γ₁ γ₂ δ₁ δ₂, impScopedArgs m as = true → linScopedArgs k as = true →
        (∀ i, i < m → γ₁ i = γ₂ i) → (∀ i, i < k → δ₁ i = δ₂ i) →
        ∀ j, toPureParaLookup γ₁ δ₁ as j = toPureParaLookup γ₂ δ₂ as j) from h.1
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i m k _ _ δ₁ δ₂ _ hlin _ hδ
    simp only [linScoped, decide_eq_true_eq] at hlin; exact hδ i hlin
  · intro _ b ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    refine congrArg PureLam.lam (ih m (k + 1) _ _ _ _ himp hlin
      (fun i hi => congrArg (PureLam.ren Nat.succ) (hγ i hi))
      (fun i hi => by cases i with | zero => rfl | succ n => exact congrArg (PureLam.ren Nat.succ) (hδ n (by omega))))
  · intro _ _ ihf iha m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    simp only [impScoped, linScoped, Bool.and_eq_true] at himp hlin
    exact congrArg2 PureLam.app
      (ihf m k γ₁ γ₂ δ₁ δ₂ himp.1 hlin.1 hγ hδ) (iha m k γ₁ γ₂ δ₁ δ₂ himp.2 hlin.2 hγ hδ)
  · intro _ b ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    refine congrArg PureLam.lam (ih (m + 1) k _ _ _ _ himp hlin
      (fun i hi => by cases i with | zero => rfl | succ n => exact congrArg (PureLam.ren Nat.succ) (hγ n (by omega)))
      (fun i hi => congrArg (PureLam.ren Nat.succ) (hδ i hi)))
  · intro _ impSrc _ ihf iha m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    simp only [impScoped, linScoped, Bool.and_eq_true] at himp hlin
    refine congrArg2 PureLam.app (ihf m k γ₁ γ₂ δ₁ δ₂ himp.1.1 hlin.1 hγ hδ)
      (iha 0 (if impSrc.isSome then 1 else 0) _ _ _ _ himp.2 hlin.2
        (fun _ hi => by omega) (fun i hi => ?_))
    cases impSrc with
    | none => simp at hi
    | some j => cases i with | zero => simp only [decide_eq_true_eq] at himp; exact hγ j himp.1.2 | succ _ => simp at hi
  · intro as _ ihas ihb m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    simp only [impScoped, linScoped, Bool.and_eq_true] at himp hlin
    exact ihb 0 as.length _ _ _ _ himp.2 hlin.2 (fun _ hi => by omega)
      (fun j _ => ihas m k γ₁ γ₂ δ₁ δ₂ himp.1 hlin.1 hγ hδ j)
  · intro _ ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ; exact ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
  · intro _ _ ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ; exact ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
  · intro _ _ _ _ _ _ _ _ _ _ _; rfl
  · intro k' _ ihas m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ j
    simp only [impScopedArgs, Bool.and_eq_true, decide_eq_true_eq] at himp
    cases j with | zero => exact hγ k' himp.1 | succ n => exact ihas m k γ₁ γ₂ δ₁ δ₂ himp.2 hlin hγ hδ n
  · intro _ _ ihu ihas m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ j
    simp only [impScopedArgs, linScopedArgs, Bool.and_eq_true] at himp hlin
    cases j with
    | zero => exact ihu m k γ₁ γ₂ δ₁ δ₂ himp.1 hlin.1 hγ hδ
    | succ n => exact ihas m k γ₁ γ₂ δ₁ δ₂ himp.2 hlin.2 hγ hδ n

/-- `toPureLamEnv` preserves `PureBetaSteps` pointwise across well-scoped environments. -/
theorem toPureLamEnv_pureBetaSteps :
    ∀ (t : DLALTerm) (m k : Nat) (γ₁ γ₂ δ₁ δ₂ : Nat → PureLam),
      impScoped m t = true → linScoped k t = true →
      (∀ i, i < m → PureBetaSteps (γ₁ i) (γ₂ i)) →
      (∀ i, i < k → PureBetaSteps (δ₁ i) (δ₂ i)) →
      PureBetaSteps (toPureLamEnv γ₁ δ₁ t) (toPureLamEnv γ₂ δ₂ t) := by
  suffices h :
      (∀ t m k γ₁ γ₂ δ₁ δ₂, impScoped m t = true → linScoped k t = true →
        (∀ i, i < m → PureBetaSteps (γ₁ i) (γ₂ i)) →
        (∀ i, i < k → PureBetaSteps (δ₁ i) (δ₂ i)) →
        PureBetaSteps (toPureLamEnv γ₁ δ₁ t) (toPureLamEnv γ₂ δ₂ t)) ∧
      (∀ as m k γ₁ γ₂ δ₁ δ₂, impScopedArgs m as = true → linScopedArgs k as = true →
        (∀ i, i < m → PureBetaSteps (γ₁ i) (γ₂ i)) →
        (∀ i, i < k → PureBetaSteps (δ₁ i) (δ₂ i)) →
        ∀ j, PureBetaSteps (toPureParaLookup γ₁ δ₁ as j) (toPureParaLookup γ₂ δ₂ as j)) from h.1
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i m k _ _ δ₁ δ₂ _ hlin _ hδ
    simp only [linScoped, decide_eq_true_eq] at hlin; exact hδ i hlin
  · intro _ _ ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    refine pureBetaSteps_lam (ih m (k + 1) _ _ _ _ himp hlin
      (fun i hi => pureBetaSteps_ren Nat.succ (hγ i hi))
      (fun i hi => by
        cases i with
        | zero => exact Star.refl _
        | succ n => exact pureBetaSteps_ren Nat.succ (hδ n (by omega))))
  · intro _ _ ihf iha m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    simp only [impScoped, linScoped, Bool.and_eq_true] at himp hlin
    exact pureBetaSteps_app
      (ihf m k γ₁ γ₂ δ₁ δ₂ himp.1 hlin.1 hγ hδ) (iha m k γ₁ γ₂ δ₁ δ₂ himp.2 hlin.2 hγ hδ)
  · intro _ _ ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    refine pureBetaSteps_lam (ih (m + 1) k _ _ _ _ himp hlin
      (fun i hi => by
        cases i with
        | zero => exact Star.refl _
        | succ n => exact pureBetaSteps_ren Nat.succ (hγ n (by omega)))
      (fun i hi => pureBetaSteps_ren Nat.succ (hδ i hi)))
  · intro _ impSrc _ ihf iha m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    simp only [impScoped, linScoped, Bool.and_eq_true] at himp hlin
    refine pureBetaSteps_app (ihf m k γ₁ γ₂ δ₁ δ₂ himp.1.1 hlin.1 hγ hδ)
      (iha 0 (if impSrc.isSome then 1 else 0) _ _ _ _ himp.2 hlin.2
        (fun _ hi => by omega) (fun i hi => ?_))
    cases impSrc with
    | none => simp at hi
    | some j => cases i with | zero => simp only [decide_eq_true_eq] at himp; exact hγ j himp.1.2 | succ _ => simp at hi
  · intro as _ ihas ihb m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
    simp only [impScoped, linScoped, Bool.and_eq_true] at himp hlin
    exact ihb 0 as.length _ _ _ _ himp.2 hlin.2 (fun _ hi => by omega)
      (fun j _ => ihas m k γ₁ γ₂ δ₁ δ₂ himp.1 hlin.1 hγ hδ j)
  · intro _ ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ; exact ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
  · intro _ _ ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ; exact ih m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ
  · intro _ _ _ _ _ _ _ _ _ _ _; exact Star.refl _
  · intro k' _ ihas m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ j
    simp only [impScopedArgs, Bool.and_eq_true, decide_eq_true_eq] at himp
    cases j with | zero => exact hγ k' himp.1 | succ n => exact ihas m k γ₁ γ₂ δ₁ δ₂ himp.2 hlin hγ hδ n
  · intro _ _ ihu ihas m k γ₁ γ₂ δ₁ δ₂ himp hlin hγ hδ j
    simp only [impScopedArgs, linScopedArgs, Bool.and_eq_true] at himp hlin
    cases j with
    | zero => exact ihu m k γ₁ γ₂ δ₁ δ₂ himp.1 hlin.1 hγ hδ
    | succ n => exact ihas m k γ₁ γ₂ δ₁ δ₂ himp.2 hlin.2 hγ hδ n

/-! ## Section 4: Dual-Context Affine Typing & Substitution Lemmas -/

/-- Intuitionistic variable context `Γ` (implicitly shared, contracted, and weakened). -/
abbrev ImpCtx := List DLALType

/-- Affine linear variable context `Δ` (each slot used at most once at the current depth). -/
abbrev LinCtx := List (Option DLALType)

/-- Elementwise disjoint partition of linear context slots. -/
inductive CtxElemSplit : Option DLALType → Option DLALType → Option DLALType → Prop
  | none : CtxElemSplit none none none
  | left (A : DLALType) : CtxElemSplit (some A) none (some A)
  | right (A : DLALType) : CtxElemSplit none (some A) (some A)

/-- Listwise disjoint partition `CtxSplit Δ₁ Δ₂ Δ` of an affine linear context `Δ`. -/
inductive CtxSplit : LinCtx → LinCtx → LinCtx → Prop
  | nil : CtxSplit [] [] []
  | cons {e₁ e₂ e : Option DLALType} {Δ₁ Δ₂ Δ : LinCtx} :
      CtxElemSplit e₁ e₂ e → CtxSplit Δ₁ Δ₂ Δ → CtxSplit (e₁ :: Δ₁) (e₂ :: Δ₂) (e :: Δ)

/-- `CtxSplit` preserves context lengths. -/
theorem ctxSplit_length_eq {Δ₁ Δ₂ Δ : LinCtx} (h : CtxSplit Δ₁ Δ₂ Δ) :
    Δ₁.length = Δ.length ∧ Δ₂.length = Δ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

/-- Empty-left splitting with an all-`none` mask. -/
theorem ctxSplit_none_left : ∀ Δ : LinCtx, CtxSplit (List.replicate Δ.length none) Δ Δ
  | [] => .nil
  | none :: Δ => .cons .none (ctxSplit_none_left Δ)
  | some A :: Δ => .cons (.right A) (ctxSplit_none_left Δ)

/-- Empty-right splitting with an all-`none` mask. -/
theorem ctxSplit_none_right : ∀ Δ : LinCtx, CtxSplit Δ (List.replicate Δ.length none) Δ
  | [] => .nil
  | none :: Δ => .cons .none (ctxSplit_none_right Δ)
  | some A :: Δ => .cons (.left A) (ctxSplit_none_right Δ)

/-- Symmetry of `CtxSplit`. -/
theorem ctxSplit_comm {Δ₁ Δ₂ Δ : LinCtx} (h : CtxSplit Δ₁ Δ₂ Δ) : CtxSplit Δ₂ Δ₁ Δ := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.right A) ih
      | right A => exact .cons (.left A) ih

/-- Left-associativity of `CtxSplit`. -/
theorem ctxSplit_assoc_left {Δ₁ Δ₂ Δ₁₂ Δ₃ Δ : LinCtx}
    (h12 : CtxSplit Δ₁ Δ₂ Δ₁₂) (h : CtxSplit Δ₁₂ Δ₃ Δ) :
    ∃ Δ₂₃ : LinCtx, CtxSplit Δ₂ Δ₃ Δ₂₃ ∧ CtxSplit Δ₁ Δ₂₃ Δ := by
  induction h12 generalizing Δ₃ Δ with
  | nil =>
      cases h with
      | nil => exact ⟨[], .nil, .nil⟩
  | cons he12 _ ih =>
      cases h with
      | cons he hs =>
          rcases ih hs with ⟨Δ₂₃, h23, h1⟩
          cases he12 with
          | none =>
              cases he with
              | none => exact ⟨none :: Δ₂₃, .cons .none h23, .cons .none h1⟩
              | right A => exact ⟨some A :: Δ₂₃, .cons (.right A) h23, .cons (.right A) h1⟩
          | left A =>
              cases he with
              | left _ => exact ⟨none :: Δ₂₃, .cons .none h23, .cons (.left A) h1⟩
          | right A =>
              cases he with
              | left _ => exact ⟨some A :: Δ₂₃, .cons (.left A) h23, .cons (.right A) h1⟩

/-- Right-associativity of `CtxSplit`. -/
theorem ctxSplit_assoc_right {Δ₁ Δ₂ Δ₃ Δ₂₃ Δ : LinCtx}
    (h23 : CtxSplit Δ₂ Δ₃ Δ₂₃) (h : CtxSplit Δ₁ Δ₂₃ Δ) :
    ∃ Δ₁₂ : LinCtx, CtxSplit Δ₁ Δ₂ Δ₁₂ ∧ CtxSplit Δ₁₂ Δ₃ Δ := by
  rcases ctxSplit_assoc_left (ctxSplit_comm h23) (ctxSplit_comm h) with ⟨Δ₂₁, h12, htot⟩
  exact ⟨Δ₂₁, ctxSplit_comm h12, ctxSplit_comm htot⟩

/-- Lookup invariant on left component of `CtxSplit`. -/
theorem ctxSplit_left_some {Δ₁ Δ₂ Δ : LinCtx} (h : CtxSplit Δ₁ Δ₂ Δ) :
    ∀ {i : Nat} {A : DLALType}, Δ₁[i]? = some (some A) →
      Δ[i]? = some (some A) ∧ Δ₂[i]? = some none := by
  induction h with
  | nil => intro i _ hi; simp at hi
  | cons he _ ih =>
      intro i A hi
      cases i with
      | zero =>
          cases he with
          | none => simp at hi
          | right _ => simp at hi
          | left B =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi; exact ⟨rfl, rfl⟩
      | succ n => exact ih hi

/-- Lookup invariant on right component of `CtxSplit`. -/
theorem ctxSplit_right_some {Δ₁ Δ₂ Δ : LinCtx} (h : CtxSplit Δ₁ Δ₂ Δ)
    {i : Nat} {A : DLALType} (hi : Δ₂[i]? = some (some A)) :
    Δ[i]? = some (some A) ∧ Δ₁[i]? = some none :=
  ctxSplit_left_some (ctxSplit_comm h) hi

/-- Affine weakening order on linear contexts: every `some A` binding in `Δ` persists in `Δ'`. -/
def LinWeaken (Δ Δ' : LinCtx) : Prop :=
  ∀ (i : Nat) (A : DLALType), Δ[i]? = some (some A) → Δ'[i]? = some (some A)

/-- Reflexivity of `LinWeaken`. -/
theorem linWeaken_refl (Δ : LinCtx) : LinWeaken Δ Δ := fun _ _ h => h

/-- Left-fill widening helper for computable choice-free weakening across `CtxSplit`. -/
def ctxWeakenLeft : LinCtx → LinCtx → LinCtx → LinCtx
  | _, _, [] => []
  | x :: xs, y :: ys, z :: zs => (match y with | some _ => x | none => z) :: ctxWeakenLeft xs ys zs
  | [], [], zs => zs
  | Δ₁, _, _ => Δ₁

/-- Right-fill widening helper pairing `ctxWeakenLeft` across `CtxSplit`. -/
def ctxWeakenRight : LinCtx → LinCtx → LinCtx → LinCtx
  | _, _, [] => []
  | x :: xs, y :: ys, _ :: zs =>
      (match y with | some _ => x | none => none) :: ctxWeakenRight xs ys zs
  | [], [], zs => List.replicate zs.length none
  | Δ₂, _, _ => Δ₂

private theorem linWeaken_tail {e : Option DLALType} {Δ : LinCtx} {z : Option DLALType} {zs : LinCtx}
    (hw : LinWeaken (e :: Δ) (z :: zs)) : LinWeaken Δ zs :=
  fun i A hi => hw (i + 1) A hi

private theorem linWeaken_none_nil {Δ : LinCtx} (hw : LinWeaken Δ []) :
    ∀ (i : Nat) (A : DLALType), Δ[i]? = some (some A) → False := by
  intro i A hi
  have h := hw i A hi
  simp at h

/-- Weakening `Δ` to `Δ'` lifts computably across `CtxSplit`. -/
theorem ctxSplit_linWeaken {Δ₁ Δ₂ Δ : LinCtx} (h : CtxSplit Δ₁ Δ₂ Δ) :
    ∀ Δ', LinWeaken Δ Δ' →
      CtxSplit (ctxWeakenLeft Δ₁ Δ Δ') (ctxWeakenRight Δ₂ Δ Δ') Δ' ∧
      LinWeaken Δ₁ (ctxWeakenLeft Δ₁ Δ Δ') ∧ LinWeaken Δ₂ (ctxWeakenRight Δ₂ Δ Δ') := by
  induction h with
  | nil =>
      intro Δ' _
      cases Δ' with
      | nil => exact ⟨.nil, fun _ _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
      | cons z zs =>
          refine ⟨ctxSplit_none_right (z :: zs), fun _ _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | @cons e₁ e₂ e Δ₁ Δ₂ Δ he hsp ih =>
      intro Δ' hw
      cases Δ' with
      | nil =>
          refine ⟨.nil, ?_, ?_⟩
          · intro i A hi
            have hleft := ctxSplit_left_some (.cons he hsp) hi
            exact False.elim (linWeaken_none_nil hw i A hleft.1)
          · intro i A hi
            have hright := ctxSplit_right_some (.cons he hsp) hi
            exact False.elim (linWeaken_none_nil hw i A hright.1)
      | cons z zs =>
          obtain ⟨hsp', hw1, hw2⟩ := ih zs (linWeaken_tail hw)
          cases he with
          | none =>
              have hz : CtxElemSplit z none z := by
                cases z with
                | none => exact .none
                | some _ => exact .left _
              refine ⟨.cons hz hsp', ?_, ?_⟩
              · intro i B hi; cases i with | zero => simp at hi | succ n => exact hw1 n B hi
              · intro i B hi; cases i with | zero => simp at hi | succ n => exact hw2 n B hi
          | left A =>
              have hza : z = some A := Option.some.inj (hw 0 A rfl)
              subst hza
              refine ⟨.cons (.left A) hsp', ?_, ?_⟩
              · intro i B hi; cases i with | zero => exact hi | succ n => exact hw1 n B hi
              · intro i B hi; cases i with | zero => simp at hi | succ n => exact hw2 n B hi
          | right A =>
              have hza : z = some A := Option.some.inj (hw 0 A rfl)
              subst hza
              refine ⟨.cons (.right A) hsp', ?_, ?_⟩
              · intro i B hi; cases i with | zero => simp at hi | succ n => exact hw1 n B hi
              · intro i B hi; cases i with | zero => exact hi | succ n => exact hw2 n B hi

/-- Insert `none` into linear context `Δ` at slot `k`. -/
def ctxInsertNone : Nat → LinCtx → LinCtx
  | 0, Δ => none :: Δ
  | _ + 1, [] => []
  | k + 1, e :: Δ => e :: ctxInsertNone k Δ

/-- Renaming index function corresponding to inserting a fresh unused slot at `k`. -/
def insertRen (k x : Nat) : Nat :=
  if x < k then x else x + 1

/-- `ctxInsertNone` lookup preserves `none`/`some` via `insertRen`. -/
theorem ctxInsertNone_getElem? (k : Nat) (Δ : LinCtx) (i : Nat) :
    (ctxInsertNone k Δ)[insertRen k i]? = Δ[i]? := by
  induction k generalizing Δ i with
  | zero => rfl
  | succ k ih =>
      cases Δ with
      | nil => simp [ctxInsertNone]
      | cons e Δ =>
          cases i with
          | zero => simp [ctxInsertNone, insertRen]
          | succ n =>
              simp only [ctxInsertNone, insertRen]
              by_cases hn : n < k
              · simp only [↓reduceIte, show n + 1 < k + 1 by omega]
                simpa [insertRen, hn] using ih Δ n
              · simp only [↓reduceIte, show ¬ n + 1 < k + 1 by omega]
                simpa [insertRen, hn] using ih Δ n

/-- `ctxInsertNone` preserves `CtxSplit`. -/
theorem ctxSplit_ctxInsertNone : ∀ (k : Nat) {Δ₁ Δ₂ Δ : LinCtx},
    CtxSplit Δ₁ Δ₂ Δ →
      CtxSplit (ctxInsertNone k Δ₁) (ctxInsertNone k Δ₂) (ctxInsertNone k Δ)
  | 0, _, _, _, h => .cons .none h
  | _ + 1, _, _, _, .nil => .nil
  | k + 1, _, _, _, .cons he h => .cons he (ctxSplit_ctxInsertNone k h)

/-- Lifting type-variable shifts over linear contexts preserves `CtxSplit`. -/
theorem ctxSplit_map_tyShift {Δ₁ Δ₂ Δ : LinCtx} (h : CtxSplit Δ₁ Δ₂ Δ) :
    CtxSplit (Δ₁.map (Option.map tyShift)) (Δ₂.map (Option.map tyShift))
      (Δ.map (Option.map tyShift)) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.left (tyShift A)) ih
      | right A => exact .cons (.right (tyShift A)) ih

/-- Mapping `Option.map (renTy ξ)` preserves `CtxSplit`. -/
theorem ctxSplit_map_renTy (ξ : Nat → Nat) {Δ₁ Δ₂ Δ : LinCtx} (h : CtxSplit Δ₁ Δ₂ Δ) :
    CtxSplit (Δ₁.map (Option.map (renTy ξ))) (Δ₂.map (Option.map (renTy ξ)))
      (Δ.map (Option.map (renTy ξ))) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.left (renTy ξ A)) ih
      | right A => exact .cons (.right (renTy ξ A)) ih

/-- Mapping `Option.map (substTy σ)` preserves `CtxSplit`. -/
theorem ctxSplit_map_substTy (σ : Nat → DLALType) {Δ₁ Δ₂ Δ : LinCtx} (h : CtxSplit Δ₁ Δ₂ Δ) :
    CtxSplit (Δ₁.map (Option.map (substTy σ))) (Δ₂.map (Option.map (substTy σ)))
      (Δ.map (Option.map (substTy σ))) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.left (substTy σ A)) ih
      | right A => exact .cons (.right (substTy σ A)) ih

mutual
  /-- Dual-context affine typing judgment `HasDLALType Γ Δ t A`:
  `Γ` is the intuitionistic context and `Δ` is the affine linear context. -/
  inductive HasDLALType : ImpCtx → LinCtx → DLALTerm → DLALType → Prop where
    | var {Γ : ImpCtx} {Δ : LinCtx} {i : Nat} {A : DLALType} :
        Δ[i]? = some (some A) → HasDLALType Γ Δ (.var i) A
    | lamLin {Γ : ImpCtx} {Δ : LinCtx} {A B : DLALType} {b : DLALTerm} :
        HasDLALType Γ (some A :: Δ) b B → HasDLALType Γ Δ (.lamLin A b) (.lolli A B)
    | appLin {Γ : ImpCtx} {Δ₁ Δ₂ Δ : LinCtx} {A B : DLALType} {f a : DLALTerm} :
        CtxSplit Δ₁ Δ₂ Δ →
        HasDLALType Γ Δ₁ f (.lolli A B) →
        HasDLALType Γ Δ₂ a A →
        HasDLALType Γ Δ (.appLin f a) B
    | lamImp {Γ : ImpCtx} {Δ : LinCtx} {A B : DLALType} {b : DLALTerm} :
        HasDLALType (A :: Γ) Δ b B → HasDLALType Γ Δ (.lamImp A b) (.imp A B)
    | appImp {Γ : ImpCtx} {Δ : LinCtx} {A B : DLALType} {f : DLALTerm}
        {impSrc : Option Nat} {a : DLALTerm} :
        HasDLALType Γ Δ f (.imp A B) →
        HasDLALImpArg Γ impSrc a A →
        HasDLALType Γ Δ (.appImp f impSrc a) B
    | para {Γ : ImpCtx} {Δ : LinCtx} {args : List (Sum Nat DLALTerm)}
        {Bs : List DLALType} {b : DLALTerm} {C : DLALType} :
        HasDLALArgs Γ Δ args Bs →
        HasDLALType [] (Bs.map some) b C →
        HasDLALType Γ Δ (.para args b) (.para C)
    | tLam {Γ : ImpCtx} {Δ : LinCtx} {b : DLALTerm} {A : DLALType} :
        HasDLALType (Γ.map tyShift) (Δ.map (Option.map tyShift)) b A →
        HasDLALType Γ Δ (.tLam b) (.forallTy A)
    | tApp {Γ : ImpCtx} {Δ : LinCtx} {f : DLALTerm} {A B : DLALType} :
        HasDLALType Γ Δ f (.forallTy A) →
        HasDLALType Γ Δ (.tApp f B) (substTyTop B A)

  /-- Typing judgment for the promotion-like single-slot argument of `appImp`. -/
  inductive HasDLALImpArg : ImpCtx → Option Nat → DLALTerm → DLALType → Prop where
    | closed {Γ : ImpCtx} {a : DLALTerm} {A : DLALType} :
        HasDLALType [] [] a A → HasDLALImpArg Γ none a A
    | cap {Γ : ImpCtx} {k : Nat} {C A : DLALType} {a : DLALTerm} :
        Γ[k]? = some C → HasDLALType [] [some C] a A → HasDLALImpArg Γ (some k) a A

  /-- List-wise typing judgment `HasDLALArgs Γ Δ args Bs` typing `para` intuitionistic captures
  and disjointly splitting `Δ` across linear `§`-arguments. -/
  inductive HasDLALArgs : ImpCtx → LinCtx → List (Sum Nat DLALTerm) → List DLALType → Prop where
    | nil {Γ : ImpCtx} {Δ : LinCtx} : HasDLALArgs Γ Δ [] []
    | consImp {Γ : ImpCtx} {Δ : LinCtx} {k : Nat} {A : DLALType}
        {as : List (Sum Nat DLALTerm)} {Bs : List DLALType} :
        Γ[k]? = some A →
        HasDLALArgs Γ Δ as Bs →
        HasDLALArgs Γ Δ (.inl k :: as) (A :: Bs)
    | consLin {Γ : ImpCtx} {Δ₁ Δ₂ Δ : LinCtx} {u : DLALTerm} {B : DLALType}
        {as : List (Sum Nat DLALTerm)} {Bs : List DLALType} :
        CtxSplit Δ₁ Δ₂ Δ →
        HasDLALType Γ Δ₁ u (.para B) →
        HasDLALArgs Γ Δ₂ as Bs →
        HasDLALArgs Γ Δ (.inr u :: as) (B :: Bs)
end

/-- Combined mutual induction principle for `HasDLALType`, `HasDLALImpArg`, and `HasDLALArgs`. -/
theorem HasDLALType.inductAll
    {P : ∀ Γ Δ t A, HasDLALType Γ Δ t A → Prop}
    {Pimp : ∀ Γ impSrc a A, HasDLALImpArg Γ impSrc a A → Prop}
    {Pargs : ∀ Γ Δ args Bs, HasDLALArgs Γ Δ args Bs → Prop}
    (hvar : ∀ {Γ Δ i A} (hi : Δ[i]? = some (some A)), P Γ Δ (.var i) A (.var hi))
    (hlamLin : ∀ {Γ Δ A B b} (hb : HasDLALType Γ (some A :: Δ) b B),
      P _ _ _ _ hb → P Γ Δ (.lamLin A b) (.lolli A B) (.lamLin hb))
    (happLin : ∀ {Γ Δ₁ Δ₂ Δ A B f a} (hsp : CtxSplit Δ₁ Δ₂ Δ)
      (hf : HasDLALType Γ Δ₁ f (.lolli A B)) (ha : HasDLALType Γ Δ₂ a A),
      P _ _ _ _ hf → P _ _ _ _ ha → P Γ Δ (.appLin f a) B (.appLin hsp hf ha))
    (hlamImp : ∀ {Γ Δ A B b} (hb : HasDLALType (A :: Γ) Δ b B),
      P _ _ _ _ hb → P Γ Δ (.lamImp A b) (.imp A B) (.lamImp hb))
    (happImp : ∀ {Γ Δ A B f impSrc a} (hf : HasDLALType Γ Δ f (.imp A B))
      (ha : HasDLALImpArg Γ impSrc a A),
      P _ _ _ _ hf → Pimp _ _ _ _ ha → P Γ Δ (.appImp f impSrc a) B (.appImp hf ha))
    (hpara : ∀ {Γ Δ args Bs b C} (hargs : HasDLALArgs Γ Δ args Bs)
      (hb : HasDLALType [] (Bs.map some) b C),
      Pargs _ _ _ _ hargs → P _ _ _ _ hb → P Γ Δ (.para args b) (.para C) (.para hargs hb))
    (htLam : ∀ {Γ Δ b A} (hb : HasDLALType (Γ.map tyShift) (Δ.map (Option.map tyShift)) b A),
      P _ _ _ _ hb → P Γ Δ (.tLam b) (.forallTy A) (.tLam hb))
    (htApp : ∀ {Γ Δ f A B} (hf : HasDLALType Γ Δ f (.forallTy A)),
      P _ _ _ _ hf → P Γ Δ (.tApp f B) (substTyTop B A) (.tApp hf))
    (himpClosed : ∀ {Γ a A} (ha : HasDLALType [] [] a A),
      P _ _ _ _ ha → Pimp Γ none a A (.closed ha))
    (himpCap : ∀ {Γ k C A a} (hk : Γ[k]? = some C) (ha : HasDLALType [] [some C] a A),
      P _ _ _ _ ha → Pimp Γ (some k) a A (.cap hk ha))
    (hargsNil : ∀ {Γ Δ}, Pargs Γ Δ [] [] .nil)
    (hargsImp : ∀ {Γ Δ k A as Bs} (hk : Γ[k]? = some A) (has : HasDLALArgs Γ Δ as Bs),
      Pargs _ _ _ _ has → Pargs Γ Δ (.inl k :: as) (A :: Bs) (.consImp hk has))
    (hargsLin : ∀ {Γ Δ₁ Δ₂ Δ u B as Bs} (hsp : CtxSplit Δ₁ Δ₂ Δ)
      (hu : HasDLALType Γ Δ₁ u (.para B)) (has : HasDLALArgs Γ Δ₂ as Bs),
      P _ _ _ _ hu → Pargs _ _ _ _ has →
      Pargs Γ Δ (.inr u :: as) (B :: Bs) (.consLin hsp hu has)) :
    (∀ {Γ Δ t A} (h : HasDLALType Γ Δ t A), P Γ Δ t A h) ∧
    (∀ {Γ impSrc a A} (h : HasDLALImpArg Γ impSrc a A), Pimp Γ impSrc a A h) ∧
    (∀ {Γ Δ args Bs} (h : HasDLALArgs Γ Δ args Bs), Pargs Γ Δ args Bs h) :=
  ⟨HasDLALType.rec (motive_1 := P) (motive_2 := Pimp) (motive_3 := Pargs)
      hvar hlamLin happLin hlamImp happImp hpara htLam htApp himpClosed himpCap
      hargsNil hargsImp hargsLin,
   HasDLALImpArg.rec (motive_1 := P) (motive_2 := Pimp) (motive_3 := Pargs)
      hvar hlamLin happLin hlamImp happImp hpara htLam htApp himpClosed himpCap
      hargsNil hargsImp hargsLin,
   HasDLALArgs.rec (motive_1 := P) (motive_2 := Pimp) (motive_3 := Pargs)
      hvar hlamLin happLin hlamImp happImp hpara htLam htApp himpClosed himpCap
      hargsNil hargsImp hargsLin⟩

private theorem HasDLALArgs.length_eq {Γ Δ args Bs} (h : HasDLALArgs Γ Δ args Bs) :
    args.length = Bs.length :=
  (HasDLALType.inductAll
    (P := fun _ _ _ _ _ => True) (Pimp := fun _ _ _ _ _ => True)
    (Pargs := fun _ _ args Bs _ => args.length = Bs.length)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ => trivial)
    rfl (fun _ _ ih => congrArg Nat.succ ih) (fun _ _ _ _ ih => congrArg Nat.succ ih)).2.2 h

/-- Well-typed terms are both linearly and intuitionistically well-scoped. -/
theorem hasDLALType_scoped :
    (∀ {Γ Δ t A}, HasDLALType Γ Δ t A → linScoped Δ.length t = true ∧ impScoped Γ.length t = true) ∧
    (∀ {Γ impSrc a A}, HasDLALImpArg Γ impSrc a A →
      linScoped (if impSrc.isSome then 1 else 0) a = true ∧
      (match impSrc with | none => True | some j => j < Γ.length) ∧
      impScoped 0 a = true) ∧
    (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
      linScopedArgs Δ.length args = true ∧ impScopedArgs Γ.length args = true) := by
  have h :
      (∀ {Γ Δ t A}, HasDLALType Γ Δ t A → linScoped Δ.length t = true ∧ impScoped Γ.length t = true) ∧
      (∀ {Γ impSrc a A}, HasDLALImpArg Γ impSrc a A →
        linScoped (if impSrc.isSome then 1 else 0) a = true ∧
        (∀ j, impSrc = some j → j < Γ.length) ∧
        impScoped 0 a = true) ∧
      (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
        linScopedArgs Δ.length args = true ∧ impScopedArgs Γ.length args = true) := by
    refine HasDLALType.inductAll
      (P := fun Γ Δ t _ _ => linScoped Δ.length t = true ∧ impScoped Γ.length t = true)
      (Pimp := fun Γ impSrc a _ _ =>
        linScoped (if impSrc.isSome then 1 else 0) a = true ∧
        (∀ j, impSrc = some j → j < Γ.length) ∧
        impScoped 0 a = true)
      (Pargs := fun Γ Δ args _ _ => linScopedArgs Δ.length args = true ∧ impScopedArgs Γ.length args = true)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro Γ Δ i A hi
      have hlt : i < Δ.length := by
        rcases Nat.lt_or_ge i Δ.length with hlt | hge
        · exact hlt
        · simp [List.getElem?_eq_none hge] at hi
      exact ⟨by simp [linScoped, hlt], rfl⟩
    · intro _ _ _ _ _ _ ih; simpa [linScoped, impScoped] using ih
    · intro _ _ _ _ _ _ _ _ hsp _ _ ihf iha
      have hlen := ctxSplit_length_eq hsp
      refine ⟨?_, by simp [impScoped, ihf.2, iha.2]⟩
      simp only [linScoped, Bool.and_eq_true]
      exact ⟨by rw [← hlen.1]; exact ihf.1, by rw [← hlen.2]; exact iha.1⟩
    · intro _ _ _ _ _ _ ih; simpa [linScoped, impScoped] using ih
    · intro _ _ _ _ _ impSrc _ _ ha ihf iha
      refine ⟨by simp [linScoped, ihf.1, iha.1], ?_⟩
      simp only [impScoped, Bool.and_eq_true, ihf.2, iha.2.2, true_and, and_true]
      cases impSrc with
      | none => rfl
      | some j => simp [iha.2.1 j rfl]
    · intro _ _ _ _ _ _ hargs _ ihargs ihb
      simp only [linScoped, impScoped, Bool.and_eq_true, hargs.length_eq]
      exact ⟨⟨ihargs.1, by simpa [List.length_map] using ihb.1⟩,
        ⟨ihargs.2, by simpa using ihb.2⟩⟩
    · intro _ _ _ _ _ ih; simpa [linScoped, impScoped, List.length_map] using ih
    · intro _ _ _ _ _ _ ih; exact ih
    · intro _ _ _ _ iha; exact ⟨iha.1, (fun _ h => by cases h), iha.2⟩
    · intro Γ k _ _ _ hk _ iha
      have hlt : k < Γ.length := by
        rcases Nat.lt_or_ge k Γ.length with hlt | hge
        · exact hlt
        · simp [List.getElem?_eq_none hge] at hk
      exact ⟨iha.1, (fun j hj => by cases hj; exact hlt), iha.2⟩
    · intro _ _; exact ⟨rfl, rfl⟩
    · intro Γ _ k _ _ _ hk _ ihas
      have hlt : k < Γ.length := by
        rcases Nat.lt_or_ge k Γ.length with hlt | hge
        · exact hlt
        · simp [List.getElem?_eq_none hge] at hk
      exact ⟨ihas.1, by simp [impScopedArgs, hlt, ihas.2]⟩
    · intro _ _ _ _ _ _ _ _ hsp _ _ ihu ihas
      have hlen := ctxSplit_length_eq hsp
      refine ⟨?_, by simp [impScopedArgs, ihu.2, ihas.2]⟩
      simp only [linScopedArgs, Bool.and_eq_true]
      exact ⟨by rw [← hlen.1]; exact ihu.1, by rw [← hlen.2]; exact ihas.1⟩
  refine ⟨h.1, fun {Γ impSrc a A} ha => ?_, h.2.2⟩
  obtain ⟨h1, h2, h3⟩ := h.2.1 ha
  refine ⟨h1, ?_, h3⟩
  cases impSrc with
  | none => trivial
  | some j => exact h2 j rfl

/-- Every linear variable occurs at most once in a well-typed term, and positive occurrences
always point to an active `some T` slot in `Δ`. -/
theorem hasDLALType_occLin :
    (∀ {Γ Δ t A}, HasDLALType Γ Δ t A → ∀ x, occLin x t ≤ 1 ∧ (0 < occLin x t → ∃ T, Δ[x]? = some (some T))) ∧
    (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
      ∀ x, occLinArgs x args ≤ 1 ∧ (0 < occLinArgs x args → ∃ T, Δ[x]? = some (some T))) := by
  suffices h :
      (∀ {Γ Δ t A}, HasDLALType Γ Δ t A → ∀ x, occLin x t ≤ 1 ∧ (0 < occLin x t → ∃ T, Δ[x]? = some (some T))) ∧
      (∀ {Γ impSrc a A}, HasDLALImpArg Γ impSrc a A → True) ∧
      (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
        ∀ x, occLinArgs x args ≤ 1 ∧ (0 < occLinArgs x args → ∃ T, Δ[x]? = some (some T))) from
    ⟨fun ht => h.1 ht, fun ha => h.2.2 ha⟩
  refine HasDLALType.inductAll
    (P := fun _ Δ t _ _ => ∀ x, occLin x t ≤ 1 ∧ (0 < occLin x t → ∃ T, Δ[x]? = some (some T)))
    (Pimp := fun _ _ _ _ _ => True)
    (Pargs := fun _ Δ args _ _ => ∀ x, occLinArgs x args ≤ 1 ∧ (0 < occLinArgs x args → ∃ T, Δ[x]? = some (some T)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ i A hi x
    by_cases hx : x = i
    · subst hx; refine ⟨by simp [occLin], fun _ => ⟨A, hi⟩⟩
    · simp [occLin, hx]
  · intro _ _ _ _ _ _ ih x; simpa [occLin] using ih (x + 1)
  · intro _ _ _ _ _ _ f a hsp _ _ ihf iha x
    obtain ⟨hl1, hl2⟩ := ihf x; obtain ⟨hr1, hr2⟩ := iha x
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (occLin x f) with hf0 | hfpos
      · simp [occLin, hf0]; exact hr1
      · obtain ⟨T, hT⟩ := hl2 hfpos
        have hs := (ctxSplit_left_some hsp hT).2
        rcases Nat.eq_zero_or_pos (occLin x a) with ha0 | hapos
        · simp [occLin, ha0]; exact hl1
        · obtain ⟨T', hT'⟩ := hr2 hapos
          rw [hs] at hT'; cases hT'
    · intro hpos
      simp only [occLin] at hpos
      rcases Nat.eq_zero_or_pos (occLin x f) with hf0 | hfpos
      · have hapos : 0 < occLin x a := by omega
        obtain ⟨T, hT⟩ := hr2 hapos
        exact ⟨T, (ctxSplit_right_some hsp hT).1⟩
      · obtain ⟨T, hT⟩ := hl2 hfpos
        exact ⟨T, (ctxSplit_left_some hsp hT).1⟩
  · intro _ _ _ _ _ _ ih x; exact ih x
  · intro _ _ _ _ _ _ _ _ _ ihf _ x; exact ihf x
  · intro _ _ _ _ _ _ _ _ ihas _ x; exact ihas x
  · intro _ Δ _ _ _ ih x
    obtain ⟨h1, h2⟩ := ih x
    refine ⟨h1, fun hpos => ?_⟩
    obtain ⟨T', hT'⟩ := h2 hpos
    simp only [List.getElem?_map] at hT'
    cases hdx : Δ[x]? with
    | none => rw [hdx] at hT'; simp at hT'
    | some o =>
        cases o with
        | none => rw [hdx] at hT'; simp at hT'
        | some T => exact ⟨T, rfl⟩
  · intro _ _ _ _ _ _ ih x; exact ih x
  · intros; trivial
  · intros; trivial
  · intro _ _ x; simp [occLinArgs]
  · intro _ _ _ _ _ _ _ _ ihas x; exact ihas x
  · intro _ _ _ _ u _ as _ hsp _ _ ihu ihas x
    obtain ⟨hu1, hu2⟩ := ihu x; obtain ⟨ha1, ha2⟩ := ihas x
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (occLin x u) with hf0 | hfpos
      · simp [occLinArgs, hf0]; exact ha1
      · obtain ⟨T, hT⟩ := hu2 hfpos
        have hs := (ctxSplit_left_some hsp hT).2
        rcases Nat.eq_zero_or_pos (occLinArgs x as) with ha0 | hapos
        · simp [occLinArgs, ha0]; exact hu1
        · obtain ⟨T', hT'⟩ := ha2 hapos
          rw [hs] at hT'; cases hT'
    · intro hpos
      simp only [occLinArgs] at hpos
      rcases Nat.eq_zero_or_pos (occLin x u) with hf0 | hfpos
      · have hapos : 0 < occLinArgs x as := by omega
        obtain ⟨T, hT⟩ := ha2 hapos
        exact ⟨T, (ctxSplit_right_some hsp hT).1⟩
      · obtain ⟨T, hT⟩ := hu2 hfpos
        exact ⟨T, (ctxSplit_left_some hsp hT).1⟩

/-- Choice-free affine linear weakening for `HasDLALType` and `HasDLALArgs`. -/
theorem hasDLALType_weakenLin :
    (∀ {Γ Δ t A}, HasDLALType Γ Δ t A → ∀ {Δ'}, LinWeaken Δ Δ' → HasDLALType Γ Δ' t A) ∧
    (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs → ∀ {Δ'}, LinWeaken Δ Δ' → HasDLALArgs Γ Δ' args Bs) := by
  suffices h :
      (∀ {Γ Δ t A}, HasDLALType Γ Δ t A → ∀ {Δ'}, LinWeaken Δ Δ' → HasDLALType Γ Δ' t A) ∧
      (∀ {Γ impSrc a A}, HasDLALImpArg Γ impSrc a A → True) ∧
      (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs → ∀ {Δ'}, LinWeaken Δ Δ' → HasDLALArgs Γ Δ' args Bs) from
    ⟨fun ht => h.1 ht, fun ha => h.2.2 ha⟩
  refine HasDLALType.inductAll
    (P := fun Γ Δ t A _ => ∀ {Δ'}, LinWeaken Δ Δ' → HasDLALType Γ Δ' t A)
    (Pimp := fun _ _ _ _ _ => True)
    (Pargs := fun Γ Δ args Bs _ => ∀ {Δ'}, LinWeaken Δ Δ' → HasDLALArgs Γ Δ' args Bs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ hi _ hw; exact .var (hw _ _ hi)
  · intro _ _ _ _ _ _ ih _ hw
    exact .lamLin (ih (fun i T hi => by cases i with | zero => exact hi | succ n => exact hw n T hi))
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihf iha Δ' hw
    obtain ⟨hsp', hw1, hw2⟩ := ctxSplit_linWeaken hsp Δ' hw
    exact .appLin hsp' (ihf hw1) (iha hw2)
  · intro _ _ _ _ _ _ ih _ hw; exact .lamImp (ih hw)
  · intro _ _ _ _ _ _ _ _ ha ihf _ _ hw; exact .appImp (ihf hw) ha
  · intro _ _ _ _ _ _ _ hb ihas _ _ hw; exact .para (ihas hw) hb
  · intro _ Δ _ _ _ ih Δ' hw
    refine .tLam (ih (fun i T hi => ?_))
    simp only [List.getElem?_map] at hi ⊢
    cases hΔi : Δ[i]? with
    | none => rw [hΔi] at hi; simp at hi
    | some o =>
        rw [hΔi] at hi
        cases o with
        | none => simp at hi
        | some B =>
            simp only [Option.map_some, Option.some.injEq] at hi
            subst hi; rw [hw i B hΔi]; rfl
  · intro _ _ _ _ _ _ ih _ hw; exact .tApp (ih hw)
  · intros; trivial
  · intros; trivial
  · intro _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ hk _ ihas _ hw; exact .consImp hk (ihas hw)
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihu ihas Δ' hw
    obtain ⟨hsp', hw1, hw2⟩ := ctxSplit_linWeaken hsp Δ' hw
    exact .consLin hsp' (ihu hw1) (ihas hw2)

/-- Inserting an unused `none` slot at index `k` in `Δ` preserves typing under `renLin (insertRen k)`. -/
theorem hasDLALType_insertNone :
    (∀ {Γ Δ t A}, HasDLALType Γ Δ t A → ∀ k, HasDLALType Γ (ctxInsertNone k Δ) (renLin (insertRen k) t) A) ∧
    (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
      ∀ k, HasDLALArgs Γ (ctxInsertNone k Δ) (renLinArgs (insertRen k) args) Bs) := by
  suffices h :
      (∀ {Γ Δ t A}, HasDLALType Γ Δ t A → ∀ k, HasDLALType Γ (ctxInsertNone k Δ) (renLin (insertRen k) t) A) ∧
      (∀ {Γ impSrc a A}, HasDLALImpArg Γ impSrc a A → True) ∧
      (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
        ∀ k, HasDLALArgs Γ (ctxInsertNone k Δ) (renLinArgs (insertRen k) args) Bs) from
    ⟨fun ht => h.1 ht, fun ha => h.2.2 ha⟩
  refine HasDLALType.inductAll
    (P := fun Γ Δ t A _ => ∀ k, HasDLALType Γ (ctxInsertNone k Δ) (renLin (insertRen k) t) A)
    (Pimp := fun _ _ _ _ _ => True)
    (Pargs := fun Γ Δ args Bs _ =>
      ∀ k, HasDLALArgs Γ (ctxInsertNone k Δ) (renLinArgs (insertRen k) args) Bs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ hi k
    refine .var ?_
    rw [ctxInsertNone_getElem?]; exact hi
  · intro Γ Δ A B b _ ih k
    have hcongr := renLin_congr_all.1 b (liftRen 1 (insertRen k)) (insertRen (k + 1)) fun x => by
      cases x with
      | zero => simp [liftRen, insertRen]
      | succ n =>
          simp only [liftRen, insertRen]
          by_cases hn : n < k <;> simp [hn, show (n + 1 < k + 1) ↔ n < k by omega]
    refine .lamLin ?_
    change HasDLALType Γ (ctxInsertNone (k + 1) (some A :: Δ)) (renLin (liftRen 1 (insertRen k)) b) B
    rw [hcongr]; exact ih (k + 1)
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihf iha k; exact .appLin (ctxSplit_ctxInsertNone k hsp) (ihf k) (iha k)
  · intro _ _ _ _ _ _ ih k; exact .lamImp (ih k)
  · intro _ _ _ _ _ _ _ _ ha ihf _ k; exact .appImp (ihf k) ha
  · intro _ _ _ _ _ _ _ hb ihas _ k; exact .para (ihas k) hb
  · intro Γ Δ b A _ ih k
    have hmap : ∀ (k : Nat) (Δ : LinCtx),
        (ctxInsertNone k Δ).map (Option.map tyShift) =
        ctxInsertNone k (Δ.map (Option.map tyShift)) := by
      intro k Δ; induction k generalizing Δ with
      | zero => rfl
      | succ k ihk => cases Δ <;> simp [ctxInsertNone, ihk]
    refine .tLam ?_
    rw [hmap]; exact ih k
  · intro _ _ _ _ _ _ ih k; exact .tApp (ih k)
  · intros; trivial
  · intros; trivial
  · intro _ _ _; exact .nil
  · intro _ _ _ _ _ _ hk _ ihas k; exact .consImp hk (ihas k)
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihu ihas k; exact .consLin (ctxSplit_ctxInsertNone k hsp) (ihu k) (ihas k)

/-- Shifting the linear context by `none :: Δ` under `renLin Nat.succ`. -/
theorem hasDLALType_shiftLin {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) : HasDLALType Γ (none :: Δ) (renLin Nat.succ t) A := by
  have h0 := hasDLALType_insertNone.1 ht 0
  have hren : renLin (insertRen 0) t = renLin Nat.succ t :=
    renLin_congr_all.1 t (insertRen 0) Nat.succ fun _ => rfl
  rwa [hren] at h0

/-- Shifting the linear context by `List.replicate m none ++ Δ` under `renLin (· + m)`. -/
theorem hasDLALType_shiftLinN (m : Nat) {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) :
    HasDLALType Γ (List.replicate m none ++ Δ) (renLin (· + m) t) A := by
  induction m generalizing t with
  | zero =>
      have hid : renLin (· + 0) t = t :=
        (renLin_congr_all.1 t _ id fun _ => rfl).trans (renLin_id_all.1 t)
      rw [hid]; exact ht
  | succ m ih =>
      have h1 := hasDLALType_shiftLin (ih ht)
      have hcomp : renLin Nat.succ (renLin (· + m) t) = renLin (· + (m + 1)) t :=
        (renLin_comp_all.1 t Nat.succ (· + m)).trans (renLin_congr_all.1 t _ _ fun x => by omega)
      rw [List.replicate_succ, List.cons_append]
      rw [hcomp] at h1
      exact h1

/-- General intuitionistic context renaming (covering both weakening and contraction in `Γ`). -/
theorem hasDLALType_renImp :
    (∀ {Γ Δ t A}, HasDLALType Γ Δ t A →
      ∀ {Γ' : ImpCtx} {ρ : Nat → Nat}, (∀ k T, Γ[k]? = some T → Γ'[ρ k]? = some T) →
      HasDLALType Γ' Δ (renImp ρ t) A) ∧
    (∀ {Γ impSrc a A}, HasDLALImpArg Γ impSrc a A →
      ∀ {Γ' : ImpCtx} {ρ : Nat → Nat}, (∀ k T, Γ[k]? = some T → Γ'[ρ k]? = some T) →
      HasDLALImpArg Γ' (impSrc.map ρ) a A) ∧
    (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
      ∀ {Γ' : ImpCtx} {ρ : Nat → Nat}, (∀ k T, Γ[k]? = some T → Γ'[ρ k]? = some T) →
      HasDLALArgs Γ' Δ (renImpArgs ρ args) Bs) := by
  refine HasDLALType.inductAll
    (P := fun Γ Δ t A _ =>
      ∀ {Γ' ρ}, (∀ k T, Γ[k]? = some T → Γ'[ρ k]? = some T) → HasDLALType Γ' Δ (renImp ρ t) A)
    (Pimp := fun Γ impSrc a A _ =>
      ∀ {Γ' ρ}, (∀ k T, Γ[k]? = some T → Γ'[ρ k]? = some T) → HasDLALImpArg Γ' (impSrc.map ρ) a A)
    (Pargs := fun Γ Δ args Bs _ =>
      ∀ {Γ' ρ}, (∀ k T, Γ[k]? = some T → Γ'[ρ k]? = some T) → HasDLALArgs Γ' Δ (renImpArgs ρ args) Bs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ hi _ _ _; exact .var hi
  · intro _ _ _ _ _ _ ih _ _ hρ; exact .lamLin (ih hρ)
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihf iha _ _ hρ; exact .appLin hsp (ihf hρ) (iha hρ)
  · intro _ _ A _ _ _ ih Γ' ρ hρ
    exact .lamImp (ih (Γ' := A :: Γ') (ρ := liftRen 1 ρ) fun k T hk => by
      cases k with | zero => exact hk | succ n => exact hρ n T hk)
  · intro _ _ _ _ _ _ _ _ _ ihf iha _ _ hρ; exact .appImp (ihf hρ) (iha hρ)
  · intro _ _ _ _ _ _ _ hb ihas _ _ _ hρ; exact .para (ihas hρ) hb
  · intro Γ _ _ _ _ ih Γ' ρ hρ
    refine .tLam (ih (Γ' := Γ'.map tyShift) (ρ := ρ) fun k T hk => ?_)
    simp only [List.getElem?_map] at hk ⊢
    cases hΓk : Γ[k]? with
    | none => rw [hΓk] at hk; simp at hk
    | some U =>
        rw [hΓk] at hk; simp only [Option.map_some, Option.some.injEq] at hk
        subst hk; rw [hρ k U hΓk]; rfl
  · intro _ _ _ _ _ _ ih _ _ hρ; exact .tApp (ih hρ)
  · intro _ _ _ ha _ _ _ _; exact .closed ha
  · intro _ _ _ _ _ hk ha _ _ _ hρ; exact .cap (hρ _ _ hk) ha
  · intro _ _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ hk _ ihas _ _ hρ; exact .consImp (hρ _ _ hk) (ihas hρ)
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihu ihas _ _ hρ; exact .consLin hsp (ihu hρ) (ihas hρ)

/-- Type substitution preserves `HasDLALType`, `HasDLALImpArg`, and `HasDLALArgs`. -/
theorem hasDLALType_tySubst :
    (∀ {Γ Δ t A}, HasDLALType Γ Δ t A →
      ∀ σ : Nat → DLALType, HasDLALType (Γ.map (substTy σ)) (Δ.map (Option.map (substTy σ)))
        (tySubstTerm σ t) (substTy σ A)) ∧
    (∀ {Γ impSrc a A}, HasDLALImpArg Γ impSrc a A →
      ∀ σ : Nat → DLALType, HasDLALImpArg (Γ.map (substTy σ)) impSrc (tySubstTerm σ a) (substTy σ A)) ∧
    (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
      ∀ σ : Nat → DLALType, HasDLALArgs (Γ.map (substTy σ)) (Δ.map (Option.map (substTy σ)))
        (tySubstTermArgs σ args) (Bs.map (substTy σ))) := by
  refine HasDLALType.inductAll
    (P := fun Γ Δ t A _ => ∀ σ, HasDLALType (Γ.map (substTy σ))
      (Δ.map (Option.map (substTy σ))) (tySubstTerm σ t) (substTy σ A))
    (Pimp := fun Γ impSrc a A _ =>
      ∀ σ, HasDLALImpArg (Γ.map (substTy σ)) impSrc (tySubstTerm σ a) (substTy σ A))
    (Pargs := fun Γ Δ args Bs _ => ∀ σ, HasDLALArgs (Γ.map (substTy σ))
      (Δ.map (Option.map (substTy σ))) (tySubstTermArgs σ args) (Bs.map (substTy σ)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ hi σ; exact .var (by simp [List.getElem?_map, hi])
  · intro _ _ _ _ _ _ ih σ; exact .lamLin (ih σ)
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihf iha σ; exact .appLin (ctxSplit_map_substTy σ hsp) (ihf σ) (iha σ)
  · intro _ _ _ _ _ _ ih σ; exact .lamImp (ih σ)
  · intro _ _ _ _ _ _ _ _ _ ihf iha σ; exact .appImp (ihf σ) (iha σ)
  · intro _ _ _ _ _ _ _ _ ihas ihb σ
    refine .para (ihas σ) ?_
    simpa [List.map_map, Function.comp_def] using ihb σ
  · intro Γ Δ _ _ _ ih σ
    refine .tLam ?_
    have hcomm : ∀ X : DLALType, substTy (liftTySubst σ) (tyShift X) = tyShift (substTy σ X) := by
      intro X; simp only [tyShift, substTy_renTy, renTy_substTy]
      exact substTy_congr (fun _ => rfl) X
    have hΓ : (Γ.map tyShift).map (substTy (liftTySubst σ)) = (Γ.map (substTy σ)).map tyShift := by
      simp [List.map_map, Function.comp_def, hcomm]
    have hΔ : (Δ.map (Option.map tyShift)).map (Option.map (substTy (liftTySubst σ))) =
        (Δ.map (Option.map (substTy σ))).map (Option.map tyShift) := by
      simp only [List.map_map, Function.comp_def]
      refine List.map_congr_left fun x _ => ?_; cases x <;> simp [hcomm]
    rw [← hΓ, ← hΔ]; exact ih (liftTySubst σ)
  · intro _ _ _ _ B _ ih σ
    have ht := HasDLALType.tApp (B := substTy σ B) (ih σ)
    simpa [tySubstTerm, substTy_substTyTop] using ht
  · intro _ _ _ _ iha σ; exact .closed (by simpa using iha σ)
  · intro _ _ C _ _ hk _ iha σ
    exact .cap (C := substTy σ C) (by simp [List.getElem?_map, hk]) (by simpa using iha σ)
  · intro _ _ _; exact .nil
  · intro _ _ _ _ _ _ hk _ ihas σ; exact .consImp (by simp [List.getElem?_map, hk]) (ihas σ)
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihu ihas σ; exact .consLin (ctxSplit_map_substTy σ hsp) (ihu σ) (ihas σ)

/-- Type variable renaming preserves `HasDLALType`. -/
theorem hasDLALType_tyRename {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ξ : Nat → Nat) (ht : HasDLALType Γ Δ t A) :
    HasDLALType (Γ.map (renTy ξ)) (Δ.map (Option.map (renTy ξ))) (tyRenameTerm ξ t) (renTy ξ A) := by
  have hs := hasDLALType_tySubst.1 ht (fun x => .tvar (ξ x))
  rw [← tyRenameTerm_eq_tySubstTerm_all.1 t ξ] at hs
  have hΓ : Γ.map (renTy ξ) = Γ.map (substTy fun x => .tvar (ξ x)) :=
    List.map_congr_left fun B _ => renTy_eq_substTy ξ B
  have hΔ : Δ.map (Option.map (renTy ξ)) = Δ.map (Option.map (substTy fun x => .tvar (ξ x))) := by
    refine List.map_congr_left fun o _ => ?_; cases o <;> simp [renTy_eq_substTy]
  rw [hΓ, hΔ, renTy_eq_substTy ξ A]; exact hs

/-- Top-level type instantiation preserves typing (`∀α. A` eliminated at `B`). -/
theorem hasDLALType_tySubstTop {Γ : ImpCtx} {Δ : LinCtx} {b : DLALTerm} {A B : DLALType}
    (hb : HasDLALType (Γ.map tyShift) (Δ.map (Option.map tyShift)) b A) :
    HasDLALType Γ Δ (tySubstTermTop B b) (substTyTop B A) := by
  have hs := hasDLALType_tySubst.1 hb (fun | 0 => B | n + 1 => .tvar n)
  have hΓ : ∀ L : ImpCtx, (L.map tyShift).map (substTy fun | 0 => B | n + 1 => .tvar n) = L := by
    intro L; induction L with
    | nil => rfl
    | cons X L ihL =>
        have hX : substTy (fun | 0 => B | n + 1 => .tvar n) (tyShift X) = X := substTyTop_tyShift B X
        simp only [List.map_cons]; rw [hX, ihL]
  have hΔ : ∀ L : LinCtx,
      (L.map (Option.map tyShift)).map (Option.map (substTy fun | 0 => B | n + 1 => .tvar n)) = L := by
    intro L; induction L with
    | nil => rfl
    | cons o L ihL =>
        cases o with
        | none => exact congrArg (none :: ·) ihL
        | some X =>
            have hX : substTy (fun | 0 => B | n + 1 => .tvar n) (tyShift X) = X := substTyTop_tyShift B X
            simp only [List.map_cons, Option.map_some]; rw [hX, ihL]
  rw [hΓ Γ, hΔ Δ] at hs
  exact hs

/-- Disjoint linear-substitution typing invariant `SubstLinTyping Γ σ Δ Δ'`: partitions `Δ'`
disjointly across active `some B` slots of `Δ`, typing each `σ i` in `Γ` with its own slice. -/
inductive SubstLinTyping (Γ : ImpCtx) : (Nat → DLALTerm) → LinCtx → LinCtx → Prop where
  | nil {σ : Nat → DLALTerm} (Δ' : LinCtx) : SubstLinTyping Γ σ [] Δ'
  | skip {σ : Nat → DLALTerm} {Δ Δ' : LinCtx} :
      SubstLinTyping Γ (fun i => σ (i + 1)) Δ Δ' →
      SubstLinTyping Γ σ (none :: Δ) Δ'
  | cons {σ : Nat → DLALTerm} {Δ₁ Δ₂ Δ' : LinCtx} {B : DLALType} {Δ : LinCtx} :
      CtxSplit Δ₁ Δ₂ Δ' →
      HasDLALType Γ Δ₁ (σ 0) B →
      SubstLinTyping Γ (fun i => σ (i + 1)) Δ Δ₂ →
      SubstLinTyping Γ σ (some B :: Δ) Δ'

/-- Pointwise equality of linear substitutions preserves `SubstLinTyping`. -/
theorem SubstLinTyping.congr {Γ : ImpCtx} {σ σ' : Nat → DLALTerm}
    (h : ∀ i, σ i = σ' i) :
    ∀ {Δ Δ' : LinCtx}, SubstLinTyping Γ σ Δ Δ' → SubstLinTyping Γ σ' Δ Δ'
  | _, _, .nil Δ' => .nil Δ'
  | _, _, .skip hs => .skip (SubstLinTyping.congr (fun i => h (i + 1)) hs)
  | _, _, .cons hsp h0 hs =>
      .cons hsp (by rw [← h 0]; exact h0) (SubstLinTyping.congr (fun i => h (i + 1)) hs)

/-- Weakening the target context of `SubstLinTyping`. -/
theorem substLinTyping_weakenLin {Γ : ImpCtx} {σ : Nat → DLALTerm} :
    ∀ {Δ Δ' Δ'' : LinCtx}, SubstLinTyping Γ σ Δ Δ' → LinWeaken Δ' Δ'' →
      SubstLinTyping Γ σ Δ Δ''
  | _, _, _, .nil _, _ => .nil _
  | _, _, _, .skip hsub, hw => .skip (substLinTyping_weakenLin hsub hw)
  | _, _, _, .cons hsp h0 hsub, hw =>
      let ⟨hsp', hw1, hw2⟩ := ctxSplit_linWeaken hsp _ hw
      .cons hsp' (hasDLALType_weakenLin.1 h0 hw1) (substLinTyping_weakenLin hsub hw2)

/-- Lookup in `SubstLinTyping` recovers well-typedness of `σ i` in the whole target context. -/
theorem substLinTyping_lookup {Γ : ImpCtx} {σ : Nat → DLALTerm} :
    ∀ {Δ Δ' : LinCtx}, SubstLinTyping Γ σ Δ Δ' → ∀ {i : Nat} {A : DLALType},
      Δ[i]? = some (some A) → HasDLALType Γ Δ' (σ i) A
  | [], _, .nil _, _, _, hi => by simp at hi
  | none :: _, _, .skip _hsub, 0, _, hi => by simp at hi
  | none :: _, _, .skip hsub, n + 1, A, hi => substLinTyping_lookup hsub hi
  | some B :: _, Δ', .cons hsp h0 _, 0, A, hi => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hasDLALType_weakenLin.1 h0 (fun j T hj => (ctxSplit_left_some hsp hj).1)
  | some _ :: _, Δ', .cons hsp _ hsub, n + 1, A, hi =>
      hasDLALType_weakenLin.1 (substLinTyping_lookup hsub hi)
        (fun j T hj => (ctxSplit_right_some hsp hj).1)

/-- Splitting `SubstLinTyping` across `CtxSplit Δa Δb Δ`. -/
theorem substLinTyping_split {Γ : ImpCtx} {σ : Nat → DLALTerm} :
    ∀ {Δa Δb Δ Δ' : LinCtx}, CtxSplit Δa Δb Δ → SubstLinTyping Γ σ Δ Δ' →
      ∃ Δa' Δb' : LinCtx, CtxSplit Δa' Δb' Δ' ∧
        SubstLinTyping Γ σ Δa Δa' ∧ SubstLinTyping Γ σ Δb Δb'
  | _, _, _, Δ', .nil, _ =>
      ⟨Δ', List.replicate Δ'.length none, ctxSplit_none_right Δ', .nil _, .nil _⟩
  | _, _, _, Δ', .cons he hsp, hsub => by
      cases he with
      | none =>
          cases hsub with
          | skip hsub' =>
              obtain ⟨Δa', Δb', hsp', ha, hb⟩ := substLinTyping_split hsp hsub'
              exact ⟨Δa', Δb', hsp', .skip ha, .skip hb⟩
      | left A =>
          cases hsub with
          | cons hsp' h0 hsub' =>
              obtain ⟨Δ₂a, Δ₂b, hsp2, ha, hb⟩ := substLinTyping_split hsp hsub'
              obtain ⟨Δa', hsp_l, hsp_tot⟩ := ctxSplit_assoc_right hsp2 hsp'
              exact ⟨Δa', Δ₂b, hsp_tot, .cons hsp_l h0 ha, .skip hb⟩
      | right A =>
          cases hsub with
          | cons hsp' h0 hsub' =>
              obtain ⟨Δ₂a, Δ₂b, hsp2, ha, hb⟩ := substLinTyping_split hsp hsub'
              obtain ⟨Δb', hsp_r, hsp_tot⟩ := ctxSplit_assoc_left hsp2 (ctxSplit_comm hsp')
              exact ⟨Δ₂a, Δb', hsp_tot, .skip ha, .cons (ctxSplit_comm hsp_r) h0 hb⟩

/-- Prepending an unused `none` slot to `Δ'` while shifting `σ` linearly by `+1`. -/
theorem substLinTyping_shiftLin {Γ : ImpCtx} {σ : Nat → DLALTerm} :
    ∀ {Δ Δ' : LinCtx}, SubstLinTyping Γ σ Δ Δ' →
      SubstLinTyping Γ (fun i => renLin Nat.succ (σ i)) Δ (none :: Δ')
  | _, _, .nil Δ' => .nil (none :: Δ')
  | _, _, .skip h => .skip (substLinTyping_shiftLin h)
  | _, _, .cons hsp h0 h => .cons (.cons .none hsp) (hasDLALType_shiftLin h0) (substLinTyping_shiftLin h)

/-- Identity substitution `DLALTerm.var` satisfies `SubstLinTyping`. -/
theorem substLinTyping_id (Γ : ImpCtx) :
    ∀ Δ : LinCtx, SubstLinTyping Γ DLALTerm.var Δ Δ
  | [] => .nil []
  | none :: Δ => .skip (substLinTyping_shiftLin (substLinTyping_id Γ Δ))
  | some A :: Δ =>
      .cons (.cons (.left A) (ctxSplit_none_left Δ)) (.var rfl)
        (substLinTyping_shiftLin (substLinTyping_id Γ Δ))

/-- Lifting `SubstLinTyping` under `lamLin` (`some A :: Δ`). -/
theorem substLinTyping_lift {Γ : ImpCtx} {σ : Nat → DLALTerm} {Δ Δ' : LinCtx}
    (A : DLALType) (h : SubstLinTyping Γ σ Δ Δ') :
    SubstLinTyping Γ (liftLinSubst 1 σ) (some A :: Δ) (some A :: Δ') := by
  refine .cons (.cons (.left A) (ctxSplit_none_left Δ')) (.var rfl) ?_
  refine SubstLinTyping.congr (fun i => ?_) (substLinTyping_shiftLin h)
  exact renLin_congr_all.1 (σ i) Nat.succ (· + 1) fun _ => rfl

/-- Shifting intuitionistic context `Γ` to `B :: Γ` across `SubstLinTyping`. -/
theorem substLinTyping_shiftImp {Γ : ImpCtx} {σ : Nat → DLALTerm} (B : DLALType) :
    ∀ {Δ Δ' : LinCtx}, SubstLinTyping Γ σ Δ Δ' →
      SubstLinTyping (B :: Γ) (shiftImpInLinSubst σ) Δ Δ'
  | _, _, .nil Δ' => .nil Δ'
  | _, _, .skip h => .skip (substLinTyping_shiftImp B h)
  | _, _, .cons hsp h0 h =>
      .cons hsp (hasDLALType_renImp.1 h0 (fun _ _ hk => hk)) (substLinTyping_shiftImp B h)

/-- Shifting type variables across `SubstLinTyping` (used under `tLam`). -/
theorem substLinTyping_tyShift {Γ : ImpCtx} {σ : Nat → DLALTerm} :
    ∀ {Δ Δ' : LinCtx}, SubstLinTyping Γ σ Δ Δ' →
      SubstLinTyping (Γ.map tyShift) (fun i => tyShiftTerm (σ i))
        (Δ.map (Option.map tyShift)) (Δ'.map (Option.map tyShift))
  | _, _, .nil Δ' => .nil _
  | _, _, .skip h => .skip (substLinTyping_tyShift h)
  | _, _, .cons hsp h0 h =>
      .cons (ctxSplit_map_renTy Nat.succ hsp)
        (hasDLALType_tyRename Nat.succ h0) (substLinTyping_tyShift h)

/-- General simultaneous linear substitution theorem for `HasDLALType` and `HasDLALArgs`. -/
theorem hasDLALType_substLin :
    (∀ {Γ Δ t A}, HasDLALType Γ Δ t A →
      ∀ {σ Δ'}, SubstLinTyping Γ σ Δ Δ' → HasDLALType Γ Δ' (substLin σ t) A) ∧
    (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
      ∀ {σ Δ'}, SubstLinTyping Γ σ Δ Δ' → HasDLALArgs Γ Δ' (substLinArgs σ args) Bs) := by
  suffices h :
      (∀ {Γ Δ t A}, HasDLALType Γ Δ t A →
        ∀ {σ Δ'}, SubstLinTyping Γ σ Δ Δ' → HasDLALType Γ Δ' (substLin σ t) A) ∧
      (∀ {Γ impSrc a A}, HasDLALImpArg Γ impSrc a A → True) ∧
      (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs →
        ∀ {σ Δ'}, SubstLinTyping Γ σ Δ Δ' → HasDLALArgs Γ Δ' (substLinArgs σ args) Bs) from
    ⟨fun ht => h.1 ht, fun ha => h.2.2 ha⟩
  refine HasDLALType.inductAll
    (P := fun Γ Δ t A _ => ∀ {σ Δ'}, SubstLinTyping Γ σ Δ Δ' → HasDLALType Γ Δ' (substLin σ t) A)
    (Pimp := fun _ _ _ _ _ => True)
    (Pargs := fun Γ Δ args Bs _ =>
      ∀ {σ Δ'}, SubstLinTyping Γ σ Δ Δ' → HasDLALArgs Γ Δ' (substLinArgs σ args) Bs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ hi _ _ hsub; exact substLinTyping_lookup hsub hi
  · intro _ _ _ _ _ _ ih _ _ hsub; exact .lamLin (ih (substLinTyping_lift _ hsub))
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihf iha _ _ hsub
    obtain ⟨Δa', Δb', hsp', ha, hb⟩ := substLinTyping_split hsp hsub
    exact .appLin hsp' (ihf ha) (iha hb)
  · intro _ _ _ _ _ _ ih _ _ hsub; exact .lamImp (ih (substLinTyping_shiftImp _ hsub))
  · intro _ _ _ _ _ _ _ _ ha ihf _ _ _ hsub; exact .appImp (ihf hsub) ha
  · intro _ _ _ _ _ _ _ hb ihas _ _ _ hsub; exact .para (ihas hsub) hb
  · intro _ _ _ _ _ ih _ _ hsub; exact .tLam (ih (substLinTyping_tyShift hsub))
  · intro _ _ _ _ _ _ ih _ _ hsub; exact .tApp (ih hsub)
  · intros; trivial
  · intros; trivial
  · intro _ _ _ Δ' _; exact .nil
  · intro _ _ _ _ _ _ hk _ ihas _ _ hsub; exact .consImp hk (ihas hsub)
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihu ihas _ _ hsub
    obtain ⟨Δa', Δb', hsp', ha, hb⟩ := substLinTyping_split hsp hsub
    exact .consLin hsp' (ihu ha) (ihas hb)

/-- Top-level single-variable linear substitution (`betaLin`) preserves typing. -/
theorem hasDLALType_substLin0 {Γ : ImpCtx} {Δ₁ Δ₂ Δ : LinCtx} {A B : DLALType} {a b : DLALTerm}
    (hsp : CtxSplit Δ₁ Δ₂ Δ) (ha : HasDLALType Γ Δ₁ a A)
    (hb : HasDLALType Γ (some A :: Δ₂) b B) :
    HasDLALType Γ Δ (substLin0 a b) B :=
  hasDLALType_substLin.1 hb (.cons hsp ha (substLinTyping_id Γ Δ₂))

/-- Remove index `k` from intuitionistic context `Γ`. -/
def impRem : Nat → ImpCtx → ImpCtx
  | 0, _ :: Γ => Γ
  | k + 1, B :: Γ => B :: impRem k Γ
  | _, [] => []

/-- Lookup `< k` in `impRem k Γ`. -/
theorem impRem_getElem?_lt : ∀ (k j : Nat) (Γ : ImpCtx), j < k → (impRem k Γ)[j]? = Γ[j]?
  | 0, _, _, hj => by omega
  | k + 1, 0, [], hj => rfl
  | k + 1, 0, _ :: _, hj => rfl
  | k + 1, j + 1, [], hj => rfl
  | k + 1, j + 1, _ :: Γ, hj => impRem_getElem?_lt k j Γ (by omega)

/-- Lookup `> k` in `impRem k Γ`. -/
theorem impRem_getElem?_gt : ∀ (k j : Nat) (Γ : ImpCtx), k < j → (impRem k Γ)[j - 1]? = Γ[j]?
  | _, 0, _, hj => by omega
  | 0, _ + 1, [], _ => rfl
  | 0, _ + 1, _ :: _, _ => rfl
  | k + 1, j + 1, [], hj => by cases j <;> simp [impRem] at *
  | k + 1, j + 1, _ :: Γ, hj => by
      have hgt : k < j := by omega
      have ih := impRem_getElem?_gt k j Γ hgt
      cases j with
      | zero => omega
      | succ m => simpa [impRem] using ih

/-- `impRem` commutes with `List.map`. -/
theorem impRem_map (f : DLALType → DLALType) :
    ∀ (k : Nat) (Γ : ImpCtx), impRem k (Γ.map f) = (impRem k Γ).map f
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: Γ => congrArg (f _ :: ·) (impRem_map f k Γ)

/-- Lifting `HasDLALImpArg` across `B :: Γ'` and `impSrc.map Nat.succ`. -/
theorem hasDLALImpArg_shift {Γ' : ImpCtx} {impSrc : Option Nat} {a : DLALTerm} {A B : DLALType}
    (h : HasDLALImpArg Γ' impSrc a A) : HasDLALImpArg (B :: Γ') (impSrc.map Nat.succ) a A := by
  cases h with
  | closed ha => exact .closed ha
  | cap hk ha => exact .cap hk ha

/-- Shifting type variables inside `HasDLALImpArg` (`tLam` case of `substImp`). -/
theorem hasDLALImpArg_tyShift {Γ' : ImpCtx} {impSrc : Option Nat} {a : DLALTerm} {A : DLALType}
    (h : HasDLALImpArg Γ' impSrc a A) :
    HasDLALImpArg (Γ'.map tyShift) impSrc (tyShiftTerm a) (tyShift A) := by
  cases h with
  | closed ha => exact .closed (by simpa [tyShiftTerm, tyShift] using hasDLALType_tyRename Nat.succ ha)
  | @cap _ _ C _ _ hk ha =>
      exact .cap (C := tyShift C) (by simp [List.getElem?_map, hk])
        (by simpa [tyShiftTerm, tyShift] using hasDLALType_tyRename Nat.succ ha)

/-- Weakening a `[some C]` derivation into `some C :: Bs.map some`. -/
private theorem hasDLALType_singleton_head {C A : DLALType} {a : DLALTerm}
    (ha : HasDLALType [] [some C] a A) (tail : LinCtx) :
    HasDLALType [] (some C :: tail) a A :=
  hasDLALType_weakenLin.1 ha fun i T hi => by
    cases i with | zero => exact hi | succ _ => simp at hi

/-- Weakening a `[]` derivation into an arbitrary all-`none` context. -/
private theorem hasDLALType_empty_lin {A : DLALType} {a : DLALTerm}
    (ha : HasDLALType [] [] a A) (Δ : LinCtx) : HasDLALType [] Δ a A :=
  hasDLALType_weakenLin.1 ha fun _ _ hi => by simp at hi

/-- Single-slot intuitionistic substitution preserves typing across `HasDLALType`. -/
theorem hasDLALType_substImp :
    ∀ {Γ Δ t T}, HasDLALType Γ Δ t T → ∀ {k impSrc arg A},
      Γ[k]? = some A → HasDLALImpArg (impRem k Γ) impSrc arg A →
      HasDLALType (impRem k Γ) Δ (substImp k impSrc arg t) T := by
  suffices h :
      (∀ {Γ Δ t T}, HasDLALType Γ Δ t T → ∀ {k impSrc arg A},
        Γ[k]? = some A → HasDLALImpArg (impRem k Γ) impSrc arg A →
        HasDLALType (impRem k Γ) Δ (substImp k impSrc arg t) T) ∧
      (∀ {Γ impSrc' a T}, HasDLALImpArg Γ impSrc' a T → ∀ {k impSrc arg A},
        Γ[k]? = some A → HasDLALImpArg (impRem k Γ) impSrc arg A → True) ∧
      (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs → ∀ {k impSrc arg A},
        Γ[k]? = some A → HasDLALImpArg (impRem k Γ) impSrc arg A →
        ∃ Bs' : List DLALType,
          HasDLALArgs (impRem k Γ) Δ (substImpPara k impSrc arg args).1 Bs' ∧
          SubstLinTyping [] (substImpPara k impSrc arg args).2 (Bs.map some) (Bs'.map some)) from
    fun {Γ Δ t T} ht {k impSrc arg A} hk ha => h.1 ht hk ha
  refine HasDLALType.inductAll
    (P := fun Γ Δ t T _ => ∀ {k impSrc arg A},
      Γ[k]? = some A → HasDLALImpArg (impRem k Γ) impSrc arg A →
      HasDLALType (impRem k Γ) Δ (substImp k impSrc arg t) T)
    (Pimp := fun Γ impSrc' a T _ => ∀ {k impSrc arg A},
      Γ[k]? = some A → HasDLALImpArg (impRem k Γ) impSrc arg A → True)
    (Pargs := fun Γ Δ args Bs _ => ∀ {k impSrc arg A},
      Γ[k]? = some A → HasDLALImpArg (impRem k Γ) impSrc arg A →
      ∃ Bs' : List DLALType,
        HasDLALArgs (impRem k Γ) Δ (substImpPara k impSrc arg args).1 Bs' ∧
        SubstLinTyping [] (substImpPara k impSrc arg args).2 (Bs.map some) (Bs'.map some))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ hi _ _ _ _ _ _; exact .var hi
  · intro _ _ _ _ _ _ ih _ _ _ _ hk ha; exact .lamLin (ih hk ha)
  · intro _ _ _ _ _ _ _ _ hsp _ _ ihf iha _ _ _ _ hk ha; exact .appLin hsp (ihf hk ha) (iha hk ha)
  · intro Γ Δ C D b _ ih k impSrc arg A hk ha
    exact .lamImp (ih (k := k + 1) hk (hasDLALImpArg_shift ha))
  · intro Γ Δ C D f src a _ ha_arg ihf _ k impSrc arg A hk ha
    have hf' := ihf hk ha
    cases ha_arg with
    | closed ha0 => exact .appImp hf' (.closed ha0)
    | @cap _ j E _ _ hj ha1 =>
        simp only [substImp]
        by_cases hjk : j = k
        · subst hjk
          have hEA : E = A := Option.some.inj (hj.symm.trans hk)
          subst hEA
          simp only [↓reduceIte]
          cases ha with
          | closed harg0 =>
              exact .appImp hf' (.closed (hasDLALType_substLin0 .nil harg0 ha1))
          | @cap _ dst C' _ _ hdst harg1 =>
              exact .appImp hf' (.cap hdst (hasDLALType_substLin0 (A := E) (.cons (.left C') .nil) harg1
                (hasDLALType_weakenLin.1 ha1 (fun i T hi => by
                  cases i with | zero => exact hi | succ _ => simp at hi))))
        · simp only [hjk, ↓reduceIte]
          have hj' : (impRem k Γ)[if j < k then j else j - 1]? = some E := by
            by_cases hlt : j < k
            · simp only [hlt, ↓reduceIte]; rw [impRem_getElem?_lt k j Γ hlt, hj]
            · have hgt : k < j := by omega
              simp only [hlt, ↓reduceIte]; rw [impRem_getElem?_gt k j Γ hgt, hj]
          exact .appImp hf' (.cap hj' ha1)
  · intro _ _ _ _ _ _ _ hb ihas _ _ _ _ _ hk ha
    obtain ⟨Bs', has', hsub'⟩ := ihas hk ha
    exact .para has' (hasDLALType_substLin.1 hb hsub')
  · intro Γ Δ b C _ ih k impSrc arg A hk ha
    refine .tLam ?_
    rw [← impRem_map tyShift k Γ]
    exact ih (k := k) (arg := tyShiftTerm arg) (A := tyShift A)
      (by simp [List.getElem?_map, hk])
      (by rw [impRem_map tyShift k Γ]; exact hasDLALImpArg_tyShift ha)
  · intro _ _ _ _ _ _ ih _ _ _ _ hk ha; exact .tApp (ih hk ha)
  · intros; trivial
  · intros; trivial
  · intro _ _ _ _ _ _ _ _; exact ⟨[], .nil, .nil []⟩
  · intro Γ Δ j T as Bs hj _ ihas k impSrc arg A hk ha
    obtain ⟨Bs', has', hsub'⟩ := ihas hk ha
    simp only [substImpPara]
    by_cases hjk : j = k
    · subst hjk
      have hTA : T = A := Option.some.inj (hj.symm.trans hk)
      subst hTA
      simp only [↓reduceIte]
      cases ha with
      | closed ha0 =>
          exact ⟨Bs', has', .cons (ctxSplit_none_left (Bs'.map some)) (hasDLALType_empty_lin ha0 _) hsub'⟩
      | @cap _ dst C _ _ hdst ha1 =>
          exact ⟨C :: Bs', .consImp hdst has',
            .cons (.cons (.left C) (ctxSplit_none_left (Bs'.map some)))
              (hasDLALType_singleton_head ha1 _) (substLinTyping_shiftLin hsub')⟩
    · simp only [hjk, ↓reduceIte]
      have hj' : (impRem k Γ)[if j < k then j else j - 1]? = some T := by
        by_cases hlt : j < k
        · simp only [hlt, ↓reduceIte]; rw [impRem_getElem?_lt k j Γ hlt, hj]
        · have hgt : k < j := by omega
          simp only [hlt, ↓reduceIte]; rw [impRem_getElem?_gt k j Γ hgt, hj]
      exact ⟨T :: Bs', .consImp hj' has',
        .cons (.cons (.left T) (ctxSplit_none_left (Bs'.map some))) (.var rfl)
          (substLinTyping_shiftLin hsub')⟩
  · intro _ _ _ _ u B as Bs hsp _ _ ihu ihas _ _ _ _ hk ha
    obtain ⟨Bs', has', hsub'⟩ := ihas hk ha
    exact ⟨B :: Bs', .consLin hsp (ihu hk ha) has',
      .cons (.cons (.left B) (ctxSplit_none_left (Bs'.map some))) (.var rfl)
        (substLinTyping_shiftLin hsub')⟩

/-- Top-level single-variable intuitionistic substitution (`betaImp`) preserves typing. -/
theorem hasDLALType_substImp0 {Γ : ImpCtx} {Δ : LinCtx} {A B : DLALType}
    {impSrc : Option Nat} {a b : DLALTerm}
    (hb : HasDLALType (A :: Γ) Δ b B) (ha : HasDLALImpArg Γ impSrc a A) :
    HasDLALType Γ Δ (substImp0 impSrc a b) B :=
  hasDLALType_substImp hb (k := 0) rfl ha

/-- Weaken a closed typing derivation `HasDLALType [] [] t A` into arbitrary contexts `Γ ; Δ`. -/
theorem HasDLALType.weaken_empty {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType [] [] t A) : HasDLALType Γ Δ t A := by
  have h1 : HasDLALType Γ [] t A := by
    have hr := hasDLALType_renImp.1 ht (Γ' := Γ) (ρ := id) (fun _ _ hk => by simp at hk)
    simpa [renImp_id_all.1 t] using hr
  exact hasDLALType_weakenLin.1 h1 (fun _ _ hi => by simp at hi)

/-! ## Section 5: Reduction, Subject Reduction, Depth Preservation, & Pure λ-Erasure -/

/-- Root redex contractions (`betaForall`, `betaLin`, `betaImp`, and associative `betaParaPara`). -/
inductive Step0 : DLALTerm → DLALTerm → Prop where
  | betaForall {b : DLALTerm} {B : DLALType} :
      Step0 (.tApp (.tLam b) B) (tySubstTermTop B b)
  | betaLin {A : DLALType} {b a : DLALTerm} :
      Step0 (.appLin (.lamLin A b) a) (substLin0 a b)
  | betaImp {A : DLALType} {b : DLALTerm} {impSrc : Option Nat} {a : DLALTerm} :
      Step0 (.appImp (.lamImp A b) impSrc a) (substImp0 impSrc a b)
  | betaParaPara (pre argsU : List (Sum Nat DLALTerm)) (bu : DLALTerm)
      (post : List (Sum Nat DLALTerm)) (b : DLALTerm) :
      Step0 (.para (pre ++ .inr (.para argsU bu) :: post) b)
        (.para (pre ++ argsU ++ post) (paraMergeLin pre.length argsU.length bu b))

/-- Full contextual one-step reduction for DLAL terms. -/
inductive DLALStep : DLALTerm → DLALTerm → Prop where
  | step0 {t t' : DLALTerm} : Step0 t t' → DLALStep t t'
  | lamLin {A : DLALType} {b b' : DLALTerm} : DLALStep b b' → DLALStep (.lamLin A b) (.lamLin A b')
  | appLinL {f f' a : DLALTerm} : DLALStep f f' → DLALStep (.appLin f a) (.appLin f' a)
  | appLinR {f a a' : DLALTerm} : DLALStep a a' → DLALStep (.appLin f a) (.appLin f a')
  | lamImp {A : DLALType} {b b' : DLALTerm} : DLALStep b b' → DLALStep (.lamImp A b) (.lamImp A b')
  | appImpL {f f' : DLALTerm} {impSrc : Option Nat} {a : DLALTerm} :
      DLALStep f f' → DLALStep (.appImp f impSrc a) (.appImp f' impSrc a)
  | appImpR {f : DLALTerm} {impSrc : Option Nat} {a a' : DLALTerm} :
      DLALStep a a' → DLALStep (.appImp f impSrc a) (.appImp f impSrc a')
  | paraArg (pre : List (Sum Nat DLALTerm)) {u u' : DLALTerm}
      (post : List (Sum Nat DLALTerm)) (b : DLALTerm) :
      DLALStep u u' →
      DLALStep (.para (pre ++ .inr u :: post) b) (.para (pre ++ .inr u' :: post) b)
  | paraBody {args : List (Sum Nat DLALTerm)} {b b' : DLALTerm} :
      DLALStep b b' → DLALStep (.para args b) (.para args b')
  | tLam {b b' : DLALTerm} : DLALStep b b' → DLALStep (.tLam b) (.tLam b')
  | tApp {f f' : DLALTerm} {B : DLALType} : DLALStep f f' → DLALStep (.tApp f B) (.tApp f' B)

/-- Reflexive-transitive multi-step DLAL reduction. -/
abbrev DLALSteps : DLALTerm → DLALTerm → Prop := Star DLALStep

/-- A DLAL term is normal iff it admits no `DLALStep`. -/
def IsDLALNormal (t : DLALTerm) : Prop := ∀ t', ¬ DLALStep t t'

/-- Concatenation of two `CtxSplit` partitions. -/
theorem CtxSplit.append {Δ₁ Δ₂ Δ Δ₁' Δ₂' Δ' : LinCtx}
    (h₁ : CtxSplit Δ₁ Δ₂ Δ) (h₂ : CtxSplit Δ₁' Δ₂' Δ') :
    CtxSplit (Δ₁ ++ Δ₁') (Δ₂ ++ Δ₂') (Δ ++ Δ') := by
  induction h₁ with
  | nil => exact h₂
  | cons he _ ih => exact .cons he ih

/-- Weakening a linear context by appending an arbitrary right tail. -/
theorem linWeaken_append_right (L R : LinCtx) : LinWeaken L (L ++ R) := by
  intro i T hi
  induction L generalizing i with
  | nil => simp at hi
  | cons _ xs ih =>
      cases i with
      | zero => exact hi
      | succ n => exact ih n hi

/-- Splitting a `HasDLALArgs` derivation along list concatenation `as₁ ++ as₂`. -/
theorem HasDLALArgs.split_append {Γ : ImpCtx} :
    ∀ (as₁ : List (Sum Nat DLALTerm)) {Δ : LinCtx} {as₂ : List (Sum Nat DLALTerm)} {Bs : List DLALType},
      HasDLALArgs Γ Δ (as₁ ++ as₂) Bs →
      ∃ Δ₁ Δ₂ Bs₁ Bs₂, CtxSplit Δ₁ Δ₂ Δ ∧ Bs = Bs₁ ++ Bs₂ ∧
        HasDLALArgs Γ Δ₁ as₁ Bs₁ ∧ HasDLALArgs Γ Δ₂ as₂ Bs₂
  | [], Δ, _, Bs, h =>
      ⟨List.replicate Δ.length none, Δ, [], Bs, ctxSplit_none_left Δ, rfl, .nil, h⟩
  | .inl k :: as₁, Δ, as₂, _, h => by
      cases h with
      | consImp hk h' =>
          obtain ⟨Δ₁, Δ₂, Bs₁, Bs₂, hsp, hBs, h1, h2⟩ := HasDLALArgs.split_append as₁ h'
          exact ⟨Δ₁, Δ₂, _ :: Bs₁, Bs₂, hsp, congrArg (_ :: ·) hBs, .consImp hk h1, h2⟩
  | .inr u :: as₁, Δ, as₂, _, h => by
      cases h with
      | consLin hsp1 hu h' =>
          obtain ⟨Δ₂a, Δ₂b, Bs₁, Bs₂, hsp2, hBs, h1, h2⟩ := HasDLALArgs.split_append as₁ h'
          obtain ⟨Δ₁, hsp_l, hsp_tot⟩ := ctxSplit_assoc_right hsp2 hsp1
          exact ⟨Δ₁, Δ₂b, _ :: Bs₁, Bs₂, hsp_tot, congrArg (_ :: ·) hBs, .consLin hsp_l hu h1, h2⟩

/-- Combining two `HasDLALArgs` derivations across a `CtxSplit` partition. -/
theorem HasDLALArgs.combine_append {Γ : ImpCtx} :
    ∀ {Δ₁ Δ₂ Δ : LinCtx} {as₁ as₂ : List (Sum Nat DLALTerm)} {Bs₁ Bs₂ : List DLALType},
      CtxSplit Δ₁ Δ₂ Δ →
      HasDLALArgs Γ Δ₁ as₁ Bs₁ →
      HasDLALArgs Γ Δ₂ as₂ Bs₂ →
      HasDLALArgs Γ Δ (as₁ ++ as₂) (Bs₁ ++ Bs₂)
  | _, _, _, [], _, [], _, hsp, .nil, h2 =>
      hasDLALType_weakenLin.2 h2 (fun _ _ hj => (ctxSplit_right_some hsp hj).1)
  | _, _, _, .inl _ :: _, _, _ :: _, _, hsp, .consImp hk h1, h2 =>
      .consImp hk (HasDLALArgs.combine_append hsp h1 h2)
  | _, _, _, .inr _ :: _, _, _ :: _, _, hsp, .consLin hsp1 hu h1, h2 =>
      let ⟨_, hsp2', hsp_tot⟩ := ctxSplit_assoc_left hsp1 hsp
      .consLin hsp_tot hu (HasDLALArgs.combine_append hsp2' h1 h2)

/-- Shifting linear substitution typing by `m` unused `none` slots. -/
theorem substLinTyping_shiftLinN (m : Nat) {Γ : ImpCtx} {σ : Nat → DLALTerm} :
    ∀ {Δ Δ' : LinCtx}, SubstLinTyping Γ σ Δ Δ' →
      SubstLinTyping Γ (fun i => renLin (· + m) (σ i)) Δ (List.replicate m none ++ Δ')
  | _, _, .nil Δ' => .nil _
  | _, _, .skip h => .skip (substLinTyping_shiftLinN m h)
  | _, _, .cons hsp h0 h => by
      have hm : ∀ Δa Δb Δc, CtxSplit Δa Δb Δc →
          CtxSplit (List.replicate m none ++ Δa) (List.replicate m none ++ Δb)
            (List.replicate m none ++ Δc) := by
        intro Δa Δb Δc hsp0
        induction m with
        | zero => exact hsp0
        | succ k ihk => simpa [List.replicate_succ] using CtxSplit.cons .none ihk
      exact .cons (hm _ _ _ hsp) (hasDLALType_shiftLinN m h0) (substLinTyping_shiftLinN m h)

/-- Step identity relating `paraMergeSubst (k + 1)` to `liftLinSubst 1 (paraMergeSubst k)`. -/
theorem paraMergeSubst_succ (k m : Nat) (bu : DLALTerm) :
    paraMergeSubst (k + 1) m bu = liftLinSubst 1 (paraMergeSubst k m bu) := by
  funext x
  cases x with
  | zero => rfl
  | succ n =>
      simp only [paraMergeSubst, liftLinSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      by_cases hlt : n < k
      · have hlt' : n + 1 < k + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte, renLin]
      · have hge : ¬ n + 1 < k + 1 := by omega
        by_cases heq : n = k
        · subst heq
          have h1 : ¬ n < n := Nat.lt_irrefl n
          have h2 : ¬ n + 1 < n + 1 := Nat.lt_irrefl (n + 1)
          simp only [h1, h2, ↓reduceIte]
          exact ((renLin_comp_all.1 bu (· + 1) (· + n)).trans
            (renLin_congr_all.1 bu (fun y => y + n + 1) (· + (n + 1)) fun y => by omega)).symm
        · have hne' : n + 1 ≠ k + 1 := by omega
          have harith : n - 1 + m + 1 = n + m := by omega
          simp only [hlt, hge, heq, hne', ↓reduceIte, renLin, harith]

/-- `paraMergeSubst` satisfies `SubstLinTyping` when merging inner `para` into outer `para`. -/
theorem substLinTyping_paraMerge (Bs₁ BsU BsPost : List DLALType) {Bu : DLALType} {bu : DLALTerm}
    (hbu : HasDLALType [] (BsU.map some) bu Bu) :
    SubstLinTyping [] (paraMergeSubst Bs₁.length BsU.length bu)
      ((Bs₁ ++ Bu :: BsPost).map some) ((Bs₁ ++ BsU ++ BsPost).map some) := by
  induction Bs₁ with
  | nil =>
      simp only [List.nil_append, List.length_nil, List.map_cons, List.map_append]
      have hsp : CtxSplit (BsU.map some ++ List.replicate (BsPost.map some).length none)
          (List.replicate (BsU.map some).length none ++ BsPost.map some)
          (BsU.map some ++ BsPost.map some) :=
        CtxSplit.append (ctxSplit_none_right (BsU.map some)) (ctxSplit_none_left (BsPost.map some))
      refine .cons hsp ?_ ?_
      · have hbu0 : HasDLALType [] (BsU.map some) (paraMergeSubst 0 BsU.length bu 0) Bu := by
          have hid : paraMergeSubst 0 BsU.length bu 0 = bu := by
            simp only [paraMergeSubst, Nat.not_lt_zero, ↓reduceIte]
            exact (renLin_congr_all.1 bu (· + 0) id fun _ => rfl).trans (renLin_id_all.1 bu)
          rwa [hid]
        exact hasDLALType_weakenLin.1 hbu0 (linWeaken_append_right _ _)
      · have htail : SubstLinTyping [] (fun i => renLin (· + BsU.length) (DLALTerm.var i))
            (BsPost.map some) (List.replicate (BsU.map some).length none ++ BsPost.map some) := by
          simpa [List.length_map] using
            substLinTyping_shiftLinN BsU.length (substLinTyping_id [] (BsPost.map some))
        refine SubstLinTyping.congr (fun i => ?_) htail
        simp [renLin, paraMergeSubst]
  | cons B Bs₁ ih =>
      simp only [List.cons_append, List.map_cons, List.length_cons]
      simpa [paraMergeSubst_succ] using substLinTyping_lift B ih

/-- Root redex contractions preserve `HasDLALType`. -/
theorem step0_preserves_typing {Γ : ImpCtx} {Δ : LinCtx} {t t' : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hs : Step0 t t') : HasDLALType Γ Δ t' A := by
  cases hs with
  | betaForall =>
      cases ht with
      | tApp hf => cases hf with | tLam hb => exact hasDLALType_tySubstTop hb
  | betaLin =>
      cases ht with
      | appLin hsp hf ha => cases hf with | lamLin hb => exact hasDLALType_substLin0 (ctxSplit_comm hsp) ha hb
  | betaImp =>
      cases ht with
      | appImp hf ha => cases hf with | lamImp hb => exact hasDLALType_substImp0 hb ha
  | betaParaPara pre argsU bu post b =>
      cases ht with
      | para hargs hb =>
          obtain ⟨Δ₁, Δ₂, Bs₁, BsTail, hsp₁₂, hBs, hpre, htail⟩ := HasDLALArgs.split_append pre hargs
          cases htail with
          | @consLin _ _ _ _ _ Bu _ BsPost hsp_u hu hpost =>
              cases hu with
              | @para _ _ _ BsU _ _ hargsU hbu =>
                  subst hBs
                  obtain ⟨Δ₁u, hsp_l, hsp_tot⟩ := ctxSplit_assoc_right hsp_u hsp₁₂
                  have hargs₁ := HasDLALArgs.combine_append hsp_l hpre hargsU
                  have hargs' := HasDLALArgs.combine_append hsp_tot hargs₁ hpost
                  have hsub := substLinTyping_paraMerge Bs₁ BsU BsPost hbu
                  rw [← hpre.length_eq, ← hargsU.length_eq] at hsub
                  exact .para hargs' (hasDLALType_substLin.1 hb hsub)

/-- Single-step `DLALStep` preserves `HasDLALType` (`Subject Reduction`). -/
theorem dlalStep_preserves_typing {Γ : ImpCtx} {Δ : LinCtx} {t t' : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hs : DLALStep t t') : HasDLALType Γ Δ t' A := by
  induction hs generalizing Γ Δ A with
  | step0 hs0 => exact step0_preserves_typing ht hs0
  | lamLin _ ih => cases ht with | lamLin hb => exact .lamLin (ih hb)
  | appLinL _ ih => cases ht with | appLin hsp hf ha => exact .appLin hsp (ih hf) ha
  | appLinR _ ih => cases ht with | appLin hsp hf ha => exact .appLin hsp hf (ih ha)
  | lamImp _ ih => cases ht with | lamImp hb => exact .lamImp (ih hb)
  | appImpL _ ih => cases ht with | appImp hf ha => exact .appImp (ih hf) ha
  | appImpR _ ih =>
      cases ht with
      | appImp hf ha =>
          refine .appImp hf ?_
          cases ha with
          | closed ha0 => exact .closed (ih ha0)
          | cap hk ha1 => exact .cap hk (ih ha1)
  | paraArg pre post b _ ih =>
      cases ht with
      | para hargs hb =>
          obtain ⟨Δ₁, Δ₂, Bs₁, BsTail, hsp₁₂, hBs, hpre, htail⟩ := HasDLALArgs.split_append pre hargs
          cases htail with
          | consLin hsp_u hu hpost =>
              subst hBs
              exact .para (HasDLALArgs.combine_append hsp₁₂ hpre (.consLin hsp_u (ih hu) hpost)) hb
  | paraBody _ ih => cases ht with | para hargs hb => exact .para hargs (ih hb)
  | tLam _ ih => cases ht with | tLam hb => exact .tLam (ih hb)
  | tApp _ ih => cases ht with | tApp hf => exact .tApp (ih hf)

/-- Multi-step `DLALSteps` preserves `HasDLALType`. -/
theorem dlalSteps_preserves_typing {Γ : ImpCtx} {Δ : LinCtx} {t t' : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hs : DLALSteps t t') : HasDLALType Γ Δ t' A := by
  induction hs with
  | refl => exact ht
  | head h _ ih => exact ih (dlalStep_preserves_typing ht h)

/-- `tySubstTerm` preserves modal box depth `boxDepth`. -/
theorem boxDepth_tySubstTerm :
    (∀ (t : DLALTerm) (σ : Nat → DLALType), boxDepth (tySubstTerm σ t) = boxDepth t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (σ : Nat → DLALType),
      boxDepthArgs (tySubstTermArgs σ as) = boxDepthArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; rfl
  · intro _ _ ih σ; exact ih σ
  · intro _ _ ihf iha σ; simp only [tySubstTerm, boxDepth, ihf σ, iha σ]
  · intro _ _ ih σ; exact ih σ
  · intro _ _ _ ihf iha σ; simp only [tySubstTerm, boxDepth, ihf σ, iha σ]
  · intro _ _ ihas ihb σ; simp only [tySubstTerm, boxDepth, ihas σ, ihb σ]
  · intro _ ih σ; exact ih (liftTySubst σ)
  · intro _ _ ih σ; exact ih σ
  · intro _; rfl
  · intro _ _ ihas σ; exact ihas σ
  · intro _ _ ihu ihas σ; simp only [tySubstTermArgs, boxDepthArgs, ihu σ, ihas σ]

/-- Linear single substitution satisfies `boxDepth (substLin0 a b) ≤ max (boxDepth b) (boxDepth a)`. -/
theorem boxDepth_substLin0_le (a b : DLALTerm) :
    boxDepth (substLin0 a b) ≤ max (boxDepth b) (boxDepth a) :=
  (boxDepth_substLin_le (boxDepth a)).1 b (fun | 0 => a | _ + 1 => .var _) fun x => by
    cases x <;> simp [boxDepth]

/-- Root redexes do not increase modal box depth (`boxDepth`). -/
theorem step0_boxDepth_le {t t' : DLALTerm} (hs : Step0 t t') : boxDepth t' ≤ boxDepth t := by
  cases hs with
  | betaForall =>
      simp only [tySubstTermTop, boxDepth_tySubstTerm.1, boxDepth, Nat.le_refl]
  | betaLin =>
      simpa [boxDepth] using boxDepth_substLin0_le _ _
  | betaImp =>
      simpa [boxDepth] using boxDepth_substImp0_le _ _ _
  | betaParaPara pre argsU bu post b =>
      have hm : ∀ x, boxDepth (paraMergeSubst pre.length argsU.length bu x) ≤ boxDepth bu := fun x => by
        simp only [paraMergeSubst]
        split
        · exact Nat.zero_le _
        · split
          · rw [boxDepth_renLin_all.1]; exact Nat.le_refl _
          · exact Nat.zero_le _
      have hb := (boxDepth_substLin_le (boxDepth bu)).1 b _ hm
      simp only [paraMergeLin, boxDepth, boxDepthArgs_append, boxDepthArgs] at hb ⊢
      omega

/-- Single-step reduction `DLALStep` never increases modal box depth. -/
theorem dlalStep_boxDepth_le {t t' : DLALTerm} (hs : DLALStep t t') : boxDepth t' ≤ boxDepth t := by
  induction hs with
  | step0 hs0 => exact step0_boxDepth_le hs0
  | lamLin _ ih => exact ih
  | appLinL _ ih => simp only [boxDepth]; omega
  | appLinR _ ih => simp only [boxDepth]; omega
  | lamImp _ ih => exact ih
  | appImpL _ ih => simp only [boxDepth]; omega
  | appImpR _ ih => simp only [boxDepth]; omega
  | paraArg pre post b _ ih =>
      simp only [boxDepth, boxDepthArgs_append, boxDepthArgs] at ih ⊢; omega
  | paraBody _ ih => simp only [boxDepth]; omega
  | tLam _ ih => exact ih
  | tApp _ ih => exact ih

/-- Multi-step reduction `DLALSteps` never increases modal box depth. -/
theorem dlalSteps_boxDepth_le {t t' : DLALTerm} (hs : DLALSteps t t') : boxDepth t' ≤ boxDepth t := by
  induction hs with
  | refl => exact Nat.le_refl _
  | head h _ ih => exact Nat.le_trans ih (dlalStep_boxDepth_le h)

