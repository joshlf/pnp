/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Manifest Types, ML Modules, and Module-Path Type Equivalence (Leroy 1994 Core)

This module establishes the syntactic and type-equivalence foundations for Xavier Leroy's
manifest-type module system, *"Manifest types, modules, and separate compilation"*,
*Proceedings of the 21st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages
(POPL '94)*, pp. 109–122 (January 1994), `doi:10.1145/174675.176926`.

## Contents

1. **Core + ML Module Syntax (`ModPath`, `CTy`, `Sig`, `SpecList`, `CExpr`, `ModExpr`, `Prog`):**
   - Module access paths `ModPath` combining de Bruijn module bindings (`var k`) with submodule
     projections (`dot p m`), avoiding variable capture and alpha-conversion overhead while keeping
     external component labels (`TyName`, `ValName`, `ModName`) human-readable.
   - Core types `CTy` (`unit`, `nat`, `bool`, function arrows `arr`, products `prod`, and
     module-path type projections `proj p t`).
   - ML module signatures `Sig` (`structSig`, `functorSig`) and specification lists `SpecList`
     supporting BOTH **abstract type declarations (`absType t`)** and **manifest type equations
     (`manType t τ`)**, alongside value specifications (`valSpec x τ`) and nested submodule
     specifications (`modSpec m S`).
   - Core expressions `CExpr` (CBV simply typed lambda calculus with `unit`, `nat`, `bool`,
     arithmetic, pairs, conditionals, and module value projections `modVal p x`), module
     expressions `ModExpr` (`path p`, `structE items`, sealing `seal M S`, functors `functorE`,
     and path-restricted functor application `app F p`), and linking programs `Prog`.
2. **Parallel Module-Path & Core-Variable Substitution Algebra:**
   - Unified parallel module-path substitution (`ModSubst`, `idModSubst`, `shiftModSubst`,
     `liftModSubst`, `subst0ModSubst`, `compModSubst`) across paths, core types, signatures,
     specifications, core expressions, and module expressions, with identity, composition, and
     shift-cancellation laws.
   - Parallel and single core-variable renaming/substitution (`shiftCExpr`, `substCExpr`,
     `substCore0`, `substCoreList`) and commutation with module-path substitution.
3. **Specification Lookups & Exact Path-Substitution Stability (`lookupSig`, `lookupManifest`,
   `lookupVal`, `PathSubstValid`):**
   - Computable lookup functions resolving signatures, manifest type equations, and value
     specifications along arbitrary nested module paths `p = X.M₁.….Mᵣ`.
   - Exact preservation of `lookupSig`, `lookupManifest`, and `lookupVal` under any valid
     parallel module-path substitution `PathSubstValid Γ₁ Γ₂ σ` (unifying weakening and exact-path
     substitution).
4. **Type Equivalence Under Module Context (`TyEquiv Γ τ₁ τ₂`):**
   - Inductive congruence closure of manifest type equations (`p.t ≡ τ` whenever `Γ(p)` exposes
     `type t = τ`), proved an equivalence relation, congruent under `arr`/`prod`, and stable under
     arbitrary valid path substitutions (`tyEquiv_subst`, `tyEquiv_shift1`, `tyEquiv_subst0`).
5. **Acyclic Context Well-Formedness, Computable Normalization & Decidability (`NoSelfManSig`,
   `WfCtx`, `normCTy`, `tyEquiv_iff_normCTy_eq`):**
   - Acyclic manifest-equation invariant `NoSelfManSig` / `WfCtx` (ruling out cyclic self-manifest
     equations while allowing value specs to reference `self` and functor results to reference
     functor parameters).
   - Structurally recursive type normalizer `normCTy Γ τ` proved sound and complete against
     `TyEquiv Γ`, yielding decidability of manifest type equivalence, constructor disjointness
     (`nat ≢ bool`, `arr ≢ nat`, etc.), and injectivity of `arr` and `prod` under `TyEquiv`.

## Prior Art Credit

Manifest types and signature strengthening for ML modules with separate compilation were
introduced by Xavier Leroy (1994, `doi:10.1145/174675.176926`) and extended to applicative
functors in Leroy (1995, POPL '95), alongside the closely related translucent sums of Harper and
Lillibridge (1994, POPL '94). Subsequent type-theoretic unifications include Dreyer, Crary, and
Harper (2003, POPL '03) and Rossberg, Russo, and Dreyer's *F-ing Modules* (2014, JFP). Mechanized
studies of ML module systems and module-calculus metatheory exist across Coq/Rocq, Agda, and Lean.
-/

namespace PNP.Leroy94ModuleSignatureCore

/-! ## Section 1: Identifiers, Module Paths, Core Types, Signatures, and Syntax -/

/-- Type component name in a structure or signature (e.g., `"t"`, `"elem"`). -/
abbrev TyName := String

/-- Value component name in a structure or signature (e.g., `"zero"`, `"step"`, `"obs"`). -/
abbrev ValName := String

/-- Submodule component name in a structure or signature (e.g., `"Ord"`, `"Set"`). -/
abbrev ModName := String

/-- Module access paths `p`: either a de Bruijn module variable `var k` (referring to an
ambient context binding, an enclosing signature's `self`, or a functor parameter) or a submodule
projection `dot p m` representing `p.m`. -/
inductive ModPath where
  -- De Bruijn module variable index.
  | var : Nat → ModPath
  -- Submodule field projection `p.m`.
  | dot : ModPath → ModName → ModPath
  deriving DecidableEq, Repr

/-- Root de Bruijn variable index at the head of a module path `p`. -/
def ModPath.root : ModPath → Nat
  | .var k => k
  | .dot p _ => p.root

/-- Core types `CTy` of the core+module calculus: `unit`, `nat`, `bool`, function arrows `arr`,
binary products `prod`, and module-path type projections `proj p t` representing `p.t`. -/
inductive CTy where
  -- Unit type `Unit`.
  | unit : CTy
  -- Natural-number type `Nat`.
  | nat : CTy
  -- Boolean type `Bool`.
  | bool : CTy
  -- Function arrow `τ₁ → τ₂`.
  | arr : CTy → CTy → CTy
  -- Product type `τ₁ × τ₂`.
  | prod : CTy → CTy → CTy
  -- Type projection `p.t` from module path `p`.
  | proj : ModPath → TyName → CTy
  deriving DecidableEq, Repr

mutual
/-- ML module signatures `Sig`:
- `structSig specs` binds de Bruijn index `0` as `self` inside `specs` (with outer context
  bindings shifted to `1, 2, …`);
- `functorSig dom cod` represents `functor (X : dom) → cod`, binding de Bruijn index `0` as the
  parameter `X` inside `cod`. -/
inductive Sig where
  -- Structure signature `sig specs end` binding `var 0` as `self`.
  | structSig : SpecList → Sig
  -- Dependent functor signature `functor (X : dom) -> cod` binding `var 0` in `cod`.
  | functorSig : Sig → Sig → Sig
  deriving DecidableEq, Repr

/-- Ordered specification list inside a structure signature, supporting abstract type declarations
(`absType`), manifest type equations (`manType`), value specifications (`valSpec`), and submodule
specifications (`modSpec`). -/
inductive SpecList where
  -- Empty specification list.
  | nil : SpecList
  -- Abstract type specification `type t`.
  | absType : TyName → SpecList → SpecList
  -- Manifest type specification `type t = τ`.
  | manType : TyName → CTy → SpecList → SpecList
  -- Value specification `val x : τ`.
  | valSpec : ValName → CTy → SpecList → SpecList
  -- Submodule specification `module m : S`.
  | modSpec : ModName → Sig → SpecList → SpecList
  deriving DecidableEq, Repr
end

/-- Core expressions `CExpr` for the call-by-value core language: de Bruijn core variables,
module value projections `modVal p x`, unit/nat/bool literals, arithmetic (`succ`, `pred`, `add`,
`isZero`), conditionals (`ifE`), products (`pair`, `fst`, `snd`), explicitly typed `λ`-abstraction,
and function application. -/
inductive CExpr where
  -- Core de Bruijn variable `var i`.
  | var : Nat → CExpr
  -- Projection `p.x` of value component `x` from module path `p`.
  | modVal : ModPath → ValName → CExpr
  -- Unit literal `()`.
  | unitLit : CExpr
  -- Natural-number literal `n`.
  | natLit : Nat → CExpr
  -- Boolean literal `b`.
  | boolLit : Bool → CExpr
  -- Natural-number successor `succ e`.
  | succ : CExpr → CExpr
  -- Natural-number predecessor `pred e` (clamped at `0`).
  | pred : CExpr → CExpr
  -- Natural-number addition `e₁ + e₂`.
  | add : CExpr → CExpr → CExpr
  -- Zero test `isZero e`.
  | isZero : CExpr → CExpr
  -- Conditional `if c then t else f`.
  | ifE : CExpr → CExpr → CExpr → CExpr
  -- Pair constructor `(e₁, e₂)`.
  | pair : CExpr → CExpr → CExpr
  -- First projection `fst e`.
  | fst : CExpr → CExpr
  -- Second projection `snd e`.
  | snd : CExpr → CExpr
  -- Explicitly typed lambda abstraction `λ(: τ). body`.
  | lam : CTy → CExpr → CExpr
  -- Function application `e₁ e₂`.
  | app : CExpr → CExpr → CExpr
  deriving DecidableEq, Repr

mutual
/-- ML module expressions `ModExpr`:
- `path p`: module path / alias reference;
- `structE items`: structure `struct items end`;
- `seal M S`: opaque signature constraint `(M : S)`;
- `functorE dom body`: functor `functor (X : dom) => body` binding `var 0` in `body`;
- `app F arg`: path-restricted functor application `F(arg)`. -/
inductive ModExpr where
  -- Module path reference `p`.
  | path : ModPath → ModExpr
  -- Structure expression `struct items end`.
  | structE : ModItems → ModExpr
  -- Signature sealing constraint `(M : S)`.
  | seal : ModExpr → Sig → ModExpr
  -- Functor expression `functor (X : dom) => body` binding `var 0` in `body`.
  | functorE : Sig → ModExpr → ModExpr
  -- Functor application `F(arg)` with path argument `arg`.
  | app : ModExpr → ModPath → ModExpr
  deriving DecidableEq, Repr

/-- Sequence of definitions inside a structure `struct items end`: concrete type definitions
(`typeDef`), value definitions (`valDef`), and submodule definitions (`modDef`). -/
inductive ModItems where
  -- Empty structure body.
  | nil : ModItems
  -- Concrete type definition `type t = τ`.
  | typeDef : TyName → CTy → ModItems → ModItems
  -- Value definition `val x = e`.
  | valDef : ValName → CExpr → ModItems → ModItems
  -- Submodule definition `module m = M`.
  | modDef : ModName → ModExpr → ModItems → ModItems
  deriving DecidableEq, Repr
end

/-- Top-level linking program `Prog`: either a final core expression `expr e`, or a sequential
module binding `letMod M body` binding `var 0` inside `body`. -/
inductive Prog where
  -- Final observable core expression.
  | expr : CExpr → Prog
  -- Sequential module binding `module X = M in body` binding `var 0` in `body`.
  | letMod : ModExpr → Prog → Prog
  deriving DecidableEq, Repr

/-- Module typing context `Γ`: de Bruijn telescope where `Γ[k]` is typed in `Γ.drop (k + 1)`. -/
abbrev ModCtx := List Sig

/-- Core value typing context `Δ`: de Bruijn list of core types for core `λ`-bound variables. -/
abbrev CoreCtx := List CTy

/-! ## Section 2: Parallel Module-Path and Core-Variable Substitution Algebra -/

/-- Parallel module-path substitution mapping each de Bruijn module variable index to a `ModPath`. -/
abbrev ModSubst := Nat → ModPath

/-- Identity module-path substitution `k ↦ var k`. -/
def idModSubst : ModSubst := fun k => .var k

/-- Shift module-path substitution `k ↦ var (k + d)`. -/
def shiftModSubst (d : Nat) : ModSubst := fun k => .var (k + d)

/-- Apply a parallel module-path substitution `σ` to a `ModPath`. -/
def substPath (σ : ModSubst) : ModPath → ModPath
  | .var k => σ k
  | .dot p m => .dot (substPath σ p) m

/-- Shift all module variables in a `ModPath` upward by `d`. -/
def shiftPath (d : Nat) (p : ModPath) : ModPath :=
  substPath (shiftModSubst d) p

/-- Lift a parallel module-path substitution `σ` under one module binder (`structSig`,
`functorSig`, `functorE`, or `letMod`). -/
def liftModSubst (σ : ModSubst) : ModSubst
  | 0 => .var 0
  | k + 1 => shiftPath 1 (σ k)

/-- Compose two parallel module-path substitutions: `(compModSubst σ₁ σ₂) k = substPath σ₁ (σ₂ k)`. -/
def compModSubst (σ₁ σ₂ : ModSubst) : ModSubst :=
  fun k => substPath σ₁ (σ₂ k)

/-- Single-variable module-path substitution `0 ↦ p`, `k + 1 ↦ var k`. -/
def subst0ModSubst (p : ModPath) : ModSubst
  | 0 => p
  | k + 1 => .var k

/-- Apply a parallel module-path substitution `σ` to a core type `CTy`. -/
def substCTy (σ : ModSubst) : CTy → CTy
  | .unit => .unit
  | .nat => .nat
  | .bool => .bool
  | .arr τ₁ τ₂ => .arr (substCTy σ τ₁) (substCTy σ τ₂)
  | .prod τ₁ τ₂ => .prod (substCTy σ τ₁) (substCTy σ τ₂)
  | .proj p t => .proj (substPath σ p) t

/-- Shift all module variables in a core type `CTy` upward by `d`. -/
def shiftCTy (d : Nat) (τ : CTy) : CTy :=
  substCTy (shiftModSubst d) τ

/-- Substitute module variable `0` with `p` in a core type `CTy`. -/
def substCTy0 (p : ModPath) (τ : CTy) : CTy :=
  substCTy (subst0ModSubst p) τ

/-- Substitute module variable `0` with `p` in a `ModPath`. -/
def substPath0 (p : ModPath) (q : ModPath) : ModPath :=
  substPath (subst0ModSubst p) q

mutual
/-- Apply a parallel module-path substitution `σ` to a signature `Sig`. -/
def substSig (σ : ModSubst) : Sig → Sig
  | .structSig specs => .structSig (substSpecList (liftModSubst σ) specs)
  | .functorSig dom cod => .functorSig (substSig σ dom) (substSig (liftModSubst σ) cod)

/-- Apply a parallel module-path substitution `σ` to a specification list `SpecList`. -/
def substSpecList (σ : ModSubst) : SpecList → SpecList
  | .nil => .nil
  | .absType t rest => .absType t (substSpecList σ rest)
  | .manType t τ rest => .manType t (substCTy σ τ) (substSpecList σ rest)
  | .valSpec x τ rest => .valSpec x (substCTy σ τ) (substSpecList σ rest)
  | .modSpec m S rest => .modSpec m (substSig σ S) (substSpecList σ rest)
end

/-- Shift all free module variables in a signature `Sig` upward by `d`. -/
def shiftSig (d : Nat) (S : Sig) : Sig :=
  substSig (shiftModSubst d) S

/-- Substitute module variable `0` with `p` in a signature `Sig`. -/
def substSig0 (p : ModPath) (S : Sig) : Sig :=
  substSig (subst0ModSubst p) S

/-- Apply a parallel module-path substitution `σ` to a core expression `CExpr`. -/
def substCExprMod (σ : ModSubst) : CExpr → CExpr
  | .var i => .var i
  | .modVal p x => .modVal (substPath σ p) x
  | .unitLit => .unitLit
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .succ e => .succ (substCExprMod σ e)
  | .pred e => .pred (substCExprMod σ e)
  | .add e₁ e₂ => .add (substCExprMod σ e₁) (substCExprMod σ e₂)
  | .isZero e => .isZero (substCExprMod σ e)
  | .ifE c t f => .ifE (substCExprMod σ c) (substCExprMod σ t) (substCExprMod σ f)
  | .pair e₁ e₂ => .pair (substCExprMod σ e₁) (substCExprMod σ e₂)
  | .fst e => .fst (substCExprMod σ e)
  | .snd e => .snd (substCExprMod σ e)
  | .lam τ body => .lam (substCTy σ τ) (substCExprMod σ body)
  | .app e₁ e₂ => .app (substCExprMod σ e₁) (substCExprMod σ e₂)

/-- Shift all module variables in a core expression `CExpr` upward by `d`. -/
def shiftCExprMod (d : Nat) (e : CExpr) : CExpr :=
  substCExprMod (shiftModSubst d) e

/-- Substitute module variable `0` with `p` in a core expression `CExpr`. -/
def substCExprMod0 (p : ModPath) (e : CExpr) : CExpr :=
  substCExprMod (subst0ModSubst p) e

mutual
/-- Apply a parallel module-path substitution `σ` to a module expression `ModExpr`. -/
def substModExpr (σ : ModSubst) : ModExpr → ModExpr
  | .path p => .path (substPath σ p)
  | .structE items => .structE (substModItems σ items)
  | .seal M S => .seal (substModExpr σ M) (substSig σ S)
  | .functorE dom body => .functorE (substSig σ dom) (substModExpr (liftModSubst σ) body)
  | .app F arg => .app (substModExpr σ F) (substPath σ arg)

/-- Apply a parallel module-path substitution `σ` to a structure item list `ModItems`. -/
def substModItems (σ : ModSubst) : ModItems → ModItems
  | .nil => .nil
  | .typeDef t τ rest => .typeDef t (substCTy σ τ) (substModItems σ rest)
  | .valDef x e rest => .valDef x (substCExprMod σ e) (substModItems σ rest)
  | .modDef m M rest => .modDef m (substModExpr σ M) (substModItems σ rest)
end

/-- Shift all free module variables in a module expression `ModExpr` upward by `d`. -/
def shiftModExpr (d : Nat) (M : ModExpr) : ModExpr :=
  substModExpr (shiftModSubst d) M

/-- Substitute module variable `0` with `p` in a module expression `ModExpr`. -/
def substModExpr0 (p : ModPath) (M : ModExpr) : ModExpr :=
  substModExpr (subst0ModSubst p) M

/-- Apply a parallel module-path substitution `σ` to a program `Prog`. -/
def substProg (σ : ModSubst) : Prog → Prog
  | .expr e => .expr (substCExprMod σ e)
  | .letMod M body => .letMod (substModExpr σ M) (substProg (liftModSubst σ) body)

/-! ### Module-Path Substitution Algebraic Laws -/

/-- Extensional equality of `substPath` under pointwise-equal substitutions. -/
theorem substPath_congr {σ₁ σ₂ : ModSubst} (h : ∀ k, σ₁ k = σ₂ k) (p : ModPath) :
    substPath σ₁ p = substPath σ₂ p := by
  induction p with
  | var k => exact h k
  | dot p m ih => simp [substPath, ih]

/-- Identity law for `substPath`. -/
@[simp] theorem substPath_id (p : ModPath) : substPath idModSubst p = p := by
  induction p with
  | var k => rfl
  | dot p m ih => simp [substPath, ih]

/-- Composition law for `substPath`. -/
theorem substPath_comp (σ₁ σ₂ : ModSubst) (p : ModPath) :
    substPath σ₁ (substPath σ₂ p) = substPath (compModSubst σ₁ σ₂) p := by
  induction p with
  | var k => rfl
  | dot p m ih => simp [substPath, ih]

/-- `shiftPath 0` is the identity on `ModPath`. -/
@[simp] theorem shiftPath_zero (p : ModPath) : shiftPath 0 p = p := by
  unfold shiftPath
  exact (substPath_congr (fun k => by simp [shiftModSubst, idModSubst]) p).trans (substPath_id p)

/-- Lifting the identity substitution yields the identity substitution. -/
theorem liftModSubst_id : ∀ k, liftModSubst idModSubst k = idModSubst k := by
  intro k
  cases k with
  | zero => rfl
  | succ j => rfl

/-- Lifting commutes with parallel module-path substitution composition. -/
theorem liftModSubst_comp (σ₁ σ₂ : ModSubst) :
    ∀ k, compModSubst (liftModSubst σ₁) (liftModSubst σ₂) k =
      liftModSubst (compModSubst σ₁ σ₂) k := by
  intro k
  cases k with
  | zero => rfl
  | succ j =>
    simp only [compModSubst, liftModSubst, shiftPath]
    rw [substPath_comp, substPath_comp]
    apply substPath_congr
    intro i
    rfl

/-- Shifting by `1` then substituting `0 ↦ p` cancels to the identity. -/
theorem compModSubst_subst0_shift1 (p : ModPath) :
    ∀ k, compModSubst (subst0ModSubst p) (shiftModSubst 1) k = idModSubst k := by
  intro k
  rfl

/-- Shifting by `d₂` then by `d₁` equals shifting by `d₂ + d₁`. -/
theorem compModSubst_shift_shift (d₁ d₂ : Nat) :
    ∀ k, compModSubst (shiftModSubst d₁) (shiftModSubst d₂) k = shiftModSubst (d₂ + d₁) k := by
  intro k
  simp [compModSubst, shiftModSubst, substPath, Nat.add_assoc]

/-- Commutation of general substitution `σ` with single substitution `0 ↦ p`. -/
theorem compModSubst_subst0 (σ : ModSubst) (p : ModPath) :
    ∀ k, compModSubst σ (subst0ModSubst p) k =
      compModSubst (subst0ModSubst (substPath σ p)) (liftModSubst σ) k := by
  intro k
  cases k with
  | zero => rfl
  | succ j =>
    simp only [compModSubst, subst0ModSubst, liftModSubst, shiftPath]
    rw [substPath_comp]
    exact ((substPath_congr (compModSubst_subst0_shift1 (substPath σ p)) (σ j)).trans
      (substPath_id (σ j))).symm

/-- `subst0ModSubst (.var 0)` composed with `liftModSubst (shiftModSubst 1)` is the identity. -/
theorem compModSubst_subst0_var0_lift_shift1 :
    ∀ k, compModSubst (subst0ModSubst (.var 0)) (liftModSubst (shiftModSubst 1)) k =
      idModSubst k := by
  intro k
  cases k with
  | zero => rfl
  | succ j => rfl

/-- Extensional equality of `substCTy`. -/
theorem substCTy_congr {σ₁ σ₂ : ModSubst} (h : ∀ k, σ₁ k = σ₂ k) (τ : CTy) :
    substCTy σ₁ τ = substCTy σ₂ τ := by
  induction τ with
  | unit => rfl
  | nat => rfl
  | bool => rfl
  | arr τ₁ τ₂ ih₁ ih₂ => simp [substCTy, ih₁, ih₂]
  | prod τ₁ τ₂ ih₁ ih₂ => simp [substCTy, ih₁, ih₂]
  | proj p t => simp [substCTy, substPath_congr h p]

/-- Identity law for `substCTy`. -/
@[simp] theorem substCTy_id (τ : CTy) : substCTy idModSubst τ = τ := by
  induction τ with
  | unit => rfl
  | nat => rfl
  | bool => rfl
  | arr τ₁ τ₂ ih₁ ih₂ => simp [substCTy, ih₁, ih₂]
  | prod τ₁ τ₂ ih₁ ih₂ => simp [substCTy, ih₁, ih₂]
  | proj p t => simp [substCTy]

/-- Composition law for `substCTy`. -/
theorem substCTy_comp (σ₁ σ₂ : ModSubst) (τ : CTy) :
    substCTy σ₁ (substCTy σ₂ τ) = substCTy (compModSubst σ₁ σ₂) τ := by
  induction τ with
  | unit => rfl
  | nat => rfl
  | bool => rfl
  | arr τ₁ τ₂ ih₁ ih₂ => simp [substCTy, ih₁, ih₂]
  | prod τ₁ τ₂ ih₁ ih₂ => simp [substCTy, ih₁, ih₂]
  | proj p t => simp [substCTy, substPath_comp]

/-- Canceling `shiftCTy 1` with `substCTy0 p`. -/
@[simp] theorem substCTy0_shiftCTy1 (p : ModPath) (τ : CTy) :
    substCTy0 p (shiftCTy 1 τ) = τ := by
  unfold substCTy0 shiftCTy
  rw [substCTy_comp]
  exact (substCTy_congr (compModSubst_subst0_shift1 p) τ).trans (substCTy_id τ)

/-- Commutation of `substCTy σ` with `substCTy0 p`. -/
theorem substCTy_substCTy0 (σ : ModSubst) (p : ModPath) (τ : CTy) :
    substCTy σ (substCTy0 p τ) = substCTy0 (substPath σ p) (substCTy (liftModSubst σ) τ) := by
  unfold substCTy0
  rw [substCTy_comp, substCTy_comp]
  exact substCTy_congr (compModSubst_subst0 σ p) τ

/-- Helper: lifting preserves pointwise equality of module-path substitutions. -/
theorem liftModSubst_congr {σ₁ σ₂ : ModSubst} (h : ∀ k, σ₁ k = σ₂ k) :
    ∀ k, liftModSubst σ₁ k = liftModSubst σ₂ k := by
  intro k
  cases k with
  | zero => rfl
  | succ j => simp [liftModSubst, h j]

mutual
/-- Extensional equality of `substSig`. -/
theorem substSig_congr {σ₁ σ₂ : ModSubst} (h : ∀ k, σ₁ k = σ₂ k) :
    ∀ S : Sig, substSig σ₁ S = substSig σ₂ S
  | .structSig specs => by
    simp [substSig, substSpecList_congr (liftModSubst_congr h) specs]
  | .functorSig dom cod => by
    simp [substSig, substSig_congr h dom, substSig_congr (liftModSubst_congr h) cod]

/-- Extensional equality of `substSpecList`. -/
theorem substSpecList_congr {σ₁ σ₂ : ModSubst} (h : ∀ k, σ₁ k = σ₂ k) :
    ∀ specs : SpecList, substSpecList σ₁ specs = substSpecList σ₂ specs
  | .nil => rfl
  | .absType t rest => by simp [substSpecList, substSpecList_congr h rest]
  | .manType t τ rest => by
    simp [substSpecList, substCTy_congr h τ, substSpecList_congr h rest]
  | .valSpec x τ rest => by
    simp [substSpecList, substCTy_congr h τ, substSpecList_congr h rest]
  | .modSpec m S rest => by
    simp [substSpecList, substSig_congr h S, substSpecList_congr h rest]
end

mutual
/-- Identity law for `substSig`. -/
theorem substSig_id : ∀ S : Sig, substSig idModSubst S = S
  | .structSig specs => by
    simp [substSig, substSpecList_congr liftModSubst_id specs, substSpecList_id specs]
  | .functorSig dom cod => by
    simp [substSig, substSig_id dom, substSig_congr liftModSubst_id cod, substSig_id cod]

/-- Identity law for `substSpecList`. -/
theorem substSpecList_id : ∀ specs : SpecList, substSpecList idModSubst specs = specs
  | .nil => rfl
  | .absType t rest => by simp [substSpecList, substSpecList_id rest]
  | .manType t τ rest => by simp [substSpecList, substSpecList_id rest]
  | .valSpec x τ rest => by simp [substSpecList, substSpecList_id rest]
  | .modSpec m S rest => by simp [substSpecList, substSig_id S, substSpecList_id rest]
end

mutual
/-- Composition law for `substSig`. -/
theorem substSig_comp (σ₁ σ₂ : ModSubst) :
    ∀ S : Sig, substSig σ₁ (substSig σ₂ S) = substSig (compModSubst σ₁ σ₂) S
  | .structSig specs => by
    simp only [substSig]
    rw [substSpecList_comp]
    congr 1
    exact substSpecList_congr (liftModSubst_comp σ₁ σ₂) specs
  | .functorSig dom cod => by
    simp only [substSig]
    rw [substSig_comp σ₁ σ₂ dom, substSig_comp (liftModSubst σ₁) (liftModSubst σ₂) cod]
    congr 1
    exact substSig_congr (liftModSubst_comp σ₁ σ₂) cod

/-- Composition law for `substSpecList`. -/
theorem substSpecList_comp (σ₁ σ₂ : ModSubst) :
    ∀ specs : SpecList,
      substSpecList σ₁ (substSpecList σ₂ specs) = substSpecList (compModSubst σ₁ σ₂) specs
  | .nil => rfl
  | .absType t rest => by
    simp [substSpecList, substSpecList_comp σ₁ σ₂ rest]
  | .manType t τ rest => by
    simp [substSpecList, substCTy_comp, substSpecList_comp σ₁ σ₂ rest]
  | .valSpec x τ rest => by
    simp [substSpecList, substCTy_comp, substSpecList_comp σ₁ σ₂ rest]
  | .modSpec m S rest => by
    simp [substSpecList, substSig_comp σ₁ σ₂ S, substSpecList_comp σ₁ σ₂ rest]
end

/-- Canceling `shiftSig 1` with `substSig0 p`. -/
@[simp] theorem substSig0_shiftSig1 (p : ModPath) (S : Sig) :
    substSig0 p (shiftSig 1 S) = S := by
  unfold substSig0 shiftSig
  rw [substSig_comp]
  exact (substSig_congr (compModSubst_subst0_shift1 p) S).trans (substSig_id S)

/-- Commutation of `substSig σ` with `substSig0 p`. -/
theorem substSig_substSig0 (σ : ModSubst) (p : ModPath) (S : Sig) :
    substSig σ (substSig0 p S) = substSig0 (substPath σ p) (substSig (liftModSubst σ) S) := by
  unfold substSig0
  rw [substSig_comp, substSig_comp]
  exact substSig_congr (compModSubst_subst0 σ p) S

/-- Shifting a signature by `d₂` then by `d₁` equals shifting by `d₂ + d₁`. -/
theorem shiftSig_shiftSig (d₁ d₂ : Nat) (S : Sig) :
    shiftSig d₁ (shiftSig d₂ S) = shiftSig (d₂ + d₁) S := by
  unfold shiftSig
  rw [substSig_comp]
  exact substSig_congr (compModSubst_shift_shift d₁ d₂) S

/-- Shifting a signature by `1` commutes with `substSig σ` via `liftModSubst σ`. -/
theorem shiftSig1_substSig (σ : ModSubst) (S : Sig) :
    shiftSig 1 (substSig σ S) = substSig (liftModSubst σ) (shiftSig 1 S) := by
  unfold shiftSig
  rw [substSig_comp, substSig_comp]
  exact substSig_congr (fun k => rfl) S

/-- Extensional equality of `substCExprMod`. -/
theorem substCExprMod_congr {σ₁ σ₂ : ModSubst} (h : ∀ k, σ₁ k = σ₂ k) (e : CExpr) :
    substCExprMod σ₁ e = substCExprMod σ₂ e := by
  induction e with
  | var i => rfl
  | modVal p x => simp [substCExprMod, substPath_congr h p]
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [substCExprMod, ih]
  | pred e ih => simp [substCExprMod, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [substCExprMod, ih₁, ih₂]
  | isZero e ih => simp [substCExprMod, ih]
  | ifE c t f ihc iht ihf => simp [substCExprMod, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [substCExprMod, ih₁, ih₂]
  | fst e ih => simp [substCExprMod, ih]
  | snd e ih => simp [substCExprMod, ih]
  | lam τ body ih => simp [substCExprMod, substCTy_congr h τ, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [substCExprMod, ih₁, ih₂]

/-- Identity law for `substCExprMod`. -/
@[simp] theorem substCExprMod_id (e : CExpr) : substCExprMod idModSubst e = e := by
  induction e with
  | var i => rfl
  | modVal p x => simp [substCExprMod]
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [substCExprMod, ih]
  | pred e ih => simp [substCExprMod, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [substCExprMod, ih₁, ih₂]
  | isZero e ih => simp [substCExprMod, ih]
  | ifE c t f ihc iht ihf => simp [substCExprMod, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [substCExprMod, ih₁, ih₂]
  | fst e ih => simp [substCExprMod, ih]
  | snd e ih => simp [substCExprMod, ih]
  | lam τ body ih => simp [substCExprMod, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [substCExprMod, ih₁, ih₂]

/-- Composition law for `substCExprMod`. -/
theorem substCExprMod_comp (σ₁ σ₂ : ModSubst) (e : CExpr) :
    substCExprMod σ₁ (substCExprMod σ₂ e) = substCExprMod (compModSubst σ₁ σ₂) e := by
  induction e with
  | var i => rfl
  | modVal p x => simp [substCExprMod, substPath_comp]
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [substCExprMod, ih]
  | pred e ih => simp [substCExprMod, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [substCExprMod, ih₁, ih₂]
  | isZero e ih => simp [substCExprMod, ih]
  | ifE c t f ihc iht ihf => simp [substCExprMod, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [substCExprMod, ih₁, ih₂]
  | fst e ih => simp [substCExprMod, ih]
  | snd e ih => simp [substCExprMod, ih]
  | lam τ body ih => simp [substCExprMod, substCTy_comp, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [substCExprMod, ih₁, ih₂]

/-- Shifting module variables in `CExpr` by `d₂` then `d₁` equals shifting by `d₂ + d₁`. -/
theorem shiftCExprMod_shiftCExprMod (d₁ d₂ : Nat) (e : CExpr) :
    shiftCExprMod d₁ (shiftCExprMod d₂ e) = shiftCExprMod (d₂ + d₁) e := by
  unfold shiftCExprMod
  rw [substCExprMod_comp]
  exact substCExprMod_congr (compModSubst_shift_shift d₁ d₂) e

mutual
/-- Extensional equality of `substModExpr`. -/
theorem substModExpr_congr {σ₁ σ₂ : ModSubst} (h : ∀ k, σ₁ k = σ₂ k) :
    ∀ M : ModExpr, substModExpr σ₁ M = substModExpr σ₂ M
  | .path p => by simp [substModExpr, substPath_congr h p]
  | .structE items => by simp [substModExpr, substModItems_congr h items]
  | .seal M S => by simp [substModExpr, substModExpr_congr h M, substSig_congr h S]
  | .functorE dom body => by
    simp [substModExpr, substSig_congr h dom, substModExpr_congr (liftModSubst_congr h) body]
  | .app F arg => by simp [substModExpr, substModExpr_congr h F, substPath_congr h arg]

/-- Extensional equality of `substModItems`. -/
theorem substModItems_congr {σ₁ σ₂ : ModSubst} (h : ∀ k, σ₁ k = σ₂ k) :
    ∀ items : ModItems, substModItems σ₁ items = substModItems σ₂ items
  | .nil => rfl
  | .typeDef t τ rest => by
    simp [substModItems, substCTy_congr h τ, substModItems_congr h rest]
  | .valDef x e rest => by
    simp [substModItems, substCExprMod_congr h e, substModItems_congr h rest]
  | .modDef m M rest => by
    simp [substModItems, substModExpr_congr h M, substModItems_congr h rest]
end

mutual
/-- Composition law for `substModExpr`. -/
theorem substModExpr_comp (σ₁ σ₂ : ModSubst) :
    ∀ M : ModExpr, substModExpr σ₁ (substModExpr σ₂ M) = substModExpr (compModSubst σ₁ σ₂) M
  | .path p => by simp [substModExpr, substPath_comp]
  | .structE items => by simp [substModExpr, substModItems_comp σ₁ σ₂ items]
  | .seal M S => by
    simp [substModExpr, substModExpr_comp σ₁ σ₂ M, substSig_comp σ₁ σ₂ S]
  | .functorE dom body => by
    simp only [substModExpr]
    rw [substSig_comp σ₁ σ₂ dom, substModExpr_comp (liftModSubst σ₁) (liftModSubst σ₂) body]
    congr 1
    exact substModExpr_congr (liftModSubst_comp σ₁ σ₂) body
  | .app F arg => by
    simp [substModExpr, substModExpr_comp σ₁ σ₂ F, substPath_comp]

/-- Composition law for `substModItems`. -/
theorem substModItems_comp (σ₁ σ₂ : ModSubst) :
    ∀ items : ModItems,
      substModItems σ₁ (substModItems σ₂ items) = substModItems (compModSubst σ₁ σ₂) items
  | .nil => rfl
  | .typeDef t τ rest => by
    simp [substModItems, substCTy_comp, substModItems_comp σ₁ σ₂ rest]
  | .valDef x e rest => by
    simp [substModItems, substCExprMod_comp, substModItems_comp σ₁ σ₂ rest]
  | .modDef m M rest => by
    simp [substModItems, substModExpr_comp σ₁ σ₂ M, substModItems_comp σ₁ σ₂ rest]
end

/-- Shifting module variables in `ModExpr` by `d₂` then `d₁` equals shifting by `d₂ + d₁`. -/
theorem shiftModExpr_shiftModExpr (d₁ d₂ : Nat) (M : ModExpr) :
    shiftModExpr d₁ (shiftModExpr d₂ M) = shiftModExpr (d₂ + d₁) M := by
  unfold shiftModExpr
  rw [substModExpr_comp]
  exact substModExpr_congr (compModSubst_shift_shift d₁ d₂) M

/-! ### Core-Variable Renaming and Substitution Algebra -/

/-- Rename core de Bruijn variables in a `CExpr` via `ξ : Nat → Nat`. -/
def renCExpr (ξ : Nat → Nat) : CExpr → CExpr
  | .var i => .var (ξ i)
  | .modVal p x => .modVal p x
  | .unitLit => .unitLit
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .succ e => .succ (renCExpr ξ e)
  | .pred e => .pred (renCExpr ξ e)
  | .add e₁ e₂ => .add (renCExpr ξ e₁) (renCExpr ξ e₂)
  | .isZero e => .isZero (renCExpr ξ e)
  | .ifE c t f => .ifE (renCExpr ξ c) (renCExpr ξ t) (renCExpr ξ f)
  | .pair e₁ e₂ => .pair (renCExpr ξ e₁) (renCExpr ξ e₂)
  | .fst e => .fst (renCExpr ξ e)
  | .snd e => .snd (renCExpr ξ e)
  | .lam τ body => .lam τ (renCExpr (fun i => match i with | 0 => 0 | j + 1 => ξ j + 1) body)
  | .app e₁ e₂ => .app (renCExpr ξ e₁) (renCExpr ξ e₂)

/-- Shift core de Bruijn variables in `e` upward by `1`. -/
def shiftCore1 (e : CExpr) : CExpr :=
  renCExpr Nat.succ e

/-- Parallel core-variable substitution mapping each core de Bruijn index to a `CExpr`. -/
abbrev CoreSubst := Nat → CExpr

/-- Lift a parallel core-variable substitution under one `λ`-binder. -/
def liftCoreSubst (γ : CoreSubst) : CoreSubst
  | 0 => .var 0
  | i + 1 => shiftCore1 (γ i)

/-- Apply a parallel core-variable substitution `γ` to a `CExpr`. -/
def substCore (γ : CoreSubst) : CExpr → CExpr
  | .var i => γ i
  | .modVal p x => .modVal p x
  | .unitLit => .unitLit
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .succ e => .succ (substCore γ e)
  | .pred e => .pred (substCore γ e)
  | .add e₁ e₂ => .add (substCore γ e₁) (substCore γ e₂)
  | .isZero e => .isZero (substCore γ e)
  | .ifE c t f => .ifE (substCore γ c) (substCore γ t) (substCore γ f)
  | .pair e₁ e₂ => .pair (substCore γ e₁) (substCore γ e₂)
  | .fst e => .fst (substCore γ e)
  | .snd e => .snd (substCore γ e)
  | .lam τ body => .lam τ (substCore (liftCoreSubst γ) body)
  | .app e₁ e₂ => .app (substCore γ e₁) (substCore γ e₂)

/-- Single core-variable substitution `0 ↦ v`, `i + 1 ↦ var i`. -/
def substCore0 (v : CExpr) (e : CExpr) : CExpr :=
  substCore (fun i => match i with | 0 => v | j + 1 => .var j) e

/-- Parallel core-variable substitution from a list of closed values `γ : List CExpr`. -/
def listCoreSubst (γ : List CExpr) : CoreSubst :=
  fun i => match γ[i]? with | some v => v | none => .var (i - γ.length)

/-- Extensional equality of `renCExpr`. -/
theorem renCExpr_congr {ξ₁ ξ₂ : Nat → Nat} (h : ∀ i, ξ₁ i = ξ₂ i) (e : CExpr) :
    renCExpr ξ₁ e = renCExpr ξ₂ e := by
  induction e generalizing ξ₁ ξ₂ with
  | var i => simp [renCExpr, h i]
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [renCExpr, ih h]
  | pred e ih => simp [renCExpr, ih h]
  | add e₁ e₂ ih₁ ih₂ => simp [renCExpr, ih₁ h, ih₂ h]
  | isZero e ih => simp [renCExpr, ih h]
  | ifE c t f ihc iht ihf => simp [renCExpr, ihc h, iht h, ihf h]
  | pair e₁ e₂ ih₁ ih₂ => simp [renCExpr, ih₁ h, ih₂ h]
  | fst e ih => simp [renCExpr, ih h]
  | snd e ih => simp [renCExpr, ih h]
  | lam τ body ih =>
    simp only [renCExpr]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ j => simp [h j]
  | app e₁ e₂ ih₁ ih₂ => simp [renCExpr, ih₁ h, ih₂ h]

/-- Identity law for `renCExpr`. -/
theorem renCExpr_id (e : CExpr) : renCExpr id e = e := by
  induction e with
  | var i => rfl
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [renCExpr, ih]
  | pred e ih => simp [renCExpr, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [renCExpr, ih₁, ih₂]
  | isZero e ih => simp [renCExpr, ih]
  | ifE c t f ihc iht ihf => simp [renCExpr, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [renCExpr, ih₁, ih₂]
  | fst e ih => simp [renCExpr, ih]
  | snd e ih => simp [renCExpr, ih]
  | lam τ body ih =>
    simp only [renCExpr]
    congr 1
    exact (renCExpr_congr (fun i => by cases i <;> rfl) body).trans ih
  | app e₁ e₂ ih₁ ih₂ => simp [renCExpr, ih₁, ih₂]

/-- Extensional equality of `substCore`. -/
theorem substCore_congr {γ₁ γ₂ : CoreSubst} (h : ∀ i, γ₁ i = γ₂ i) (e : CExpr) :
    substCore γ₁ e = substCore γ₂ e := by
  induction e generalizing γ₁ γ₂ with
  | var i => exact h i
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [substCore, ih h]
  | pred e ih => simp [substCore, ih h]
  | add e₁ e₂ ih₁ ih₂ => simp [substCore, ih₁ h, ih₂ h]
  | isZero e ih => simp [substCore, ih h]
  | ifE c t f ihc iht ihf => simp [substCore, ihc h, iht h, ihf h]
  | pair e₁ e₂ ih₁ ih₂ => simp [substCore, ih₁ h, ih₂ h]
  | fst e ih => simp [substCore, ih h]
  | snd e ih => simp [substCore, ih h]
  | lam τ body ih =>
    simp only [substCore]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ j => simp [liftCoreSubst, h j]
  | app e₁ e₂ ih₁ ih₂ => simp [substCore, ih₁ h, ih₂ h]

/-- Identity law for `substCore`. -/
theorem substCore_id (e : CExpr) : substCore CExpr.var e = e := by
  induction e with
  | var i => rfl
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [substCore, ih]
  | pred e ih => simp [substCore, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [substCore, ih₁, ih₂]
  | isZero e ih => simp [substCore, ih]
  | ifE c t f ihc iht ihf => simp [substCore, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [substCore, ih₁, ih₂]
  | fst e ih => simp [substCore, ih]
  | snd e ih => simp [substCore, ih]
  | lam τ body ih =>
    simp only [substCore]
    congr 1
    exact (substCore_congr (fun i => by cases i <;> rfl) body).trans ih
  | app e₁ e₂ ih₁ ih₂ => simp [substCore, ih₁, ih₂]

/-- Applying `substCore (listCoreSubst [])` is the identity on `CExpr`. -/
@[simp] theorem substCore_nil (e : CExpr) : substCore (listCoreSubst []) e = e :=
  (substCore_congr (fun i => by simp [listCoreSubst]) e).trans (substCore_id e)

/-- Core renaming commutes with module-path substitution. -/
theorem substCExprMod_renCExpr (σ : ModSubst) (ξ : Nat → Nat) (e : CExpr) :
    substCExprMod σ (renCExpr ξ e) = renCExpr ξ (substCExprMod σ e) := by
  induction e generalizing ξ with
  | var i => rfl
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [substCExprMod, renCExpr, ih]
  | pred e ih => simp [substCExprMod, renCExpr, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [substCExprMod, renCExpr, ih₁, ih₂]
  | isZero e ih => simp [substCExprMod, renCExpr, ih]
  | ifE c t f ihc iht ihf => simp [substCExprMod, renCExpr, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [substCExprMod, renCExpr, ih₁, ih₂]
  | fst e ih => simp [substCExprMod, renCExpr, ih]
  | snd e ih => simp [substCExprMod, renCExpr, ih]
  | lam τ body ih => simp [substCExprMod, renCExpr, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [substCExprMod, renCExpr, ih₁, ih₂]

/-- Core substitution followed by module-path substitution commutes cleanly. -/
theorem substCExprMod_substCore (σ : ModSubst) (γ : CoreSubst) (e : CExpr) :
    substCExprMod σ (substCore γ e) =
      substCore (fun i => substCExprMod σ (γ i)) (substCExprMod σ e) := by
  induction e generalizing γ with
  | var i => rfl
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [substCExprMod, substCore, ih]
  | pred e ih => simp [substCExprMod, substCore, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [substCExprMod, substCore, ih₁, ih₂]
  | isZero e ih => simp [substCExprMod, substCore, ih]
  | ifE c t f ihc iht ihf => simp [substCExprMod, substCore, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [substCExprMod, substCore, ih₁, ih₂]
  | fst e ih => simp [substCExprMod, substCore, ih]
  | snd e ih => simp [substCExprMod, substCore, ih]
  | lam τ body ih =>
    simp only [substCExprMod, substCore]
    congr 1
    rw [ih]
    apply substCore_congr
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp [liftCoreSubst, shiftCore1, substCExprMod_renCExpr]
  | app e₁ e₂ ih₁ ih₂ => simp [substCExprMod, substCore, ih₁, ih₂]

/-- Composition of `substCore` with `renCExpr`. -/
theorem substCore_renCExpr (γ : CoreSubst) (ξ : Nat → Nat) (e : CExpr) :
    substCore γ (renCExpr ξ e) = substCore (fun i => γ (ξ i)) e := by
  induction e generalizing γ ξ with
  | var i => rfl
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [substCore, renCExpr, ih]
  | pred e ih => simp [substCore, renCExpr, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [substCore, renCExpr, ih₁, ih₂]
  | isZero e ih => simp [substCore, renCExpr, ih]
  | ifE c t f ihc iht ihf => simp [substCore, renCExpr, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [substCore, renCExpr, ih₁, ih₂]
  | fst e ih => simp [substCore, renCExpr, ih]
  | snd e ih => simp [substCore, renCExpr, ih]
  | lam τ body ih =>
    simp only [substCore, renCExpr]
    congr 1
    rw [ih]
    apply substCore_congr
    intro i
    cases i with
    | zero => rfl
    | succ j => rfl
  | app e₁ e₂ ih₁ ih₂ => simp [substCore, renCExpr, ih₁, ih₂]

/-- Composition of `renCExpr` with `renCExpr`. -/
theorem renCExpr_comp (ξ₁ ξ₂ : Nat → Nat) (e : CExpr) :
    renCExpr ξ₁ (renCExpr ξ₂ e) = renCExpr (fun i => ξ₁ (ξ₂ i)) e := by
  induction e generalizing ξ₁ ξ₂ with
  | var i => rfl
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [renCExpr, ih]
  | pred e ih => simp [renCExpr, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [renCExpr, ih₁, ih₂]
  | isZero e ih => simp [renCExpr, ih]
  | ifE c t f ihc iht ihf => simp [renCExpr, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [renCExpr, ih₁, ih₂]
  | fst e ih => simp [renCExpr, ih]
  | snd e ih => simp [renCExpr, ih]
  | lam τ body ih =>
    simp only [renCExpr]
    congr 1
    rw [ih]
    apply renCExpr_congr
    intro i
    cases i with
    | zero => rfl
    | succ j => rfl
  | app e₁ e₂ ih₁ ih₂ => simp [renCExpr, ih₁, ih₂]

/-- Renaming a core expression after `substCore` equals composing renaming onto the substitution. -/
theorem renCExpr_substCore (ξ : Nat → Nat) (γ : CoreSubst) (e : CExpr) :
    renCExpr ξ (substCore γ e) = substCore (fun i => renCExpr ξ (γ i)) e := by
  induction e generalizing ξ γ with
  | var i => rfl
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [renCExpr, substCore, ih]
  | pred e ih => simp [renCExpr, substCore, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [renCExpr, substCore, ih₁, ih₂]
  | isZero e ih => simp [renCExpr, substCore, ih]
  | ifE c t f ihc iht ihf => simp [renCExpr, substCore, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [renCExpr, substCore, ih₁, ih₂]
  | fst e ih => simp [renCExpr, substCore, ih]
  | snd e ih => simp [renCExpr, substCore, ih]
  | lam τ body ih =>
    simp only [renCExpr, substCore]
    congr 1
    rw [ih]
    apply substCore_congr
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [liftCoreSubst, shiftCore1]
      rw [renCExpr_comp, renCExpr_comp]
  | app e₁ e₂ ih₁ ih₂ => simp [renCExpr, substCore, ih₁, ih₂]

/-- Composition law for `substCore`. -/
theorem substCore_comp (γ₁ γ₂ : CoreSubst) (e : CExpr) :
    substCore γ₁ (substCore γ₂ e) = substCore (fun i => substCore γ₁ (γ₂ i)) e := by
  induction e generalizing γ₁ γ₂ with
  | var i => rfl
  | modVal p x => rfl
  | unitLit => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | succ e ih => simp [substCore, ih]
  | pred e ih => simp [substCore, ih]
  | add e₁ e₂ ih₁ ih₂ => simp [substCore, ih₁, ih₂]
  | isZero e ih => simp [substCore, ih]
  | ifE c t f ihc iht ihf => simp [substCore, ihc, iht, ihf]
  | pair e₁ e₂ ih₁ ih₂ => simp [substCore, ih₁, ih₂]
  | fst e ih => simp [substCore, ih]
  | snd e ih => simp [substCore, ih]
  | lam τ body ih =>
    simp only [substCore]
    congr 1
    rw [ih]
    apply substCore_congr
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [liftCoreSubst, shiftCore1]
      rw [substCore_renCExpr, renCExpr_substCore]
      rfl
  | app e₁ e₂ ih₁ ih₂ => simp [substCore, ih₁, ih₂]

/-- Substituting `v` into a lifted substitution `liftCoreSubst γ` extends `γ` at index `0`. -/
theorem substCore0_liftCoreSubst (v : CExpr) (γ : CoreSubst) (e : CExpr) :
    substCore0 v (substCore (liftCoreSubst γ) e) =
      substCore (fun i => match i with | 0 => v | j + 1 => γ j) e := by
  unfold substCore0
  rw [substCore_comp]
  apply substCore_congr
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [liftCoreSubst, shiftCore1]
    rw [substCore_renCExpr]
    exact substCore_id (γ j)

/-- Extending a closed list substitution `γ` with a closed value `v` matches `substCore0`. -/
theorem substCore0_lift_listCoreSubst (v : CExpr) (γ : List CExpr) (e : CExpr) :
    substCore0 v (substCore (liftCoreSubst (listCoreSubst γ)) e) =
      substCore (listCoreSubst (v :: γ)) e := by
  rw [substCore0_liftCoreSubst]
  apply substCore_congr
  intro i
  cases i with
  | zero => rfl
  | succ j => simp [listCoreSubst]

/-! ## Section 3: Specification Lookups and Valid Path Substitutions -/

/-- Look up a type component `t` in a `SpecList`: returns `some none` for an abstract type
`type t`, `some (some τ)` for a manifest type `type t = τ`, and `none` if absent. -/
def findTypeSpec : SpecList → TyName → Option (Option CTy)
  | .nil, _ => none
  | .absType t' rest, t => if t' == t then some none else findTypeSpec rest t
  | .manType t' τ rest, t => if t' == t then some (some τ) else findTypeSpec rest t
  | .valSpec _ _ rest, t => findTypeSpec rest t
  | .modSpec _ _ rest, t => findTypeSpec rest t

/-- Look up a value specification `val x : τ` in a `SpecList`. -/
def findValSpec : SpecList → ValName → Option CTy
  | .nil, _ => none
  | .absType _ rest, x => findValSpec rest x
  | .manType _ _ rest, x => findValSpec rest x
  | .valSpec x' τ rest, x => if x' == x then some τ else findValSpec rest x
  | .modSpec _ _ rest, x => findValSpec rest x

/-- Look up a submodule specification `module m : S` in a `SpecList`. -/
def findModSpec : SpecList → ModName → Option Sig
  | .nil, _ => none
  | .absType _ rest, m => findModSpec rest m
  | .manType _ _ rest, m => findModSpec rest m
  | .valSpec _ _ rest, m => findModSpec rest m
  | .modSpec m' S rest, m => if m' == m then some S else findModSpec rest m

/-- `findTypeSpec` commutes with parallel module-path substitution. -/
theorem findTypeSpec_subst (σ : ModSubst) :
    ∀ (specs : SpecList) (t : TyName),
      findTypeSpec (substSpecList σ specs) t =
        (findTypeSpec specs t).map (Option.map (substCTy σ))
  | .nil, _ => rfl
  | .absType t' rest, t => by
    simp only [substSpecList, findTypeSpec]
    by_cases h : (t' == t) = true
    · simp [h]
    · simp [h, findTypeSpec_subst σ rest t]
  | .manType t' τ rest, t => by
    simp only [substSpecList, findTypeSpec]
    by_cases h : (t' == t) = true
    · simp [h]
    · simp [h, findTypeSpec_subst σ rest t]
  | .valSpec _ _ rest, t => findTypeSpec_subst σ rest t
  | .modSpec _ _ rest, t => findTypeSpec_subst σ rest t

/-- `findValSpec` commutes with parallel module-path substitution. -/
theorem findValSpec_subst (σ : ModSubst) :
    ∀ (specs : SpecList) (x : ValName),
      findValSpec (substSpecList σ specs) x = (findValSpec specs x).map (substCTy σ)
  | .nil, _ => rfl
  | .absType _ rest, x => findValSpec_subst σ rest x
  | .manType _ _ rest, x => findValSpec_subst σ rest x
  | .valSpec x' τ rest, x => by
    simp only [substSpecList, findValSpec]
    by_cases h : (x' == x) = true
    · simp [h]
    · simp [h, findValSpec_subst σ rest x]
  | .modSpec _ _ rest, x => findValSpec_subst σ rest x

/-- `findModSpec` commutes with parallel module-path substitution. -/
theorem findModSpec_subst (σ : ModSubst) :
    ∀ (specs : SpecList) (m : ModName),
      findModSpec (substSpecList σ specs) m = (findModSpec specs m).map (substSig σ)
  | .nil, _ => rfl
  | .absType _ rest, m => findModSpec_subst σ rest m
  | .manType _ _ rest, m => findModSpec_subst σ rest m
  | .valSpec _ _ rest, m => findModSpec_subst σ rest m
  | .modSpec m' S rest, m => by
    simp only [substSpecList, findModSpec]
    by_cases h : (m' == m) = true
    · simp [h]
    · simp [h, findModSpec_subst σ rest m]

/-- Resolve the signature of a module path `p` in context `Γ`, lifting de Bruijn indices into
the ambient scope of `Γ` and opening enclosing `self` binders along projections. -/
def lookupSig (Γ : ModCtx) : ModPath → Option Sig
  | .var k => (Γ[k]?).map (shiftSig (k + 1))
  | .dot p m =>
    match lookupSig Γ p with
    | some (.structSig specs) => (findModSpec specs m).map (substSig0 p)
    | _ => none

/-- Look up the manifest type equation `p.t = τ` exposed by `Γ` along module path `p`, opening
the `self` binder of `p`'s signature to `p`. -/
def lookupManifest (Γ : ModCtx) (p : ModPath) (t : TyName) : Option CTy :=
  match lookupSig Γ p with
  | some (.structSig specs) =>
    match findTypeSpec specs t with
    | some (some τ) => some (substCTy0 p τ)
    | _ => none
  | _ => none

/-- Look up the type `τ` of value component `p.x` exposed by `Γ` along module path `p`, opening
the `self` binder of `p`'s signature to `p`. -/
def lookupVal (Γ : ModCtx) (p : ModPath) (x : ValName) : Option CTy :=
  match lookupSig Γ p with
  | some (.structSig specs) =>
    match findValSpec specs x with
    | some τ => some (substCTy0 p τ)
    | none => none
  | _ => none

/-- A parallel module-path substitution `σ` is **exact-valid** from `Γ₁` to `Γ₂` when every
variable lookup `lookupSig Γ₁ (.var k) = some S` is preserved as `lookupSig Γ₂ (σ k) = some
(substSig σ S)`. -/
def PathSubstValid (Γ₁ Γ₂ : ModCtx) (σ : ModSubst) : Prop :=
  ∀ k S, lookupSig Γ₁ (.var k) = some S → lookupSig Γ₂ (σ k) = some (substSig σ S)

/-- Weakening shift `shiftModSubst 1` is exact-valid from `Γ` to `T :: Γ`. -/
theorem pathSubstValid_shift1 (Γ : ModCtx) (T : Sig) :
    PathSubstValid Γ (T :: Γ) (shiftModSubst 1) := by
  intro k S h
  simp only [lookupSig, Option.map_eq_some_iff] at h
  rcases h with ⟨S₀, hget, rfl⟩
  simp only [shiftModSubst, lookupSig, List.getElem?_cons_succ, hget, Option.map_some,
    Option.some.injEq]
  change shiftSig (k + 1 + 1) S₀ = shiftSig 1 (shiftSig (k + 1) S₀)
  exact (shiftSig_shiftSig 1 (k + 1) S₀).symm

/-- Shifting by `d` along a prefix `Δ` (`Δ.length = d`) is exact-valid from `Γ` to `Δ ++ Γ`. -/
theorem pathSubstValid_shift_append (Δ Γ : ModCtx) :
    PathSubstValid Γ (Δ ++ Γ) (shiftModSubst Δ.length) := by
  intro k S h
  simp only [lookupSig, Option.map_eq_some_iff] at h
  rcases h with ⟨S₀, hget, rfl⟩
  have hidx : (Δ ++ Γ)[k + Δ.length]? = Γ[k]? := by
    rw [Nat.add_comm]
    have h' := List.getElem?_append_right (l₁ := Δ) (l₂ := Γ) (Nat.le_add_right Δ.length k)
    simpa [Nat.add_sub_cancel_left] using h'
  simp only [shiftModSubst, lookupSig, hidx, hget, Option.map_some, Option.some.injEq]
  change shiftSig (k + Δ.length + 1) S₀ = shiftSig Δ.length (shiftSig (k + 1) S₀)
  have hadd : k + Δ.length + 1 = k + 1 + Δ.length := by omega
  rw [hadd]
  exact (shiftSig_shiftSig Δ.length (k + 1) S₀).symm

/-- Exact-valid path substitutions preserve `lookupSig` along arbitrary nested paths `q`. -/
theorem lookupSig_subst {Γ₁ Γ₂ : ModCtx} {σ : ModSubst} (hσ : PathSubstValid Γ₁ Γ₂ σ)
    (q : ModPath) {S : Sig} (h : lookupSig Γ₁ q = some S) :
    lookupSig Γ₂ (substPath σ q) = some (substSig σ S) := by
  induction q generalizing S with
  | var k => exact hσ k S h
  | dot q' m ih =>
    simp only [lookupSig] at h
    cases hq : lookupSig Γ₁ q' with
    | none => simp [hq] at h
    | some Sq =>
      rw [hq] at h
      cases Sq with
      | functorSig _ _ => simp at h
      | structSig specs =>
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨Sm, hfind, rfl⟩
        have ihq := ih hq
        simp only [substPath, lookupSig, ihq, substSig]
        rw [findModSpec_subst, hfind]
        simp only [Option.map_some, Option.some.injEq]
        exact (substSig_substSig0 σ q' Sm).symm

/-- Shifting a path `q` by `1` in `T :: Γ` shifts its signature by `1`. -/
theorem lookupSig_shift1 (Γ : ModCtx) (T : Sig) (q : ModPath) :
    lookupSig (T :: Γ) (shiftPath 1 q) = (lookupSig Γ q).map (shiftSig 1) := by
  cases h : lookupSig Γ q with
  | some S =>
    have h' := lookupSig_subst (pathSubstValid_shift1 Γ T) q h
    simpa [shiftPath, shiftSig] using h'
  | none =>
    induction q with
    | var k =>
      simp only [lookupSig, Option.map_eq_none_iff] at h
      simp [shiftPath, shiftModSubst, substPath, lookupSig, h]
    | dot q' m ih =>
      simp only [lookupSig] at h
      cases hq' : lookupSig Γ q' with
      | none =>
        have ih' : lookupSig (T :: Γ) (shiftPath 1 q') = none := by simpa using ih hq'
        simp only [shiftPath, substPath, lookupSig] at ih' ⊢
        rw [ih']
        rfl
      | some Sq =>
        rw [hq'] at h
        have hq1 := lookupSig_subst (pathSubstValid_shift1 Γ T) q' hq'
        cases Sq with
        | functorSig _ _ =>
          simp [shiftPath, substPath, lookupSig, hq1, substSig]
        | structSig specs =>
          simp only [Option.map_eq_none_iff] at h
          simp [shiftPath, substPath, lookupSig, hq1, substSig, findModSpec_subst, h]

/-- Lifting an exact-valid path substitution under one binder preserves exact-validity. -/
theorem pathSubstValid_lift {Γ₁ Γ₂ : ModCtx} {σ : ModSubst} (hσ : PathSubstValid Γ₁ Γ₂ σ)
    (T : Sig) : PathSubstValid (T :: Γ₁) (substSig σ T :: Γ₂) (liftModSubst σ) := by
  intro k S h
  cases k with
  | zero =>
    simp only [lookupSig, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [liftModSubst, lookupSig, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
    exact shiftSig1_substSig σ T
  | succ j =>
    simp only [lookupSig, List.getElem?_cons_succ, Option.map_eq_some_iff] at h
    rcases h with ⟨Sj, hget, rfl⟩
    have hj : lookupSig Γ₁ (.var j) = some (shiftSig (j + 1) Sj) := by
      simp [lookupSig, hget]
    have hσj := hσ j (shiftSig (j + 1) Sj) hj
    simp only [liftModSubst]
    rw [lookupSig_shift1 Γ₂ (substSig σ T) (σ j), hσj]
    simp only [Option.map_some, Option.some.injEq]
    rw [shiftSig1_substSig σ (shiftSig (j + 1) Sj)]
    have hshift : shiftSig 1 (shiftSig (j + 1) Sj) = shiftSig (j + 1 + 1) Sj :=
      shiftSig_shiftSig 1 (j + 1) Sj
    rw [hshift]

/-- Single-path substitution `0 ↦ p` is exact-valid from `S₀ :: Γ` to `Γ` whenever
`lookupSig Γ p = some S₀`. -/
theorem pathSubstValid_subst0 {Γ : ModCtx} {p : ModPath} {S₀ : Sig}
    (hp : lookupSig Γ p = some S₀) :
    PathSubstValid (S₀ :: Γ) Γ (subst0ModSubst p) := by
  intro k S h
  cases k with
  | zero =>
    simp only [lookupSig, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h
    subst h
    change lookupSig Γ p = some (substSig0 p (shiftSig 1 S₀))
    rw [substSig0_shiftSig1]
    exact hp
  | succ j =>
    simp only [lookupSig, List.getElem?_cons_succ, Option.map_eq_some_iff] at h
    rcases h with ⟨Sj, hget, rfl⟩
    simp only [subst0ModSubst, lookupSig, hget, Option.map_some, Option.some.injEq]
    change shiftSig (j + 1) Sj = substSig0 p (shiftSig (j + 1 + 1) Sj)
    rw [← shiftSig_shiftSig 1 (j + 1) Sj, substSig0_shiftSig1]

/-- Exact-valid path substitutions preserve `lookupManifest`. -/
theorem lookupManifest_subst {Γ₁ Γ₂ : ModCtx} {σ : ModSubst} (hσ : PathSubstValid Γ₁ Γ₂ σ)
    {p : ModPath} {t : TyName} {τ : CTy} (h : lookupManifest Γ₁ p t = some τ) :
    lookupManifest Γ₂ (substPath σ p) t = some (substCTy σ τ) := by
  unfold lookupManifest at h ⊢
  cases hp : lookupSig Γ₁ p with
  | none => simp [hp] at h
  | some Sp =>
    rw [hp] at h
    cases Sp with
    | functorSig _ _ => simp at h
    | structSig specs =>
      dsimp only at h
      have hp2 := lookupSig_subst hσ p hp
      rw [hp2]
      simp only [substSig, findTypeSpec_subst]
      cases hf : findTypeSpec specs t with
      | none => simp [hf] at h
      | some o =>
        rw [hf] at h
        cases o with
        | none => simp at h
        | some τ₀ =>
          simp only [Option.some.injEq] at h
          subst h
          simp only [Option.map_some, Option.some.injEq]
          exact (substCTy_substCTy0 σ p τ₀).symm

/-- Exact-valid path substitutions preserve `lookupVal`. -/
theorem lookupVal_subst {Γ₁ Γ₂ : ModCtx} {σ : ModSubst} (hσ : PathSubstValid Γ₁ Γ₂ σ)
    {p : ModPath} {x : ValName} {τ : CTy} (h : lookupVal Γ₁ p x = some τ) :
    lookupVal Γ₂ (substPath σ p) x = some (substCTy σ τ) := by
  unfold lookupVal at h ⊢
  cases hp : lookupSig Γ₁ p with
  | none => simp [hp] at h
  | some Sp =>
    rw [hp] at h
    cases Sp with
    | functorSig _ _ => simp at h
    | structSig specs =>
      dsimp only at h
      have hp2 := lookupSig_subst hσ p hp
      rw [hp2]
      simp only [substSig, findValSpec_subst]
      cases hf : findValSpec specs x with
      | none => simp [hf] at h
      | some τ₀ =>
        rw [hf] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [Option.map_some, Option.some.injEq]
        exact (substCTy_substCTy0 σ p τ₀).symm

/-! ## Section 4: Manifest Type Equivalence Under Module Context (`Γ ⊢ τ₁ ≡ τ₂`) -/

/-- Type equivalence `TyEquiv Γ τ₁ τ₂` (written `Γ ⊢ τ₁ ≡ τ₂`) generated by manifest type
equations exposed in module context `Γ`, closed under reflexivity, symmetry, transitivity, and
structural congruence on arrows and products. -/
inductive TyEquiv (Γ : ModCtx) : CTy → CTy → Prop where
  -- Reflexivity `Γ ⊢ τ ≡ τ`.
  | refl (τ : CTy) : TyEquiv Γ τ τ
  -- Symmetry `Γ ⊢ τ₁ ≡ τ₂ → Γ ⊢ τ₂ ≡ τ₁`.
  | symm {τ₁ τ₂ : CTy} : TyEquiv Γ τ₁ τ₂ → TyEquiv Γ τ₂ τ₁
  -- Transitivity `Γ ⊢ τ₁ ≡ τ₂ → Γ ⊢ τ₂ ≡ τ₃ → Γ ⊢ τ₁ ≡ τ₃`.
  | trans {τ₁ τ₂ τ₃ : CTy} : TyEquiv Γ τ₁ τ₂ → TyEquiv Γ τ₂ τ₃ → TyEquiv Γ τ₁ τ₃
  -- Arrow congruence.
  | arrCong {A₁ A₂ B₁ B₂ : CTy} :
      TyEquiv Γ A₁ A₂ → TyEquiv Γ B₁ B₂ → TyEquiv Γ (.arr A₁ B₁) (.arr A₂ B₂)
  -- Product congruence.
  | prodCong {A₁ A₂ B₁ B₂ : CTy} :
      TyEquiv Γ A₁ A₂ → TyEquiv Γ B₁ B₂ → TyEquiv Γ (.prod A₁ B₁) (.prod A₂ B₂)
  -- Manifest type equation `p.t ≡ τ` when `Γ(p)` exposes `type t = τ`.
  | manifest {p : ModPath} {t : TyName} {τ : CTy} :
      lookupManifest Γ p t = some τ → TyEquiv Γ (.proj p t) τ

/-- Reflexivity wrapper for `TyEquiv`. -/
theorem tyEquiv_refl (Γ : ModCtx) (τ : CTy) : TyEquiv Γ τ τ := .refl τ

/-- Symmetry wrapper for `TyEquiv`. -/
theorem tyEquiv_symm {Γ : ModCtx} {τ₁ τ₂ : CTy} (h : TyEquiv Γ τ₁ τ₂) : TyEquiv Γ τ₂ τ₁ :=
  .symm h

/-- Transitivity wrapper for `TyEquiv`. -/
theorem tyEquiv_trans {Γ : ModCtx} {τ₁ τ₂ τ₃ : CTy}
    (h₁ : TyEquiv Γ τ₁ τ₂) (h₂ : TyEquiv Γ τ₂ τ₃) : TyEquiv Γ τ₁ τ₃ :=
  .trans h₁ h₂

/-- **Substitution Stability of Manifest Type Equivalence:**
Any exact-valid module-path substitution `PathSubstValid Γ₁ Γ₂ σ` preserves `TyEquiv`. -/
theorem tyEquiv_subst {Γ₁ Γ₂ : ModCtx} {σ : ModSubst} (hσ : PathSubstValid Γ₁ Γ₂ σ)
    {τ₁ τ₂ : CTy} (h : TyEquiv Γ₁ τ₁ τ₂) : TyEquiv Γ₂ (substCTy σ τ₁) (substCTy σ τ₂) := by
  induction h with
  | refl τ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | arrCong _ _ ih₁ ih₂ => exact .arrCong ih₁ ih₂
  | prodCong _ _ ih₁ ih₂ => exact .prodCong ih₁ ih₂
  | manifest hm => exact .manifest (lookupManifest_subst hσ hm)

/-- Weakening stability of `TyEquiv` under pushing a new module binding `T :: Γ`. -/
theorem tyEquiv_shift1 {Γ : ModCtx} (T : Sig) {τ₁ τ₂ : CTy} (h : TyEquiv Γ τ₁ τ₂) :
    TyEquiv (T :: Γ) (shiftCTy 1 τ₁) (shiftCTy 1 τ₂) :=
  tyEquiv_subst (pathSubstValid_shift1 Γ T) h

/-- Exact-path substitution stability of `TyEquiv` for `0 ↦ p`. -/
theorem tyEquiv_subst0 {Γ : ModCtx} {p : ModPath} {S₀ : Sig}
    (hp : lookupSig Γ p = some S₀) {τ₁ τ₂ : CTy} (h : TyEquiv (S₀ :: Γ) τ₁ τ₂) :
    TyEquiv Γ (substCTy0 p τ₁) (substCTy0 p τ₂) :=
  tyEquiv_subst (pathSubstValid_subst0 hp) h

/-! ## Section 5: Acyclic Context Well-Formedness, Type Normalization & Decidability -/

/-- Predicate asserting every module variable in `p` has index `≥ k`. -/
def PathFreeBelow (k : Nat) (p : ModPath) : Prop :=
  k ≤ p.root

/-- Predicate asserting every module variable in `τ` has index `≥ k`. -/
def CTyFreeBelow (k : Nat) : CTy → Prop
  | .unit => True
  | .nat => True
  | .bool => True
  | .arr τ₁ τ₂ => CTyFreeBelow k τ₁ ∧ CTyFreeBelow k τ₂
  | .prod τ₁ τ₂ => CTyFreeBelow k τ₁ ∧ CTyFreeBelow k τ₂
  | .proj p _ => PathFreeBelow k p

mutual
/-- Acyclic manifest-equation invariant at nesting depth `d`: every manifest type equation
`manType t τ` inside `S` references only module bindings strictly outside the `d + 1` enclosing
structure/functor scopes (ruling out cyclic self-manifest equations). -/
def NoSelfManSigBelow (d : Nat) : Sig → Prop
  | .structSig specs => NoSelfManSpecsBelow (d + 1) specs
  | .functorSig dom cod => NoSelfManSigBelow 0 dom ∧ NoSelfManSigBelow 0 cod

/-- Companion predicate for `SpecList` at nesting depth `d`. -/
def NoSelfManSpecsBelow (d : Nat) : SpecList → Prop
  | .nil => True
  | .absType _ rest => NoSelfManSpecsBelow d rest
  | .manType _ τ rest => CTyFreeBelow d τ ∧ NoSelfManSpecsBelow d rest
  | .valSpec _ _ rest => NoSelfManSpecsBelow d rest
  | .modSpec _ S rest => NoSelfManSigBelow d S ∧ NoSelfManSpecsBelow d rest
end

/-- Top-level acyclic manifest-equation predicate for a signature `S`. -/
abbrev NoSelfManSig (S : Sig) : Prop := NoSelfManSigBelow 0 S

/-- Well-formed acyclic module context `WfCtx Γ`: every binding in `Γ` satisfies `NoSelfManSig`. -/
def WfCtx : ModCtx → Prop
  | [] => True
  | S :: Γ' => NoSelfManSig S ∧ WfCtx Γ'

/-- Unshift a module path downward by `1` (clamping `0` to `0`). -/
def unshiftPath1 : ModPath → ModPath
  | .var k => .var (k - 1)
  | .dot p m => .dot (unshiftPath1 p) m

/-- Unshift all module variables in a core type downward by `1`. -/
def unshiftCTy1 : CTy → CTy
  | .unit => .unit
  | .nat => .nat
  | .bool => .bool
  | .arr τ₁ τ₂ => .arr (unshiftCTy1 τ₁) (unshiftCTy1 τ₂)
  | .prod τ₁ τ₂ => .prod (unshiftCTy1 τ₁) (unshiftCTy1 τ₂)
  | .proj p t => .proj (unshiftPath1 p) t

/-- `unshiftPath1 (shiftPath 1 p) = p`. -/
@[simp] theorem unshiftPath1_shiftPath1 (p : ModPath) : unshiftPath1 (shiftPath 1 p) = p := by
  induction p with
  | var k => simp [shiftPath, shiftModSubst, substPath, unshiftPath1]
  | dot p m ih => simp [shiftPath, substPath, unshiftPath1] at ih ⊢; exact ih

/-- `unshiftCTy1 (shiftCTy 1 τ) = τ`. -/
@[simp] theorem unshiftCTy1_shiftCTy1 (τ : CTy) : unshiftCTy1 (shiftCTy 1 τ) = τ := by
  induction τ with
  | unit => rfl
  | nat => rfl
  | bool => rfl
  | arr τ₁ τ₂ ih₁ ih₂ => simp [shiftCTy, substCTy, unshiftCTy1] at ih₁ ih₂ ⊢; exact ⟨ih₁, ih₂⟩
  | prod τ₁ τ₂ ih₁ ih₂ => simp [shiftCTy, substCTy, unshiftCTy1] at ih₁ ih₂ ⊢; exact ⟨ih₁, ih₂⟩
  | proj p t =>
    simp only [shiftCTy, substCTy, unshiftCTy1, CTy.proj.injEq, and_true]
    exact unshiftPath1_shiftPath1 p

/-- If `PathFreeBelow 1 p`, then `shiftPath 1 (unshiftPath1 p) = p`. -/
theorem shiftPath1_unshiftPath1 {p : ModPath} (hp : PathFreeBelow 1 p) :
    shiftPath 1 (unshiftPath1 p) = p := by
  induction p with
  | var k =>
    simp only [PathFreeBelow, ModPath.root] at hp
    simp only [unshiftPath1, shiftPath, shiftModSubst, substPath, ModPath.var.injEq]
    omega
  | dot p m ih =>
    simp only [unshiftPath1, shiftPath, substPath, ModPath.dot.injEq, and_true]
    exact ih hp

/-- If `CTyFreeBelow 1 τ`, then `shiftCTy 1 (unshiftCTy1 τ) = τ`. -/
theorem shiftCTy1_unshiftCTy1 {τ : CTy} (hτ : CTyFreeBelow 1 τ) :
    shiftCTy 1 (unshiftCTy1 τ) = τ := by
  induction τ with
  | unit => rfl
  | nat => rfl
  | bool => rfl
  | arr τ₁ τ₂ ih₁ ih₂ =>
    simp only [CTyFreeBelow] at hτ
    simp only [unshiftCTy1, shiftCTy, substCTy, CTy.arr.injEq]
    exact ⟨ih₁ hτ.1, ih₂ hτ.2⟩
  | prod τ₁ τ₂ ih₁ ih₂ =>
    simp only [CTyFreeBelow] at hτ
    simp only [unshiftCTy1, shiftCTy, substCTy, CTy.prod.injEq]
    exact ⟨ih₁ hτ.1, ih₂ hτ.2⟩
  | proj p t =>
    simp only [CTyFreeBelow] at hτ
    simp only [unshiftCTy1, shiftCTy, substCTy, CTy.proj.injEq, and_true]
    exact shiftPath1_unshiftPath1 hτ

/-- Shifting a path by `d` raises its root by `d`. -/
@[simp] theorem root_shiftPath (d : Nat) (p : ModPath) : (shiftPath d p).root = p.root + d := by
  induction p with
  | var k => rfl
  | dot p m ih => simpa [shiftPath, substPath, ModPath.root] using ih

/-- `substPath` preserves `PathFreeBelow` when the substitution maps indices `≥ k` to paths with
root `≥ k'`. -/
theorem pathFreeBelow_subst {k k' : Nat} {σ : ModSubst}
    (hσ : ∀ j, k ≤ j → k' ≤ (σ j).root) {p : ModPath} (hp : PathFreeBelow k p) :
    PathFreeBelow k' (substPath σ p) := by
  induction p with
  | var j => exact hσ j hp
  | dot p m ih => exact ih hp

/-- `substCTy` preserves `CTyFreeBelow` under the corresponding root lower bound on `σ`. -/
theorem ctyFreeBelow_subst {k k' : Nat} {σ : ModSubst}
    (hσ : ∀ j, k ≤ j → k' ≤ (σ j).root) {τ : CTy} (hτ : CTyFreeBelow k τ) :
    CTyFreeBelow k' (substCTy σ τ) := by
  induction τ with
  | unit => trivial
  | nat => trivial
  | bool => trivial
  | arr τ₁ τ₂ ih₁ ih₂ => exact ⟨ih₁ hτ.1, ih₂ hτ.2⟩
  | prod τ₁ τ₂ ih₁ ih₂ => exact ⟨ih₁ hτ.1, ih₂ hτ.2⟩
  | proj p t => exact pathFreeBelow_subst hσ hτ

/-- `shiftCTy d` yields `CTyFreeBelow d`. -/
theorem ctyFreeBelow_shift (d : Nat) (τ : CTy) : CTyFreeBelow d (shiftCTy d τ) := by
  have h0 : CTyFreeBelow 0 τ := by
    induction τ with
    | unit => trivial
    | nat => trivial
    | bool => trivial
    | arr _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
    | prod _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
    | proj p _ => exact Nat.zero_le _
  exact ctyFreeBelow_subst (fun j _ => by simp [shiftModSubst, ModPath.root]) h0

/-- Lifting a root-lower-bound hypothesis under one binder increases both thresholds by `1`. -/
theorem liftModSubst_root_bound {k k' : Nat} {σ : ModSubst}
    (hσ : ∀ j, k ≤ j → k' ≤ (σ j).root) :
    ∀ j, k + 1 ≤ j → k' + 1 ≤ (liftModSubst σ j).root := by
  intro j hj
  cases j with
  | zero => omega
  | succ i =>
    simp only [liftModSubst, root_shiftPath]
    have hi := hσ i (by omega)
    omega

mutual
/-- `substSig` preserves `NoSelfManSigBelow` when `σ` maps indices `≥ d` to paths with root `≥ d'`. -/
theorem noSelfManSigBelow_subst :
    ∀ (S : Sig) {d d' : Nat} {σ : ModSubst},
      (∀ j, d ≤ j → d' ≤ (σ j).root) → NoSelfManSigBelow d S → NoSelfManSigBelow d' (substSig σ S)
  | .structSig specs, _, _, _, hσ, h =>
    noSelfManSpecsBelow_subst specs (liftModSubst_root_bound hσ) h
  | .functorSig dom cod, _, _, _, _, ⟨hdom, hcod⟩ =>
    ⟨noSelfManSigBelow_subst dom (fun _ _ => Nat.zero_le _) hdom,
     noSelfManSigBelow_subst cod (fun _ _ => Nat.zero_le _) hcod⟩

/-- Companion lemma for `SpecList`. -/
theorem noSelfManSpecsBelow_subst :
    ∀ (specs : SpecList) {d d' : Nat} {σ : ModSubst},
      (∀ j, d ≤ j → d' ≤ (σ j).root) → NoSelfManSpecsBelow d specs →
        NoSelfManSpecsBelow d' (substSpecList σ specs)
  | .nil, _, _, _, _, _ => trivial
  | .absType _ rest, _, _, _, hσ, h => noSelfManSpecsBelow_subst rest hσ h
  | .manType _ _ rest, _, _, _, hσ, ⟨hτ, hrest⟩ =>
    ⟨ctyFreeBelow_subst hσ hτ, noSelfManSpecsBelow_subst rest hσ hrest⟩
  | .valSpec _ _ rest, _, _, _, hσ, h => noSelfManSpecsBelow_subst rest hσ h
  | .modSpec _ S rest, _, _, _, hσ, ⟨hS, hrest⟩ =>
    ⟨noSelfManSigBelow_subst S hσ hS, noSelfManSpecsBelow_subst rest hσ hrest⟩
end

/-- `shiftSig d` preserves `NoSelfManSig` and raises the threshold by `d`. -/
theorem noSelfManSig_shift (d : Nat) {S : Sig} (hS : NoSelfManSig S) :
    NoSelfManSigBelow d (shiftSig d S) :=
  noSelfManSigBelow_subst S (fun j _ => by simp [shiftModSubst, ModPath.root]) hS

/-- `substSig0 p` preserves `NoSelfManSig`. -/
theorem noSelfManSig_subst0 (p : ModPath) {S : Sig} (hS : NoSelfManSig S) :
    NoSelfManSig (substSig0 p S) :=
  noSelfManSigBelow_subst S (fun _ _ => Nat.zero_le _) hS

/-- Finding a manifest type in `NoSelfManSpecsBelow d specs` yields `CTyFreeBelow d`. -/
theorem findTypeSpec_noSelfMan {d : Nat} :
    ∀ (specs : SpecList), NoSelfManSpecsBelow d specs →
      ∀ {t : TyName} {τ : CTy}, findTypeSpec specs t = some (some τ) → CTyFreeBelow d τ
  | .nil, _, _, _, hf => by simp [findTypeSpec] at hf
  | .absType t' rest, h, t, τ, hf => by
    simp only [findTypeSpec] at hf
    by_cases heq : (t' == t) = true
    · simp [heq] at hf
    · simp [heq] at hf
      exact findTypeSpec_noSelfMan rest h hf
  | .manType t' τ' rest, h, t, τ, hf => by
    simp only [findTypeSpec] at hf
    by_cases heq : (t' == t) = true
    · simp [heq] at hf
      subst hf
      exact h.1
    · simp [heq] at hf
      exact findTypeSpec_noSelfMan rest h.2 hf
  | .valSpec _ _ rest, h, _, _, hf => findTypeSpec_noSelfMan rest h hf
  | .modSpec _ _ rest, h, _, _, hf => findTypeSpec_noSelfMan rest h.2 hf

/-- Finding a submodule in `NoSelfManSpecsBelow d specs` yields `NoSelfManSigBelow d`. -/
theorem findModSpec_noSelfMan {d : Nat} :
    ∀ (specs : SpecList), NoSelfManSpecsBelow d specs →
      ∀ {m : ModName} {S : Sig}, findModSpec specs m = some S → NoSelfManSigBelow d S
  | .nil, _, _, _, hf => by simp [findModSpec] at hf
  | .absType _ rest, h, _, _, hf => findModSpec_noSelfMan rest h hf
  | .manType _ _ rest, h, _, _, hf => findModSpec_noSelfMan rest h.2 hf
  | .valSpec _ _ rest, h, _, _, hf => findModSpec_noSelfMan rest h hf
  | .modSpec m' S' rest, h, m, S, hf => by
    simp only [findModSpec] at hf
    by_cases heq : (m' == m) = true
    · simp [heq] at hf
      subst hf
      exact h.1
    · simp [heq] at hf
      exact findModSpec_noSelfMan rest h.2 hf

/-- Looking up a path rooted at `var 0` in `S :: Γ'` yields a signature satisfying
`NoSelfManSigBelow 1` whenever `NoSelfManSig S`. -/
theorem lookupSig_head_noSelfMan {S : Sig} {Γ' : ModCtx} (hS : NoSelfManSig S)
    {p : ModPath} (hroot : p.root = 0) {Sp : Sig} (hl : lookupSig (S :: Γ') p = some Sp) :
    NoSelfManSigBelow 1 Sp := by
  induction p generalizing Sp with
  | var k =>
    simp only [ModPath.root] at hroot
    subst hroot
    simp only [lookupSig, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hl
    subst hl
    exact noSelfManSig_shift 1 hS
  | dot p' m ih =>
    simp only [lookupSig] at hl
    cases hp' : lookupSig (S :: Γ') p' with
    | none => simp [hp'] at hl
    | some Sq =>
      rw [hp'] at hl
      cases Sq with
      | functorSig _ _ => simp at hl
      | structSig specs =>
        simp only [Option.map_eq_some_iff] at hl
        rcases hl with ⟨Sm, hfind, rfl⟩
        have hSq : NoSelfManSigBelow 1 (.structSig specs) := ih hroot hp'
        have hSm : NoSelfManSigBelow 2 Sm := findModSpec_noSelfMan specs hSq hfind
        exact noSelfManSigBelow_subst Sm (d := 2) (d' := 1) (fun j hj => by
          cases j with
          | zero => omega
          | succ i =>
            simp only [subst0ModSubst, ModPath.root]
            omega) hSm

/-- Looking up a manifest type on a path rooted at `var 0` in `S :: Γ'` produces a type with
no references to `var 0` (`CTyFreeBelow 1 τ`) whenever `NoSelfManSig S`. -/
theorem lookupManifest_head_freeBelow1 {S : Sig} {Γ' : ModCtx} (hS : NoSelfManSig S)
    {p : ModPath} (hroot : p.root = 0) {t : TyName} {τ : CTy}
    (hm : lookupManifest (S :: Γ') p t = some τ) :
    CTyFreeBelow 1 τ := by
  unfold lookupManifest at hm
  cases hp : lookupSig (S :: Γ') p with
  | none => simp [hp] at hm
  | some Sp =>
    rw [hp] at hm
    cases Sp with
    | functorSig _ _ => simp at hm
    | structSig specs =>
      dsimp only at hm
      cases hf : findTypeSpec specs t with
      | none => simp [hf] at hm
      | some o =>
        rw [hf] at hm
        cases o with
        | none => simp at hm
        | some τ₀ =>
          simp only [Option.some.injEq] at hm
          subst hm
          have hSp : NoSelfManSigBelow 1 (.structSig specs) := lookupSig_head_noSelfMan hS hroot hp
          have hτ₀ : CTyFreeBelow 2 τ₀ := findTypeSpec_noSelfMan specs hSp hf
          exact ctyFreeBelow_subst (k := 2) (k' := 1) (fun j hj => by
            cases j with
            | zero => omega
            | succ i =>
              simp only [subst0ModSubst, ModPath.root]
              omega) hτ₀

/-- One layer of recursive manifest-type normalization over `Γ = S :: Γ'`, unfolding paths
rooted at `0` using `lookupManifest Γ` and delegating paths rooted at `k + 1` to `recNorm`. -/
def normCTyStep (Γ : ModCtx) (recNorm : CTy → CTy) : CTy → CTy
  | .unit => .unit
  | .nat => .nat
  | .bool => .bool
  | .arr τ₁ τ₂ => .arr (normCTyStep Γ recNorm τ₁) (normCTyStep Γ recNorm τ₂)
  | .prod τ₁ τ₂ => .prod (normCTyStep Γ recNorm τ₁) (normCTyStep Γ recNorm τ₂)
  | .proj p t =>
    match p.root with
    | 0 =>
      match lookupManifest Γ p t with
      | some τ => shiftCTy 1 (recNorm (unshiftCTy1 τ))
      | none => .proj p t
    | _ + 1 =>
      shiftCTy 1 (recNorm (.proj (unshiftPath1 p) t))

/-- Computable manifest-type normalizer `normCTy Γ τ` defined by structural recursion on `Γ`. -/
def normCTy : ModCtx → CTy → CTy
  | [], τ => τ
  | S :: Γ', τ => normCTyStep (S :: Γ') (normCTy Γ') τ

/-- `normCTy` on a shifted type `shiftCTy 1 τ` in `S :: Γ'` equals `shiftCTy 1 (normCTy Γ' τ)`. -/
theorem normCTy_shiftCTy1 (S : Sig) (Γ' : ModCtx) (τ : CTy) :
    normCTy (S :: Γ') (shiftCTy 1 τ) = shiftCTy 1 (normCTy Γ' τ) := by
  induction τ with
  | unit => cases Γ' <;> rfl
  | nat => cases Γ' <;> rfl
  | bool => cases Γ' <;> rfl
  | arr τ₁ τ₂ ih₁ ih₂ =>
    cases Γ' with
    | nil =>
      simp only [shiftCTy, substCTy, normCTy, normCTyStep] at ih₁ ih₂ ⊢
      exact congr (congrArg CTy.arr ih₁) ih₂
    | cons S' Γ'' =>
      simp only [shiftCTy, substCTy, normCTy, normCTyStep] at ih₁ ih₂ ⊢
      exact congr (congrArg CTy.arr ih₁) ih₂
  | prod τ₁ τ₂ ih₁ ih₂ =>
    cases Γ' with
    | nil =>
      simp only [shiftCTy, substCTy, normCTy, normCTyStep] at ih₁ ih₂ ⊢
      exact congr (congrArg CTy.prod ih₁) ih₂
    | cons S' Γ'' =>
      simp only [shiftCTy, substCTy, normCTy, normCTyStep] at ih₁ ih₂ ⊢
      exact congr (congrArg CTy.prod ih₁) ih₂
  | proj p t =>
    simp only [shiftCTy, substCTy, normCTy, normCTyStep]
    have hroot : (substPath (shiftModSubst 1) p).root = p.root + 1 := root_shiftPath 1 p
    rw [hroot]
    have hun : unshiftPath1 (substPath (shiftModSubst 1) p) = p := unshiftPath1_shiftPath1 p
    rw [hun]

/-- Helper: `lookupManifest (S :: Γ') (shiftPath 1 p) t = (lookupManifest Γ' p t).map (shiftCTy 1)`. -/
theorem lookupManifest_shift1 (S : Sig) (Γ' : ModCtx) (p : ModPath) (t : TyName) :
    lookupManifest (S :: Γ') (shiftPath 1 p) t =
      (lookupManifest Γ' p t).map (shiftCTy 1) := by
  unfold lookupManifest
  rw [lookupSig_shift1 Γ' S p]
  cases lookupSig Γ' p with
  | none => rfl
  | some Sp =>
    cases Sp with
    | functorSig _ _ => rfl
    | structSig specs =>
      simp only [Option.map_some, shiftSig, substSig, findTypeSpec_subst]
      cases findTypeSpec specs t with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some τ₀ =>
          simp only [Option.map_some, Option.some.injEq]
          exact (substCTy_substCTy0 (shiftModSubst 1) p τ₀).symm

/-- **Soundness of Type Normalization:** Under a well-formed acyclic context `WfCtx Γ`, any
equivalent types `TyEquiv Γ τ₁ τ₂` have identical normal forms `normCTy Γ τ₁ = normCTy Γ τ₂`. -/
theorem tyEquiv_normCTy_eq {Γ : ModCtx} (hwf : WfCtx Γ) {τ₁ τ₂ : CTy} (h : TyEquiv Γ τ₁ τ₂) :
    normCTy Γ τ₁ = normCTy Γ τ₂ := by
  induction h with
  | refl τ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | arrCong _ _ ih₁ ih₂ =>
    cases Γ with
    | nil =>
      change CTy.arr _ _ = CTy.arr _ _
      exact congr (congrArg CTy.arr ih₁) ih₂
    | cons S Γ' =>
      change CTy.arr (normCTy (S :: Γ') _) (normCTy (S :: Γ') _) =
        CTy.arr (normCTy (S :: Γ') _) (normCTy (S :: Γ') _)
      exact congr (congrArg CTy.arr ih₁) ih₂
  | prodCong _ _ ih₁ ih₂ =>
    cases Γ with
    | nil =>
      change CTy.prod _ _ = CTy.prod _ _
      exact congr (congrArg CTy.prod ih₁) ih₂
    | cons S Γ' =>
      change CTy.prod (normCTy (S :: Γ') _) (normCTy (S :: Γ') _) =
        CTy.prod (normCTy (S :: Γ') _) (normCTy (S :: Γ') _)
      exact congr (congrArg CTy.prod ih₁) ih₂
  | @manifest p t τ hm =>
    induction Γ generalizing p τ with
    | nil =>
      have hempty : ∀ q : ModPath, lookupSig [] q = none := by
        intro q
        induction q with
        | var k => simp [lookupSig]
        | dot q' m ihq => simp [lookupSig, ihq]
      simp [lookupManifest, hempty] at hm
    | cons S Γ' ihΓ =>
      rcases hwf with ⟨hS, hΓ'⟩
      cases hroot : p.root with
      | zero =>
        have hfree : CTyFreeBelow 1 τ := lookupManifest_head_freeBelow1 hS hroot hm
        have hτeq : shiftCTy 1 (unshiftCTy1 τ) = τ := shiftCTy1_unshiftCTy1 hfree
        change normCTyStep (S :: Γ') (normCTy Γ') (.proj p t) = normCTy (S :: Γ') τ
        simp only [normCTyStep, hroot, hm]
        rw [← hτeq, normCTy_shiftCTy1 S Γ' (unshiftCTy1 τ), unshiftCTy1_shiftCTy1]
      | succ k =>
        have hpfree : PathFreeBelow 1 p := by
          simp only [PathFreeBelow, hroot]
          omega
        have hpeq : shiftPath 1 (unshiftPath1 p) = p := shiftPath1_unshiftPath1 hpfree
        rw [← hpeq] at hm
        rw [lookupManifest_shift1 S Γ' (unshiftPath1 p) t] at hm
        simp only [Option.map_eq_some_iff] at hm
        rcases hm with ⟨τ', hm', rfl⟩
        change normCTyStep (S :: Γ') (normCTy Γ') (.proj p t) =
          normCTy (S :: Γ') (shiftCTy 1 τ')
        simp only [normCTyStep, hroot]
        rw [normCTy_shiftCTy1 S Γ' τ']
        exact congrArg (shiftCTy 1) (ihΓ hΓ' hm')

/-- **Completeness of Type Normalization:** Under `WfCtx Γ`, every type `τ` is equivalent to
its computed normal form `normCTy Γ τ`. -/
theorem tyEquiv_to_normCTy {Γ : ModCtx} (hwf : WfCtx Γ) (τ : CTy) :
    TyEquiv Γ τ (normCTy Γ τ) := by
  induction Γ generalizing τ with
  | nil => exact .refl τ
  | cons S Γ' ihΓ =>
    rcases hwf with ⟨hS, hΓ'⟩
    induction τ with
    | unit => exact .refl .unit
    | nat => exact .refl .nat
    | bool => exact .refl .bool
    | arr τ₁ τ₂ ih₁ ih₂ => exact .arrCong ih₁ ih₂
    | prod τ₁ τ₂ ih₁ ih₂ => exact .prodCong ih₁ ih₂
    | proj p t =>
      simp only [normCTy, normCTyStep]
      cases hroot : p.root with
      | zero =>
        cases hm : lookupManifest (S :: Γ') p t with
        | none => exact .refl (.proj p t)
        | some τ' =>
          have h1 : TyEquiv (S :: Γ') (.proj p t) τ' := .manifest hm
          have hfree : CTyFreeBelow 1 τ' := lookupManifest_head_freeBelow1 hS hroot hm
          have h2 : TyEquiv Γ' (unshiftCTy1 τ') (normCTy Γ' (unshiftCTy1 τ')) :=
            ihΓ hΓ' (unshiftCTy1 τ')
          have h3 : TyEquiv (S :: Γ') (shiftCTy 1 (unshiftCTy1 τ'))
              (shiftCTy 1 (normCTy Γ' (unshiftCTy1 τ'))) :=
            tyEquiv_shift1 S h2
          rw [shiftCTy1_unshiftCTy1 hfree] at h3
          exact .trans h1 h3
      | succ k =>
        have hpfree : PathFreeBelow 1 p := by
          simp only [PathFreeBelow, hroot]
          omega
        have hpeq : shiftPath 1 (unshiftPath1 p) = p := shiftPath1_unshiftPath1 hpfree
        have h2 : TyEquiv Γ' (.proj (unshiftPath1 p) t)
            (normCTy Γ' (.proj (unshiftPath1 p) t)) :=
          ihΓ hΓ' (.proj (unshiftPath1 p) t)
        have h3 : TyEquiv (S :: Γ') (shiftCTy 1 (.proj (unshiftPath1 p) t))
            (shiftCTy 1 (normCTy Γ' (.proj (unshiftPath1 p) t))) :=
          tyEquiv_shift1 S h2
        have h4 : shiftCTy 1 (.proj (unshiftPath1 p) t) = .proj p t := by
          change CTy.proj (shiftPath 1 (unshiftPath1 p)) t = CTy.proj p t
          rw [hpeq]
        rw [h4] at h3
        exact h3

/-- **Decidability of Manifest Type Equivalence (Leroy 1994, Sec. 2.4):**
Under any well-formed acyclic context `WfCtx Γ`, `TyEquiv Γ τ₁ τ₂` holds if and only if the
computable normal forms `normCTy Γ τ₁` and `normCTy Γ τ₂` are syntactically identical. -/
theorem tyEquiv_iff_normCTy_eq {Γ : ModCtx} (hwf : WfCtx Γ) (τ₁ τ₂ : CTy) :
    TyEquiv Γ τ₁ τ₂ ↔ normCTy Γ τ₁ = normCTy Γ τ₂ := by
  constructor
  · exact tyEquiv_normCTy_eq hwf
  · intro heq
    have h₁ := tyEquiv_to_normCTy hwf τ₁
    have h₂ := tyEquiv_to_normCTy hwf τ₂
    rw [heq] at h₁
    exact .trans h₁ (.symm h₂)

/-- `normCTy` preserves `.unit`. -/
@[simp] theorem normCTy_unit (Γ : ModCtx) : normCTy Γ .unit = .unit := by
  cases Γ <;> rfl

/-- `normCTy` preserves `.nat`. -/
@[simp] theorem normCTy_nat (Γ : ModCtx) : normCTy Γ .nat = .nat := by
  cases Γ <;> rfl

/-- `normCTy` preserves `.bool`. -/
@[simp] theorem normCTy_bool (Γ : ModCtx) : normCTy Γ .bool = .bool := by
  cases Γ <;> rfl

/-- `normCTy` distributes over `.arr`. -/
@[simp] theorem normCTy_arr (Γ : ModCtx) (A B : CTy) :
    normCTy Γ (.arr A B) = .arr (normCTy Γ A) (normCTy Γ B) := by
  cases Γ <;> rfl

/-- `normCTy` distributes over `.prod`. -/
@[simp] theorem normCTy_prod (Γ : ModCtx) (A B : CTy) :
    normCTy Γ (.prod A B) = .prod (normCTy Γ A) (normCTy Γ B) := by
  cases Γ <;> rfl

/-- Injectivity of function arrows `arr` under manifest type equivalence in a well-formed context. -/
theorem tyEquiv_arr_inj {Γ : ModCtx} (hwf : WfCtx Γ) {A₁ A₂ B₁ B₂ : CTy}
    (h : TyEquiv Γ (.arr A₁ B₁) (.arr A₂ B₂)) :
    TyEquiv Γ A₁ A₂ ∧ TyEquiv Γ B₁ B₂ := by
  have heq := tyEquiv_normCTy_eq hwf h
  simp only [normCTy_arr, CTy.arr.injEq] at heq
  exact ⟨(tyEquiv_iff_normCTy_eq hwf A₁ A₂).mpr heq.1,
         (tyEquiv_iff_normCTy_eq hwf B₁ B₂).mpr heq.2⟩

/-- Injectivity of product types `prod` under manifest type equivalence in a well-formed context. -/
theorem tyEquiv_prod_inj {Γ : ModCtx} (hwf : WfCtx Γ) {A₁ A₂ B₁ B₂ : CTy}
    (h : TyEquiv Γ (.prod A₁ B₁) (.prod A₂ B₂)) :
    TyEquiv Γ A₁ A₂ ∧ TyEquiv Γ B₁ B₂ := by
  have heq := tyEquiv_normCTy_eq hwf h
  simp only [normCTy_prod, CTy.prod.injEq] at heq
  exact ⟨(tyEquiv_iff_normCTy_eq hwf A₁ A₂).mpr heq.1,
         (tyEquiv_iff_normCTy_eq hwf B₁ B₂).mpr heq.2⟩

/-- Consistency: `nat` and `bool` are never equivalent in any well-formed context. -/
theorem tyEquiv_nat_ne_bool {Γ : ModCtx} (hwf : WfCtx Γ) : ¬ TyEquiv Γ .nat .bool := by
  intro h
  have heq := tyEquiv_normCTy_eq hwf h
  simp at heq

/-- Consistency: a function arrow is never equivalent to `nat` in any well-formed context. -/
theorem tyEquiv_arr_ne_nat {Γ : ModCtx} (hwf : WfCtx Γ) (A B : CTy) :
    ¬ TyEquiv Γ (.arr A B) .nat := by
  intro h
  have heq := tyEquiv_normCTy_eq hwf h
  simp at heq

/-- Consistency: a product type is never equivalent to `nat` in any well-formed context. -/
theorem tyEquiv_prod_ne_nat {Γ : ModCtx} (hwf : WfCtx Γ) (A B : CTy) :
    ¬ TyEquiv Γ (.prod A B) .nat := by
  intro h
  have heq := tyEquiv_normCTy_eq hwf h
  simp at heq

end PNP.Leroy94ModuleSignatureCore
