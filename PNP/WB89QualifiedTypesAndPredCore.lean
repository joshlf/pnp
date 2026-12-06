/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Qualified Types, Class Constraints, & Declarative Typing (Wadler & Blott 1989 Core)

This module formalizes the static semantics of **Type Classes** and **Qualified Types**
introduced by Philip Wadler and Stephen Blott (*How to make ad-hoc polymorphism less ad hoc*,
POPL '89, pp. 60–76, `doi:10.1145/75277.75283`), incorporating the structured constraint
entailment framework of Mark P. Jones (*Qualified Types: Theory and Practice*, 1994) and
Hall–Hammond–Peyton Jones–Wadler (*Type classes in Haskell*, 1996).

## Main Contents

1. **Types & Dual-Variable Substitution Algebra (`Ty`, `renBVar`, `substBVar`, `applyTySubst`):**
   - Monomorphic and polymorphic ML types with bound scheme/instance variables (`bvar`), free
     type variables (`tvar`), base types (`Int`, `Bool`, `Unit`), functions (`tArr`), pairs
     (`tPair`), and lists (`tList`).
   - Capture-avoiding de Bruijn substitution algebra for scheme/instance instantiation (`instTy`,
     `liftTy`) together with free type-variable substitutions (`TySubst`, `applyTySubst`),
     commutativity laws, and scoping invariants (`TyBVarScoped`).
2. **Predicates, Qualified Types, Schemes, & Class Environments (`Pred`, `QualTy`, `Scheme`,
   `ClassEnv`):**
   - Type-class declarations (`ClassDecl`) carrying superclasses and overloaded method
     signatures, instance declarations (`InstDecl`) carrying head patterns and context
     constraints, and well-formedness / acyclicity / non-overlapping / head-coverage predicates
     (`HasSuperRank`, `WellFormedClassEnv`, `NonOverlapping`, `HeadCoversVars`).
3. **Proof-Relevant Constraint Entailment (`EntailsDeriv`, `EntailsListDeriv`, `Entails`):**
   - Inductive constraint entailment `P ⊢_E π` by assumption (`byAssump`), superclass projection
     (`bySuper`), and instance instantiation (`byInst`), with constructive metatheory:
     free-variable substitution stability, bound-variable lifting/instantiation stability,
     predicate-context weakening, and entailment cut (transitivity).
4. **Decidable Non-Overlapping Instance Resolution (`matchHeadTy`, `resolvePred`):**
   - Computable head-pattern matcher (`matchHeadTy`) with soundness (`matchHeadTy_sound`) and
     completeness (`matchHeadTy_complete`) under head-variable coverage.
   - Computable proof-producing constraint solver (`resolvePred`) returning kernel-checked
     `EntailsDeriv` witnesses, together with completeness (`resolvePred_complete`) under
     acyclic, Paterson size-decreasing, non-overlapping instance environments.
5. **Core ML + Type-Class Source Language & Declarative Typing (`SrcExpr`, `SrcHasType`):**
   - Expressions covering literals, polymorphic variable instantiation, overloaded class method
     references, lambdas, applications, qualified polymorphic `let`, conditionals, pairs,
     lists with structural list recursion (`listRec`), and primitive operations.
   - Declarative typing judgment `SrcHasType E P Γ k e τ` with predicate weakening,
     term-context weakening, free type-variable substitution, and entailment cut.

## Prior Art Credit

Type classes were introduced by Wadler and Blott (1989) and generalized to qualified types by
Jones (1994) and to Haskell's full type-class system by Hall, Hammond, Peyton Jones, and Wadler
(1996). Prior formalizations of type-class elaboration and coherence include Bottu et al.
(2017/2019) and community Coq/Rocq, Agda, and Lean typeclass metatheory developments.
-/

namespace PNP.WB89QualifiedTypesAndPredCore

/-- Identifier for a type class (e.g., `Eq`, `Ord`, `Show`). -/
abbrev ClassId : Type := Nat

/-- Identifier for an overloaded class method (e.g., `eq`, `lt`, `show`). -/
abbrev MethodId : Type := Nat

/-- Identifier for a source-level term variable. -/
abbrev VarId : Type := Nat

/-- Canonical class identifier for `Eq`. -/
abbrev eqClass : ClassId := 0

/-- Canonical class identifier for `Ord` (with superclass `Eq`). -/
abbrev ordClass : ClassId := 1

/-- Canonical class identifier for `Show`. -/
abbrev showClass : ClassId := 2

/-- Canonical method identifier for equality `eq : a → a → Bool`. -/
abbrev eqMethod : MethodId := 0

/-- Canonical method identifier for strict order `lt : a → a → Bool`. -/
abbrev ltMethod : MethodId := 0

/-- Canonical method identifier for integer display `show : a → Int`. -/
abbrev showMethod : MethodId := 0

/-! ### Section 1: Types and Substitution Algebra -/

/-- Core ML types with bound scheme/instance variables (`bvar`), free type variables (`tvar`),
primitive types, arrows, products, and lists. -/
inductive Ty : Type where
  | bvar (idx : Nat) : Ty
  | tvar (id : Nat) : Ty
  | tInt : Ty
  | tBool : Ty
  | tUnit : Ty
  | tArr (dom cod : Ty) : Ty
  | tPair (fst snd : Ty) : Ty
  | tList (elem : Ty) : Ty
  deriving DecidableEq, Repr

/-- Structural size of a type (strictly positive on every constructor). -/
def tySize : Ty → Nat
  | .bvar _ => 1
  | .tvar _ => 1
  | .tInt => 1
  | .tBool => 1
  | .tUnit => 1
  | .tArr a b => 1 + tySize a + tySize b
  | .tPair a b => 1 + tySize a + tySize b
  | .tList a => 1 + tySize a

/-- Every type has strictly positive structural size. -/
theorem tySize_pos (τ : Ty) : 0 < tySize τ := by
  cases τ <;> simp [tySize] <;> omega

/-- Predicate asserting that every bound type variable `bvar i` in `τ` satisfies `i < k`. -/
def TyBVarScoped (k : Nat) : Ty → Prop
  | .bvar i => i < k
  | .tvar _ => True
  | .tInt => True
  | .tBool => True
  | .tUnit => True
  | .tArr a b => TyBVarScoped k a ∧ TyBVarScoped k b
  | .tPair a b => TyBVarScoped k a ∧ TyBVarScoped k b
  | .tList a => TyBVarScoped k a

/-- Decidable boolean check corresponding to `TyBVarScoped`. -/
def tyBVarScopedB (k : Nat) : Ty → Bool
  | .bvar i => decide (i < k)
  | .tvar _ => true
  | .tInt => true
  | .tBool => true
  | .tUnit => true
  | .tArr a b => tyBVarScopedB k a && tyBVarScopedB k b
  | .tPair a b => tyBVarScopedB k a && tyBVarScopedB k b
  | .tList a => tyBVarScopedB k a

/-- `tyBVarScopedB` reflects `TyBVarScoped`. -/
theorem tyBVarScopedB_iff (k : Nat) (τ : Ty) :
    tyBVarScopedB k τ = true ↔ TyBVarScoped k τ := by
  induction τ with
  | bvar i => simp [tyBVarScopedB, TyBVarScoped]
  | tvar _ | tInt | tBool | tUnit => simp [tyBVarScopedB, TyBVarScoped]
  | tArr a b iha ihb => simp [tyBVarScopedB, TyBVarScoped, iha, ihb]
  | tPair a b iha ihb => simp [tyBVarScopedB, TyBVarScoped, iha, ihb]
  | tList a iha => simp [tyBVarScopedB, TyBVarScoped, iha]

/-- Monotonicity of `TyBVarScoped` under scope weakening. -/
theorem tyBVarScoped_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) {τ : Ty} (hs : TyBVarScoped k₁ τ) :
    TyBVarScoped k₂ τ := by
  induction τ with
  | bvar i => exact Nat.lt_of_lt_of_le hs h
  | tvar _ | tInt | tBool | tUnit => trivial
  | tArr a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tPair a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tList a iha => exact iha hs

/-- A monotype contains no bound scheme variables (`TyBVarScoped 0`). -/
abbrev IsMonoTy (τ : Ty) : Prop := TyBVarScoped 0 τ

/-- Simultaneous renaming of bound type variables (`bvar`). -/
def renBVar (r : Nat → Nat) : Ty → Ty
  | .bvar i => .bvar (r i)
  | .tvar n => .tvar n
  | .tInt => .tInt
  | .tBool => .tBool
  | .tUnit => .tUnit
  | .tArr a b => .tArr (renBVar r a) (renBVar r b)
  | .tPair a b => .tPair (renBVar r a) (renBVar r b)
  | .tList a => .tList (renBVar r a)

/-- Simultaneous substitution of bound type variables (`bvar`). -/
def substBVar (σ : Nat → Ty) : Ty → Ty
  | .bvar i => σ i
  | .tvar n => .tvar n
  | .tInt => .tInt
  | .tBool => .tBool
  | .tUnit => .tUnit
  | .tArr a b => .tArr (substBVar σ a) (substBVar σ b)
  | .tPair a b => .tPair (substBVar σ a) (substBVar σ b)
  | .tList a => .tList (substBVar σ a)

/-- Shifting renaming by `d` above cutoff `c`. -/
def shiftRen (c d : Nat) (i : Nat) : Nat :=
  if i < c then i else i + d

/-- Lift bound variables at or above `c` by `d`. -/
def liftTyAt (c d : Nat) (τ : Ty) : Ty :=
  renBVar (shiftRen c d) τ

/-- Lift all bound variables in `τ` by `d`. -/
abbrev liftTy (d : Nat) (τ : Ty) : Ty :=
  renBVar (· + d) τ

/-- Instantiation substitution mapping `bvar 0 .. bvar (args.length - 1)` to `args` and shifting
remaining outer bound variables down by `args.length`. -/
def instSubst (args : List Ty) (i : Nat) : Ty :=
  if h : i < args.length then args[i] else .bvar (i - args.length)

/-- Instantiate the leading bound variables of `τ` with `args`. -/
def instTy (args : List Ty) (τ : Ty) : Ty :=
  substBVar (instSubst args) τ

/-- Lift a bound-variable substitution under `k` additional binders. -/
def liftBSubst (k : Nat) (σ : Nat → Ty) (i : Nat) : Ty :=
  if i < k then .bvar i else liftTy k (σ (i - k))

/-- Identity bound-variable renaming leaves every type unchanged. -/
theorem renBVar_id (τ : Ty) : renBVar id τ = τ := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [renBVar, iha, ihb]
  | tPair a b iha ihb => simp [renBVar, iha, ihb]
  | tList a iha => simp [renBVar, iha]

/-- Composition of bound-variable renamings. -/
theorem renBVar_comp (r₁ r₂ : Nat → Nat) (τ : Ty) :
    renBVar r₁ (renBVar r₂ τ) = renBVar (fun i => r₁ (r₂ i)) τ := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [renBVar, iha, ihb]
  | tPair a b iha ihb => simp [renBVar, iha, ihb]
  | tList a iha => simp [renBVar, iha]

/-- Extensionality for `renBVar` on scoped types. -/
theorem renBVar_congr_scoped {k : Nat} {r₁ r₂ : Nat → Nat} {τ : Ty}
    (hs : TyBVarScoped k τ) (heq : ∀ i, i < k → r₁ i = r₂ i) :
    renBVar r₁ τ = renBVar r₂ τ := by
  induction τ with
  | bvar i => simp [renBVar, heq i hs]
  | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [renBVar, iha hs.1, ihb hs.2]
  | tPair a b iha ihb => simp [renBVar, iha hs.1, ihb hs.2]
  | tList a iha => simp [renBVar, iha hs]

/-- Identity bound-variable substitution leaves every type unchanged. -/
theorem substBVar_id (τ : Ty) : substBVar Ty.bvar τ = τ := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [substBVar, iha, ihb]
  | tPair a b iha ihb => simp [substBVar, iha, ihb]
  | tList a iha => simp [substBVar, iha]

/-- Extensionality for `substBVar`. -/
theorem substBVar_congr {σ₁ σ₂ : Nat → Ty} (heq : ∀ i, σ₁ i = σ₂ i) (τ : Ty) :
    substBVar σ₁ τ = substBVar σ₂ τ := by
  induction τ with
  | bvar i => exact heq i
  | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [substBVar, iha, ihb]
  | tPair a b iha ihb => simp [substBVar, iha, ihb]
  | tList a iha => simp [substBVar, iha]

/-- Extensionality for `substBVar` on scoped types. -/
theorem substBVar_congr_scoped {k : Nat} {σ₁ σ₂ : Nat → Ty} {τ : Ty}
    (hs : TyBVarScoped k τ) (heq : ∀ i, i < k → σ₁ i = σ₂ i) :
    substBVar σ₁ τ = substBVar σ₂ τ := by
  induction τ with
  | bvar i => exact heq i hs
  | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [substBVar, iha hs.1, ihb hs.2]
  | tPair a b iha ihb => simp [substBVar, iha hs.1, ihb hs.2]
  | tList a iha => simp [substBVar, iha hs]

/-- Fusion of renaming after substitution on bound type variables. -/
theorem renBVar_substBVar (r : Nat → Nat) (σ : Nat → Ty) (τ : Ty) :
    renBVar r (substBVar σ τ) = substBVar (fun i => renBVar r (σ i)) τ := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [renBVar, substBVar, iha, ihb]
  | tPair a b iha ihb => simp [renBVar, substBVar, iha, ihb]
  | tList a iha => simp [renBVar, substBVar, iha]

/-- Fusion of substitution after renaming on bound type variables. -/
theorem substBVar_renBVar (σ : Nat → Ty) (r : Nat → Nat) (τ : Ty) :
    substBVar σ (renBVar r τ) = substBVar (fun i => σ (r i)) τ := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [renBVar, substBVar, iha, ihb]
  | tPair a b iha ihb => simp [renBVar, substBVar, iha, ihb]
  | tList a iha => simp [renBVar, substBVar, iha]

/-- Composition of bound-variable substitutions. -/
theorem substBVar_comp (σ₁ σ₂ : Nat → Ty) (τ : Ty) :
    substBVar σ₁ (substBVar σ₂ τ) = substBVar (fun i => substBVar σ₁ (σ₂ i)) τ := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [substBVar, iha, ihb]
  | tPair a b iha ihb => simp [substBVar, iha, ihb]
  | tList a iha => simp [substBVar, iha]

/-- Instantiating with an empty list of type arguments is the identity. -/
theorem instTy_nil (τ : Ty) : instTy [] τ = τ := by
  unfold instTy
  have h : instSubst [] = Ty.bvar := by
    funext i
    simp [instSubst]
  rw [h, substBVar_id]

/-- Instantiating after lifting by `args.length` recovers the original type. -/
theorem instTy_liftTy (args : List Ty) (τ : Ty) :
    instTy args (liftTy args.length τ) = τ := by
  unfold instTy liftTy
  rw [substBVar_renBVar]
  have h : (fun i => instSubst args (i + args.length)) = Ty.bvar := by
    funext i
    unfold instSubst
    split
    · omega
    · simp
  rw [h, substBVar_id]

/-- Scoping preservation under `renBVar`. -/
theorem tyBVarScoped_renBVar {k₁ k₂ : Nat} {r : Nat → Nat} {τ : Ty}
    (hr : ∀ i, i < k₁ → r i < k₂) (hs : TyBVarScoped k₁ τ) :
    TyBVarScoped k₂ (renBVar r τ) := by
  induction τ with
  | bvar i => exact hr i hs
  | tvar _ | tInt | tBool | tUnit => trivial
  | tArr a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tPair a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tList a iha => exact iha hs

/-- Scoping preservation under `substBVar`. -/
theorem tyBVarScoped_substBVar {k₁ k₂ : Nat} {σ : Nat → Ty} {τ : Ty}
    (hσ : ∀ i, i < k₁ → TyBVarScoped k₂ (σ i)) (hs : TyBVarScoped k₁ τ) :
    TyBVarScoped k₂ (substBVar σ τ) := by
  induction τ with
  | bvar i => exact hσ i hs
  | tvar _ | tInt | tBool | tUnit => trivial
  | tArr a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tPair a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tList a iha => exact iha hs

/-- Scoping preservation under `instTy`. -/
theorem tyBVarScoped_instTy {k : Nat} {args : List Ty} {τ : Ty}
    (hargs : ∀ t, t ∈ args → TyBVarScoped k t)
    (hs : TyBVarScoped (args.length + k) τ) :
    TyBVarScoped k (instTy args τ) := by
  apply tyBVarScoped_substBVar _ hs
  intro i hi
  unfold instSubst
  split
  · rename_i hlt
    exact hargs args[i] (List.getElem_mem hlt)
  · rename_i hge
    simp [TyBVarScoped]
    omega

/-- Scoping preservation under `liftTy`. -/
theorem tyBVarScoped_liftTy {k d : Nat} {τ : Ty} (hs : TyBVarScoped k τ) :
    TyBVarScoped (d + k) (liftTy d τ) := by
  apply tyBVarScoped_renBVar _ hs
  intro i hi
  omega

/-- Single-variable method-signature substitution commutes with arbitrary `substBVar`. -/
theorem substBVar_instTy_single {σ : Nat → Ty} {τ mty : Ty}
    (hm : TyBVarScoped 1 mty) :
    substBVar σ (instTy [τ] mty) = instTy [substBVar σ τ] mty := by
  unfold instTy
  rw [substBVar_comp]
  apply substBVar_congr_scoped hm
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp [instSubst]

/-- `instTy args (instTy [τ] mty) = instTy [instTy args τ] mty` when `mty` only mentions
`bvar 0`. -/
theorem instTy_instTy_single {args : List Ty} {τ mty : Ty} (hm : TyBVarScoped 1 mty) :
    instTy args (instTy [τ] mty) = instTy [instTy args τ] mty :=
  substBVar_instTy_single hm

/-- Lifting `instTy [τ] mty` commutes with `instTy [liftTy d τ] mty` for `TyBVarScoped 1 mty`. -/
theorem liftTy_instTy_single {d : Nat} {τ mty : Ty} (hm : TyBVarScoped 1 mty) :
    liftTy d (instTy [τ] mty) = instTy [liftTy d τ] mty := by
  unfold instTy liftTy
  rw [renBVar_substBVar]
  apply substBVar_congr_scoped hm
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp [instSubst]

/-- Free type-variable substitution mapping `tvar n` to a type. -/
abbrev TySubst : Type := Nat → Ty

/-- Identity free type-variable substitution. -/
def idTySubst : TySubst := Ty.tvar

/-- Apply a free type-variable substitution `θ` to `τ` (leaving `bvar`s untouched). -/
def applyTySubst (θ : TySubst) : Ty → Ty
  | .bvar i => .bvar i
  | .tvar n => θ n
  | .tInt => .tInt
  | .tBool => .tBool
  | .tUnit => .tUnit
  | .tArr a b => .tArr (applyTySubst θ a) (applyTySubst θ b)
  | .tPair a b => .tPair (applyTySubst θ a) (applyTySubst θ b)
  | .tList a => .tList (applyTySubst θ a)

/-- Composition of free type-variable substitutions. -/
def compTySubst (θ₁ θ₂ : TySubst) : TySubst :=
  fun n => applyTySubst θ₁ (θ₂ n)

/-- Single free type-variable substitution `n ↦ σ`. -/
def singleTySubst (n : Nat) (σ : Ty) : TySubst :=
  fun m => if m == n then σ else .tvar m

/-- Identity free type-variable substitution leaves every type unchanged. -/
theorem applyTySubst_id (τ : Ty) : applyTySubst idTySubst τ = τ := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [applyTySubst, iha, ihb]
  | tPair a b iha ihb => simp [applyTySubst, iha, ihb]
  | tList a iha => simp [applyTySubst, iha]

/-- Composition law for `applyTySubst`. -/
theorem applyTySubst_comp (θ₁ θ₂ : TySubst) (τ : Ty) :
    applyTySubst θ₁ (applyTySubst θ₂ τ) = applyTySubst (compTySubst θ₁ θ₂) τ := by
  induction τ with
  | bvar _ | tvar _ | tInt | tBool | tUnit => rfl
  | tArr a b iha ihb => simp [applyTySubst, iha, ihb]
  | tPair a b iha ihb => simp [applyTySubst, iha, ihb]
  | tList a iha => simp [applyTySubst, iha]

/-- A free type-variable substitution whose range contains no `bvar`s (`IsMonoTy`) commutes with
every bound-variable renaming `renBVar`. -/
theorem applyTySubst_renBVar {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n))
    (r : Nat → Nat) (τ : Ty) :
    applyTySubst θ (renBVar r τ) = renBVar r (applyTySubst θ τ) := by
  induction τ with
  | bvar _ | tInt | tBool | tUnit => rfl
  | tvar n =>
    simp only [renBVar, applyTySubst]
    have hm : TyBVarScoped 0 (θ n) := hθ n
    have hfix : renBVar r (θ n) = renBVar id (θ n) :=
      renBVar_congr_scoped hm (fun _ hi => absurd hi (Nat.not_lt_zero _))
    rw [hfix, renBVar_id]
  | tArr a b iha ihb => simp [renBVar, applyTySubst, iha, ihb]
  | tPair a b iha ihb => simp [renBVar, applyTySubst, iha, ihb]
  | tList a iha => simp [renBVar, applyTySubst, iha]

/-- A monotype-valued free type-variable substitution commutes with `substBVar`. -/
theorem applyTySubst_substBVar {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n))
    (σ : Nat → Ty) (τ : Ty) :
    applyTySubst θ (substBVar σ τ) =
      substBVar (fun i => applyTySubst θ (σ i)) (applyTySubst θ τ) := by
  induction τ with
  | bvar _ | tInt | tBool | tUnit => rfl
  | tvar n =>
    simp only [substBVar, applyTySubst]
    have hm : TyBVarScoped 0 (θ n) := hθ n
    have hfix : substBVar (fun i => applyTySubst θ (σ i)) (θ n) = substBVar Ty.bvar (θ n) :=
      substBVar_congr_scoped hm (fun _ hi => absurd hi (Nat.not_lt_zero _))
    rw [hfix, substBVar_id]
  | tArr a b iha ihb => simp [substBVar, applyTySubst, iha, ihb]
  | tPair a b iha ihb => simp [substBVar, applyTySubst, iha, ihb]
  | tList a iha => simp [substBVar, applyTySubst, iha]

/-- A monotype-valued free type-variable substitution commutes unconditionally with `instTy`. -/
theorem applyTySubst_instTy {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n))
    (args : List Ty) (τ : Ty) :
    applyTySubst θ (instTy args τ) =
      instTy (args.map (applyTySubst θ)) (applyTySubst θ τ) := by
  unfold instTy
  rw [applyTySubst_substBVar hθ]
  apply substBVar_congr
  intro i
  unfold instSubst
  by_cases h : i < args.length
  · simp [h]
  · simp [h, applyTySubst]

/-- Monotype-valued `applyTySubst` preserves `TyBVarScoped k`. -/
theorem tyBVarScoped_applyTySubst {k : Nat} {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n))
    {τ : Ty} (hs : TyBVarScoped k τ) :
    TyBVarScoped k (applyTySubst θ τ) := by
  induction τ with
  | bvar i => exact hs
  | tvar n => exact tyBVarScoped_mono (Nat.zero_le k) (hθ n)
  | tInt | tBool | tUnit => trivial
  | tArr a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tPair a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | tList a iha => exact iha hs

/-- Monotype-valued `applyTySubst` leaves types without `tvar`s (such as method signatures)
unchanged. -/
def HasNoTVar : Ty → Prop
  | .bvar _ => True
  | .tvar _ => False
  | .tInt => True
  | .tBool => True
  | .tUnit => True
  | .tArr a b => HasNoTVar a ∧ HasNoTVar b
  | .tPair a b => HasNoTVar a ∧ HasNoTVar b
  | .tList a => HasNoTVar a

/-- Any type with `HasNoTVar` is invariant under `applyTySubst`. -/
theorem applyTySubst_of_hasNoTVar {τ : Ty} (h : HasNoTVar τ) (θ : TySubst) :
    applyTySubst θ τ = τ := by
  induction τ with
  | bvar _ | tInt | tBool | tUnit => rfl
  | tvar _ => exact False.elim h
  | tArr a b iha ihb => simp [applyTySubst, iha h.1, ihb h.2]
  | tPair a b iha ihb => simp [applyTySubst, iha h.1, ihb h.2]
  | tList a iha => simp [applyTySubst, iha h]

/-! ### Section 2: Predicates, Qualified Types, Schemes, & Class Environments -/

/-- A type-class constraint predicate `C τ`. -/
structure Pred where
  -- Type class identifier `C`.
  cls : ClassId
  -- Argument type `τ`.
  ty : Ty
  deriving DecidableEq, Repr

/-- Apply a bound-variable renaming to a predicate. -/
def renPred (r : Nat → Nat) (p : Pred) : Pred :=
  ⟨p.cls, renBVar r p.ty⟩

/-- Lift all bound variables in a predicate by `d`. -/
abbrev liftPred (d : Nat) (p : Pred) : Pred :=
  ⟨p.cls, liftTy d p.ty⟩

/-- Apply a bound-variable substitution to a predicate. -/
def substPred (σ : Nat → Ty) (p : Pred) : Pred :=
  ⟨p.cls, substBVar σ p.ty⟩

/-- Instantiate leading bound variables in a predicate with `args`. -/
def instPred (args : List Ty) (p : Pred) : Pred :=
  ⟨p.cls, instTy args p.ty⟩

/-- Apply a free type-variable substitution to a predicate. -/
def applyPredSubst (θ : TySubst) (p : Pred) : Pred :=
  ⟨p.cls, applyTySubst θ p.ty⟩

/-- Scoping of a predicate in bound-variable depth `k`. -/
def PredScoped (k : Nat) (p : Pred) : Prop :=
  TyBVarScoped k p.ty

/-- Free-variable predicate substitution commutes with `instPred`. -/
theorem applyPredSubst_instPred {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n))
    (args : List Ty) (p : Pred) :
    applyPredSubst θ (instPred args p) =
      instPred (args.map (applyTySubst θ)) (applyPredSubst θ p) := by
  cases p
  simp [applyPredSubst, instPred, applyTySubst_instTy hθ]

/-- A qualified type `P ⇒ τ` pairing a list of class constraints with an underlying type. -/
structure QualTy where
  -- Required type-class constraints `P`.
  preds : List Pred
  -- Underlying monotype `τ`.
  ty : Ty
  deriving DecidableEq, Repr

/-- A polymorphic qualified type scheme `∀ α₀ ... α_{arity-1}. P ⇒ τ`. -/
structure Scheme where
  -- Number of universally quantified type variables (`bvar 0 .. bvar (arity - 1)`).
  arity : Nat
  -- Qualified body `P ⇒ τ`.
  qual : QualTy
  deriving DecidableEq, Repr

/-- Lift a monotype `τ` into an unconstrained, zero-arity type scheme. -/
def monoScheme (τ : Ty) : Scheme :=
  ⟨0, ⟨[], τ⟩⟩

/-- Scoping of a qualified type at depth `k`. -/
def QualTyScoped (k : Nat) (q : QualTy) : Prop :=
  (∀ p, p ∈ q.preds → PredScoped k p) ∧ TyBVarScoped k q.ty

/-- Scoping of a type scheme at outer bound-variable depth `k`. -/
def SchemeScoped (k : Nat) (σ : Scheme) : Prop :=
  QualTyScoped (σ.arity + k) σ.qual

/-- Lift a scheme across `d` outer type binders without modifying its own quantified variables. -/
def liftScheme (d : Nat) (σ : Scheme) : Scheme :=
  ⟨σ.arity,
    ⟨σ.qual.preds.map (renPred (shiftRen σ.arity d)),
     liftTyAt σ.arity d σ.qual.ty⟩⟩

/-- Apply a free type-variable substitution to a scheme. -/
def applySchemeSubst (θ : TySubst) (σ : Scheme) : Scheme :=
  ⟨σ.arity,
    ⟨σ.qual.preds.map (applyPredSubst θ),
     applyTySubst θ σ.qual.ty⟩⟩

/-- `liftScheme d` preserves scheme scoping, raising outer depth from `k` to `d + k`. -/
theorem schemeScoped_liftScheme {k d : Nat} {σ : Scheme} (hs : SchemeScoped k σ) :
    SchemeScoped (d + k) (liftScheme d σ) := by
  simp only [SchemeScoped, QualTyScoped, liftScheme] at hs ⊢
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    apply tyBVarScoped_renBVar _ (hs.1 p₀ hp₀)
    intro i hi
    unfold shiftRen
    split <;> omega
  · apply tyBVarScoped_renBVar _ hs.2
    intro i hi
    unfold shiftRen
    split <;> omega

/-- `applySchemeSubst` preserves `SchemeScoped k` for monotype-valued substitutions. -/
theorem schemeScoped_applySchemeSubst {k : Nat} {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n))
    {σ : Scheme} (hs : SchemeScoped k σ) :
    SchemeScoped k (applySchemeSubst θ σ) := by
  refine ⟨?_, tyBVarScoped_applyTySubst hθ hs.2⟩
  intro p hp
  rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
  exact tyBVarScoped_applyTySubst hθ (hs.1 p₀ hp₀)

/-- Type-class declaration specifying class ID, direct superclasses, and overloaded method
signatures (each method signature is parameterized by `bvar 0` for the class type parameter). -/
structure ClassDecl where
  -- Unique class identifier.
  cls : ClassId
  -- Ordered list of direct superclasses.
  superclasses : List ClassId
  -- Ordered list of overloaded `(methodId, signature)` pairs parameterized by `bvar 0`.
  methods : List (MethodId × Ty)
  deriving DecidableEq, Repr

/-- Type-class instance declaration `∀ bvar 0..arity-1. context ⇒ cls headTy`. -/
structure InstDecl where
  -- Unique instance identifier (used to distinguish overlapping instances explicitly).
  instId : Nat
  -- Class implemented by this instance.
  cls : ClassId
  -- Number of pattern type variables (`bvar 0 .. bvar (arity - 1)`).
  arity : Nat
  -- Head type pattern `headTy` (e.g., `tInt`, `tList (bvar 0)`, or `bvar 0`).
  headTy : Ty
  -- Prerequisite context predicates over `bvar 0 .. bvar (arity - 1)`.
  context : List Pred
  deriving DecidableEq, Repr

/-- Class and instance environment `E`. -/
structure ClassEnv where
  -- Declared type classes.
  classes : List ClassDecl
  -- Declared type-class instances.
  instances : List InstDecl
  deriving DecidableEq, Repr

/-- Look up a class declaration by `ClassId`. -/
def ClassEnv.findClass (E : ClassEnv) (c : ClassId) : Option ClassDecl :=
  E.classes.find? (fun cd => cd.cls == c)

/-- Return the direct superclasses of class `c` in `E`. -/
def ClassEnv.superclassesOf (E : ClassEnv) (c : ClassId) : List ClassId :=
  match E.findClass c with
  | some cd => cd.superclasses
  | none => []

/-- Look up the `(index, signature)` of method `m` in class `c`. -/
def ClassEnv.findMethodWithIdx (E : ClassEnv) (c : ClassId) (m : MethodId) :
    Option (Nat × Ty) :=
  match E.findClass c with
  | none => none
  | some cd =>
    let rec go (idx : Nat) : List (MethodId × Ty) → Option (Nat × Ty)
      | [] => none
      | (mid, mty) :: rest =>
        if mid == m then some (idx, mty) else go (idx + 1) rest
    go 0 cd.methods

/-- Look up the method signature of method `m` in class `c`. -/
def ClassEnv.methodTyOf (E : ClassEnv) (c : ClassId) (m : MethodId) : Option Ty :=
  (E.findMethodWithIdx c m).map Prod.snd

/-- Helper lemma linking `findMethodWithIdx` to list indexing on `cd.methods`. -/
theorem findMethodWithIdx_go_spec (m : MethodId) (idx : Nat) (ms : List (MethodId × Ty))
    (k : Nat) (mty : Ty)
    (h : ClassEnv.findMethodWithIdx.go m idx ms = some (k, mty)) :
    idx ≤ k ∧ ms[k - idx]? = some (m, mty) := by
  induction ms generalizing idx with
  | nil => simp [ClassEnv.findMethodWithIdx.go] at h
  | cons hd tl ih =>
    rcases hd with ⟨mid, ty⟩
    simp only [ClassEnv.findMethodWithIdx.go] at h
    by_cases heq : (mid == m) = true
    · simp only [heq, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hm : mid = m := beq_iff_eq.mp heq
      subst hm
      exact ⟨Nat.le_refl _, by simp⟩
    · simp only [heq, Bool.false_eq_true, ite_false] at h
      rcases ih (idx + 1) h with ⟨hle, hget⟩
      refine ⟨by omega, ?_⟩
      have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
      rw [hsub]
      simpa using hget

/-- If `E.findMethodWithIdx c m = some (k, mty)`, then `E.findClass c = some cd` with
`cd.methods[k]? = some (m, mty)`. -/
theorem ClassEnv.findMethodWithIdx_spec {E : ClassEnv} {c : ClassId} {m : MethodId}
    {k : Nat} {mty : Ty} (h : E.findMethodWithIdx c m = some (k, mty)) :
    ∃ cd, E.findClass c = some cd ∧ cd.methods[k]? = some (m, mty) := by
  unfold ClassEnv.findMethodWithIdx at h
  cases hfc : E.findClass c with
  | none => simp [hfc] at h
  | some cd =>
    simp only [hfc] at h
    rcases findMethodWithIdx_go_spec m 0 cd.methods k mty h with ⟨_, hget⟩
    exact ⟨cd, rfl, by simpa using hget⟩

/-- A ranking function witnessing acyclicity of the superclass hierarchy in `E`, with every
declared class ranked strictly below `E.classes.length`. -/
def HasSuperRank (E : ClassEnv) (rank : ClassId → Nat) : Prop :=
  (∀ cd, cd ∈ E.classes → rank cd.cls < E.classes.length) ∧
  (∀ cd, cd ∈ E.classes → ∀ s, s ∈ cd.superclasses →
    (∃ sd, E.findClass s = some sd) ∧ rank s < rank cd.cls)

/-- Every class in `E` is well-formed: acyclic superclass hierarchy, valid method signatures
scoped in `bvar 0` with no free `tvar`s, and every instance scoped in its own `arity` with
no free `tvar`s. -/
structure WellFormedClassEnv (E : ClassEnv) : Prop where
  -- Acyclic superclass hierarchy witnessed by a bounded rank function.
  acyclic : ∃ rank, HasSuperRank E rank
  -- Every method signature uses only `bvar 0` and contains no free `tvar`s.
  methods_wf : ∀ cd, cd ∈ E.classes → ∀ p, p ∈ cd.methods →
    TyBVarScoped 1 p.2 ∧ HasNoTVar p.2
  -- Every instance declaration is scoped in its own `arity` with no free `tvar`s.
  insts_wf : ∀ inst, inst ∈ E.instances →
    TyBVarScoped inst.arity inst.headTy ∧ HasNoTVar inst.headTy ∧
    (∀ p, p ∈ inst.context → TyBVarScoped inst.arity p.ty ∧ HasNoTVar p.ty)

/-- Membership of `bvar i` inside a type pattern `τ`. -/
def OccursBVar (i : Nat) : Ty → Prop
  | .bvar j => j = i
  | .tvar _ => False
  | .tInt => False
  | .tBool => False
  | .tUnit => False
  | .tArr a b => OccursBVar i a ∨ OccursBVar i b
  | .tPair a b => OccursBVar i a ∨ OccursBVar i b
  | .tList a => OccursBVar i a

/-- Head-variable coverage (the Wadler–Blott / Haskell Paterson condition on instance heads):
every pattern variable `bvar i` (`i < inst.arity`) occurs in `inst.headTy`. -/
def HeadCoversVars (E : ClassEnv) : Prop :=
  ∀ inst, inst ∈ E.instances → ∀ i, i < inst.arity → OccursBVar i inst.headTy

/-- Non-overlapping instances: no two distinct instance declarations (or distinct instantiations
of the same instance) in `E` can match the same class and type. -/
def NonOverlapping (E : ClassEnv) : Prop :=
  ∀ inst₁, inst₁ ∈ E.instances →
  ∀ inst₂, inst₂ ∈ E.instances →
  ∀ args₁ args₂,
    args₁.length = inst₁.arity →
    args₂.length = inst₂.arity →
    inst₁.cls = inst₂.cls →
    instTy args₁ inst₁.headTy = instTy args₂ inst₂.headTy →
    inst₁ = inst₂ ∧ args₁ = args₂

/-- Paterson structural size-decrease condition on instance contexts: every context predicate
has strictly smaller type size than the instantiated head type. -/
def PatersonDecreasing (E : ClassEnv) : Prop :=
  ∀ inst, inst ∈ E.instances →
  ∀ args, args.length = inst.arity →
  ∀ p, p ∈ inst.context →
    tySize (instTy args p.ty) < tySize (instTy args inst.headTy)

/-- If `bvar i` occurs in `pat` and `instTy args₁ pat = instTy args₂ pat` with `i < args₁.length`
and `i < args₂.length`, then `args₁[i] = args₂[i]`. -/
theorem instTy_inj_of_occurs {pat : Ty} {i : Nat} {args₁ args₂ : List Ty}
    (hocc : OccursBVar i pat) (h₁ : i < args₁.length) (h₂ : i < args₂.length)
    (heq : instTy args₁ pat = instTy args₂ pat) :
    args₁[i] = args₂[i] := by
  induction pat with
  | bvar j =>
    have hj : j = i := hocc
    subst hj
    simp only [instTy, substBVar, instSubst, h₁, h₂, ↓reduceDIte] at heq
    exact heq
  | tvar _ | tInt | tBool | tUnit => exact False.elim hocc
  | tArr a b iha ihb =>
    simp only [instTy, substBVar, Ty.tArr.injEq] at heq
    rcases hocc with ha | hb
    · exact iha ha heq.1
    · exact ihb hb heq.2
  | tPair a b iha ihb =>
    simp only [instTy, substBVar, Ty.tPair.injEq] at heq
    rcases hocc with ha | hb
    · exact iha ha heq.1
    · exact ihb hb heq.2
  | tList a iha =>
    simp only [instTy, substBVar, Ty.tList.injEq] at heq
    exact iha hocc heq

/-- Under head-variable coverage, matching `inst.headTy` determines `args` uniquely. -/
theorem instTy_args_unique {pat : Ty} {arity : Nat} {args₁ args₂ : List Ty}
    (hcov : ∀ i, i < arity → OccursBVar i pat)
    (h₁ : args₁.length = arity) (h₂ : args₂.length = arity)
    (heq : instTy args₁ pat = instTy args₂ pat) :
    args₁ = args₂ := by
  apply List.ext_getElem (by omega)
  intro i hi₁ hi₂
  exact instTy_inj_of_occurs (hcov i (by omega)) hi₁ hi₂ heq

/-! ### Section 3: Proof-Relevant Constraint Entailment (`P ⊢_E π`) -/

mutual

/-- Proof-relevant constraint entailment derivation `P ⊢_E π` in class environment `E`.
Each constructor corresponds directly to a dictionary-construction step in Wadler & Blott
(1989):
- `byAssump`: reference the `i`-th dictionary parameter from context `P`;
- `bySuper`: project the `j`-th superclass dictionary from a subclass dictionary;
- `byInst`: apply an instance dictionary transformer to derivations of its context predicates. -/
inductive EntailsDeriv (E : ClassEnv) (P : List Pred) : Pred → Type where
  | byAssump (i : Nat) (π : Pred) (hi : P[i]? = some π) : EntailsDeriv E P π
  | bySuper (c₁ c₂ : ClassId) (τ : Ty) (j : Nat)
      (hsup : (E.superclassesOf c₁)[j]? = some c₂)
      (d : EntailsDeriv E P ⟨c₁, τ⟩) : EntailsDeriv E P ⟨c₂, τ⟩
  | byInst (inst : InstDecl) (hmem : inst ∈ E.instances)
      (args : List Ty) (hlen : args.length = inst.arity)
      (subs : EntailsListDeriv E P (inst.context.map (instPred args))) :
      EntailsDeriv E P ⟨inst.cls, instTy args inst.headTy⟩

/-- Proof-relevant entailment derivation for a list of predicates `P ⊢_E Q`. -/
inductive EntailsListDeriv (E : ClassEnv) (P : List Pred) : List Pred → Type where
  | nil : EntailsListDeriv E P []
  | cons {π : Pred} {ps : List Pred}
      (hd : EntailsDeriv E P π) (tl : EntailsListDeriv E P ps) :
      EntailsListDeriv E P (π :: ps)

end

/-- Propositional constraint entailment `P ⊢_E π`. -/
def Entails (E : ClassEnv) (P : List Pred) (π : Pred) : Prop :=
  Nonempty (EntailsDeriv E P π)

/-- Propositional list constraint entailment `P ⊢_E Q`. -/
def EntailsList (E : ClassEnv) (P : List Pred) (Q : List Pred) : Prop :=
  Nonempty (EntailsListDeriv E P Q)

/-- Project the `i`-th element derivation from an `EntailsListDeriv`. -/
def EntailsListDeriv.get {E : ClassEnv} {P : List Pred} :
    {Q : List Pred} → EntailsListDeriv E P Q →
    ∀ (i : Nat) (π : Pred), Q[i]? = some π → EntailsDeriv E P π
  | _, .nil, _, _, hi => absurd hi (by simp)
  | _, .cons hd _, 0, _, hi => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      exact hi ▸ hd
  | _, .cons _ tl, i + 1, π, hi => tl.get i π (by simpa using hi)

/-- Append two list-entailment derivations. -/
def EntailsListDeriv.append {E : ClassEnv} {P : List Pred} :
    {Q₁ Q₂ : List Pred} → EntailsListDeriv E P Q₁ → EntailsListDeriv E P Q₂ →
    EntailsListDeriv E P (Q₁ ++ Q₂)
  | _, _, .nil, b => b
  | _, _, .cons hd tl, b => .cons hd (tl.append b)

/-- Look up a predicate in a list and return its index with proof. -/
def findPredIdx (P : List Pred) (π : Pred) : Option { i : Nat // P[i]? = some π } :=
  let rec go (idx : Nat) : (rest : List Pred) → Option { j : Nat // rest[j]? = some π }
    | [] => none
    | p :: ps =>
      if h : p = π then
        some ⟨0, by simp [h]⟩
      else
        match go (idx + 1) ps with
        | none => none
        | some ⟨j, hj⟩ => some ⟨j + 1, by simpa using hj⟩
  go 0 P

/-- Helper: if `p ∈ P`, then `findPredIdx P p` succeeds. -/
theorem findPredIdx_go_isSome (π : Pred) (idx : Nat) (P : List Pred) (hmem : π ∈ P) :
    (findPredIdx.go π idx P).isSome = true := by
  induction P generalizing idx with
  | nil => simp at hmem
  | cons p ps ih =>
    simp only [findPredIdx.go]
    by_cases h : p = π
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hmem' : π ∈ ps := by
        rcases List.mem_cons.mp hmem with rfl | hps
        · exact absurd rfl h
        · exact hps
      have hsome := ih (idx + 1) hmem'
      cases hgo : findPredIdx.go π (idx + 1) ps with
      | none => simp [hgo] at hsome
      | some _ => rfl

/-- Constructive membership-to-index lookup for predicates. -/
def memToIdx (P : List Pred) (π : Pred) (hmem : π ∈ P) : { i : Nat // P[i]? = some π } :=
  match h : findPredIdx P π with
  | some res => res
  | none =>
    False.elim (by
      have hsome := findPredIdx_go_isSome π 0 P hmem
      unfold findPredIdx at h
      simp [h] at hsome)

mutual

/-- Constructive predicate-context weakening via an index map `mapIdx`. -/
def entailsDeriv_weaken {E : ClassEnv} {P₁ P₂ : List Pred}
    (mapIdx : ∀ (i : Nat) (π : Pred), P₁[i]? = some π → { j : Nat // P₂[j]? = some π })
    {π : Pred} : EntailsDeriv E P₁ π → EntailsDeriv E P₂ π
  | .byAssump i π hi =>
    let ⟨j, hj⟩ := mapIdx i π hi
    .byAssump j π hj
  | .bySuper c₁ c₂ τ j hsup d =>
    .bySuper c₁ c₂ τ j hsup (entailsDeriv_weaken mapIdx d)
  | .byInst inst hmem args hlen subs =>
    .byInst inst hmem args hlen (entailsListDeriv_weaken mapIdx subs)

/-- Constructive list-entailment weakening. -/
def entailsListDeriv_weaken {E : ClassEnv} {P₁ P₂ : List Pred}
    (mapIdx : ∀ (i : Nat) (π : Pred), P₁[i]? = some π → { j : Nat // P₂[j]? = some π })
    {Q : List Pred} : EntailsListDeriv E P₁ Q → EntailsListDeriv E P₂ Q
  | .nil => .nil
  | .cons hd tl =>
    .cons (entailsDeriv_weaken mapIdx hd) (entailsListDeriv_weaken mapIdx tl)

end

/-- Propositional weakening of constraint entailment under context inclusion `P₁ ⊆ P₂`. -/
theorem entails_weaken {E : ClassEnv} {P₁ P₂ : List Pred} {π : Pred}
    (hsub : ∀ p, p ∈ P₁ → p ∈ P₂) (h : Entails E P₁ π) :
    Entails E P₂ π := by
  rcases h with ⟨d⟩
  have hmap : ∀ (i : Nat) (p : Pred), P₁[i]? = some p → { j : Nat // P₂[j]? = some p } :=
    fun i p hi => memToIdx P₂ p (hsub p (List.mem_of_getElem? hi))
  exact ⟨entailsDeriv_weaken hmap d⟩

/-- Propositional weakening of list constraint entailment under context inclusion `P₁ ⊆ P₂`. -/
theorem entailsList_weaken {E : ClassEnv} {P₁ P₂ Q : List Pred}
    (hsub : ∀ p, p ∈ P₁ → p ∈ P₂) (h : EntailsList E P₁ Q) :
    EntailsList E P₂ Q := by
  rcases h with ⟨ds⟩
  have hmap : ∀ (i : Nat) (p : Pred), P₁[i]? = some p → { j : Nat // P₂[j]? = some p } :=
    fun i p hi => memToIdx P₂ p (hsub p (List.mem_of_getElem? hi))
  exact ⟨entailsListDeriv_weaken hmap ds⟩

mutual

/-- Constructive cut (transitivity) for constraint entailment derivations:
if `P ⊢_E Q` and `Q ⊢_E π`, then `P ⊢_E π`. -/
def entailsDeriv_cut {E : ClassEnv} {P Q : List Pred}
    (dQ : EntailsListDeriv E P Q) {π : Pred} :
    EntailsDeriv E Q π → EntailsDeriv E P π
  | .byAssump i π hi => dQ.get i π hi
  | .bySuper c₁ c₂ τ j hsup d =>
    .bySuper c₁ c₂ τ j hsup (entailsDeriv_cut dQ d)
  | .byInst inst hmem args hlen subs =>
    .byInst inst hmem args hlen (entailsListDeriv_cut dQ subs)

/-- Constructive cut for list entailment derivations. -/
def entailsListDeriv_cut {E : ClassEnv} {P Q R : List Pred}
    (dQ : EntailsListDeriv E P Q) :
    EntailsListDeriv E Q R → EntailsListDeriv E P R
  | .nil => .nil
  | .cons hd tl => .cons (entailsDeriv_cut dQ hd) (entailsListDeriv_cut dQ tl)

end

/-- Propositional cut (transitivity) of constraint entailment. -/
theorem entails_cut {E : ClassEnv} {P Q : List Pred} {π : Pred}
    (hQ : EntailsList E P Q) (hπ : Entails E Q π) :
    Entails E P π := by
  rcases hQ with ⟨dQ⟩
  rcases hπ with ⟨dπ⟩
  exact ⟨entailsDeriv_cut dQ dπ⟩

/-- Helper: `renBVar r` commutes with `instTy args` on types scoped in `args.length`. -/
theorem renBVar_instTy_scoped {r : Nat → Nat} {args : List Ty} {τ : Ty}
    (hs : TyBVarScoped args.length τ) :
    renBVar r (instTy args τ) = instTy (args.map (renBVar r)) τ := by
  unfold instTy
  rw [renBVar_substBVar]
  apply substBVar_congr_scoped hs
  intro i hi
  simp [instSubst, hi]

/-- Helper: `substBVar σ` commutes with `instTy args` on types scoped in `args.length`. -/
theorem substBVar_instTy_scoped {σ : Nat → Ty} {args : List Ty} {τ : Ty}
    (hs : TyBVarScoped args.length τ) :
    substBVar σ (instTy args τ) = instTy (args.map (substBVar σ)) τ := by
  unfold instTy
  rw [substBVar_comp]
  apply substBVar_congr_scoped hs
  intro i hi
  simp [instSubst, hi]

mutual

/-- Constructive bound-variable renaming stability of entailment derivations under a well-formed
class environment (every instance head and context is scoped in `inst.arity`). -/
def entailsDeriv_ren {E : ClassEnv} (hwf : WellFormedClassEnv E)
    (r : Nat → Nat) {P : List Pred} {π : Pred} :
    EntailsDeriv E P π → EntailsDeriv E (P.map (renPred r)) (renPred r π)
  | .byAssump i π hi =>
    .byAssump i (renPred r π) (by rw [List.getElem?_map, hi]; rfl)
  | .bySuper c₁ c₂ τ j hsup d =>
    .bySuper c₁ c₂ (renBVar r τ) j hsup (entailsDeriv_ren hwf r d)
  | .byInst inst hmem args hlen subs =>
    let hinst := hwf.insts_wf inst hmem
    have hhead : renBVar r (instTy args inst.headTy) =
        instTy (args.map (renBVar r)) inst.headTy :=
      renBVar_instTy_scoped (hlen ▸ hinst.1)
    have hctx : (inst.context.map (instPred args)).map (renPred r) =
        inst.context.map (instPred (args.map (renBVar r))) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply, renPred, instPred]
      congr 1
      exact renBVar_instTy_scoped (hlen ▸ (hinst.2.2 p hp).1)
    let subs' := hctx ▸ entailsListDeriv_ren hwf r subs
    let d' : EntailsDeriv E (P.map (renPred r))
        ⟨inst.cls, instTy (args.map (renBVar r)) inst.headTy⟩ :=
      .byInst inst hmem (args.map (renBVar r)) (by simpa using hlen) subs'
    have hpred : (⟨inst.cls, instTy (args.map (renBVar r)) inst.headTy⟩ : Pred) =
        renPred r ⟨inst.cls, instTy args inst.headTy⟩ := by
      simp [renPred, hhead]
    hpred ▸ d'

/-- Constructive bound-variable renaming stability of list entailment derivations. -/
def entailsListDeriv_ren {E : ClassEnv} (hwf : WellFormedClassEnv E)
    (r : Nat → Nat) {P Q : List Pred} :
    EntailsListDeriv E P Q → EntailsListDeriv E (P.map (renPred r)) (Q.map (renPred r))
  | .nil => .nil
  | .cons hd tl =>
    .cons (entailsDeriv_ren hwf r hd) (entailsListDeriv_ren hwf r tl)

end

mutual

/-- Constructive bound-variable substitution stability of entailment derivations. -/
def entailsDeriv_substBVar {E : ClassEnv} (hwf : WellFormedClassEnv E)
    (σ : Nat → Ty) {P : List Pred} {π : Pred} :
    EntailsDeriv E P π → EntailsDeriv E (P.map (substPred σ)) (substPred σ π)
  | .byAssump i π hi =>
    .byAssump i (substPred σ π) (by rw [List.getElem?_map, hi]; rfl)
  | .bySuper c₁ c₂ τ j hsup d =>
    .bySuper c₁ c₂ (substBVar σ τ) j hsup (entailsDeriv_substBVar hwf σ d)
  | .byInst inst hmem args hlen subs =>
    let hinst := hwf.insts_wf inst hmem
    have hhead : substBVar σ (instTy args inst.headTy) =
        instTy (args.map (substBVar σ)) inst.headTy :=
      substBVar_instTy_scoped (hlen ▸ hinst.1)
    have hctx : (inst.context.map (instPred args)).map (substPred σ) =
        inst.context.map (instPred (args.map (substBVar σ))) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply, substPred, instPred]
      congr 1
      exact substBVar_instTy_scoped (hlen ▸ (hinst.2.2 p hp).1)
    let subs' := hctx ▸ entailsListDeriv_substBVar hwf σ subs
    let d' : EntailsDeriv E (P.map (substPred σ))
        ⟨inst.cls, instTy (args.map (substBVar σ)) inst.headTy⟩ :=
      .byInst inst hmem (args.map (substBVar σ)) (by simpa using hlen) subs'
    have hpred : (⟨inst.cls, instTy (args.map (substBVar σ)) inst.headTy⟩ : Pred) =
        substPred σ ⟨inst.cls, instTy args inst.headTy⟩ := by
      simp [substPred, hhead]
    hpred ▸ d'

/-- Constructive bound-variable substitution stability of list entailment derivations. -/
def entailsListDeriv_substBVar {E : ClassEnv} (hwf : WellFormedClassEnv E)
    (σ : Nat → Ty) {P Q : List Pred} :
    EntailsListDeriv E P Q → EntailsListDeriv E (P.map (substPred σ)) (Q.map (substPred σ))
  | .nil => .nil
  | .cons hd tl =>
    .cons (entailsDeriv_substBVar hwf σ hd) (entailsListDeriv_substBVar hwf σ tl)

end

mutual

/-- Constructive free type-variable substitution stability of entailment derivations under a
monotype-valued substitution `θ`. -/
def entailsDeriv_applyTySubst {E : ClassEnv} (hwf : WellFormedClassEnv E)
    {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n)) {P : List Pred} {π : Pred} :
    EntailsDeriv E P π → EntailsDeriv E (P.map (applyPredSubst θ)) (applyPredSubst θ π)
  | .byAssump i π hi =>
    .byAssump i (applyPredSubst θ π) (by rw [List.getElem?_map, hi]; rfl)
  | .bySuper c₁ c₂ τ j hsup d =>
    .bySuper c₁ c₂ (applyTySubst θ τ) j hsup (entailsDeriv_applyTySubst hwf hθ d)
  | .byInst inst hmem args hlen subs =>
    let hinst := hwf.insts_wf inst hmem
    have hhead : applyTySubst θ (instTy args inst.headTy) =
        instTy (args.map (applyTySubst θ)) inst.headTy := by
      rw [applyTySubst_instTy hθ, applyTySubst_of_hasNoTVar hinst.2.1]
    have hctx : (inst.context.map (instPred args)).map (applyPredSubst θ) =
        inst.context.map (instPred (args.map (applyTySubst θ))) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply, applyPredSubst, instPred]
      congr 1
      rw [applyTySubst_instTy hθ, applyTySubst_of_hasNoTVar (hinst.2.2 p hp).2]
    let subs' := hctx ▸ entailsListDeriv_applyTySubst hwf hθ subs
    let d' : EntailsDeriv E (P.map (applyPredSubst θ))
        ⟨inst.cls, instTy (args.map (applyTySubst θ)) inst.headTy⟩ :=
      .byInst inst hmem (args.map (applyTySubst θ)) (by simpa using hlen) subs'
    have hpred : (⟨inst.cls, instTy (args.map (applyTySubst θ)) inst.headTy⟩ : Pred) =
        applyPredSubst θ ⟨inst.cls, instTy args inst.headTy⟩ := by
      simp [applyPredSubst, hhead]
    hpred ▸ d'

/-- Constructive free type-variable substitution stability of list entailment derivations. -/
def entailsListDeriv_applyTySubst {E : ClassEnv} (hwf : WellFormedClassEnv E)
    {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n)) {P Q : List Pred} :
    EntailsListDeriv E P Q →
      EntailsListDeriv E (P.map (applyPredSubst θ)) (Q.map (applyPredSubst θ))
  | .nil => .nil
  | .cons hd tl =>
    .cons (entailsDeriv_applyTySubst hwf hθ hd) (entailsListDeriv_applyTySubst hwf hθ tl)

end

/-- Propositional free type-variable substitution stability (`P ⊢_E π → θ(P) ⊢_E θ(π)`). -/
theorem entails_subst {E : ClassEnv} (hwf : WellFormedClassEnv E)
    {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n)) {P : List Pred} {π : Pred}
    (h : Entails E P π) :
    Entails E (P.map (applyPredSubst θ)) (applyPredSubst θ π) := by
  rcases h with ⟨d⟩
  exact ⟨entailsDeriv_applyTySubst hwf hθ d⟩

/-- Propositional free type-variable substitution stability for predicate lists. -/
theorem entailsList_subst {E : ClassEnv} (hwf : WellFormedClassEnv E)
    {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n)) {P Q : List Pred}
    (h : EntailsList E P Q) :
    EntailsList E (P.map (applyPredSubst θ)) (Q.map (applyPredSubst θ)) := by
  rcases h with ⟨ds⟩
  exact ⟨entailsListDeriv_applyTySubst hwf hθ ds⟩

/-! ### Section 4: Decidable Pattern Matching & Instance Resolution (`resolvePred`) -/

/-- Structural pattern matching collecting candidate `(bvar_idx, target_ty)` bindings. -/
def matchBindings : Ty → Ty → Option (List (Nat × Ty))
  | .bvar i, t => some [(i, t)]
  | .tvar n, .tvar m => if n == m then some [] else none
  | .tInt, .tInt => some []
  | .tBool, .tBool => some []
  | .tUnit, .tUnit => some []
  | .tArr p₁ p₂, .tArr t₁ t₂ =>
    match matchBindings p₁ t₁, matchBindings p₂ t₂ with
    | some b₁, some b₂ => some (b₁ ++ b₂)
    | _, _ => none
  | .tPair p₁ p₂, .tPair t₁ t₂ =>
    match matchBindings p₁ t₁, matchBindings p₂ t₂ with
    | some b₁, some b₂ => some (b₁ ++ b₂)
    | _, _ => none
  | .tList p₁, .tList t₁ => matchBindings p₁ t₁
  | _, _ => none

/-- Look up the first binding for `i` in an association list, defaulting to `Ty.tUnit`. -/
def lookupBinding (bs : List (Nat × Ty)) (i : Nat) : Ty :=
  match bs.find? (fun p => p.1 == i) with
  | some (_, t) => t
  | none => .tUnit

/-- Decidable head-pattern matcher: attempts to match `pat` (of arity `arity`) against `target`,
verifying exact reconstruction `instTy args pat = target` before returning `some args`. -/
def matchHeadTy (arity : Nat) (pat target : Ty) : Option (List Ty) :=
  match matchBindings pat target with
  | none => none
  | some bs =>
    let args := (List.range arity).map (lookupBinding bs)
    if instTy args pat == target then some args else none

/-- Soundness of `matchHeadTy`: any returned argument list has length `arity` and reconstructs
`target` exactly via `instTy`. -/
theorem matchHeadTy_sound {arity : Nat} {pat target : Ty} {args : List Ty}
    (h : matchHeadTy arity pat target = some args) :
    args.length = arity ∧ instTy args pat = target := by
  unfold matchHeadTy at h
  cases hmb : matchBindings pat target with
  | none => simp [hmb] at h
  | some bs =>
    simp only [hmb] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨by simp, beq_iff_eq.mp heq⟩
    · simp at h

/-- Helper: `matchBindings pat (instTy args pat)` always succeeds on `TyBVarScoped args.length`
patterns, and every binding `(i, t)` it produces satisfies `t = args[i]`, while every occurring
`bvar i` appears in the output list. -/
theorem matchBindings_instTy {pat : Ty} {args : List Ty}
    (hs : TyBVarScoped args.length pat) :
    ∃ bs, matchBindings pat (instTy args pat) = some bs ∧
      (∀ i t, (i, t) ∈ bs → ∃ h : i < args.length, t = args[i]) ∧
      (∀ i, OccursBVar i pat → ∃ h : i < args.length, (i, args[i]) ∈ bs) := by
  induction pat with
  | bvar j =>
    have hj : j < args.length := hs
    refine ⟨[(j, args[j])], ?_, ?_, ?_⟩
    · simp [instTy, substBVar, instSubst, hj, matchBindings]
    · intro i t hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨hj, rfl⟩
    · intro i hocc
      have hji : j = i := hocc
      subst hji
      exact ⟨hj, by simp⟩
  | tvar _ | tInt | tBool | tUnit =>
    refine ⟨[], by simp [instTy, substBVar, matchBindings], ?_, ?_⟩
    · intro _ _ h; simp at h
    · intro _ h; exact False.elim h
  | tArr a b iha ihb =>
    rcases iha hs.1 with ⟨b₁, hm₁, hall₁, hocc₁⟩
    rcases ihb hs.2 with ⟨b₂, hm₂, hall₂, hocc₂⟩
    refine ⟨b₁ ++ b₂, ?_, ?_, ?_⟩
    · change matchBindings (.tArr a b) (.tArr (instTy args a) (instTy args b)) = some (b₁ ++ b₂)
      simp [matchBindings, hm₁, hm₂]
    · intro i t hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hall₁ i t h1
      · exact hall₂ i t h2
    · intro i hocc
      rcases hocc with ha | hb
      · rcases hocc₁ i ha with ⟨hi, hmem⟩
        exact ⟨hi, List.mem_append_left _ hmem⟩
      · rcases hocc₂ i hb with ⟨hi, hmem⟩
        exact ⟨hi, List.mem_append_right _ hmem⟩
  | tPair a b iha ihb =>
    rcases iha hs.1 with ⟨b₁, hm₁, hall₁, hocc₁⟩
    rcases ihb hs.2 with ⟨b₂, hm₂, hall₂, hocc₂⟩
    refine ⟨b₁ ++ b₂, ?_, ?_, ?_⟩
    · change matchBindings (.tPair a b) (.tPair (instTy args a) (instTy args b)) = some (b₁ ++ b₂)
      simp [matchBindings, hm₁, hm₂]
    · intro i t hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hall₁ i t h1
      · exact hall₂ i t h2
    · intro i hocc
      rcases hocc with ha | hb
      · rcases hocc₁ i ha with ⟨hi, hmem⟩
        exact ⟨hi, List.mem_append_left _ hmem⟩
      · rcases hocc₂ i hb with ⟨hi, hmem⟩
        exact ⟨hi, List.mem_append_right _ hmem⟩
  | tList a iha =>
    rcases iha hs with ⟨b₁, hm₁, hall₁, hocc₁⟩
    refine ⟨b₁, ?_, hall₁, hocc₁⟩
    change matchBindings (.tList a) (.tList (instTy args a)) = some b₁
    simpa [matchBindings] using hm₁

/-- Completeness of `matchHeadTy` under `TyBVarScoped` and `OccursBVar` head coverage. -/
theorem matchHeadTy_complete {arity : Nat} {pat : Ty} {args : List Ty}
    (hlen : args.length = arity)
    (hs : TyBVarScoped arity pat)
    (hcov : ∀ i, i < arity → OccursBVar i pat) :
    matchHeadTy arity pat (instTy args pat) = some args := by
  rcases matchBindings_instTy (hlen.symm ▸ hs) with ⟨bs, hmb, hall, hocc⟩
  unfold matchHeadTy
  simp only [hmb]
  have hargs_eq : (List.range arity).map (lookupBinding bs) = args := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_range]
    have hi_ar : i < arity := by omega
    rcases hocc i (hcov i hi_ar) with ⟨hi_len, hmem⟩
    unfold lookupBinding
    cases hfind : bs.find? (fun p => p.1 == i) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind (i, args[i]) hmem
      simp at hnone
    | some p =>
      have hp_mem : p ∈ bs := List.mem_of_find?_eq_some hfind
      have hp_eq : (p.1 == i) = true := List.find?_some (p := fun q : Nat × Ty => q.1 == i) hfind
      rcases p with ⟨j, t⟩
      have hji : j = i := beq_iff_eq.mp hp_eq
      subst hji
      rcases hall j t hp_mem with ⟨_, rfl⟩
      rfl
  rw [hargs_eq]
  simp

/-- Superclass-chain search from a single derivation `d : EntailsDeriv E P ⟨c₁, τ⟩` toward a
target class `targetCls`. -/
def resolveSuperFrom (E : ClassEnv) (P : List Pred) (τ : Ty) (targetCls : ClassId) :
    Nat → (c : ClassId) → EntailsDeriv E P ⟨c, τ⟩ → Option (EntailsDeriv E P ⟨targetCls, τ⟩)
  | 0, c, d =>
    if h : c = targetCls then some (h ▸ d) else none
  | fuel + 1, c, d =>
    if h : c = targetCls then
      some (h ▸ d)
    else
      let rec trySupers (j : Nat) (sups : List ClassId)
          (hmatch : ∀ k s, sups[k]? = some s → (E.superclassesOf c)[j + k]? = some s) :
          Option (EntailsDeriv E P ⟨targetCls, τ⟩) :=
        match sups with
        | [] => none
        | s :: rest =>
          let hs : (E.superclassesOf c)[j]? = some s := hmatch 0 s (by simp)
          match resolveSuperFrom E P τ targetCls fuel s (.bySuper c s τ j hs d) with
          | some res => some res
          | none =>
            trySupers (j + 1) rest (fun k s' hk => by
              have h1 := hmatch (k + 1) s' (by simpa using hk)
              simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1)
      trySupers 0 (E.superclassesOf c) (fun k s hk => by simpa using hk)

/-- Search all assumptions in `P` (plus their superclass closures) for `π`. -/
def resolveFromContext (E : ClassEnv) (P : List Pred) (superFuel : Nat) (π : Pred) :
    Option (EntailsDeriv E P π) :=
  let rec go (i : Nat) (rest : List Pred)
      (hmatch : ∀ k p, rest[k]? = some p → P[i + k]? = some p) :
      Option (EntailsDeriv E P π) :=
    match rest with
    | [] => none
    | p :: ps =>
      let hp : P[i]? = some p := hmatch 0 p (by simp)
      if hty : p.ty = π.ty then
        let d₀ : EntailsDeriv E P ⟨p.cls, π.ty⟩ := by
          have heq : p = ⟨p.cls, π.ty⟩ := by cases p; cases hty; rfl
          exact heq ▸ EntailsDeriv.byAssump (E := E) i p hp
        match resolveSuperFrom E P π.ty π.cls superFuel p.cls d₀ with
        | some res => some res
        | none =>
          go (i + 1) ps (fun k p' hk => by
            have h1 := hmatch (k + 1) p' (by simpa using hk)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1)
      else
        go (i + 1) ps (fun k p' hk => by
          have h1 := hmatch (k + 1) p' (by simpa using hk)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1)
  go 0 P (fun k p hk => by simpa using hk)

mutual

/-- Decidable, proof-producing constraint solver `resolvePred E P fuel π`:
first attempts assumption and superclass projection from `P`, then scans matching instances in
`E.instances` and recursively resolves their context predicates within `fuel`. -/
def resolvePred (E : ClassEnv) (P : List Pred) :
    Nat → (π : Pred) → Option (EntailsDeriv E P π)
  | 0, π => resolveFromContext E P E.classes.length π
  | fuel + 1, π =>
    match resolveFromContext E P E.classes.length π with
    | some d => some d
    | none =>
      resolveTryInstances E P fuel π E.instances (fun _ h => h)

/-- Helper scanning candidate instances in `E.instances`. -/
def resolveTryInstances (E : ClassEnv) (P : List Pred) (fuel : Nat) (π : Pred) :
    (insts : List InstDecl) → (∀ inst, inst ∈ insts → inst ∈ E.instances) →
    Option (EntailsDeriv E P π)
  | [], _ => none
  | inst :: rest, hsub =>
    if hcls : inst.cls = π.cls then
      match hm : matchHeadTy inst.arity inst.headTy π.ty with
      | some args =>
        let hsound := matchHeadTy_sound hm
        match resolvePredList E P fuel (inst.context.map (instPred args)) with
        | some subs =>
          let d₀ : EntailsDeriv E P ⟨inst.cls, instTy args inst.headTy⟩ :=
            .byInst inst (hsub inst (by simp)) args hsound.1 subs
          have hpred : (⟨inst.cls, instTy args inst.headTy⟩ : Pred) = π := by
            cases π; simp only [Pred.mk.injEq]; exact ⟨hcls, hsound.2⟩
          some (hpred ▸ d₀)
        | none =>
          resolveTryInstances E P fuel π rest (fun x hx => hsub x (by simp [hx]))
      | none =>
        resolveTryInstances E P fuel π rest (fun x hx => hsub x (by simp [hx]))
    else
      resolveTryInstances E P fuel π rest (fun x hx => hsub x (by simp [hx]))

/-- Resolve a list of predicates in lockstep. -/
def resolvePredList (E : ClassEnv) (P : List Pred) (fuel : Nat) :
    (Q : List Pred) → Option (EntailsListDeriv E P Q)
  | [] => some .nil
  | π :: ps =>
    match resolvePred E P fuel π, resolvePredList E P fuel ps with
    | some hd, some tl => some (.cons hd tl)
    | _, _ => none

end

/-- Soundness of `resolvePred`: any `some d` immediately witnesses `Entails E P π`. -/
theorem resolvePred_sound {E : ClassEnv} {P : List Pred} {fuel : Nat} {π : Pred}
    {d : EntailsDeriv E P π} (_h : resolvePred E P fuel π = some d) :
    Entails E P π :=
  ⟨d⟩

/-- Helper: `resolveFromContext` on an empty context `P = []` always returns `none`. -/
theorem resolveFromContext_nil (E : ClassEnv) (superFuel : Nat) (π : Pred) :
    resolveFromContext E [] superFuel π = none := rfl

-- Predicates distinguishing purely instance-driven derivations (without `byAssump` or
-- `bySuper`).
mutual

/-- `IsInstanceOnly d` asserts that `d` uses only instance declarations (`byInst`). -/
def IsInstanceOnly {E : ClassEnv} {P : List Pred} {π : Pred} : EntailsDeriv E P π → Prop
  | .byAssump _ _ _ => False
  | .bySuper _ _ _ _ _ _ => False
  | .byInst _ _ _ _ subs => IsInstanceOnlyList subs

/-- List counterpart of `IsInstanceOnly`. -/
def IsInstanceOnlyList {E : ClassEnv} {P : List Pred} {Q : List Pred} :
    EntailsListDeriv E P Q → Prop
  | .nil => True
  | .cons hd tl => IsInstanceOnly hd ∧ IsInstanceOnlyList tl

end

/-- Projecting from an instance-only list derivation yields an instance-only derivation. -/
theorem isInstanceOnly_get {E : ClassEnv} {P : List Pred} :
    {Q : List Pred} → (ds : EntailsListDeriv E P Q) → IsInstanceOnlyList ds →
    ∀ (j : Nat) (q : Pred) (hj : Q[j]? = some q), IsInstanceOnly (ds.get j q hj)
  | _, .nil, _, _, _, hj => absurd hj (by simp)
  | _, .cons hd _, hds, 0, _, hj => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact hds.1
  | _, .cons _ tl, hds, j + 1, q, hj =>
      isInstanceOnly_get tl hds.2 j q (by simpa using hj)

/-- Helper: if `resolvePredList` succeeds on every element of `Q`, it returns `some`. -/
theorem resolvePredList_isSome {E : ClassEnv} {P : List Pred} {fuel : Nat} {Q : List Pred}
    (hall : ∀ p, p ∈ Q → (resolvePred E P fuel p).isSome = true) :
    (resolvePredList E P fuel Q).isSome = true := by
  induction Q with
  | nil => simp [resolvePredList]
  | cons p ps ih =>
    have h1 := hall p (by simp)
    have h2 := ih (fun q hq => hall q (by simp [hq]))
    unfold resolvePredList
    cases hp : resolvePred E P fuel p with
    | none => simp [hp] at h1
    | some _ =>
      cases hps : resolvePredList E P fuel ps with
      | none => simp [hps] at h2
      | some _ => rfl

/-- Helper: `resolveTryInstances` finds the unique matching instance when `inst ∈ insts` and
its subgoals resolve. -/
theorem resolveTryInstances_isSome {E : ClassEnv} (hwf : WellFormedClassEnv E)
    (hcov : HeadCoversVars E)
    {fuel : Nat} {inst : InstDecl} {args : List Ty}
    (hlen : args.length = inst.arity)
    (hsubs : (resolvePredList E [] fuel (inst.context.map (instPred args))).isSome = true)
    (insts : List InstDecl) (hsub : ∀ x, x ∈ insts → x ∈ E.instances)
    (hmem : inst ∈ insts) :
    (resolveTryInstances E [] fuel ⟨inst.cls, instTy args inst.headTy⟩ insts hsub).isSome =
      true := by
  induction insts with
  | nil => simp at hmem
  | cons hd tl ih =>
    unfold resolveTryInstances
    by_cases hcls : hd.cls = inst.cls
    · simp only [hcls, ↓reduceDIte]
      split
      · rename_i args' hm
        split
        · rfl
        · rename_i hres
          rcases List.mem_cons.mp hmem with rfl | htl
          · have hinst_wf := hwf.insts_wf inst (hsub inst (by simp))
            have hmc := matchHeadTy_complete hlen hinst_wf.1 (hcov inst (hsub inst (by simp)))
            rw [hmc] at hm
            simp only [Option.some.injEq] at hm
            subst hm
            simp [hres] at hsubs
          · exact ih (fun x hx => hsub x (by simp [hx])) htl
      · rename_i hm
        rcases List.mem_cons.mp hmem with rfl | htl
        · have hinst_wf := hwf.insts_wf inst (hsub inst (by simp))
          have hmc := matchHeadTy_complete hlen hinst_wf.1 (hcov inst (hsub inst (by simp)))
          rw [hmc] at hm
          simp at hm
        · exact ih (fun x hx => hsub x (by simp [hx])) htl
    · simp only [hcls, ↓reduceDIte]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd rfl hcls
      · exact ih (fun x hx => hsub x (by simp [hx])) htl

/-- Monotonicity of `resolvePred` in `fuel` for empty context `P = []`. -/
theorem resolvePred_fuel_mono {E : ClassEnv} :
    ∀ {fuel₁ fuel₂ : Nat}, fuel₁ ≤ fuel₂ →
    (∀ π, (resolvePred E [] fuel₁ π).isSome = true →
      (resolvePred E [] fuel₂ π).isSome = true) := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ _ π h
    simp [resolvePred, resolveFromContext_nil] at h
  | succ f₁ ih =>
    intro fuel₂ hle π h
    cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      have hf : f₁ ≤ f₂ := by omega
      have htry : ∀ insts (hsub : ∀ x, x ∈ insts → x ∈ E.instances),
          (resolveTryInstances E [] f₁ π insts hsub).isSome = true →
          (resolveTryInstances E [] f₂ π insts hsub).isSome = true := by
        intro insts hsub hti
        induction insts with
        | nil => simp [resolveTryInstances] at hti
        | cons hd tl ihtl =>
          unfold resolveTryInstances at hti ⊢
          split at hti
          · rename_i hcls
            simp only [hcls, ↓reduceDIte]
            split at hti
            · rename_i args hm
              split at hti
              · rename_i subs hr1
                have hr2 : (resolvePredList E [] f₂
                    (hd.context.map (instPred args))).isSome = true := by
                  apply resolvePredList_isSome
                  intro p hp
                  apply ih hf p
                  have hmem_some : ∀ (Q : List Pred),
                      (resolvePredList E [] f₁ Q).isSome = true →
                      ∀ q, q ∈ Q → (resolvePred E [] f₁ q).isSome = true := by
                    intro Q hQ
                    induction Q with
                    | nil => intro _ hq; simp at hq
                    | cons q₀ qs ihq =>
                      unfold resolvePredList at hQ
                      cases hq0 : resolvePred E [] f₁ q₀ with
                      | none => simp [hq0] at hQ
                      | some _ =>
                        cases hqs : resolvePredList E [] f₁ qs with
                        | none => simp [hq0, hqs] at hQ
                        | some _ =>
                          intro q hmem
                          rcases List.mem_cons.mp hmem with rfl | hrest
                          · simp [hq0]
                          · exact ihq (by simp [hqs]) q hrest
                  exact hmem_some _ (by simp [hr1]) p hp
                cases hr2' : resolvePredList E [] f₂ (hd.context.map (instPred args)) with
                | some _ => rfl
                | none => simp [hr2'] at hr2
              · rename_i hr1
                cases hr2' : resolvePredList E [] f₂ (hd.context.map (instPred args)) with
                | some _ => rfl
                | none => exact ihtl (fun x hx => hsub x (by simp [hx])) hti
            · rename_i hm
              exact ihtl (fun x hx => hsub x (by simp [hx])) hti
          · rename_i hcls
            simp only [hcls, ↓reduceDIte]
            exact ihtl (fun x hx => hsub x (by simp [hx])) hti
      simp only [resolvePred, resolveFromContext_nil] at h ⊢
      exact htry E.instances (fun _ hx => hx) h

/-- Completeness of `resolvePred` on instance-only derivations under well-formed, head-covering,
Paterson size-decreasing environments: `fuel = tySize π.ty` always suffices! -/
theorem resolvePred_complete_instOnly {E : ClassEnv}
    (hwf : WellFormedClassEnv E)
    (hcov : HeadCoversVars E)
    (hpat : PatersonDecreasing E)
    {π : Pred} (d : EntailsDeriv E [] π) (hio : IsInstanceOnly d) :
    (resolvePred E [] (tySize π.ty) π).isSome = true := by
  have haux : ∀ (n : Nat) (π : Pred) (d : EntailsDeriv E [] π),
      IsInstanceOnly d → tySize π.ty ≤ n → (resolvePred E [] n π).isSome = true := by
    intro n
    induction n with
    | zero =>
      intro π _ _ hle
      have hpos := tySize_pos π.ty
      omega
    | succ k ih =>
      intro π d hio hle
      cases d with
      | byAssump _ _ hi => simp at hi
      | bySuper _ _ _ _ _ _ => exact False.elim hio
      | byInst inst hmem args hlen subs =>
        simp only [resolvePred, resolveFromContext_nil]
        apply resolveTryInstances_isSome hwf hcov hlen _ E.instances (fun _ hx => hx) hmem
        apply resolvePredList_isSome
        intro p hp
        rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
        have hlt : tySize (instTy args p₀.ty) < tySize (instTy args inst.headTy) :=
          hpat inst hmem args hlen p₀ hp₀
        have hget : ∃ (i : Nat),
            (inst.context.map (instPred args))[i]? = some (instPred args p₀) := by
          rcases List.getElem_of_mem hp with ⟨i, hi, heq⟩
          exact ⟨i, by rw [List.getElem?_eq_getElem hi, heq]⟩
        rcases hget with ⟨i, hi⟩
        exact ih (instPred args p₀) (subs.get i (instPred args p₀) hi)
          (isInstanceOnly_get subs hio i (instPred args p₀) hi)
          (by simp only [instPred] at hle ⊢; omega)
  exact haux (tySize π.ty) π d hio (Nat.le_refl _)

/-! ### Section 5: Core ML + Type-Class Source Language & Declarative Typing -/

/-- Primitive binary operators in the Core ML + Type Classes language. -/
inductive BinOp : Type where
  | intEq
  | intLt
  | intAdd
  | boolEq
  | boolAnd
  deriving DecidableEq, Repr

/-- Primitive unary operators in the Core ML + Type Classes language. -/
inductive UnOp : Type where
  | intNeg
  | boolNot
  deriving DecidableEq, Repr

/-- Input and result monotypes of primitive binary operators. -/
def binOpTypes : BinOp → Ty × Ty × Ty
  | .intEq => (.tInt, .tInt, .tBool)
  | .intLt => (.tInt, .tInt, .tBool)
  | .intAdd => (.tInt, .tInt, .tInt)
  | .boolEq => (.tBool, .tBool, .tBool)
  | .boolAnd => (.tBool, .tBool, .tBool)

/-- Input and result monotypes of primitive unary operators. -/
def unOpTypes : UnOp → Ty × Ty
  | .intNeg => (.tInt, .tInt)
  | .boolNot => (.tBool, .tBool)

/-- Core ML + Type-Class source expressions.
Type arguments at polymorphic variable uses (`var x tyArgs`) and overloaded method calls
(`method cls meth ty`) record the resolved monomorphic type instantiation while keeping all
type-class constraint entailment and dictionary construction completely implicit. -/
inductive SrcExpr : Type where
  | litInt (n : Int) : SrcExpr
  | litBool (b : Bool) : SrcExpr
  | litUnit : SrcExpr
  | var (x : VarId) (tyArgs : List Ty) : SrcExpr
  | method (cls : ClassId) (meth : MethodId) (ty : Ty) : SrcExpr
  | lam (x : VarId) (argTy : Ty) (body : SrcExpr) : SrcExpr
  | app (fn arg : SrcExpr) : SrcExpr
  | letPoly (x : VarId) (scheme : Scheme) (rhs body : SrcExpr) : SrcExpr
  | ifE (cond tBranch fBranch : SrcExpr) : SrcExpr
  | pair (fst snd : SrcExpr) : SrcExpr
  | fst (e : SrcExpr) : SrcExpr
  | snd (e : SrcExpr) : SrcExpr
  | nil (elemTy : Ty) : SrcExpr
  | cons (hd tl : SrcExpr) : SrcExpr
  | listRec (elemTy resTy : Ty) (scrut onNil onCons : SrcExpr) : SrcExpr
  | binOp (op : BinOp) (lhs rhs : SrcExpr) : SrcExpr
  | unOp (op : UnOp) (arg : SrcExpr) : SrcExpr
  deriving DecidableEq, Repr

/-- Apply a free type-variable substitution `θ` to all type annotations in a source expression. -/
def applySrcSubst (θ : TySubst) : SrcExpr → SrcExpr
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litUnit => .litUnit
  | .var x args => .var x (args.map (applyTySubst θ))
  | .method c m τ => .method c m (applyTySubst θ τ)
  | .lam x argTy body => .lam x (applyTySubst θ argTy) (applySrcSubst θ body)
  | .app fn arg => .app (applySrcSubst θ fn) (applySrcSubst θ arg)
  | .letPoly x σ rhs body =>
    .letPoly x (applySchemeSubst θ σ) (applySrcSubst θ rhs) (applySrcSubst θ body)
  | .ifE c t f => .ifE (applySrcSubst θ c) (applySrcSubst θ t) (applySrcSubst θ f)
  | .pair a b => .pair (applySrcSubst θ a) (applySrcSubst θ b)
  | .fst e => .fst (applySrcSubst θ e)
  | .snd e => .snd (applySrcSubst θ e)
  | .nil τ => .nil (applyTySubst θ τ)
  | .cons h t => .cons (applySrcSubst θ h) (applySrcSubst θ t)
  | .listRec a r s n c =>
    .listRec (applyTySubst θ a) (applyTySubst θ r)
      (applySrcSubst θ s) (applySrcSubst θ n) (applySrcSubst θ c)
  | .binOp op a b => .binOp op (applySrcSubst θ a) (applySrcSubst θ b)
  | .unOp op a => .unOp op (applySrcSubst θ a)

/-- Source term-variable typing context mapping `VarId` to polymorphic qualified `Scheme`. -/
abbrev SrcCtx : Type := List (VarId × Scheme)

/-- Look up the most recent binding for `x` in `Γ`. -/
def lookupSrcCtx : SrcCtx → VarId → Option Scheme
  | [], _ => none
  | (y, σ) :: rest, x => if y == x then some σ else lookupSrcCtx rest x

/-- Lift every scheme in `Γ` by `d` outer type binders. -/
def liftSrcCtx (d : Nat) (Γ : SrcCtx) : SrcCtx :=
  Γ.map (fun (x, σ) => (x, liftScheme d σ))

/-- Apply a free type-variable substitution to every scheme in `Γ`. -/
def applySrcCtxSubst (θ : TySubst) (Γ : SrcCtx) : SrcCtx :=
  Γ.map (fun (x, σ) => (x, applySchemeSubst θ σ))

/-- Lookup commutes with `liftSrcCtx`. -/
theorem lookupSrcCtx_lift (d : Nat) (Γ : SrcCtx) (x : VarId) :
    lookupSrcCtx (liftSrcCtx d Γ) x = (lookupSrcCtx Γ x).map (liftScheme d) := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    simp only [liftSrcCtx, List.map_cons, lookupSrcCtx]
    split
    · rfl
    · exact ih

/-- Lookup commutes with `applySrcCtxSubst`. -/
theorem lookupSrcCtx_applySubst (θ : TySubst) (Γ : SrcCtx) (x : VarId) :
    lookupSrcCtx (applySrcCtxSubst θ Γ) x =
      (lookupSrcCtx Γ x).map (applySchemeSubst θ) := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    simp only [applySrcCtxSubst, List.map_cons, lookupSrcCtx]
    split
    · rfl
    · exact ih

/-- Declarative Wadler–Blott typing judgment `E ; P ; Γ ⊢_k e : τ` at bound type-variable depth
`k`. -/
inductive SrcHasType (E : ClassEnv) :
    List Pred → SrcCtx → Nat → SrcExpr → Ty → Prop where
  | litInt {P Γ k} (n : Int) :
      SrcHasType E P Γ k (.litInt n) .tInt
  | litBool {P Γ k} (b : Bool) :
      SrcHasType E P Γ k (.litBool b) .tBool
  | litUnit {P Γ k} :
      SrcHasType E P Γ k .litUnit .tUnit
  | var {P Γ k} {x : VarId} {σ : Scheme} {args : List Ty}
      (hlook : lookupSrcCtx Γ x = some σ)
      (hlen : args.length = σ.arity)
      (hargs : ∀ t, t ∈ args → TyBVarScoped k t)
      (hent : EntailsList E P (σ.qual.preds.map (instPred args))) :
      SrcHasType E P Γ k (.var x args) (instTy args σ.qual.ty)
  | method {P Γ k} {c : ClassId} {m : MethodId} {τ mty : Ty}
      (hmeth : E.methodTyOf c m = some mty)
      (hτ : TyBVarScoped k τ)
      (hent : Entails E P ⟨c, τ⟩) :
      SrcHasType E P Γ k (.method c m τ) (instTy [τ] mty)
  | lam {P Γ k} {x : VarId} {argTy resTy : Ty} {body : SrcExpr}
      (harg : TyBVarScoped k argTy)
      (hbody : SrcHasType E P ((x, monoScheme argTy) :: Γ) k body resTy) :
      SrcHasType E P Γ k (.lam x argTy body) (.tArr argTy resTy)
  | app {P Γ k} {fn arg : SrcExpr} {dom cod : Ty}
      (hfn : SrcHasType E P Γ k fn (.tArr dom cod))
      (harg : SrcHasType E P Γ k arg dom) :
      SrcHasType E P Γ k (.app fn arg) cod
  | letPoly {P Γ k} {x : VarId} {σ : Scheme} {rhs body : SrcExpr} {τ : Ty}
      (hσ : SchemeScoped k σ)
      (hrhs : SrcHasType E (P.map (liftPred σ.arity) ++ σ.qual.preds)
        (liftSrcCtx σ.arity Γ) (σ.arity + k) rhs σ.qual.ty)
      (hbody : SrcHasType E P ((x, σ) :: Γ) k body τ) :
      SrcHasType E P Γ k (.letPoly x σ rhs body) τ
  | ifE {P Γ k} {c t f : SrcExpr} {τ : Ty}
      (hc : SrcHasType E P Γ k c .tBool)
      (ht : SrcHasType E P Γ k t τ)
      (hf : SrcHasType E P Γ k f τ) :
      SrcHasType E P Γ k (.ifE c t f) τ
  | pair {P Γ k} {a b : SrcExpr} {τ₁ τ₂ : Ty}
      (ha : SrcHasType E P Γ k a τ₁)
      (hb : SrcHasType E P Γ k b τ₂) :
      SrcHasType E P Γ k (.pair a b) (.tPair τ₁ τ₂)
  | fst {P Γ k} {e : SrcExpr} {τ₁ τ₂ : Ty}
      (he : SrcHasType E P Γ k e (.tPair τ₁ τ₂)) :
      SrcHasType E P Γ k (.fst e) τ₁
  | snd {P Γ k} {e : SrcExpr} {τ₁ τ₂ : Ty}
      (he : SrcHasType E P Γ k e (.tPair τ₁ τ₂)) :
      SrcHasType E P Γ k (.snd e) τ₂
  | nil {P Γ k} {τ : Ty} (hτ : TyBVarScoped k τ) :
      SrcHasType E P Γ k (.nil τ) (.tList τ)
  | cons {P Γ k} {hd tl : SrcExpr} {τ : Ty}
      (hhd : SrcHasType E P Γ k hd τ)
      (htl : SrcHasType E P Γ k tl (.tList τ)) :
      SrcHasType E P Γ k (.cons hd tl) (.tList τ)
  | listRec {P Γ k} {a r : Ty} {scrut onNil onCons : SrcExpr}
      (ha : TyBVarScoped k a)
      (hr : TyBVarScoped k r)
      (hscrut : SrcHasType E P Γ k scrut (.tList a))
      (hnil : SrcHasType E P Γ k onNil r)
      (hcons : SrcHasType E P Γ k onCons (.tArr a (.tArr (.tList a) (.tArr r r)))) :
      SrcHasType E P Γ k (.listRec a r scrut onNil onCons) r
  | binOp {P Γ k} {op : BinOp} {lhs rhs : SrcExpr}
      (hlhs : SrcHasType E P Γ k lhs (binOpTypes op).1)
      (hrhs : SrcHasType E P Γ k rhs (binOpTypes op).2.1) :
      SrcHasType E P Γ k (.binOp op lhs rhs) (binOpTypes op).2.2
  | unOp {P Γ k} {op : UnOp} {arg : SrcExpr}
      (harg : SrcHasType E P Γ k arg (unOpTypes op).1) :
      SrcHasType E P Γ k (.unOp op arg) (unOpTypes op).2

/-- Predicate-context weakening for declarative typing (`P₁ ⊆ P₂`). -/
theorem srcHasType_weaken_preds {E : ClassEnv} {P₁ P₂ : List Pred} {Γ : SrcCtx} {k : Nat}
    {e : SrcExpr} {τ : Ty}
    (h : SrcHasType E P₁ Γ k e τ) (hsub : ∀ p, p ∈ P₁ → p ∈ P₂) :
    SrcHasType E P₂ Γ k e τ := by
  induction h generalizing P₂ with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | var hlook hlen hargs hent =>
    exact .var hlook hlen hargs (entailsList_weaken hsub hent)
  | method hmeth hτ hent =>
    exact .method hmeth hτ (entails_weaken hsub hent)
  | lam harg _ ih => exact .lam harg (ih hsub)
  | app _ _ ihf iha => exact .app (ihf hsub) (iha hsub)
  | letPoly hσ _ _ ihr ihb =>
    refine .letPoly hσ (ihr ?_) (ihb hsub)
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p₀, hp₀, rfl⟩
      exact List.mem_append_left _ (List.mem_map_of_mem (hsub p₀ hp₀))
    · exact List.mem_append_right _ h2
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hsub) (iht hsub) (ihf hsub)
  | pair _ _ iha ihb => exact .pair (iha hsub) (ihb hsub)
  | fst _ ih => exact .fst (ih hsub)
  | snd _ ih => exact .snd (ih hsub)
  | nil hτ => exact .nil hτ
  | cons _ _ ihh iht => exact .cons (ihh hsub) (iht hsub)
  | listRec ha hr _ _ _ ihs ihn ihc =>
    exact .listRec ha hr (ihs hsub) (ihn hsub) (ihc hsub)
  | binOp _ _ ihl ihr => exact .binOp (ihl hsub) (ihr hsub)
  | unOp _ ih => exact .unOp (ih hsub)

/-- Term-context weakening for declarative typing (lookup-preserving extension `Γ₁ ⊑ Γ₂`). -/
theorem srcHasType_weaken_env {E : ClassEnv} {P : List Pred} {Γ₁ Γ₂ : SrcCtx} {k : Nat}
    {e : SrcExpr} {τ : Ty}
    (h : SrcHasType E P Γ₁ k e τ)
    (hsub : ∀ x σ, lookupSrcCtx Γ₁ x = some σ → lookupSrcCtx Γ₂ x = some σ) :
    SrcHasType E P Γ₂ k e τ := by
  induction h generalizing Γ₂ with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | var hlook hlen hargs hent => exact .var (hsub _ _ hlook) hlen hargs hent
  | method hmeth hτ hent => exact .method hmeth hτ hent
  | @lam P Γ k x argTy resTy body harg _ ih =>
    refine .lam harg (ih ?_)
    intro y σ hy
    simp only [lookupSrcCtx] at hy ⊢
    by_cases hxy : (x == y) = true
    · simp only [hxy, ite_true] at hy ⊢; exact hy
    · simp only [hxy, Bool.false_eq_true, ite_false] at hy ⊢; exact hsub y σ hy
  | app _ _ ihf iha => exact .app (ihf hsub) (iha hsub)
  | @letPoly P Γ k x σ rhs body τ hσ _ _ ihr ihb =>
    refine .letPoly hσ (ihr ?_) (ihb ?_)
    · intro y σ' hy
      rw [lookupSrcCtx_lift] at hy ⊢
      cases hl : lookupSrcCtx Γ y with
      | none => simp [hl] at hy
      | some σ₀ =>
        simp only [hl, Option.map_some, Option.some.injEq] at hy
        rw [hsub y σ₀ hl]
        simp [hy]
    · intro y σ' hy
      simp only [lookupSrcCtx] at hy ⊢
      by_cases hxy : (x == y) = true
      · simp only [hxy, ite_true] at hy ⊢; exact hy
      · simp only [hxy, Bool.false_eq_true, ite_false] at hy ⊢; exact hsub y σ' hy
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hsub) (iht hsub) (ihf hsub)
  | pair _ _ iha ihb => exact .pair (iha hsub) (ihb hsub)
  | fst _ ih => exact .fst (ih hsub)
  | snd _ ih => exact .snd (ih hsub)
  | nil hτ => exact .nil hτ
  | cons _ _ ihh iht => exact .cons (ihh hsub) (iht hsub)
  | listRec ha hr _ _ _ ihs ihn ihc =>
    exact .listRec ha hr (ihs hsub) (ihn hsub) (ihc hsub)
  | binOp _ _ ihl ihr => exact .binOp (ihl hsub) (ihr hsub)
  | unOp _ ih => exact .unOp (ih hsub)

/-- Helper: lifting and free-variable substitution commute on `SrcCtx`. -/
theorem liftSrcCtx_applySubst {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n))
    (d : Nat) (Γ : SrcCtx) :
    applySrcCtxSubst θ (liftSrcCtx d Γ) = liftSrcCtx d (applySrcCtxSubst θ Γ) := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, σ⟩
    simp only [applySrcCtxSubst, liftSrcCtx, List.map_cons, List.cons.injEq, Prod.mk.injEq]
    refine ⟨⟨trivial, ?_⟩, ih⟩
    rcases σ with ⟨ar, ⟨ps, ty⟩⟩
    simp only [applySchemeSubst, liftScheme, Scheme.mk.injEq, QualTy.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩
    · rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, applyPredSubst, renPred]
      congr 1
      exact applyTySubst_renBVar hθ (shiftRen ar d) p.ty
    · exact applyTySubst_renBVar hθ (shiftRen ar d) ty

/-- Helper: `binOpTypes` are ground types invariant under `applyTySubst`. -/
theorem applyTySubst_binOpTypes (θ : TySubst) (op : BinOp) :
    applyTySubst θ (binOpTypes op).1 = (binOpTypes op).1 ∧
    applyTySubst θ (binOpTypes op).2.1 = (binOpTypes op).2.1 ∧
    applyTySubst θ (binOpTypes op).2.2 = (binOpTypes op).2.2 := by
  cases op <;> simp [binOpTypes, applyTySubst]

/-- Helper: `unOpTypes` are ground types invariant under `applyTySubst`. -/
theorem applyTySubst_unOpTypes (θ : TySubst) (op : UnOp) :
    applyTySubst θ (unOpTypes op).1 = (unOpTypes op).1 ∧
    applyTySubst θ (unOpTypes op).2 = (unOpTypes op).2 := by
  cases op <;> simp [unOpTypes, applyTySubst]

/-- Free type-variable substitution stability for declarative typing (`SrcHasType`). -/
theorem srcHasType_subst_ty {E : ClassEnv} (hwf : WellFormedClassEnv E)
    {θ : TySubst} (hθ : ∀ n, IsMonoTy (θ n))
    {P : List Pred} {Γ : SrcCtx} {k : Nat} {e : SrcExpr} {τ : Ty}
    (h : SrcHasType E P Γ k e τ) :
    SrcHasType E (P.map (applyPredSubst θ)) (applySrcCtxSubst θ Γ) k
      (applySrcSubst θ e) (applyTySubst θ τ) := by
  induction h with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | @var P Γ k x σ args hlook hlen hargs hent =>
    rw [applyTySubst_instTy hθ]
    refine .var (σ := applySchemeSubst θ σ) ?_ (by simpa [applySchemeSubst] using hlen) ?_ ?_
    · rw [lookupSrcCtx_applySubst, hlook]; rfl
    · intro t ht
      rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
      exact tyBVarScoped_applyTySubst hθ (hargs t₀ ht₀)
    · have h1 := entailsList_subst hwf hθ hent
      have hmap : (σ.qual.preds.map (instPred args)).map (applyPredSubst θ) =
          (applySchemeSubst θ σ).qual.preds.map (instPred (args.map (applyTySubst θ))) := by
        simp only [applySchemeSubst, List.map_map]
        apply List.map_congr_left
        intro p _
        exact applyPredSubst_instPred hθ args p
      rwa [hmap] at h1
  | @method P Γ k c m τ mty hmeth hτ hent =>
    have hnotv : HasNoTVar mty := by
      unfold ClassEnv.methodTyOf at hmeth
      cases hfm : E.findMethodWithIdx c m with
      | none => simp [hfm] at hmeth
      | some p =>
        simp only [hfm, Option.map_some, Option.some.injEq] at hmeth
        subst hmeth
        rcases ClassEnv.findMethodWithIdx_spec hfm with ⟨cd, hfc, hget⟩
        have hcd_mem : cd ∈ E.classes := List.mem_of_find?_eq_some hfc
        have hp_mem : (m, p.2) ∈ cd.methods := List.mem_of_getElem? hget
        exact (hwf.methods_wf cd hcd_mem (m, p.2) hp_mem).2
    have heq : applyTySubst θ (instTy [τ] mty) = instTy [applyTySubst θ τ] mty := by
      rw [applyTySubst_instTy hθ, applyTySubst_of_hasNoTVar hnotv]
      rfl
    rw [heq]
    exact .method hmeth (tyBVarScoped_applyTySubst hθ hτ) (entails_subst hwf hθ hent)
  | lam harg _ ih =>
    exact .lam (tyBVarScoped_applyTySubst hθ harg) ih
  | app _ _ ihf iha =>
    exact .app ihf iha
  | @letPoly P Γ k x σ rhs body τ hσ _ _ ihr ihb =>
    refine .letPoly (schemeScoped_applySchemeSubst hθ hσ) ?_ ihb
    have hpreds : (P.map (liftPred σ.arity) ++ σ.qual.preds).map (applyPredSubst θ) =
        (P.map (applyPredSubst θ)).map (liftPred (applySchemeSubst θ σ).arity) ++
          (applySchemeSubst θ σ).qual.preds := by
      rw [List.map_append, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, applyPredSubst, liftPred, applySchemeSubst]
      congr 1
      exact applyTySubst_renBVar hθ (· + σ.arity) p.ty
    rw [hpreds, liftSrcCtx_applySubst hθ] at ihr
    exact ihr
  | ifE _ _ _ ihc iht ihf => exact .ifE ihc iht ihf
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | nil hτ => exact .nil (tyBVarScoped_applyTySubst hθ hτ)
  | cons _ _ ihh iht => exact .cons ihh iht
  | listRec ha hr _ _ _ ihs ihn ihc =>
    exact .listRec (tyBVarScoped_applyTySubst hθ ha) (tyBVarScoped_applyTySubst hθ hr)
      ihs ihn ihc
  | @binOp P Γ k op lhs rhs _ _ ihl ihr =>
    rcases applyTySubst_binOpTypes θ op with ⟨h1, h2, h3⟩
    rw [h3]
    exact .binOp (h1 ▸ ihl) (h2 ▸ ihr)
  | @unOp P Γ k op arg _ ih =>
    rcases applyTySubst_unOpTypes θ op with ⟨h1, h2⟩
    rw [h2]
    exact .unOp (h1 ▸ ih)

/-- Entailment cut on declarative typing: if `P' ⊢_E P` and `E ; P ; Γ ⊢_k e : τ`, then
`E ; P' ; Γ ⊢_k e : τ`. -/
theorem srcHasType_cut_preds {E : ClassEnv} (hwf : WellFormedClassEnv E)
    {P P' : List Pred} {Γ : SrcCtx} {k : Nat} {e : SrcExpr} {τ : Ty}
    (h : SrcHasType E P Γ k e τ) (hcut : EntailsList E P' P) :
    SrcHasType E P' Γ k e τ := by
  induction h generalizing P' with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | var hlook hlen hargs hent =>
    rcases hcut with ⟨dP⟩
    rcases hent with ⟨dQ⟩
    exact .var hlook hlen hargs ⟨entailsListDeriv_cut dP dQ⟩
  | method hmeth hτ hent =>
    exact .method hmeth hτ (entails_cut hcut hent)
  | lam harg _ ih => exact .lam harg (ih hcut)
  | app _ _ ihf iha => exact .app (ihf hcut) (iha hcut)
  | @letPoly P Γ k x σ rhs body τ hσ _ _ ihr ihb =>
    refine .letPoly hσ (ihr ?_) (ihb hcut)
    rcases hcut with ⟨dP⟩
    have hlift : EntailsList E (P'.map (liftPred σ.arity)) (P.map (liftPred σ.arity)) :=
      ⟨entailsListDeriv_ren hwf (· + σ.arity) dP⟩
    have h1 : EntailsList E (P'.map (liftPred σ.arity) ++ σ.qual.preds)
        (P.map (liftPred σ.arity)) :=
      entailsList_weaken (fun p hp => List.mem_append_left _ hp) hlift
    have h2 : EntailsList E (P'.map (liftPred σ.arity) ++ σ.qual.preds) σ.qual.preds := by
      have hself : ∀ (A B : List Pred), EntailsList E (A ++ B) B := by
        intro A B
        have hgo : ∀ (n : Nat) (R : List Pred),
            (∀ j q, R[j]? = some q → (A ++ B)[n + j]? = some q) →
            EntailsListDeriv E (A ++ B) R := by
          intro n R
          induction R generalizing n with
          | nil => intro _; exact .nil
          | cons q qs ihq =>
            intro hm
            refine .cons (.byAssump n q (hm 0 q (by simp))) (ihq (n + 1) ?_)
            intro j q' hj
            have h1 := hm (j + 1) q' (by simpa using hj)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
        exact ⟨hgo A.length B (fun j q hj => by
          rw [List.getElem?_append_right (Nat.le_add_right A.length j)]
          simpa using hj)⟩
      exact hself _ _
    rcases h1 with ⟨d1⟩
    rcases h2 with ⟨d2⟩
    exact ⟨d1.append d2⟩
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hcut) (iht hcut) (ihf hcut)
  | pair _ _ iha ihb => exact .pair (iha hcut) (ihb hcut)
  | fst _ ih => exact .fst (ih hcut)
  | snd _ ih => exact .snd (ih hcut)
  | nil hτ => exact .nil hτ
  | cons _ _ ihh iht => exact .cons (ihh hcut) (iht hcut)
  | listRec ha hr _ _ _ ihs ihn ihc =>
    exact .listRec ha hr (ihs hcut) (ihn hcut) (ihc hcut)
  | binOp _ _ ihl ihr => exact .binOp (ihl hcut) (ihr hcut)
  | unOp _ ih => exact .unOp (ih hcut)

end PNP.WB89QualifiedTypesAndPredCore
