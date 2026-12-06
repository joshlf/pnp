/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Logic.Relation

/-!
# Edinburgh Logical Framework (`LF` / `λΠ`) Core Calculus (`PNP.HHP93DependentLambdaPiCore`)

This module mechanizes the core syntax, capture-avoiding simultaneous substitution algebra,
full `β`-reduction, Takahashi parallel-reduction Church–Rosser confluence, `Π`-injectivity,
and three-level dependent typing judgments of the Edinburgh Logical Framework (`LF`, the
`λΠ`-calculus), introduced by Robert Harper, Furio Honsell, and Gordon Plotkin (*A framework
for defining logics*, *Journal of the ACM* **40**(1):143–184, 1993,
`doi:10.1145/138027.138060`; preliminary version LICS 1987).

## Main Components

1. **Three-Level Stratified Syntax (`Obj`, `Fam`, `Kind`):**
   De Bruijn-indexed object terms (`var`, `constO`, `lam`, `app`), type families (`constF`,
   `piF`, `appF`), and kinds (`type`, `piK`).
2. **Capture-Avoiding Renaming & Simultaneous Substitution (`ren*`, `subst*`):**
   Complete σ-calculus algebraic fusion laws (`ren*_id`, `ren*_comp`, `subst*_id`,
   `subst*_ren*`, `ren*_subst*`, `subst*_comp`) and single-variable substitution laws
   (`subst*0_shift*`, `ren*_subst*0`, `subst*_subst*0`) across all three syntactic levels,
   plus scope invariance for closed terms (`ScopedObj`, `ScopedFam`, `ScopedKind`).
3. **Full `β`-Reduction & Church–Rosser Confluence (`ObjStep`, `FamStep`, `KindStep`):**
   Full reduction inside object abstractions, applications, type-family `Π`-types, family-level
   applications, and kind `Π`-binders, together with Takahashi parallel reduction
   (`ObjPar`, `FamPar`, `KindPar`), complete developments (`devObj`, `devFam`, `devKind`),
   the diamond property, Church–Rosser confluence (`hhp93_confluent`), common-reduct
   characterization of `β`-conversion, and **`Π`-injectivity** (`hhp93_pi_injective`,
   `hhp93_piK_injective`).
4. **Signatures, Contexts, & `λΠ` Typing Judgments (`Sig`, `Ctx`, `ValidCtx`, `ValidKind`,
   `HasKind`, `HasType`, `ValidSig`):**
   Mutually defined Edinburgh `LF` judgments with definitional `β`-conversion at both the
   type-family and kind levels, plus context-validity and scope-scoping invariants ensuring
   that every constant declared in a valid signature has a closed kind/type.

## Prior Art Credit

The `λΠ` logical framework was introduced by Harper, Honsell, and Plotkin (1987, 1993).
Subsequent canonical-forms and hereditary-substitution formulations were developed by
Watkins, Cervesato, Pfenning, and Walker (2002) and Harper and Licata (2007), realized in
systems including Twelf and Beluga, with numerous prior mechanizations of `λΠ`, canonical
`LF`, and Takahashi parallel-reduction confluence in Coq, Agda, Abella, and Lean.
-/

namespace PNP.HHP93DependentLambdaPiCore

/-! ### 1. Three-Level Stratified Syntax -/

mutual
  /-- Object-level terms of Edinburgh `LF` (`λΠ`) using de Bruijn indices for bound variables
  and natural-number identifiers for object constants. -/
  inductive Obj : Type where
    -- Bound object variable (de Bruijn index `0` is innermost binder).
    | var (k : Nat) : Obj
    -- Object constant declared in a signature `Σ`.
    | constO (c : Nat) : Obj
    -- Dependent `λ`-abstraction `λx : ty. body`.
    | lam (ty : Fam) (body : Obj) : Obj
    -- Object application `fn arg`.
    | app (fn arg : Obj) : Obj
    deriving DecidableEq, Repr

  /-- Type-family terms of Edinburgh `LF` (`λΠ`), indexing base families by objects. -/
  inductive Fam : Type where
    -- Base type-family constant `a` declared in a signature `Σ`.
    | constF (a : Nat) : Fam
    -- Dependent function type `Πx : dom. cod`.
    | piF (dom cod : Fam) : Fam
    -- Family-level application `fam arg` (`P M`).
    | appF (fam : Fam) (arg : Obj) : Fam
    deriving DecidableEq, Repr
end

/-- Kind-level terms of Edinburgh `LF` (`λΠ`): the base kind `Type` and dependent kind
products `Πx : dom. cod`. -/
inductive Kind : Type where
  -- Base kind `Type` classifying well-formed types.
  | type : Kind
  -- Dependent kind product `Πx : dom. cod`.
  | piK (dom : Fam) (cod : Kind) : Kind
  deriving DecidableEq, Repr

/-! ### 2. Capture-Avoiding Renaming and Simultaneous Substitution -/

/-- Variable-to-variable renaming map on de Bruijn indices. -/
abbrev Ren : Type := Nat → Nat

/-- Lift a renaming under one binder: variable `0` stays `0`, and `n + 1` maps to `ρ n + 1`. -/
def liftRen (ρ : Ren) : Ren
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Lifting the identity renaming yields the identity renaming. -/
theorem liftRen_id : liftRen id = id := by
  funext n
  cases n <;> rfl

/-- Lifting commutes with renaming composition. -/
theorem liftRen_comp (ρ₁ ρ₂ : Ren) : liftRen (ρ₁ ∘ ρ₂) = liftRen ρ₁ ∘ liftRen ρ₂ := by
  funext n
  cases n <;> rfl

/-- `liftRen` respects pointwise extensionality. -/
theorem liftRen_ext {ρ₁ ρ₂ : Ren} (h : ∀ n, ρ₁ n = ρ₂ n) : ∀ n, liftRen ρ₁ n = liftRen ρ₂ n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (h n)

mutual
  /-- Apply a capture-avoiding renaming `ρ` to an object term. -/
  def renObj (ρ : Ren) : Obj → Obj
    | .var k => .var (ρ k)
    | .constO c => .constO c
    | .lam A M => .lam (renFam ρ A) (renObj (liftRen ρ) M)
    | .app M N => .app (renObj ρ M) (renObj ρ N)

  /-- Apply a capture-avoiding renaming `ρ` to a type family. -/
  def renFam (ρ : Ren) : Fam → Fam
    | .constF a => .constF a
    | .piF A B => .piF (renFam ρ A) (renFam (liftRen ρ) B)
    | .appF P M => .appF (renFam ρ P) (renObj ρ M)
end

/-- Apply a capture-avoiding renaming `ρ` to a kind. -/
def renKind (ρ : Ren) : Kind → Kind
  | .type => .type
  | .piK A K => .piK (renFam ρ A) (renKind (liftRen ρ) K)

/-- Shift all free variables in an object up by `1` (weakening under one binder). -/
abbrev shiftObj : Obj → Obj := renObj Nat.succ

/-- Shift all free variables in a type family up by `1` (weakening under one binder). -/
abbrev shiftFam : Fam → Fam := renFam Nat.succ

/-- Shift all free variables in a kind up by `1` (weakening under one binder). -/
abbrev shiftKind : Kind → Kind := renKind Nat.succ

mutual
  /-- Extensionality of object renaming. -/
  theorem renObj_ext {ρ₁ ρ₂ : Ren} (h : ∀ n, ρ₁ n = ρ₂ n) :
      ∀ M : Obj, renObj ρ₁ M = renObj ρ₂ M
    | .var k => congrArg Obj.var (h k)
    | .constO _ => rfl
    | .lam A M => by
        simp only [renObj, renFam_ext h A, renObj_ext (liftRen_ext h) M]
    | .app M N => by
        simp only [renObj, renObj_ext h M, renObj_ext h N]

  /-- Extensionality of type-family renaming. -/
  theorem renFam_ext {ρ₁ ρ₂ : Ren} (h : ∀ n, ρ₁ n = ρ₂ n) :
      ∀ A : Fam, renFam ρ₁ A = renFam ρ₂ A
    | .constF _ => rfl
    | .piF A B => by
        simp only [renFam, renFam_ext h A, renFam_ext (liftRen_ext h) B]
    | .appF P M => by
        simp only [renFam, renFam_ext h P, renObj_ext h M]
end

/-- Extensionality of kind renaming. -/
theorem renKind_ext {ρ₁ ρ₂ : Ren} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ K : Kind, renKind ρ₁ K = renKind ρ₂ K
  | .type => rfl
  | .piK A K => by
      simp only [renKind, renFam_ext h A, renKind_ext (liftRen_ext h) K]

mutual
  /-- Identity renaming leaves every object unchanged. -/
  theorem renObj_id : ∀ M : Obj, renObj id M = M
    | .var _ => rfl
    | .constO _ => rfl
    | .lam A M => by
        simp only [renObj, liftRen_id, renFam_id A, renObj_id M]
    | .app M N => by
        simp only [renObj, renObj_id M, renObj_id N]

  /-- Identity renaming leaves every type family unchanged. -/
  theorem renFam_id : ∀ A : Fam, renFam id A = A
    | .constF _ => rfl
    | .piF A B => by
        simp only [renFam, liftRen_id, renFam_id A, renFam_id B]
    | .appF P M => by
        simp only [renFam, renFam_id P, renObj_id M]
end

/-- Identity renaming leaves every kind unchanged. -/
theorem renKind_id : ∀ K : Kind, renKind id K = K
  | .type => rfl
  | .piK A K => by
      simp only [renKind, liftRen_id, renFam_id A, renKind_id K]

mutual
  /-- Composition law for object renaming. -/
  theorem renObj_comp (ρ₁ ρ₂ : Ren) :
      ∀ M : Obj, renObj ρ₁ (renObj ρ₂ M) = renObj (ρ₁ ∘ ρ₂) M
    | .var _ => rfl
    | .constO _ => rfl
    | .lam A M => by
        simp only [renObj, renFam_comp ρ₁ ρ₂ A, renObj_comp (liftRen ρ₁) (liftRen ρ₂) M,
          liftRen_comp]
    | .app M N => by
        simp only [renObj, renObj_comp ρ₁ ρ₂ M, renObj_comp ρ₁ ρ₂ N]

  /-- Composition law for type-family renaming. -/
  theorem renFam_comp (ρ₁ ρ₂ : Ren) :
      ∀ A : Fam, renFam ρ₁ (renFam ρ₂ A) = renFam (ρ₁ ∘ ρ₂) A
    | .constF _ => rfl
    | .piF A B => by
        simp only [renFam, renFam_comp ρ₁ ρ₂ A, renFam_comp (liftRen ρ₁) (liftRen ρ₂) B,
          liftRen_comp]
    | .appF P M => by
        simp only [renFam, renFam_comp ρ₁ ρ₂ P, renObj_comp ρ₁ ρ₂ M]
end

/-- Composition law for kind renaming. -/
theorem renKind_comp (ρ₁ ρ₂ : Ren) :
    ∀ K : Kind, renKind ρ₁ (renKind ρ₂ K) = renKind (ρ₁ ∘ ρ₂) K
  | .type => rfl
  | .piK A K => by
      simp only [renKind, renFam_comp ρ₁ ρ₂ A, renKind_comp (liftRen ρ₁) (liftRen ρ₂) K,
        liftRen_comp]

/-- Simultaneous substitution mapping de Bruijn indices to object terms. -/
abbrev Subst : Type := Nat → Obj

/-- Lift a simultaneous substitution under one binder. -/
def liftSubst (σ : Subst) : Subst
  | 0 => .var 0
  | n + 1 => shiftObj (σ n)

/-- Lifting the variable-identity substitution yields the variable-identity substitution. -/
theorem liftSubst_id : liftSubst Obj.var = Obj.var := by
  funext n
  cases n <;> rfl

/-- `liftSubst` respects pointwise extensionality. -/
theorem liftSubst_ext {σ₁ σ₂ : Subst} (h : ∀ n, σ₁ n = σ₂ n) :
    ∀ n, liftSubst σ₁ n = liftSubst σ₂ n
  | 0 => rfl
  | n + 1 => congrArg shiftObj (h n)

mutual
  /-- Apply a simultaneous substitution `σ` to an object term. -/
  def substObj (σ : Subst) : Obj → Obj
    | .var k => σ k
    | .constO c => .constO c
    | .lam A M => .lam (substFam σ A) (substObj (liftSubst σ) M)
    | .app M N => .app (substObj σ M) (substObj σ N)

  /-- Apply a simultaneous substitution `σ` to a type family. -/
  def substFam (σ : Subst) : Fam → Fam
    | .constF a => .constF a
    | .piF A B => .piF (substFam σ A) (substFam (liftSubst σ) B)
    | .appF P M => .appF (substFam σ P) (substObj σ M)
end

/-- Apply a simultaneous substitution `σ` to a kind. -/
def substKind (σ : Subst) : Kind → Kind
  | .type => .type
  | .piK A K => .piK (substFam σ A) (substKind (liftSubst σ) K)

/-- Single-variable substitution map substituting `N` for index `0` and shifting all higher
indices down by `1`. -/
def subst0 (N : Obj) : Subst
  | 0 => N
  | n + 1 => .var n

/-- Substitute `N` for de Bruijn index `0` in object `M` (`M[N/x]`). -/
abbrev substObj0 (M N : Obj) : Obj := substObj (subst0 N) M

/-- Substitute `N` for de Bruijn index `0` in type family `A` (`A[N/x]`). -/
abbrev substFam0 (A : Fam) (N : Obj) : Fam := substFam (subst0 N) A

/-- Substitute `N` for de Bruijn index `0` in kind `K` (`K[N/x]`). -/
abbrev substKind0 (K : Kind) (N : Obj) : Kind := substKind (subst0 N) K

mutual
  /-- Extensionality of object substitution. -/
  theorem substObj_ext {σ₁ σ₂ : Subst} (h : ∀ n, σ₁ n = σ₂ n) :
      ∀ M : Obj, substObj σ₁ M = substObj σ₂ M
    | .var k => h k
    | .constO _ => rfl
    | .lam A M => by
        simp only [substObj, substFam_ext h A, substObj_ext (liftSubst_ext h) M]
    | .app M N => by
        simp only [substObj, substObj_ext h M, substObj_ext h N]

  /-- Extensionality of type-family substitution. -/
  theorem substFam_ext {σ₁ σ₂ : Subst} (h : ∀ n, σ₁ n = σ₂ n) :
      ∀ A : Fam, substFam σ₁ A = substFam σ₂ A
    | .constF _ => rfl
    | .piF A B => by
        simp only [substFam, substFam_ext h A, substFam_ext (liftSubst_ext h) B]
    | .appF P M => by
        simp only [substFam, substFam_ext h P, substObj_ext h M]
end

/-- Extensionality of kind substitution. -/
theorem substKind_ext {σ₁ σ₂ : Subst} (h : ∀ n, σ₁ n = σ₂ n) :
    ∀ K : Kind, substKind σ₁ K = substKind σ₂ K
  | .type => rfl
  | .piK A K => by
      simp only [substKind, substFam_ext h A, substKind_ext (liftSubst_ext h) K]

mutual
  /-- Identity substitution leaves every object unchanged. -/
  theorem substObj_id : ∀ M : Obj, substObj Obj.var M = M
    | .var _ => rfl
    | .constO _ => rfl
    | .lam A M => by
        simp only [substObj, liftSubst_id, substFam_id A, substObj_id M]
    | .app M N => by
        simp only [substObj, substObj_id M, substObj_id N]

  /-- Identity substitution leaves every type family unchanged. -/
  theorem substFam_id : ∀ A : Fam, substFam Obj.var A = A
    | .constF _ => rfl
    | .piF A B => by
        simp only [substFam, liftSubst_id, substFam_id A, substFam_id B]
    | .appF P M => by
        simp only [substFam, substFam_id P, substObj_id M]
end

/-- Identity substitution leaves every kind unchanged. -/
theorem substKind_id : ∀ K : Kind, substKind Obj.var K = K
  | .type => rfl
  | .piK A K => by
      simp only [substKind, liftSubst_id, substFam_id A, substKind_id K]

/-- Lifting commutes with composing a substitution after a renaming. -/
theorem liftSubst_comp_liftRen (σ : Subst) (ρ : Ren) :
    ∀ n, liftSubst σ (liftRen ρ n) = liftSubst (σ ∘ ρ) n
  | 0 => rfl
  | _ + 1 => rfl

mutual
  /-- Fusion of simultaneous substitution after renaming on objects. -/
  theorem substObj_renObj (σ : Subst) (ρ : Ren) :
      ∀ M : Obj, substObj σ (renObj ρ M) = substObj (σ ∘ ρ) M
    | .var _ => rfl
    | .constO _ => rfl
    | .lam A M => by
        simp only [renObj, substObj, substFam_renFam σ ρ A,
          substObj_renObj (liftSubst σ) (liftRen ρ) M]
        congr 1
        exact substObj_ext (liftSubst_comp_liftRen σ ρ) M
    | .app M N => by
        simp only [renObj, substObj, substObj_renObj σ ρ M, substObj_renObj σ ρ N]

  /-- Fusion of simultaneous substitution after renaming on type families. -/
  theorem substFam_renFam (σ : Subst) (ρ : Ren) :
      ∀ A : Fam, substFam σ (renFam ρ A) = substFam (σ ∘ ρ) A
    | .constF _ => rfl
    | .piF A B => by
        simp only [renFam, substFam, substFam_renFam σ ρ A,
          substFam_renFam (liftSubst σ) (liftRen ρ) B]
        congr 1
        exact substFam_ext (liftSubst_comp_liftRen σ ρ) B
    | .appF P M => by
        simp only [renFam, substFam, substFam_renFam σ ρ P, substObj_renObj σ ρ M]
end

/-- Fusion of simultaneous substitution after renaming on kinds. -/
theorem substKind_renKind (σ : Subst) (ρ : Ren) :
    ∀ K : Kind, substKind σ (renKind ρ K) = substKind (σ ∘ ρ) K
  | .type => rfl
  | .piK A K => by
      simp only [renKind, substKind, substFam_renFam σ ρ A,
        substKind_renKind (liftSubst σ) (liftRen ρ) K]
      congr 1
      exact substKind_ext (liftSubst_comp_liftRen σ ρ) K

/-- Lifting commutes with composing a renaming after a substitution. -/
theorem liftRen_comp_liftSubst (ρ : Ren) (σ : Subst) :
    ∀ n, renObj (liftRen ρ) (liftSubst σ n) = liftSubst (renObj ρ ∘ σ) n
  | 0 => rfl
  | n + 1 => by
      simp only [liftSubst, shiftObj, renObj_comp, Function.comp]
      exact renObj_ext (fun _ => rfl) (σ n)

mutual
  /-- Fusion of renaming after simultaneous substitution on objects. -/
  theorem renObj_substObj (ρ : Ren) (σ : Subst) :
      ∀ M : Obj, renObj ρ (substObj σ M) = substObj (renObj ρ ∘ σ) M
    | .var _ => rfl
    | .constO _ => rfl
    | .lam A M => by
        simp only [substObj, renObj, renFam_substFam ρ σ A,
          renObj_substObj (liftRen ρ) (liftSubst σ) M]
        congr 1
        exact substObj_ext (liftRen_comp_liftSubst ρ σ) M
    | .app M N => by
        simp only [substObj, renObj, renObj_substObj ρ σ M, renObj_substObj ρ σ N]

  /-- Fusion of renaming after simultaneous substitution on type families. -/
  theorem renFam_substFam (ρ : Ren) (σ : Subst) :
      ∀ A : Fam, renFam ρ (substFam σ A) = substFam (renObj ρ ∘ σ) A
    | .constF _ => rfl
    | .piF A B => by
        simp only [substFam, renFam, renFam_substFam ρ σ A,
          renFam_substFam (liftRen ρ) (liftSubst σ) B]
        congr 1
        exact substFam_ext (liftRen_comp_liftSubst ρ σ) B
    | .appF P M => by
        simp only [substFam, renFam, renFam_substFam ρ σ P, renObj_substObj ρ σ M]
end

/-- Fusion of renaming after simultaneous substitution on kinds. -/
theorem renKind_substKind (ρ : Ren) (σ : Subst) :
    ∀ K : Kind, renKind ρ (substKind σ K) = substKind (renObj ρ ∘ σ) K
  | .type => rfl
  | .piK A K => by
      simp only [substKind, renKind, renFam_substFam ρ σ A,
        renKind_substKind (liftRen ρ) (liftSubst σ) K]
      congr 1
      exact substKind_ext (liftRen_comp_liftSubst ρ σ) K

/-- Lifting commutes with simultaneous substitution composition. -/
theorem liftSubst_comp (τ σ : Subst) :
    ∀ n, substObj (liftSubst τ) (liftSubst σ n) = liftSubst (substObj τ ∘ σ) n
  | 0 => rfl
  | n + 1 => by
      simp only [liftSubst, shiftObj, substObj_renObj, renObj_substObj, Function.comp]
      rfl

mutual
  /-- Associativity / composition law for simultaneous substitution on objects. -/
  theorem substObj_comp (τ σ : Subst) :
      ∀ M : Obj, substObj τ (substObj σ M) = substObj (substObj τ ∘ σ) M
    | .var _ => rfl
    | .constO _ => rfl
    | .lam A M => by
        simp only [substObj, substFam_comp τ σ A, substObj_comp (liftSubst τ) (liftSubst σ) M]
        congr 1
        exact substObj_ext (liftSubst_comp τ σ) M
    | .app M N => by
        simp only [substObj, substObj_comp τ σ M, substObj_comp τ σ N]

  /-- Associativity / composition law for simultaneous substitution on type families. -/
  theorem substFam_comp (τ σ : Subst) :
      ∀ A : Fam, substFam τ (substFam σ A) = substFam (substObj τ ∘ σ) A
    | .constF _ => rfl
    | .piF A B => by
        simp only [substFam, substFam_comp τ σ A, substFam_comp (liftSubst τ) (liftSubst σ) B]
        congr 1
        exact substFam_ext (liftSubst_comp τ σ) B
    | .appF P M => by
        simp only [substFam, substFam_comp τ σ P, substObj_comp τ σ M]
end

/-- Associativity / composition law for simultaneous substitution on kinds. -/
theorem substKind_comp (τ σ : Subst) :
    ∀ K : Kind, substKind τ (substKind σ K) = substKind (substObj τ ∘ σ) K
  | .type => rfl
  | .piK A K => by
      simp only [substKind, substFam_comp τ σ A, substKind_comp (liftSubst τ) (liftSubst σ) K]
      congr 1
      exact substKind_ext (liftSubst_comp τ σ) K

/-! #### Derived Single-Substitution and Shifting Identities -/

/-- Substituting into a shifted object cancels the shift. -/
theorem substObj0_shiftObj (M N : Obj) : substObj0 (shiftObj M) N = M := by
  rw [substObj0, shiftObj, substObj_renObj]
  exact substObj_id M

/-- Substituting into a shifted type family cancels the shift. -/
theorem substFam0_shiftFam (A : Fam) (N : Obj) : substFam0 (shiftFam A) N = A := by
  rw [substFam0, shiftFam, substFam_renFam]
  exact substFam_id A

/-- Substituting into a shifted kind cancels the shift. -/
theorem substKind0_shiftKind (K : Kind) (N : Obj) : substKind0 (shiftKind K) N = K := by
  rw [substKind0, shiftKind, substKind_renKind]
  exact substKind_id K

/-- Renaming distributes over single-variable substitution on objects. -/
theorem renObj_substObj0 (ρ : Ren) (M N : Obj) :
    renObj ρ (substObj0 M N) = substObj0 (renObj (liftRen ρ) M) (renObj ρ N) := by
  rw [substObj0, substObj0, renObj_substObj, substObj_renObj]
  apply substObj_ext
  intro n
  cases n <;> rfl

/-- Renaming distributes over single-variable substitution on type families. -/
theorem renFam_substFam0 (ρ : Ren) (A : Fam) (N : Obj) :
    renFam ρ (substFam0 A N) = substFam0 (renFam (liftRen ρ) A) (renObj ρ N) := by
  rw [substFam0, substFam0, renFam_substFam, substFam_renFam]
  apply substFam_ext
  intro n
  cases n <;> rfl

/-- Renaming distributes over single-variable substitution on kinds. -/
theorem renKind_substKind0 (ρ : Ren) (K : Kind) (N : Obj) :
    renKind ρ (substKind0 K N) = substKind0 (renKind (liftRen ρ) K) (renObj ρ N) := by
  rw [substKind0, substKind0, renKind_substKind, substKind_renKind]
  apply substKind_ext
  intro n
  cases n <;> rfl

/-- Simultaneous substitution distributes over single-variable substitution on objects. -/
theorem substObj_substObj0 (σ : Subst) (M N : Obj) :
    substObj σ (substObj0 M N) = substObj0 (substObj (liftSubst σ) M) (substObj σ N) := by
  rw [substObj0, substObj0, substObj_comp, substObj_comp]
  apply substObj_ext
  intro n
  cases n with
  | zero => rfl
  | succ k =>
      simp only [Function.comp, subst0, liftSubst]
      exact (substObj0_shiftObj (σ k) (substObj σ N)).symm

/-- Simultaneous substitution distributes over single-variable substitution on type families. -/
theorem substFam_substFam0 (σ : Subst) (A : Fam) (N : Obj) :
    substFam σ (substFam0 A N) = substFam0 (substFam (liftSubst σ) A) (substObj σ N) := by
  rw [substFam0, substFam0, substFam_comp, substFam_comp]
  apply substFam_ext
  intro n
  cases n with
  | zero => rfl
  | succ k =>
      simp only [Function.comp, subst0, liftSubst]
      exact (substObj0_shiftObj (σ k) (substObj σ N)).symm

/-- Simultaneous substitution distributes over single-variable substitution on kinds. -/
theorem substKind_substKind0 (σ : Subst) (K : Kind) (N : Obj) :
    substKind σ (substKind0 K N) = substKind0 (substKind (liftSubst σ) K) (substObj σ N) := by
  rw [substKind0, substKind0, substKind_comp, substKind_comp]
  apply substKind_ext
  intro n
  cases n with
  | zero => rfl
  | succ k =>
      simp only [Function.comp, subst0, liftSubst]
      exact (substObj0_shiftObj (σ k) (substObj σ N)).symm

/-- Lifting a renaming commutes with shifting objects. -/
theorem renObj_liftRen_shift (ρ : Ren) (M : Obj) :
    renObj (liftRen ρ) (shiftObj M) = shiftObj (renObj ρ M) := by
  dsimp only [shiftObj]
  rw [renObj_comp, renObj_comp]
  rfl

/-- Lifting a renaming commutes with shifting type families. -/
theorem renFam_liftRen_shift (ρ : Ren) (A : Fam) :
    renFam (liftRen ρ) (shiftFam A) = shiftFam (renFam ρ A) := by
  dsimp only [shiftFam]
  rw [renFam_comp, renFam_comp]
  rfl

/-- Lifting a substitution commutes with shifting type families. -/
theorem substFam_liftSubst_shift (σ : Subst) (A : Fam) :
    substFam (liftSubst σ) (shiftFam A) = shiftFam (substFam σ A) := by
  dsimp only [shiftFam]
  rw [substFam_renFam, renFam_substFam]
  rfl

/-! ### 3. De Bruijn Scoping and Closedness Invariance -/

mutual
  /-- All free de Bruijn variables in object `M` are strictly less than `n`. -/
  def ScopedObj (n : Nat) : Obj → Prop
    | .var k => k < n
    | .constO _ => True
    | .lam A M => ScopedFam n A ∧ ScopedObj (n + 1) M
    | .app M N => ScopedObj n M ∧ ScopedObj n N

  /-- All free de Bruijn variables in type family `A` are strictly less than `n`. -/
  def ScopedFam (n : Nat) : Fam → Prop
    | .constF _ => True
    | .piF A B => ScopedFam n A ∧ ScopedFam (n + 1) B
    | .appF P M => ScopedFam n P ∧ ScopedObj n M
end

/-- All free de Bruijn variables in kind `K` are strictly less than `n`. -/
def ScopedKind (n : Nat) : Kind → Prop
  | .type => True
  | .piK A K => ScopedFam n A ∧ ScopedKind (n + 1) K

mutual
  /-- Renamings that agree on `{0, ..., n-1}` agree on every `n`-scoped object. -/
  theorem renObj_eq_of_scoped {n : Nat} {ρ₁ ρ₂ : Ren} (h : ∀ k < n, ρ₁ k = ρ₂ k) :
      ∀ {M : Obj}, ScopedObj n M → renObj ρ₁ M = renObj ρ₂ M
    | .var k, hk => congrArg Obj.var (h k hk)
    | .constO _, _ => rfl
    | .lam A M, ⟨hA, hM⟩ => by
        simp only [renObj, renFam_eq_of_scoped h hA]
        congr 1
        refine renObj_eq_of_scoped (fun k hk => ?_) hM
        cases k with
        | zero => rfl
        | succ j => exact congrArg Nat.succ (h j (Nat.lt_of_succ_lt_succ hk))
    | .app M N, ⟨hM, hN⟩ => by
        simp only [renObj, renObj_eq_of_scoped h hM, renObj_eq_of_scoped h hN]

  /-- Renamings that agree on `{0, ..., n-1}` agree on every `n`-scoped type family. -/
  theorem renFam_eq_of_scoped {n : Nat} {ρ₁ ρ₂ : Ren} (h : ∀ k < n, ρ₁ k = ρ₂ k) :
      ∀ {A : Fam}, ScopedFam n A → renFam ρ₁ A = renFam ρ₂ A
    | .constF _, _ => rfl
    | .piF A B, ⟨hA, hB⟩ => by
        simp only [renFam, renFam_eq_of_scoped h hA]
        congr 1
        refine renFam_eq_of_scoped (fun k hk => ?_) hB
        cases k with
        | zero => rfl
        | succ j => exact congrArg Nat.succ (h j (Nat.lt_of_succ_lt_succ hk))
    | .appF P M, ⟨hP, hM⟩ => by
        simp only [renFam, renFam_eq_of_scoped h hP, renObj_eq_of_scoped h hM]
end

/-- Renamings that agree on `{0, ..., n-1}` agree on every `n`-scoped kind. -/
theorem renKind_eq_of_scoped {n : Nat} {ρ₁ ρ₂ : Ren} (h : ∀ k < n, ρ₁ k = ρ₂ k) :
    ∀ {K : Kind}, ScopedKind n K → renKind ρ₁ K = renKind ρ₂ K
  | .type, _ => rfl
  | .piK A K, ⟨hA, hK⟩ => by
      simp only [renKind, renFam_eq_of_scoped h hA]
      congr 1
      refine renKind_eq_of_scoped (fun k hk => ?_) hK
      cases k with
      | zero => rfl
      | succ j => exact congrArg Nat.succ (h j (Nat.lt_of_succ_lt_succ hk))

mutual
  /-- Substitutions that agree on `{0, ..., n-1}` agree on every `n`-scoped object. -/
  theorem substObj_eq_of_scoped {n : Nat} {σ₁ σ₂ : Subst} (h : ∀ k < n, σ₁ k = σ₂ k) :
      ∀ {M : Obj}, ScopedObj n M → substObj σ₁ M = substObj σ₂ M
    | .var k, hk => h k hk
    | .constO _, _ => rfl
    | .lam A M, ⟨hA, hM⟩ => by
        simp only [substObj, substFam_eq_of_scoped h hA]
        congr 1
        refine substObj_eq_of_scoped (fun k hk => ?_) hM
        cases k with
        | zero => rfl
        | succ j => exact congrArg shiftObj (h j (Nat.lt_of_succ_lt_succ hk))
    | .app M N, ⟨hM, hN⟩ => by
        simp only [substObj, substObj_eq_of_scoped h hM, substObj_eq_of_scoped h hN]

  /-- Substitutions that agree on `{0, ..., n-1}` agree on every `n`-scoped type family. -/
  theorem substFam_eq_of_scoped {n : Nat} {σ₁ σ₂ : Subst} (h : ∀ k < n, σ₁ k = σ₂ k) :
      ∀ {A : Fam}, ScopedFam n A → substFam σ₁ A = substFam σ₂ A
    | .constF _, _ => rfl
    | .piF A B, ⟨hA, hB⟩ => by
        simp only [substFam, substFam_eq_of_scoped h hA]
        congr 1
        refine substFam_eq_of_scoped (fun k hk => ?_) hB
        cases k with
        | zero => rfl
        | succ j => exact congrArg shiftObj (h j (Nat.lt_of_succ_lt_succ hk))
    | .appF P M, ⟨hP, hM⟩ => by
        simp only [substFam, substFam_eq_of_scoped h hP, substObj_eq_of_scoped h hM]
end

/-- Substitutions that agree on `{0, ..., n-1}` agree on every `n`-scoped kind. -/
theorem substKind_eq_of_scoped {n : Nat} {σ₁ σ₂ : Subst} (h : ∀ k < n, σ₁ k = σ₂ k) :
    ∀ {K : Kind}, ScopedKind n K → substKind σ₁ K = substKind σ₂ K
  | .type, _ => rfl
  | .piK A K, ⟨hA, hK⟩ => by
      simp only [substKind, substFam_eq_of_scoped h hA]
      congr 1
      refine substKind_eq_of_scoped (fun k hk => ?_) hK
      cases k with
      | zero => rfl
      | succ j => exact congrArg shiftObj (h j (Nat.lt_of_succ_lt_succ hk))

/-- Every closed (`0`-scoped) type family is invariant under arbitrary renaming. -/
theorem renFam_of_scoped_zero {A : Fam} (hA : ScopedFam 0 A) (ρ : Ren) :
    renFam ρ A = A := by
  calc renFam ρ A = renFam id A := renFam_eq_of_scoped (fun _ hk => absurd hk (Nat.not_lt_zero _)) hA
    _ = A := renFam_id A

/-- Every closed (`0`-scoped) kind is invariant under arbitrary renaming. -/
theorem renKind_of_scoped_zero {K : Kind} (hK : ScopedKind 0 K) (ρ : Ren) :
    renKind ρ K = K := by
  calc renKind ρ K = renKind id K :=
        renKind_eq_of_scoped (fun _ hk => absurd hk (Nat.not_lt_zero _)) hK
    _ = K := renKind_id K

/-- Every closed (`0`-scoped) type family is invariant under arbitrary substitution. -/
theorem substFam_of_scoped_zero {A : Fam} (hA : ScopedFam 0 A) (σ : Subst) :
    substFam σ A = A := by
  calc substFam σ A = substFam Obj.var A :=
        substFam_eq_of_scoped (fun _ hk => absurd hk (Nat.not_lt_zero _)) hA
    _ = A := substFam_id A

/-- Every closed (`0`-scoped) kind is invariant under arbitrary substitution. -/
theorem substKind_of_scoped_zero {K : Kind} (hK : ScopedKind 0 K) (σ : Subst) :
    substKind σ K = K := by
  calc substKind σ K = substKind Obj.var K :=
        substKind_eq_of_scoped (fun _ hk => absurd hk (Nat.not_lt_zero _)) hK
    _ = K := substKind_id K

/-! ### 4. Full `β`-Reduction Across Objects, Type Families, and Kinds -/

mutual
  /-- One-step full `β`-reduction on `LF` objects. -/
  inductive ObjStep : Obj → Obj → Prop where
    -- Top-level `β`-contraction `(λx : A. M) N →_β M[N/x]`.
    | beta (A : Fam) (M N : Obj) : ObjStep (.app (.lam A M) N) (substObj0 M N)
    -- Reduction inside a `λ`-abstraction's domain type annotation.
    | lamTy {A A' : Fam} (M : Obj) : FamStep A A' → ObjStep (.lam A M) (.lam A' M)
    -- Reduction inside a `λ`-abstraction's body.
    | lamBody (A : Fam) {M M' : Obj} : ObjStep M M' → ObjStep (.lam A M) (.lam A M')
    -- Reduction in the function position of an application.
    | appL {M M' : Obj} (N : Obj) : ObjStep M M' → ObjStep (.app M N) (.app M' N)
    -- Reduction in the argument position of an application.
    | appR (M : Obj) {N N' : Obj} : ObjStep N N' → ObjStep (.app M N) (.app M N')

  /-- One-step full `β`-reduction on `LF` type families. -/
  inductive FamStep : Fam → Fam → Prop where
    -- Reduction in the domain of a dependent product `Πx : A. B`.
    | piDom {A A' : Fam} (B : Fam) : FamStep A A' → FamStep (.piF A B) (.piF A' B)
    -- Reduction in the codomain of a dependent product `Πx : A. B`.
    | piCod (A : Fam) {B B' : Fam} : FamStep B B' → FamStep (.piF A B) (.piF A B')
    -- Reduction in the family position of a family application `P M`.
    | appFL {P P' : Fam} (M : Obj) : FamStep P P' → FamStep (.appF P M) (.appF P' M)
    -- Reduction in the object argument of a family application `P M`.
    | appFR (P : Fam) {M M' : Obj} : ObjStep M M' → FamStep (.appF P M) (.appF P M')
end

/-- One-step full `β`-reduction on `LF` kinds. -/
inductive KindStep : Kind → Kind → Prop where
  -- Reduction in the domain of a kind product `Πx : A. K`.
  | piKDom {A A' : Fam} (K : Kind) : FamStep A A' → KindStep (.piK A K) (.piK A' K)
  -- Reduction in the codomain of a kind product `Πx : A. K`.
  | piKCod (A : Fam) {K K' : Kind} : KindStep K K' → KindStep (.piK A K) (.piK A K')

/-- Reflexive-transitive closure of object `β`-reduction (`→_β*`). -/
abbrev ObjSteps : Obj → Obj → Prop := Relation.ReflTransGen ObjStep

/-- Reflexive-transitive closure of type-family `β`-reduction (`→_β*`). -/
abbrev FamSteps : Fam → Fam → Prop := Relation.ReflTransGen FamStep

/-- Reflexive-transitive closure of kind `β`-reduction (`→_β*`). -/
abbrev KindSteps : Kind → Kind → Prop := Relation.ReflTransGen KindStep

/-- Definitional `β`-conversion on objects (`≡_β`). -/
abbrev ObjConv : Obj → Obj → Prop := Relation.EqvGen ObjStep

/-- Definitional `β`-conversion on type families (`≡_β`). -/
abbrev FamConv : Fam → Fam → Prop := Relation.EqvGen FamStep

/-- Definitional `β`-conversion on kinds (`≡_β`). -/
abbrev KindConv : Kind → Kind → Prop := Relation.EqvGen KindStep

/-- Predicate asserting that an object `M` has no `β`-redexes (`β`-normal form). -/
def IsBetaNormalObj (M : Obj) : Prop := ∀ M', ¬ ObjStep M M'

/-- Congruence of `ObjSteps` under `lam` in the domain type. -/
theorem objSteps_lamTy {A A' : Fam} (M : Obj) (h : FamSteps A A') :
    ObjSteps (.lam A M) (.lam A' M) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.lamTy M hstep)

/-- Congruence of `ObjSteps` under `lam` in the body. -/
theorem objSteps_lamBody (A : Fam) {M M' : Obj} (h : ObjSteps M M') :
    ObjSteps (.lam A M) (.lam A M') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.lamBody A hstep)

/-- Combined congruence of `ObjSteps` under `lam`. -/
theorem objSteps_lam {A A' : Fam} {M M' : Obj} (hA : FamSteps A A') (hM : ObjSteps M M') :
    ObjSteps (.lam A M) (.lam A' M') :=
  (objSteps_lamTy M hA).trans (objSteps_lamBody A' hM)

/-- Congruence of `ObjSteps` in the function position of `app`. -/
theorem objSteps_appL {M M' : Obj} (N : Obj) (h : ObjSteps M M') :
    ObjSteps (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.appL N hstep)

/-- Congruence of `ObjSteps` in the argument position of `app`. -/
theorem objSteps_appR (M : Obj) {N N' : Obj} (h : ObjSteps N N') :
    ObjSteps (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.appR M hstep)

/-- Combined congruence of `ObjSteps` under `app`. -/
theorem objSteps_app {M M' N N' : Obj} (hM : ObjSteps M M') (hN : ObjSteps N N') :
    ObjSteps (.app M N) (.app M' N') :=
  (objSteps_appL N hM).trans (objSteps_appR M' hN)

/-- Congruence of `FamSteps` in the domain of `piF`. -/
theorem famSteps_piDom {A A' : Fam} (B : Fam) (h : FamSteps A A') :
    FamSteps (.piF A B) (.piF A' B) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.piDom B hstep)

/-- Congruence of `FamSteps` in the codomain of `piF`. -/
theorem famSteps_piCod (A : Fam) {B B' : Fam} (h : FamSteps B B') :
    FamSteps (.piF A B) (.piF A B') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.piCod A hstep)

/-- Combined congruence of `FamSteps` under `piF`. -/
theorem famSteps_piF {A A' B B' : Fam} (hA : FamSteps A A') (hB : FamSteps B B') :
    FamSteps (.piF A B) (.piF A' B') :=
  (famSteps_piDom B hA).trans (famSteps_piCod A' hB)

/-- Congruence of `FamSteps` in the family position of `appF`. -/
theorem famSteps_appFL {P P' : Fam} (M : Obj) (h : FamSteps P P') :
    FamSteps (.appF P M) (.appF P' M) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.appFL M hstep)

/-- Congruence of `FamSteps` in the object argument of `appF`. -/
theorem famSteps_appFR (P : Fam) {M M' : Obj} (h : ObjSteps M M') :
    FamSteps (.appF P M) (.appF P M') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.appFR P hstep)

/-- Combined congruence of `FamSteps` under `appF`. -/
theorem famSteps_appF {P P' : Fam} {M M' : Obj} (hP : FamSteps P P') (hM : ObjSteps M M') :
    FamSteps (.appF P M) (.appF P' M') :=
  (famSteps_appFL M hP).trans (famSteps_appFR P' hM)

/-- Congruence of `KindSteps` in the domain of `piK`. -/
theorem kindSteps_piKDom {A A' : Fam} (K : Kind) (h : FamSteps A A') :
    KindSteps (.piK A K) (.piK A' K) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.piKDom K hstep)

/-- Congruence of `KindSteps` in the codomain of `piK`. -/
theorem kindSteps_piKCod (A : Fam) {K K' : Kind} (h : KindSteps K K') :
    KindSteps (.piK A K) (.piK A K') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.piKCod A hstep)

/-- Combined congruence of `KindSteps` under `piK`. -/
theorem kindSteps_piK {A A' : Fam} {K K' : Kind} (hA : FamSteps A A') (hK : KindSteps K K') :
    KindSteps (.piK A K) (.piK A' K') :=
  (kindSteps_piKDom K hA).trans (kindSteps_piKCod A' hK)

/-- Every multi-step object reduction induces definitional `β`-conversion. -/
theorem objConv_of_steps {M N : Obj} (h : ObjSteps M N) : ObjConv M N := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)

/-- Every multi-step type-family reduction induces definitional `β`-conversion. -/
theorem famConv_of_steps {A B : Fam} (h : FamSteps A B) : FamConv A B := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)

/-- Every multi-step kind reduction induces definitional `β`-conversion. -/
theorem kindConv_of_steps {K₁ K₂ : Kind} (h : KindSteps K₁ K₂) : KindConv K₁ K₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)

/-! ### 5. Takahashi Parallel Reduction, Complete Developments, and Church–Rosser Confluence -/

mutual
  /-- Takahashi parallel `β`-reduction on `LF` objects. -/
  inductive ObjPar : Obj → Obj → Prop where
    -- Reflexive variable step.
    | var (k : Nat) : ObjPar (.var k) (.var k)
    -- Reflexive object constant step.
    | constO (c : Nat) : ObjPar (.constO c) (.constO c)
    -- Parallel reduction inside `λ`-abstraction.
    | lam {A A' : Fam} {M M' : Obj} :
        FamPar A A' → ObjPar M M' → ObjPar (.lam A M) (.lam A' M')
    -- Parallel reduction inside application.
    | app {M M' N N' : Obj} :
        ObjPar M M' → ObjPar N N' → ObjPar (.app M N) (.app M' N')
    -- Parallel `β`-contraction `(λx : A. M) N ⇒ M'[N'/x]`.
    | beta {A : Fam} {M M' N N' : Obj} :
        ObjPar M M' → ObjPar N N' → ObjPar (.app (.lam A M) N) (substObj0 M' N')

  /-- Takahashi parallel `β`-reduction on `LF` type families. -/
  inductive FamPar : Fam → Fam → Prop where
    -- Reflexive base type-family constant step.
    | constF (a : Nat) : FamPar (.constF a) (.constF a)
    -- Parallel reduction inside `Πx : A. B`.
    | piF {A A' B B' : Fam} :
        FamPar A A' → FamPar B B' → FamPar (.piF A B) (.piF A' B')
    -- Parallel reduction inside family application `P M`.
    | appF {P P' : Fam} {M M' : Obj} :
        FamPar P P' → ObjPar M M' → FamPar (.appF P M) (.appF P' M')
end

/-- Takahashi parallel `β`-reduction on `LF` kinds. -/
inductive KindPar : Kind → Kind → Prop where
  -- Reflexive `Type` step.
  | type : KindPar .type .type
  -- Parallel reduction inside `Πx : A. K`.
  | piK {A A' : Fam} {K K' : Kind} :
      FamPar A A' → KindPar K K' → KindPar (.piK A K) (.piK A' K')

mutual
  /-- Parallel reduction on objects is reflexive. -/
  theorem objPar_refl : ∀ M : Obj, ObjPar M M
    | .var k => .var k
    | .constO c => .constO c
    | .lam A M => .lam (famPar_refl A) (objPar_refl M)
    | .app M N => .app (objPar_refl M) (objPar_refl N)

  /-- Parallel reduction on type families is reflexive. -/
  theorem famPar_refl : ∀ A : Fam, FamPar A A
    | .constF a => .constF a
    | .piF A B => .piF (famPar_refl A) (famPar_refl B)
    | .appF P M => .appF (famPar_refl P) (objPar_refl M)
end

/-- Parallel reduction on kinds is reflexive. -/
theorem kindPar_refl : ∀ K : Kind, KindPar K K
  | .type => .type
  | .piK A K => .piK (famPar_refl A) (kindPar_refl K)

mutual
  /-- One-step object `β`-reduction implies parallel reduction. -/
  theorem objPar_of_step {M M' : Obj} (h : ObjStep M M') : ObjPar M M' := by
    cases h with
    | beta A M N => exact .beta (objPar_refl M) (objPar_refl N)
    | lamTy M hA => exact .lam (famPar_of_step hA) (objPar_refl M)
    | lamBody A hM => exact .lam (famPar_refl A) (objPar_of_step hM)
    | appL N hM => exact .app (objPar_of_step hM) (objPar_refl N)
    | appR M hN => exact .app (objPar_refl M) (objPar_of_step hN)

  /-- One-step type-family `β`-reduction implies parallel reduction. -/
  theorem famPar_of_step {A A' : Fam} (h : FamStep A A') : FamPar A A' := by
    cases h with
    | piDom B hA => exact .piF (famPar_of_step hA) (famPar_refl B)
    | piCod A hB => exact .piF (famPar_refl A) (famPar_of_step hB)
    | appFL M hP => exact .appF (famPar_of_step hP) (objPar_refl M)
    | appFR P hM => exact .appF (famPar_refl P) (objPar_of_step hM)
end

/-- One-step kind `β`-reduction implies parallel reduction. -/
theorem kindPar_of_step {K K' : Kind} (h : KindStep K K') : KindPar K K' := by
  induction h with
  | piKDom K hA => exact .piK (famPar_of_step hA) (kindPar_refl K)
  | piKCod A _ ih => exact .piK (famPar_refl A) ih

mutual
  /-- Parallel object reduction is contained in multi-step `β`-reduction. -/
  theorem objSteps_of_par {M M' : Obj} (h : ObjPar M M') : ObjSteps M M' := by
    cases h with
    | var _ => exact .refl
    | constO _ => exact .refl
    | lam hA hM => exact objSteps_lam (famSteps_of_par hA) (objSteps_of_par hM)
    | app hM hN => exact objSteps_app (objSteps_of_par hM) (objSteps_of_par hN)
    | @beta A M₀ M' N₀ N' hM hN =>
        have h1 : ObjSteps (.app (.lam A M₀) N₀) (.app (.lam A M') N') :=
          objSteps_app (objSteps_lamBody A (objSteps_of_par hM)) (objSteps_of_par hN)
        exact .tail h1 (.beta A M' N')

  /-- Parallel type-family reduction is contained in multi-step `β`-reduction. -/
  theorem famSteps_of_par {A A' : Fam} (h : FamPar A A') : FamSteps A A' := by
    cases h with
    | constF _ => exact .refl
    | piF hA hB => exact famSteps_piF (famSteps_of_par hA) (famSteps_of_par hB)
    | appF hP hM => exact famSteps_appF (famSteps_of_par hP) (objSteps_of_par hM)
end

/-- Parallel kind reduction is contained in multi-step `β`-reduction. -/
theorem kindSteps_of_par {K K' : Kind} (h : KindPar K K') : KindSteps K K' := by
  induction h with
  | type => exact .refl
  | piK hA _ ih => exact kindSteps_piK (famSteps_of_par hA) ih

mutual
  /-- Parallel object reduction is stable under renaming. -/
  theorem objPar_ren {M M' : Obj} (ρ : Ren) (h : ObjPar M M') :
      ObjPar (renObj ρ M) (renObj ρ M') := by
    cases h with
    | var k => exact .var (ρ k)
    | constO c => exact .constO c
    | lam hA hM => exact .lam (famPar_ren ρ hA) (objPar_ren (liftRen ρ) hM)
    | app hM hN => exact .app (objPar_ren ρ hM) (objPar_ren ρ hN)
    | @beta A M₀ M₁ N₀ N₁ hM hN =>
        rw [renObj_substObj0]
        exact .beta (objPar_ren (liftRen ρ) hM) (objPar_ren ρ hN)

  /-- Parallel type-family reduction is stable under renaming. -/
  theorem famPar_ren {A A' : Fam} (ρ : Ren) (h : FamPar A A') :
      FamPar (renFam ρ A) (renFam ρ A') := by
    cases h with
    | constF a => exact .constF a
    | piF hA hB => exact .piF (famPar_ren ρ hA) (famPar_ren (liftRen ρ) hB)
    | appF hP hM => exact .appF (famPar_ren ρ hP) (objPar_ren ρ hM)
end

/-- Parallel kind reduction is stable under renaming. -/
theorem kindPar_ren {K K' : Kind} (ρ : Ren) (h : KindPar K K') :
    KindPar (renKind ρ K) (renKind ρ K') := by
  induction h generalizing ρ with
  | type => exact .type
  | piK hA _ ih => exact .piK (famPar_ren ρ hA) (ih (liftRen ρ))

/-- Pointwise parallel reduction lifts under a binder. -/
theorem liftSubst_par {σ σ' : Subst} (h : ∀ n, ObjPar (σ n) (σ' n)) :
    ∀ n, ObjPar (liftSubst σ n) (liftSubst σ' n)
  | 0 => .var 0
  | n + 1 => objPar_ren Nat.succ (h n)

mutual
  /-- Parallel object reduction is stable under simultaneous parallel substitution. -/
  theorem objPar_subst {M M' : Obj} {σ σ' : Subst}
      (hM : ObjPar M M') (hσ : ∀ n, ObjPar (σ n) (σ' n)) :
      ObjPar (substObj σ M) (substObj σ' M') := by
    cases hM with
    | var k => exact hσ k
    | constO c => exact .constO c
    | lam hA hB =>
        exact .lam (famPar_subst hA hσ) (objPar_subst hB (liftSubst_par hσ))
    | app hF hN =>
        exact .app (objPar_subst hF hσ) (objPar_subst hN hσ)
    | @beta A M₀ M₁ N₀ N₁ hBody hArg =>
        rw [substObj_substObj0]
        exact .beta (objPar_subst hBody (liftSubst_par hσ)) (objPar_subst hArg hσ)

  /-- Parallel type-family reduction is stable under simultaneous parallel substitution. -/
  theorem famPar_subst {A A' : Fam} {σ σ' : Subst}
      (hA : FamPar A A') (hσ : ∀ n, ObjPar (σ n) (σ' n)) :
      FamPar (substFam σ A) (substFam σ' A') := by
    cases hA with
    | constF a => exact .constF a
    | piF hDom hCod =>
        exact .piF (famPar_subst hDom hσ) (famPar_subst hCod (liftSubst_par hσ))
    | appF hP hM =>
        exact .appF (famPar_subst hP hσ) (objPar_subst hM hσ)
end

/-- Parallel kind reduction is stable under simultaneous parallel substitution. -/
theorem kindPar_subst {K K' : Kind} {σ σ' : Subst}
    (hK : KindPar K K') (hσ : ∀ n, ObjPar (σ n) (σ' n)) :
    KindPar (substKind σ K) (substKind σ' K') := by
  induction hK generalizing σ σ' with
  | type => exact .type
  | piK hA _ ih => exact .piK (famPar_subst hA hσ) (ih (liftSubst_par hσ))

/-- Parallel reduction is stable under single-variable substitution. -/
theorem objPar_subst0 {M M' N N' : Obj} (hM : ObjPar M M') (hN : ObjPar N N') :
    ObjPar (substObj0 M N) (substObj0 M' N') := by
  apply objPar_subst hM
  intro n
  cases n with
  | zero => exact hN
  | succ k => exact .var k

/-- Parallel type-family reduction is stable under single-variable substitution. -/
theorem famPar_subst0 {A A' : Fam} {N N' : Obj} (hA : FamPar A A') (hN : ObjPar N N') :
    FamPar (substFam0 A N) (substFam0 A' N') := by
  apply famPar_subst hA
  intro n
  cases n with
  | zero => exact hN
  | succ k => exact .var k

/-- Parallel kind reduction is stable under single-variable substitution. -/
theorem kindPar_subst0 {K K' : Kind} {N N' : Obj} (hK : KindPar K K') (hN : ObjPar N N') :
    KindPar (substKind0 K N) (substKind0 K' N') := by
  apply kindPar_subst hK
  intro n
  cases n with
  | zero => exact hN
  | succ k => exact .var k

mutual
  /-- Takahashi complete development on objects: simultaneously contracts every `β`-redex
  present in the input term. -/
  def devObj : Obj → Obj
    | .var k => .var k
    | .constO c => .constO c
    | .lam A M => .lam (devFam A) (devObj M)
    | .app (.lam _ M) N => substObj0 (devObj M) (devObj N)
    | .app M N => .app (devObj M) (devObj N)

  /-- Takahashi complete development on type families. -/
  def devFam : Fam → Fam
    | .constF a => .constF a
    | .piF A B => .piF (devFam A) (devFam B)
    | .appF P M => .appF (devFam P) (devObj M)
end

/-- Takahashi complete development on kinds. -/
def devKind : Kind → Kind
  | .type => .type
  | .piK A K => .piK (devFam A) (devKind K)

mutual
  /-- Takahashi triangle property on objects: every one-step parallel reduct reduces in one
  parallel step to the complete development `devObj M`. -/
  theorem objPar_devObj {M M' : Obj} (h : ObjPar M M') : ObjPar M' (devObj M) := by
    cases h with
    | var k => exact .var k
    | constO c => exact .constO c
    | lam hA hM => exact .lam (famPar_devFam hA) (objPar_devObj hM)
    | @beta A M₀ M₁ N₀ N₁ hM hN =>
        exact objPar_subst0 (objPar_devObj hM) (objPar_devObj hN)
    | @app M₀ M₁ N₀ N₁ hM hN =>
        cases hM with
        | lam hA hBody =>
            exact .beta (objPar_devObj hBody) (objPar_devObj hN)
        | var k => exact .app (.var k) (objPar_devObj hN)
        | constO c => exact .app (.constO c) (objPar_devObj hN)
        | app hF hX => exact .app (objPar_devObj (.app hF hX)) (objPar_devObj hN)
        | beta hBody hX => exact .app (objPar_devObj (.beta hBody hX)) (objPar_devObj hN)

  /-- Takahashi triangle property on type families. -/
  theorem famPar_devFam {A A' : Fam} (h : FamPar A A') : FamPar A' (devFam A) := by
    cases h with
    | constF a => exact .constF a
    | piF hA hB => exact .piF (famPar_devFam hA) (famPar_devFam hB)
    | appF hP hM => exact .appF (famPar_devFam hP) (objPar_devObj hM)
end

/-- Takahashi triangle property on kinds. -/
theorem kindPar_devKind {K K' : Kind} (h : KindPar K K') : KindPar K' (devKind K) := by
  induction h with
  | type => exact .type
  | piK hA _ ih => exact .piK (famPar_devFam hA) ih

/-- Diamond property for parallel reduction on objects. -/
theorem objPar_diamond {M M₁ M₂ : Obj} (h₁ : ObjPar M M₁) (h₂ : ObjPar M M₂) :
    ∃ M₃, ObjPar M₁ M₃ ∧ ObjPar M₂ M₃ :=
  ⟨devObj M, objPar_devObj h₁, objPar_devObj h₂⟩

/-- Diamond property for parallel reduction on type families. -/
theorem famPar_diamond {A A₁ A₂ : Fam} (h₁ : FamPar A A₁) (h₂ : FamPar A A₂) :
    ∃ A₃, FamPar A₁ A₃ ∧ FamPar A₂ A₃ :=
  ⟨devFam A, famPar_devFam h₁, famPar_devFam h₂⟩

/-- Diamond property for parallel reduction on kinds. -/
theorem kindPar_diamond {K K₁ K₂ : Kind} (h₁ : KindPar K K₁) (h₂ : KindPar K K₂) :
    ∃ K₃, KindPar K₁ K₃ ∧ KindPar K₂ K₃ :=
  ⟨devKind K, kindPar_devKind h₁, kindPar_devKind h₂⟩

/-- Abstract strip lemma: any relation satisfying the diamond property has confluent
reflexive-transitive closure. -/
theorem confluent_of_diamond {α : Type} {R : α → α → Prop}
    (hdiam : ∀ {a b c}, R a b → R a c → ∃ d, R b d ∧ R c d) :
    ∀ {a b c}, Relation.ReflTransGen R a b → Relation.ReflTransGen R a c →
      ∃ d, Relation.ReflTransGen R b d ∧ Relation.ReflTransGen R c d := by
  have hstrip : ∀ {a b c}, R a b → Relation.ReflTransGen R a c →
      ∃ d, Relation.ReflTransGen R b d ∧ R c d := by
    intro a b c hab hac
    induction hac generalizing b with
    | refl => exact ⟨b, .refl, hab⟩
    | tail _ hxy ih =>
        rcases ih hab with ⟨d₁, hbd₁, hxd₁⟩
        rcases hdiam hxd₁ hxy with ⟨d₂, hd₁d₂, hyd₂⟩
        exact ⟨d₂, .tail hbd₁ hd₁d₂, hyd₂⟩
  intro a b c hab hac
  induction hab generalizing c with
  | refl => exact ⟨c, hac, .refl⟩
  | tail _ hxy ih =>
      rcases ih hac with ⟨d₁, hxd₁, hcd₁⟩
      rcases hstrip hxy hxd₁ with ⟨d₂, hyd₂, hd₁d₂⟩
      exact ⟨d₂, hyd₂, .tail hcd₁ hd₁d₂⟩

/-- Equivalence between `ObjSteps` and reflexive-transitive parallel reduction `ObjPar*`. -/
theorem objSteps_iff_parSteps {M N : Obj} :
    ObjSteps M N ↔ Relation.ReflTransGen ObjPar M N := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (objPar_of_step hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hpar ih => exact ih.trans (objSteps_of_par hpar)

/-- Equivalence between `FamSteps` and reflexive-transitive parallel reduction `FamPar*`. -/
theorem famSteps_iff_parSteps {A B : Fam} :
    FamSteps A B ↔ Relation.ReflTransGen FamPar A B := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (famPar_of_step hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hpar ih => exact ih.trans (famSteps_of_par hpar)

/-- Equivalence between `KindSteps` and reflexive-transitive parallel reduction `KindPar*`. -/
theorem kindSteps_iff_parSteps {K₁ K₂ : Kind} :
    KindSteps K₁ K₂ ↔ Relation.ReflTransGen KindPar K₁ K₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (kindPar_of_step hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hpar ih => exact ih.trans (kindSteps_of_par hpar)

/-- **Church–Rosser Confluence for `LF` Objects:** multi-step `β`-reduction on objects is
confluent. -/
theorem hhp93_obj_confluent {M M₁ M₂ : Obj} (h₁ : ObjSteps M M₁) (h₂ : ObjSteps M M₂) :
    ∃ M₃, ObjSteps M₁ M₃ ∧ ObjSteps M₂ M₃ := by
  rcases confluent_of_diamond objPar_diamond (objSteps_iff_parSteps.mp h₁)
      (objSteps_iff_parSteps.mp h₂) with ⟨M₃, hm₁, hm₂⟩
  exact ⟨M₃, objSteps_iff_parSteps.mpr hm₁, objSteps_iff_parSteps.mpr hm₂⟩

/-- **Church–Rosser Confluence for `LF` Type Families:** multi-step `β`-reduction on type
families is confluent. -/
theorem hhp93_fam_confluent {A A₁ A₂ : Fam} (h₁ : FamSteps A A₁) (h₂ : FamSteps A A₂) :
    ∃ A₃, FamSteps A₁ A₃ ∧ FamSteps A₂ A₃ := by
  rcases confluent_of_diamond famPar_diamond (famSteps_iff_parSteps.mp h₁)
      (famSteps_iff_parSteps.mp h₂) with ⟨A₃, ha₁, ha₂⟩
  exact ⟨A₃, famSteps_iff_parSteps.mpr ha₁, famSteps_iff_parSteps.mpr ha₂⟩

/-- **Church–Rosser Confluence for `LF` Kinds:** multi-step `β`-reduction on kinds is
confluent. -/
theorem hhp93_kind_confluent {K K₁ K₂ : Kind} (h₁ : KindSteps K K₁) (h₂ : KindSteps K K₂) :
    ∃ K₃, KindSteps K₁ K₃ ∧ KindSteps K₂ K₃ := by
  rcases confluent_of_diamond kindPar_diamond (kindSteps_iff_parSteps.mp h₁)
      (kindSteps_iff_parSteps.mp h₂) with ⟨K₃, hk₁, hk₂⟩
  exact ⟨K₃, kindSteps_iff_parSteps.mpr hk₁, kindSteps_iff_parSteps.mpr hk₂⟩

/-- **Combined Church–Rosser Confluence across all three `LF` (`λΠ`) levels**
(HHP93 §2.2, Theorem 2.1). -/
theorem hhp93_confluent :
    (∀ {M M₁ M₂ : Obj}, ObjSteps M M₁ → ObjSteps M M₂ →
      ∃ M₃, ObjSteps M₁ M₃ ∧ ObjSteps M₂ M₃) ∧
    (∀ {A A₁ A₂ : Fam}, FamSteps A A₁ → FamSteps A A₂ →
      ∃ A₃, FamSteps A₁ A₃ ∧ FamSteps A₂ A₃) ∧
    (∀ {K K₁ K₂ : Kind}, KindSteps K K₁ → KindSteps K K₂ →
      ∃ K₃, KindSteps K₁ K₃ ∧ KindSteps K₂ K₃) :=
  ⟨hhp93_obj_confluent, hhp93_fam_confluent, hhp93_kind_confluent⟩

/-- Abstract Church–Rosser property: for any confluent relation, its equivalence closure
coincides with joinability. -/
theorem eqvGen_iff_joinable_of_confluent {α : Type} {R : α → α → Prop}
    (hconf : ∀ {a b c}, Relation.ReflTransGen R a b → Relation.ReflTransGen R a c →
      ∃ d, Relation.ReflTransGen R b d ∧ Relation.ReflTransGen R c d) {x y : α} :
    Relation.EqvGen R x y ↔ ∃ z, Relation.ReflTransGen R x z ∧ Relation.ReflTransGen R y z := by
  constructor
  · intro h
    induction h with
    | rel _ _ hr => exact ⟨_, .single hr, .refl⟩
    | refl a => exact ⟨a, .refl, .refl⟩
    | symm _ _ _ ih =>
        rcases ih with ⟨z, hz1, hz2⟩
        exact ⟨z, hz2, hz1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
        rcases ih1 with ⟨z1, hx1, hy1⟩
        rcases ih2 with ⟨z2, hy2, hz2⟩
        rcases hconf hy1 hy2 with ⟨w, h1w, h2w⟩
        exact ⟨w, hx1.trans h1w, hz2.trans h2w⟩
  · rintro ⟨z, hxz, hyz⟩
    have toEqv : ∀ {a b}, Relation.ReflTransGen R a b → Relation.EqvGen R a b := by
      intro a b hab
      induction hab with
      | refl => exact .refl _
      | tail _ hr ih => exact .trans _ _ _ ih (.rel _ _ hr)
    exact .trans _ _ _ (toEqv hxz) (.symm _ _ (toEqv hyz))

/-- Common-reduct characterization of object `β`-conversion. -/
theorem objConv_iff_joinable {M N : Obj} :
    ObjConv M N ↔ ∃ P, ObjSteps M P ∧ ObjSteps N P :=
  eqvGen_iff_joinable_of_confluent hhp93_obj_confluent

/-- Common-reduct characterization of type-family `β`-conversion. -/
theorem famConv_iff_joinable {A B : Fam} :
    FamConv A B ↔ ∃ C, FamSteps A C ∧ FamSteps B C :=
  eqvGen_iff_joinable_of_confluent hhp93_fam_confluent

/-- Common-reduct characterization of kind `β`-conversion. -/
theorem kindConv_iff_joinable {K₁ K₂ : Kind} :
    KindConv K₁ K₂ ↔ ∃ K₃, KindSteps K₁ K₃ ∧ KindSteps K₂ K₃ :=
  eqvGen_iff_joinable_of_confluent hhp93_kind_confluent

/-! ### 6. Structural Inversion Under Reduction and `Π`-Injectivity -/

/-- Multi-step reduction preserves the `piF` head constructor of a type family. -/
theorem famSteps_piF_inv {A B C : Fam} (h : FamSteps (.piF A B) C) :
    ∃ A' B', C = .piF A' B' ∧ FamSteps A A' ∧ FamSteps B B' := by
  generalize hsrc : Fam.piF A B = X at h
  induction h generalizing A B with
  | refl => exact ⟨A, B, hsrc.symm, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih hsrc with ⟨A₁, B₁, rfl, hA₁, hB₁⟩
      cases hstep with
      | piDom _ hA' => exact ⟨_, B₁, rfl, .tail hA₁ hA', hB₁⟩
      | piCod _ hB' => exact ⟨A₁, _, rfl, hA₁, .tail hB₁ hB'⟩

/-- Multi-step reduction fixes every base type-family constant `constF a`. -/
theorem famSteps_constF_inv {a : Nat} {C : Fam} (h : FamSteps (.constF a) C) :
    C = .constF a := by
  have aux : ∀ {X Y : Fam}, FamSteps X Y → X = .constF a → Y = .constF a := by
    intro X Y hXY
    induction hXY with
    | refl => intro hX; exact hX
    | tail _ hstep ih =>
        intro hX
        rw [ih hX] at hstep
        cases hstep
  exact aux h rfl

/-- Multi-step reduction preserves the `appF` head constructor of a type family. -/
theorem famSteps_appF_inv {P : Fam} {M : Obj} {C : Fam} (h : FamSteps (.appF P M) C) :
    ∃ P' M', C = .appF P' M' ∧ FamSteps P P' ∧ ObjSteps M M' := by
  generalize hsrc : Fam.appF P M = X at h
  induction h generalizing P M with
  | refl => exact ⟨P, M, hsrc.symm, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih hsrc with ⟨P₁, M₁, rfl, hP₁, hM₁⟩
      cases hstep with
      | appFL _ hP' => exact ⟨_, M₁, rfl, .tail hP₁ hP', hM₁⟩
      | appFR _ hM' => exact ⟨P₁, _, rfl, hP₁, .tail hM₁ hM'⟩

/-- Multi-step reduction fixes the base kind `Kind.type`. -/
theorem kindSteps_type_inv {K : Kind} (h : KindSteps .type K) : K = .type := by
  have aux : ∀ {X Y : Kind}, KindSteps X Y → X = .type → Y = .type := by
    intro X Y hXY
    induction hXY with
    | refl => intro hX; exact hX
    | tail _ hstep ih =>
        intro hX
        rw [ih hX] at hstep
        cases hstep
  exact aux h rfl

/-- Multi-step reduction preserves the `piK` head constructor of a kind. -/
theorem kindSteps_piK_inv {A : Fam} {K K' : Kind} (h : KindSteps (.piK A K) K') :
    ∃ A' K₁, K' = .piK A' K₁ ∧ FamSteps A A' ∧ KindSteps K K₁ := by
  generalize hsrc : Kind.piK A K = X at h
  induction h generalizing A K with
  | refl => exact ⟨A, K, hsrc.symm, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih hsrc with ⟨A₁, K₁, rfl, hA₁, hK₁⟩
      cases hstep with
      | piKDom _ hA' => exact ⟨_, K₁, rfl, .tail hA₁ hA', hK₁⟩
      | piKCod _ hK' => exact ⟨A₁, _, rfl, hA₁, .tail hK₁ hK'⟩

/-- **`Π`-Injectivity for Type Families (`hhp93_pi_injective`):**
If `Πx : A₁. B₁ ≡_β Πx : A₂. B₂`, then `A₁ ≡_β A₂` and `B₁ ≡_β B₂`. -/
theorem hhp93_pi_injective {A₁ B₁ A₂ B₂ : Fam}
    (h : FamConv (.piF A₁ B₁) (.piF A₂ B₂)) :
    FamConv A₁ A₂ ∧ FamConv B₁ B₂ := by
  rcases famConv_iff_joinable.mp h with ⟨C, h₁, h₂⟩
  rcases famSteps_piF_inv h₁ with ⟨A₁', B₁', rfl, hA₁, hB₁⟩
  rcases famSteps_piF_inv h₂ with ⟨A₂', B₂', hEq, hA₂, hB₂⟩
  injection hEq with hAEq hBEq
  subst hAEq
  subst hBEq
  exact ⟨famConv_iff_joinable.mpr ⟨A₁', hA₁, hA₂⟩,
         famConv_iff_joinable.mpr ⟨B₁', hB₁, hB₂⟩⟩

/-- **`Π`-Injectivity for Kinds (`hhp93_piK_injective`):**
If `Πx : A₁. K₁ ≡_β Πx : A₂. K₂`, then `A₁ ≡_β A₂` and `K₁ ≡_β K₂`. -/
theorem hhp93_piK_injective {A₁ A₂ : Fam} {K₁ K₂ : Kind}
    (h : KindConv (.piK A₁ K₁) (.piK A₂ K₂)) :
    FamConv A₁ A₂ ∧ KindConv K₁ K₂ := by
  rcases kindConv_iff_joinable.mp h with ⟨K₃, h₁, h₂⟩
  rcases kindSteps_piK_inv h₁ with ⟨A₁', K₁', rfl, hA₁, hK₁⟩
  rcases kindSteps_piK_inv h₂ with ⟨A₂', K₂', hEq, hA₂, hK₂⟩
  injection hEq with hAEq hKEq
  subst hAEq
  subst hKEq
  exact ⟨famConv_iff_joinable.mpr ⟨A₁', hA₁, hA₂⟩,
         kindConv_iff_joinable.mpr ⟨K₁', hK₁, hK₂⟩⟩

/-- Distinct base type-family constants are never `β`-convertible. -/
theorem famConv_constF_inj {a₁ a₂ : Nat} (h : FamConv (.constF a₁) (.constF a₂)) :
    a₁ = a₂ := by
  rcases famConv_iff_joinable.mp h with ⟨C, h₁, h₂⟩
  have h1 := famSteps_constF_inv h₁
  have h2 := famSteps_constF_inv h₂
  rw [h1] at h2
  injection h2

/-- A base type-family constant is never `β`-convertible to a `Π`-type. -/
theorem not_famConv_constF_piF (a : Nat) (A B : Fam) :
    ¬ FamConv (.constF a) (.piF A B) := by
  intro h
  rcases famConv_iff_joinable.mp h with ⟨C, h₁, h₂⟩
  have h1 := famSteps_constF_inv h₁
  rcases famSteps_piF_inv h₂ with ⟨_, _, h2, _, _⟩
  rw [h1] at h2
  cases h2

/-- A family application is never `β`-convertible to a `Π`-type. -/
theorem not_famConv_appF_piF (P : Fam) (M : Obj) (A B : Fam) :
    ¬ FamConv (.appF P M) (.piF A B) := by
  intro h
  rcases famConv_iff_joinable.mp h with ⟨C, h₁, h₂⟩
  rcases famSteps_appF_inv h₁ with ⟨_, _, h1, _, _⟩
  rcases famSteps_piF_inv h₂ with ⟨_, _, h2, _, _⟩
  rw [h1] at h2
  cases h2

/-- The base kind `Type` is never `β`-convertible to a kind product `Πx : A. K`. -/
theorem not_kindConv_type_piK (A : Fam) (K : Kind) :
    ¬ KindConv .type (.piK A K) := by
  intro h
  rcases kindConv_iff_joinable.mp h with ⟨K₃, h₁, h₂⟩
  have h1 := kindSteps_type_inv h₁
  rcases kindSteps_piK_inv h₂ with ⟨_, _, h2, _, _⟩
  rw [h1] at h2
  cases h2

/-! ### 7. Congruence, Renaming, and Substitution Stability of `β`-Conversion -/

/-- Multi-step object reduction is stable under renaming. -/
theorem objSteps_ren {M N : Obj} (ρ : Ren) (h : ObjSteps M N) :
    ObjSteps (renObj ρ M) (renObj ρ N) := by
  have hpar := objSteps_iff_parSteps.mp h
  clear h
  apply objSteps_iff_parSteps.mpr
  induction hpar with
  | refl => exact .refl
  | tail _ hp ih => exact .tail ih (objPar_ren ρ hp)

/-- Multi-step type-family reduction is stable under renaming. -/
theorem famSteps_ren {A B : Fam} (ρ : Ren) (h : FamSteps A B) :
    FamSteps (renFam ρ A) (renFam ρ B) := by
  have hpar := famSteps_iff_parSteps.mp h
  clear h
  apply famSteps_iff_parSteps.mpr
  induction hpar with
  | refl => exact .refl
  | tail _ hp ih => exact .tail ih (famPar_ren ρ hp)

/-- Multi-step kind reduction is stable under renaming. -/
theorem kindSteps_ren {K₁ K₂ : Kind} (ρ : Ren) (h : KindSteps K₁ K₂) :
    KindSteps (renKind ρ K₁) (renKind ρ K₂) := by
  have hpar := kindSteps_iff_parSteps.mp h
  clear h
  apply kindSteps_iff_parSteps.mpr
  induction hpar with
  | refl => exact .refl
  | tail _ hp ih => exact .tail ih (kindPar_ren ρ hp)

/-- Multi-step object reduction is stable under simultaneous substitution. -/
theorem objSteps_subst {M N : Obj} (σ : Subst) (h : ObjSteps M N) :
    ObjSteps (substObj σ M) (substObj σ N) := by
  have hpar := objSteps_iff_parSteps.mp h
  clear h
  apply objSteps_iff_parSteps.mpr
  induction hpar with
  | refl => exact .refl
  | tail _ hp ih => exact .tail ih (objPar_subst hp (fun n => objPar_refl (σ n)))

/-- Multi-step type-family reduction is stable under simultaneous substitution. -/
theorem famSteps_subst {A B : Fam} (σ : Subst) (h : FamSteps A B) :
    FamSteps (substFam σ A) (substFam σ B) := by
  have hpar := famSteps_iff_parSteps.mp h
  clear h
  apply famSteps_iff_parSteps.mpr
  induction hpar with
  | refl => exact .refl
  | tail _ hp ih => exact .tail ih (famPar_subst hp (fun n => objPar_refl (σ n)))

/-- Multi-step kind reduction is stable under simultaneous substitution. -/
theorem kindSteps_subst {K₁ K₂ : Kind} (σ : Subst) (h : KindSteps K₁ K₂) :
    KindSteps (substKind σ K₁) (substKind σ K₂) := by
  have hpar := kindSteps_iff_parSteps.mp h
  clear h
  apply kindSteps_iff_parSteps.mpr
  induction hpar with
  | refl => exact .refl
  | tail _ hp ih => exact .tail ih (kindPar_subst hp (fun n => objPar_refl (σ n)))

/-- Multi-step type-family reduction is stable under single-variable substitution in the
argument position. -/
theorem famSteps_subst0_arg (A : Fam) {N N' : Obj} (h : ObjSteps N N') :
    FamSteps (substFam0 A N) (substFam0 A N') := by
  have hpar := objSteps_iff_parSteps.mp h
  clear h
  apply famSteps_iff_parSteps.mpr
  induction hpar with
  | refl => exact .refl
  | tail _ hp ih => exact .tail ih (famPar_subst0 (famPar_refl A) hp)

/-- Multi-step kind reduction is stable under single-variable substitution in the argument
position. -/
theorem kindSteps_subst0_arg (K : Kind) {N N' : Obj} (h : ObjSteps N N') :
    KindSteps (substKind0 K N) (substKind0 K N') := by
  have hpar := objSteps_iff_parSteps.mp h
  clear h
  apply kindSteps_iff_parSteps.mpr
  induction hpar with
  | refl => exact .refl
  | tail _ hp ih => exact .tail ih (kindPar_subst0 (kindPar_refl K) hp)

/-- Type-family `β`-conversion is stable under renaming. -/
theorem famConv_ren {A B : Fam} (ρ : Ren) (h : FamConv A B) :
    FamConv (renFam ρ A) (renFam ρ B) := by
  rcases famConv_iff_joinable.mp h with ⟨C, h₁, h₂⟩
  exact famConv_iff_joinable.mpr ⟨renFam ρ C, famSteps_ren ρ h₁, famSteps_ren ρ h₂⟩

/-- Kind `β`-conversion is stable under renaming. -/
theorem kindConv_ren {K₁ K₂ : Kind} (ρ : Ren) (h : KindConv K₁ K₂) :
    KindConv (renKind ρ K₁) (renKind ρ K₂) := by
  rcases kindConv_iff_joinable.mp h with ⟨K₃, h₁, h₂⟩
  exact kindConv_iff_joinable.mpr ⟨renKind ρ K₃, kindSteps_ren ρ h₁, kindSteps_ren ρ h₂⟩

/-- Type-family `β`-conversion is stable under simultaneous substitution. -/
theorem famConv_subst {A B : Fam} (σ : Subst) (h : FamConv A B) :
    FamConv (substFam σ A) (substFam σ B) := by
  rcases famConv_iff_joinable.mp h with ⟨C, h₁, h₂⟩
  exact famConv_iff_joinable.mpr ⟨substFam σ C, famSteps_subst σ h₁, famSteps_subst σ h₂⟩

/-- Kind `β`-conversion is stable under simultaneous substitution. -/
theorem kindConv_subst {K₁ K₂ : Kind} (σ : Subst) (h : KindConv K₁ K₂) :
    KindConv (substKind σ K₁) (substKind σ K₂) := by
  rcases kindConv_iff_joinable.mp h with ⟨K₃, h₁, h₂⟩
  exact kindConv_iff_joinable.mpr ⟨substKind σ K₃, kindSteps_subst σ h₁, kindSteps_subst σ h₂⟩

/-- Type-family `β`-conversion is congruent in both arguments of `piF`. -/
theorem famConv_piF {A₁ A₂ B₁ B₂ : Fam} (hA : FamConv A₁ A₂) (hB : FamConv B₁ B₂) :
    FamConv (.piF A₁ B₁) (.piF A₂ B₂) := by
  rcases famConv_iff_joinable.mp hA with ⟨A₃, hA₁, hA₂⟩
  rcases famConv_iff_joinable.mp hB with ⟨B₃, hB₁, hB₂⟩
  exact famConv_iff_joinable.mpr ⟨.piF A₃ B₃, famSteps_piF hA₁ hB₁, famSteps_piF hA₂ hB₂⟩

/-- Type-family `β`-conversion is congruent under single-variable substitution in both
positions. -/
theorem famConv_subst0 {A₁ A₂ : Fam} {N₁ N₂ : Obj}
    (hA : FamConv A₁ A₂) (hN : ObjConv N₁ N₂) :
    FamConv (substFam0 A₁ N₁) (substFam0 A₂ N₂) := by
  rcases famConv_iff_joinable.mp hA with ⟨A₃, hA₁, hA₂⟩
  rcases objConv_iff_joinable.mp hN with ⟨N₃, hN₁, hN₂⟩
  refine famConv_iff_joinable.mpr ⟨substFam0 A₃ N₃, ?_, ?_⟩
  · exact (famSteps_subst (subst0 N₁) hA₁).trans (famSteps_subst0_arg A₃ hN₁)
  · exact (famSteps_subst (subst0 N₂) hA₂).trans (famSteps_subst0_arg A₃ hN₂)

/-- Kind `β`-conversion is congruent under single-variable substitution in both positions. -/
theorem kindConv_subst0 {K₁ K₂ : Kind} {N₁ N₂ : Obj}
    (hK : KindConv K₁ K₂) (hN : ObjConv N₁ N₂) :
    KindConv (substKind0 K₁ N₁) (substKind0 K₂ N₂) := by
  rcases kindConv_iff_joinable.mp hK with ⟨K₃, hK₁, hK₂⟩
  rcases objConv_iff_joinable.mp hN with ⟨N₃, hN₁, hN₂⟩
  refine kindConv_iff_joinable.mpr ⟨substKind0 K₃ N₃, ?_, ?_⟩
  · exact (kindSteps_subst (subst0 N₁) hK₁).trans (kindSteps_subst0_arg K₃ hN₁)
  · exact (kindSteps_subst (subst0 N₂) hK₂).trans (kindSteps_subst0_arg K₃ hN₂)

/-! ### 8. Signatures, Contexts, and Edinburgh `LF` (`λΠ`) Typing Judgments -/

/-- An Edinburgh `LF` signature `Σ` declaring kinds for type-family constants and types for
object constants. -/
structure Sig : Type where
  -- Kind assigned to each type-family constant identifier `a`.
  famKind : Nat → Option Kind
  -- Type assigned to each object constant identifier `c`.
  objType : Nat → Option Fam

/-- Typing context `Γ`: a list of type families where index `0` is the innermost bound
variable. -/
abbrev Ctx : Type := List Fam

/-- Look up de Bruijn variable `k` in context `Γ`, shifting its declared type into the
ambient scope of `Γ`. -/
def ctxLookup : Ctx → Nat → Option Fam
  | [], _ => none
  | A :: _, 0 => some (shiftFam A)
  | _ :: Γ, k + 1 => (ctxLookup Γ k).map shiftFam

/-- Every variable found in `Γ` has index strictly less than `Γ.length`. -/
theorem ctxLookup_lt_length {Γ : Ctx} {k : Nat} {A : Fam}
    (h : ctxLookup Γ k = some A) : k < Γ.length := by
  induction Γ generalizing k A with
  | nil => cases h
  | cons B Γ ih =>
      cases k with
      | zero => exact Nat.zero_lt_succ _
      | succ j =>
          simp only [ctxLookup, Option.map_eq_some_iff] at h
          rcases h with ⟨A₀, hlook, _⟩
          exact Nat.succ_lt_succ (ih hlook)

/-- Renaming compatibility between contexts: `ρ` maps every variable declared in `Γ` to a
variable in `Δ` whose type is the `ρ`-renamed type. -/
def CtxRen (ρ : Ren) (Γ Δ : Ctx) : Prop :=
  ∀ k A, ctxLookup Γ k = some A → ctxLookup Δ (ρ k) = some (renFam ρ A)

/-- Lifting a context renaming under a bound type family `A`. -/
theorem ctxRen_cons {ρ : Ren} {Γ Δ : Ctx} (h : CtxRen ρ Γ Δ) (A : Fam) :
    CtxRen (liftRen ρ) (A :: Γ) (renFam ρ A :: Δ) := by
  intro k B hlook
  cases k with
  | zero =>
      simp only [ctxLookup, Option.some.injEq] at hlook
      subst hlook
      simp only [liftRen, ctxLookup, Option.some.injEq]
      exact (renFam_liftRen_shift ρ A).symm
  | succ j =>
      simp only [ctxLookup, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨B₀, hB₀, rfl⟩
      simp only [liftRen, ctxLookup, Option.map_eq_some_iff]
      refine ⟨renFam ρ B₀, h j B₀ hB₀, ?_⟩
      exact (renFam_liftRen_shift ρ B₀).symm

/-- Weakening by one binder (`Nat.succ`) is a valid context renaming from `Γ` to `A :: Γ`. -/
theorem ctxRen_shift (A : Fam) (Γ : Ctx) : CtxRen Nat.succ Γ (A :: Γ) := by
  intro k B hlook
  simp only [ctxLookup, Option.map_eq_some_iff]
  exact ⟨B, hlook, rfl⟩

/-- Any renaming from the empty context into an arbitrary context `Δ` is vacuously valid. -/
theorem ctxRen_nil (ρ : Ren) (Δ : Ctx) : CtxRen ρ [] Δ := by
  intro k A hlook
  cases hlook

/-- Pointwise `β`-convertibility of two equal-length contexts. -/
inductive CtxConv : Ctx → Ctx → Prop where
  -- Empty contexts are convertible.
  | nil : CtxConv [] []
  -- Extending convertible contexts by `β`-convertible types yields convertible contexts.
  | cons {A B : Fam} {Γ Δ : Ctx} : FamConv A B → CtxConv Γ Δ → CtxConv (A :: Γ) (B :: Δ)

mutual
  /-- Context validity judgment `⊢_S Γ` in Edinburgh `LF`. -/
  inductive ValidCtx (S : Sig) : Ctx → Prop where
    -- Empty context is valid.
    | nil : ValidCtx S []
    -- Extending a valid context by a well-kinded type `A : Type`.
    | cons {Γ : Ctx} {A : Fam} :
        ValidCtx S Γ → HasKind S Γ A .type → ValidCtx S (A :: Γ)

  /-- Kind validity judgment `Γ ⊢_S K kind` in Edinburgh `LF`. -/
  inductive ValidKind (S : Sig) : Ctx → Kind → Prop where
    -- Base kind `Type` is valid in any valid context.
    | type {Γ : Ctx} : ValidCtx S Γ → ValidKind S Γ .type
    -- Dependent kind product `Πx : A. K`.
    | piK {Γ : Ctx} {A : Fam} {K : Kind} :
        HasKind S Γ A .type → ValidKind S (A :: Γ) K → ValidKind S Γ (.piK A K)

  /-- Type-family kinding judgment `Γ ⊢_S A : K` in Edinburgh `LF`. -/
  inductive HasKind (S : Sig) : Ctx → Fam → Kind → Prop where
    -- Type-family constant lookup in signature `S`.
    | constF {Γ : Ctx} {a : Nat} {K : Kind} :
        ValidCtx S Γ → S.famKind a = some K → HasKind S Γ (.constF a) K
    -- Dependent function type formation `Πx : A. B : Type`.
    | piF {Γ : Ctx} {A B : Fam} :
        HasKind S Γ A .type → HasKind S (A :: Γ) B .type → HasKind S Γ (.piF A B) .type
    -- Dependent family-level application `P M : K[M/x]`.
    | appF {Γ : Ctx} {P A : Fam} {K : Kind} {M : Obj} :
        HasKind S Γ P (.piK A K) → HasType S Γ M A →
        HasKind S Γ (.appF P M) (substKind0 K M)
    -- Definitional `β`-conversion at the kind level.
    | conv {Γ : Ctx} {A : Fam} {K₁ K₂ : Kind} :
        HasKind S Γ A K₁ → ValidKind S Γ K₂ → KindConv K₁ K₂ → HasKind S Γ A K₂

  /-- Object typing judgment `Γ ⊢_S M : A` in Edinburgh `LF`. -/
  inductive HasType (S : Sig) : Ctx → Obj → Fam → Prop where
    -- Variable lookup in context `Γ`.
    | var {Γ : Ctx} {k : Nat} {A : Fam} :
        ValidCtx S Γ → ctxLookup Γ k = some A → HasType S Γ (.var k) A
    -- Object constant lookup in signature `S`.
    | constO {Γ : Ctx} {c : Nat} {A : Fam} :
        ValidCtx S Γ → S.objType c = some A → HasType S Γ (.constO c) A
    -- Dependent `λ`-abstraction `λx : A. M : Πx : A. B`.
    | lam {Γ : Ctx} {A B : Fam} {M : Obj} :
        HasKind S Γ A .type → HasType S (A :: Γ) M B →
        HasType S Γ (.lam A M) (.piF A B)
    -- Dependent object application `M N : B[N/x]`.
    | app {Γ : Ctx} {M N : Obj} {A B : Fam} :
        HasType S Γ M (.piF A B) → HasType S Γ N A →
        HasType S Γ (.app M N) (substFam0 B N)
    -- Definitional `β`-conversion at the type-family level.
    | conv {Γ : Ctx} {M : Obj} {A B : Fam} :
        HasType S Γ M A → HasKind S Γ B .type → FamConv A B → HasType S Γ M B
end

/-- A valid Edinburgh `LF` signature `S`: every declared family constant has a valid closed
kind, and every declared object constant has a well-kinded closed type of kind `Type`. -/
structure ValidSig (S : Sig) : Prop where
  -- Every family constant's kind is valid in the empty context.
  famKind_valid : ∀ a K, S.famKind a = some K → ValidKind S [] K
  -- Every object constant's type has kind `Type` in the empty context.
  objType_valid : ∀ c A, S.objType c = some A → HasKind S [] A .type

/-- Context substitution well-typedness: `σ` maps every variable of `Γ` to a well-typed
object in `Δ` at the `σ`-substituted type. -/
def CtxSubst (S : Sig) (σ : Subst) (Γ Δ : Ctx) : Prop :=
  ∀ k A, ctxLookup Γ k = some A → HasType S Δ (σ k) (substFam σ A)

mutual
  /-- Every valid kind lives in a valid context. -/
  theorem validCtx_of_validKind {S : Sig} {Γ : Ctx} {K : Kind} :
      ValidKind S Γ K → ValidCtx S Γ
    | .type hΓ => hΓ
    | .piK hA _ => validCtx_of_hasKind hA

  /-- Every well-kinded type family lives in a valid context. -/
  theorem validCtx_of_hasKind {S : Sig} {Γ : Ctx} {A : Fam} {K : Kind} :
      HasKind S Γ A K → ValidCtx S Γ
    | .constF hΓ _ => hΓ
    | .piF hA _ => validCtx_of_hasKind hA
    | .appF hP _ => validCtx_of_hasKind hP
    | .conv hA _ _ => validCtx_of_hasKind hA

  /-- Every well-typed object lives in a valid context. -/
  theorem validCtx_of_hasType {S : Sig} {Γ : Ctx} {M : Obj} {A : Fam} :
      HasType S Γ M A → ValidCtx S Γ
    | .var hΓ _ => hΓ
    | .constO hΓ _ => hΓ
    | .lam hA _ => validCtx_of_hasKind hA
    | .app hM _ => validCtx_of_hasType hM
    | .conv hM _ _ => validCtx_of_hasType hM
end

mutual
  /-- Every valid kind in `Γ` is `Γ.length`-scoped. -/
  theorem scopedKind_of_validKind {S : Sig} {Γ : Ctx} {K : Kind} :
      ValidKind S Γ K → ScopedKind Γ.length K
    | .type _ => trivial
    | .piK hA hK => ⟨scopedFam_of_hasKind hA, scopedKind_of_validKind hK⟩

  /-- Every well-kinded type family in `Γ` is `Γ.length`-scoped. -/
  theorem scopedFam_of_hasKind {S : Sig} {Γ : Ctx} {A : Fam} {K : Kind} :
      HasKind S Γ A K → ScopedFam Γ.length A
    | .constF _ _ => trivial
    | .piF hA hB => ⟨scopedFam_of_hasKind hA, scopedFam_of_hasKind hB⟩
    | .appF hP hM => ⟨scopedFam_of_hasKind hP, scopedObj_of_hasType hM⟩
    | .conv hA _ _ => scopedFam_of_hasKind hA

  /-- Every well-typed object in `Γ` is `Γ.length`-scoped. -/
  theorem scopedObj_of_hasType {S : Sig} {Γ : Ctx} {M : Obj} {A : Fam} :
      HasType S Γ M A → ScopedObj Γ.length M
    | .var _ hlook => ctxLookup_lt_length hlook
    | .constO _ _ => trivial
    | .lam hA hM => ⟨scopedFam_of_hasKind hA, scopedObj_of_hasType hM⟩
    | .app hM hN => ⟨scopedObj_of_hasType hM, scopedObj_of_hasType hN⟩
    | .conv hM _ _ => scopedObj_of_hasType hM
end

/-- In a valid signature, every family constant's kind is closed (`0`-scoped). -/
theorem validSig_famKind_scoped {S : Sig} (hS : ValidSig S) {a : Nat} {K : Kind}
    (ha : S.famKind a = some K) : ScopedKind 0 K :=
  scopedKind_of_validKind (hS.famKind_valid a K ha)

/-- In a valid signature, every object constant's type is closed (`0`-scoped). -/
theorem validSig_objType_scoped {S : Sig} (hS : ValidSig S) {c : Nat} {A : Fam}
    (hc : S.objType c = some A) : ScopedFam 0 A :=
  scopedFam_of_hasKind (hS.objType_valid c A hc)

end PNP.HHP93DependentLambdaPiCore
