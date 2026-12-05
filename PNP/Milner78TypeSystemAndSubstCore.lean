/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Nodup

/-!
# Milner (1978) Core ML Type System, Polymorphic Substitution, and Semantic Type Soundness

This module formalizes the syntax, type language, capture-free locally nameless type schemes,
declarative Hindley–Milner typing relation, substitution stability, and call-by-value semantic
type soundness from Robin Milner, *"A theory of type polymorphism in programming"*,
*Journal of Computer and System Sciences* **17**(3):348–375 (December 1978),
`doi:10.1016/0022-0000(78)90014-4`.

## Main Contents

1. **Core ML Expressions and Types:**
   - Expressions `Expr` (`var`, `litBool`, `litInt`, `lam`, `app`, `letIn`, `pair`, `fst`, `snd`)
     with term variables `VarName := ℕ`, syntactic size `exprSize`, and value predicate `IsValue`.
   - Monotypes `MonoType` (`tVar`, `tBase`, `tArr`, `tProd`) and locally nameless polymorphic
     type schemes `TypeScheme` (`arity : ℕ`, `body : SchemeBody` separating free variables `fVar`
     from universally quantified generic variables `bVar`).
2. **Type Substitutions, Generalization, and Generic Instantiation:**
   - Total type substitutions `TSubst := ℕ → MonoType`, identity `idSubst`, single-variable
     update `singleSubst`, composition `compSubst`, and idempotence predicate `IsIdempotentSubst`.
   - Capture-free substitution on schemes (`applyScheme`) and environments (`applyEnv`),
     strictly satisfying `applyScheme (compSubst S₂ S₁) σ = applyScheme S₂ (applyScheme S₁ σ)`
     with zero α-renaming overhead (following Naraschewski–Nipkow's locally nameless encoding).
   - Computable generalization `gen Γ τ` and generic instantiation `IsGenericInstance σ τ`
     (`σ ⊑ τ`), plus the generic-more-general preorder `SchemeMoreGeneral σ₁ σ₂` (`σ₁ ≤_gen σ₂`).
3. **Declarative Hindley–Milner Typing & Structural Metatheory:**
   - Inductive typing judgment `HMHasType Γ e τ` (`Γ ⊢ e : τ`) with `let`-polymorphic
     generalization and `var` instantiation.
   - Generalization strengthening (`hmHasType_env_more_general`), full substitution stability
     (`hmHasType_subst`: `Γ ⊢ e : τ → applyEnv S Γ ⊢ e : applySubst S τ`), weakening
     (`hmHasType_weaken`), and polymorphic term-substitution (`hmHasType_term_subst`).
4. **Call-by-Value Operational Semantics & Milner's Type Soundness:**
   - Small-step call-by-value reduction `Step` and reflexive-transitive closure `StepStar`.
   - Canonical forms, Progress (`hm_progress`), Preservation (`hm_preservation`), and Milner's
     famous slogan *"Well-typed programs cannot go wrong"* (`milner78_type_soundness`: every
     reduct of a well-typed closed program is not stuck), contrasted with a concrete stuck
     ill-typed program (`stuck_app_bool_not_typable`).
-/

namespace PNP.Milner78TypeSystemAndSubstCore

/-! ## Section 1: List Utilities for Computable Free-Variable Sets -/

/-- Returns the `0`-based index of the first occurrence of `v` in `xs`, or `none`. -/
def listIdxOf (v : ℕ) : List ℕ → Option ℕ
  | [] => none
  | x :: xs => if x == v then some 0 else (listIdxOf v xs).map (· + 1)

/-- If `listIdxOf v xs = some i`, then `i < xs.length`, `v ∈ xs`, and `xs[i]? = some v`. -/
theorem listIdxOf_eq_some {v i : ℕ} :
    ∀ {xs : List ℕ}, listIdxOf v xs = some i → i < xs.length ∧ v ∈ xs ∧ xs[i]? = some v
  | [], h => by simp [listIdxOf] at h
  | x :: xs, h => by
    simp only [listIdxOf] at h
    by_cases hxv : x = v
    · subst hxv
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.zero_lt_succ _, List.mem_cons_self, rfl⟩
    · have hbeq : (x == v) = false := beq_false_of_ne hxv
      rw [hbeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨j, hj, rfl⟩
      rcases listIdxOf_eq_some hj with ⟨hjl, hmem, hget⟩
      exact ⟨Nat.succ_lt_succ hjl, List.mem_cons_of_mem x hmem, hget⟩

/-- `listIdxOf v xs = none` if and only if `v ∉ xs`. -/
theorem listIdxOf_eq_none_iff {v : ℕ} :
    ∀ {xs : List ℕ}, listIdxOf v xs = none ↔ v ∉ xs
  | [] => by simp [listIdxOf]
  | x :: xs => by
    simp only [listIdxOf]
    by_cases hxv : x = v
    · subst hxv
      simp
    · have hbeq : (x == v) = false := beq_false_of_ne hxv
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff, listIdxOf_eq_none_iff,
        List.mem_cons, not_or]
      exact ⟨fun h => ⟨Ne.symm hxv, h⟩, fun h => h.2⟩

/-- `v ∈ xs` if and only if `listIdxOf v xs` returns `some i` for some `i`. -/
theorem mem_iff_exists_listIdxOf {v : ℕ} {xs : List ℕ} :
    v ∈ xs ↔ ∃ i, listIdxOf v xs = some i := by
  cases h : listIdxOf v xs with
  | none =>
    have hnot : v ∉ xs := listIdxOf_eq_none_iff.mp h
    exact ⟨fun hm => absurd hm hnot, fun ⟨_, hi⟩ => nomatch hi⟩
  | some i =>
    have hm := (listIdxOf_eq_some h).2.1
    exact ⟨fun _ => ⟨i, rfl⟩, fun _ => hm⟩

/-- Removes duplicate natural numbers from `xs`, retaining the first occurrence of each element. -/
def dedupNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => x :: (dedupNat xs).filter (· != x)

/-- Membership in `dedupNat xs` is equivalent to membership in `xs`. -/
@[simp]
theorem mem_dedupNat {v : ℕ} : ∀ {xs : List ℕ}, v ∈ dedupNat xs ↔ v ∈ xs
  | [] => by simp [dedupNat]
  | x :: xs => by
    simp only [dedupNat, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq, mem_dedupNat]
    by_cases h : v = x
    · subst h; simp
    · simp [h]

/-- `dedupNat xs` has no duplicate elements. -/
theorem nodup_dedupNat : ∀ (xs : List ℕ), (dedupNat xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    simp only [dedupNat, List.nodup_cons, List.mem_filter, bne_iff_ne, ne_eq, not_true_eq_false,
      and_false, not_false_eq_true, true_and]
    exact (nodup_dedupNat xs).filter _

/-- Maximum element of a list of natural numbers (or `0` if empty). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Every element of `xs` is bounded above by `listMax xs`. -/
theorem le_listMax_of_mem {v : ℕ} : ∀ {xs : List ℕ}, v ∈ xs → v ≤ listMax xs
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMax_of_mem hmem) (Nat.le_max_right _ _)

/-! ## Section 2: Core ML Expressions, Monotypes, and Locally Nameless Type Schemes -/

/-- Term variable identifiers in Core ML expressions. -/
abbrev VarName := ℕ

/-- Primitive base types of Core ML (`bool` and `int`). -/
inductive BaseType where
  | bool : BaseType
  | int : BaseType
  deriving DecidableEq, Repr

/-- Core ML expressions with `let`-polymorphism, functions, base literals, and pairs. -/
inductive Expr where
  | var (x : VarName) : Expr
  | litBool (b : Bool) : Expr
  | litInt (n : Int) : Expr
  | lam (x : VarName) (body : Expr) : Expr
  | app (e₁ e₂ : Expr) : Expr
  | letIn (x : VarName) (e₁ e₂ : Expr) : Expr
  | pair (e₁ e₂ : Expr) : Expr
  | fst (e : Expr) : Expr
  | snd (e : Expr) : Expr
  deriving DecidableEq, Repr

/-- Syntactic AST node count of a Core ML expression. -/
def exprSize : Expr → ℕ
  | .var _ => 1
  | .litBool _ => 1
  | .litInt _ => 1
  | .lam _ body => 1 + exprSize body
  | .app e₁ e₂ => 1 + exprSize e₁ + exprSize e₂
  | .letIn _ e₁ e₂ => 1 + exprSize e₁ + exprSize e₂
  | .pair e₁ e₂ => 1 + exprSize e₁ + exprSize e₂
  | .fst e => 1 + exprSize e
  | .snd e => 1 + exprSize e

/-- Monotypes of the Hindley–Milner type language. -/
inductive MonoType where
  | tVar (v : ℕ) : MonoType
  | tBase (b : BaseType) : MonoType
  | tArr (dom cod : MonoType) : MonoType
  | tProd (fst snd : MonoType) : MonoType
  deriving DecidableEq, Repr

/-- Node-count size of a monotype (every constructor contributes `1`). -/
def monoSize : MonoType → ℕ
  | .tVar _ => 1
  | .tBase _ => 1
  | .tArr a b => 1 + monoSize a + monoSize b
  | .tProd a b => 1 + monoSize a + monoSize b

/-- Leaf count of a monotype (counting `tVar` and `tBase` leaves). -/
def monoLeaves : MonoType → ℕ
  | .tVar _ => 1
  | .tBase _ => 1
  | .tArr a b => monoLeaves a + monoLeaves b
  | .tProd a b => monoLeaves a + monoLeaves b

/-- Every monotype has strictly positive leaf count. -/
theorem monoLeaves_pos : ∀ τ : MonoType, 1 ≤ monoLeaves τ
  | .tVar _ => Nat.le_refl 1
  | .tBase _ => Nat.le_refl 1
  | .tArr a b => by
    have ha := monoLeaves_pos a
    simp only [monoLeaves]; omega
  | .tProd a b => by
    have ha := monoLeaves_pos a
    simp only [monoLeaves]; omega

/-- Every monotype's node size is at least its leaf count. -/
theorem monoLeaves_le_monoSize : ∀ τ : MonoType, monoLeaves τ ≤ monoSize τ
  | .tVar _ => Nat.le_refl 1
  | .tBase _ => Nat.le_refl 1
  | .tArr a b => by
    have ha := monoLeaves_le_monoSize a
    have hb := monoLeaves_le_monoSize b
    simp only [monoLeaves, monoSize]; omega
  | .tProd a b => by
    have ha := monoLeaves_le_monoSize a
    have hb := monoLeaves_le_monoSize b
    simp only [monoLeaves, monoSize]; omega

/-- Every monotype has strictly positive size. -/
theorem monoSize_pos (τ : MonoType) : 1 ≤ monoSize τ :=
  Nat.le_trans (monoLeaves_pos τ) (monoLeaves_le_monoSize τ)

/-- Locally nameless body of a polymorphic type scheme: `fVar v` is a free type variable
subject to substitution, while `bVar i` is the `i`-th universally quantified generic variable. -/
inductive SchemeBody where
  | fVar (v : ℕ) : SchemeBody
  | bVar (i : ℕ) : SchemeBody
  | tBase (b : BaseType) : SchemeBody
  | tArr (dom cod : SchemeBody) : SchemeBody
  | tProd (fst snd : SchemeBody) : SchemeBody
  deriving DecidableEq, Repr

/-- Polymorphic type scheme `∀ α₀ ... α_{arity-1}. body`, where `arity` is the number of
universally quantified generic type variables and `body` is a locally nameless scheme body
referencing bound variables `0 .. arity - 1`. -/
structure TypeScheme where
  -- Number of universally quantified generic type variables.
  arity : ℕ
  -- Locally nameless scheme body referencing bound variables `0 .. arity - 1`.
  body : SchemeBody
  deriving DecidableEq, Repr

/-- Embeds a monotype into a `SchemeBody` with all type variables free (`fVar`). -/
def monoToBody : MonoType → SchemeBody
  | .tVar v => .fVar v
  | .tBase b => .tBase b
  | .tArr a b => .tArr (monoToBody a) (monoToBody b)
  | .tProd a b => .tProd (monoToBody a) (monoToBody b)

/-- Embeds a monotype as a monomorphic (`arity = 0`) type scheme. -/
def monoToScheme (τ : MonoType) : TypeScheme := ⟨0, monoToBody τ⟩

/-- Typing environment mapping term variables to polymorphic type schemes (head shadows tail). -/
abbrev TypeEnv := List (VarName × TypeScheme)

/-- Looks up the innermost binding of term variable `x` in typing environment `Γ`. -/
def lookupEnv (Γ : TypeEnv) (x : VarName) : Option TypeScheme :=
  match Γ with
  | [] => none
  | (y, σ) :: rest => if y == x then some σ else lookupEnv rest x

/-- `lookupEnv` on a cons with matching key returns the head scheme. -/
@[simp]
theorem lookupEnv_cons_self (x : VarName) (σ : TypeScheme) (Γ : TypeEnv) :
    lookupEnv ((x, σ) :: Γ) x = some σ := by
  simp [lookupEnv]

/-- `lookupEnv` on a cons with a distinct key skips the head. -/
theorem lookupEnv_cons_ne {x y : VarName} (h : y ≠ x) (σ : TypeScheme) (Γ : TypeEnv) :
    lookupEnv ((y, σ) :: Γ) x = lookupEnv Γ x := by
  simp [lookupEnv, beq_false_of_ne h]

/-- `lookupEnv` on an appended environment preserves every hit in the prefix. -/
theorem lookupEnv_append_of_some {Γ₁ Γ₂ : TypeEnv} {x : VarName} {σ : TypeScheme}
    (h : lookupEnv Γ₁ x = some σ) : lookupEnv (Γ₁ ++ Γ₂) x = some σ := by
  induction Γ₁ with
  | nil => simp [lookupEnv] at h
  | cons p rest ih =>
    rcases p with ⟨y, σ'⟩
    simp only [List.cons_append, lookupEnv] at h ⊢
    by_cases hyx : (y == x) = true
    · rw [hyx] at h ⊢; exact h
    · simp only [Bool.not_eq_true] at hyx
      rw [hyx] at h ⊢
      exact ih h

/-! ## Section 3: Free Type Variables, Well-Formedness, and Substitutions -/

/-- Free type variables occurring in a monotype (with possible duplicates). -/
def ftvMono : MonoType → List ℕ
  | .tVar v => [v]
  | .tBase _ => []
  | .tArr a b => ftvMono a ++ ftvMono b
  | .tProd a b => ftvMono a ++ ftvMono b

/-- Free type variables (`fVar`) occurring in a scheme body. -/
def ftvBody : SchemeBody → List ℕ
  | .fVar v => [v]
  | .bVar _ => []
  | .tBase _ => []
  | .tArr a b => ftvBody a ++ ftvBody b
  | .tProd a b => ftvBody a ++ ftvBody b

/-- Free type variables of a type scheme. -/
def ftvScheme (σ : TypeScheme) : List ℕ := ftvBody σ.body

/-- Free type variables of a typing environment. -/
def ftvEnv (Γ : TypeEnv) : List ℕ := Γ.flatMap (fun p => ftvScheme p.2)

/-- `ftvBody (monoToBody τ)` equals `ftvMono τ`. -/
@[simp]
theorem ftvBody_monoToBody : ∀ τ : MonoType, ftvBody (monoToBody τ) = ftvMono τ
  | .tVar _ => rfl
  | .tBase _ => rfl
  | .tArr a b => by simp [monoToBody, ftvBody, ftvMono, ftvBody_monoToBody a, ftvBody_monoToBody b]
  | .tProd a b => by simp [monoToBody, ftvBody, ftvMono, ftvBody_monoToBody a, ftvBody_monoToBody b]

/-- Every free variable of a looked-up scheme in `Γ` belongs to `ftvEnv Γ`. -/
theorem ftvScheme_subset_ftvEnv_of_lookup {Γ : TypeEnv} {x : VarName} {σ : TypeScheme}
    (h : lookupEnv Γ x = some σ) {v : ℕ} (hv : v ∈ ftvScheme σ) : v ∈ ftvEnv Γ := by
  induction Γ with
  | nil => simp [lookupEnv] at h
  | cons p rest ih =>
    rcases p with ⟨y, σ'⟩
    simp only [lookupEnv] at h
    simp only [ftvEnv, List.flatMap_cons, List.mem_append]
    by_cases hyx : (y == x) = true
    · rw [hyx] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact Or.inl hv
    · simp only [Bool.not_eq_true] at hyx
      rw [hyx] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr (ih h)

/-- Every bound variable `bVar i` in `b` satisfies `i < k`. -/
def WFBound (k : ℕ) : SchemeBody → Prop
  | .fVar _ => True
  | .bVar i => i < k
  | .tBase _ => True
  | .tArr a b => WFBound k a ∧ WFBound k b
  | .tProd a b => WFBound k a ∧ WFBound k b

/-- A type scheme is well-formed when all bound variables lie strictly below `arity`. -/
def WFScheme (σ : TypeScheme) : Prop := WFBound σ.arity σ.body

/-- A typing environment is well-formed when all of its schemes are well-formed. -/
def WFEnv (Γ : TypeEnv) : Prop := ∀ p ∈ Γ, WFScheme p.2

/-- Every monotype embedded as a `SchemeBody` has no bound variables, hence satisfies `WFBound k`. -/
theorem wfBound_monoToBody (k : ℕ) : ∀ τ : MonoType, WFBound k (monoToBody τ)
  | .tVar _ => trivial
  | .tBase _ => trivial
  | .tArr a b => ⟨wfBound_monoToBody k a, wfBound_monoToBody k b⟩
  | .tProd a b => ⟨wfBound_monoToBody k a, wfBound_monoToBody k b⟩

/-- Every monomorphic scheme `monoToScheme τ` is well-formed. -/
theorem wfScheme_monoToScheme (τ : MonoType) : WFScheme (monoToScheme τ) :=
  wfBound_monoToBody 0 τ

/-- A total type substitution mapping each type variable index to a monotype. -/
abbrev TSubst := ℕ → MonoType

/-- The identity type substitution. -/
def idSubst : TSubst := MonoType.tVar

/-- Single-variable type substitution mapping `v ↦ τ` and fixing all other variables. -/
def singleSubst (v : ℕ) (τ : MonoType) : TSubst :=
  fun u => if u = v then τ else MonoType.tVar u

/-- Applies type substitution `S` to a monotype `τ`. -/
def applySubst (S : TSubst) : MonoType → MonoType
  | .tVar v => S v
  | .tBase b => .tBase b
  | .tArr a b => .tArr (applySubst S a) (applySubst S b)
  | .tProd a b => .tProd (applySubst S a) (applySubst S b)

/-- Composes substitutions: `(compSubst S₂ S₁) v = applySubst S₂ (S₁ v)`. -/
def compSubst (S₂ S₁ : TSubst) : TSubst :=
  fun v => applySubst S₂ (S₁ v)

/-- A substitution `S` is idempotent when `compSubst S S = S`. -/
def IsIdempotentSubst (S : TSubst) : Prop :=
  compSubst S S = S

/-- Capture-free application of substitution `S` to a locally nameless scheme body. -/
def applySchemeBody (S : TSubst) : SchemeBody → SchemeBody
  | .fVar v => monoToBody (S v)
  | .bVar i => .bVar i
  | .tBase b => .tBase b
  | .tArr a b => .tArr (applySchemeBody S a) (applySchemeBody S b)
  | .tProd a b => .tProd (applySchemeBody S a) (applySchemeBody S b)

/-- Capture-free application of substitution `S` to a polymorphic type scheme. -/
def applyScheme (S : TSubst) (σ : TypeScheme) : TypeScheme :=
  ⟨σ.arity, applySchemeBody S σ.body⟩

/-- Applies substitution `S` pointwise to a typing environment `Γ`. -/
def applyEnv (S : TSubst) (Γ : TypeEnv) : TypeEnv :=
  Γ.map (fun p => (p.1, applyScheme S p.2))

/-- Identity substitution leaves every monotype unchanged. -/
@[simp]
theorem applySubst_id : ∀ τ : MonoType, applySubst idSubst τ = τ
  | .tVar _ => rfl
  | .tBase _ => rfl
  | .tArr a b => by simp [applySubst, applySubst_id a, applySubst_id b]
  | .tProd a b => by simp [applySubst, applySubst_id a, applySubst_id b]

/-- Substitution application on monotypes is strictly functorial with respect to `compSubst`. -/
theorem applySubst_comp (S₂ S₁ : TSubst) :
    ∀ τ : MonoType, applySubst (compSubst S₂ S₁) τ = applySubst S₂ (applySubst S₁ τ)
  | .tVar _ => rfl
  | .tBase _ => rfl
  | .tArr a b => by simp [applySubst, applySubst_comp S₂ S₁ a, applySubst_comp S₂ S₁ b]
  | .tProd a b => by simp [applySubst, applySubst_comp S₂ S₁ a, applySubst_comp S₂ S₁ b]

/-- Composition of substitutions is associative. -/
theorem compSubst_assoc (S₃ S₂ S₁ : TSubst) :
    compSubst S₃ (compSubst S₂ S₁) = compSubst (compSubst S₃ S₂) S₁ := by
  funext v
  simp [compSubst, applySubst_comp]

/-- Left identity law for substitution composition. -/
@[simp]
theorem compSubst_id_left (S : TSubst) : compSubst idSubst S = S := by
  funext v; simp [compSubst]

/-- Right identity law for substitution composition. -/
@[simp]
theorem compSubst_id_right (S : TSubst) : compSubst S idSubst = S := by
  funext v; rfl

/-- `applySchemeBody` commutes with `monoToBody`. -/
theorem applySchemeBody_monoToBody (S : TSubst) :
    ∀ τ : MonoType, applySchemeBody S (monoToBody τ) = monoToBody (applySubst S τ)
  | .tVar _ => rfl
  | .tBase _ => rfl
  | .tArr a b => by
    simp [monoToBody, applySchemeBody, applySubst,
      applySchemeBody_monoToBody S a, applySchemeBody_monoToBody S b]
  | .tProd a b => by
    simp [monoToBody, applySchemeBody, applySubst,
      applySchemeBody_monoToBody S a, applySchemeBody_monoToBody S b]

/-- `applyScheme` commutes with `monoToScheme`. -/
@[simp]
theorem applyScheme_monoToScheme (S : TSubst) (τ : MonoType) :
    applyScheme S (monoToScheme τ) = monoToScheme (applySubst S τ) := by
  simp [applyScheme, monoToScheme, applySchemeBody_monoToBody]

/-- Identity substitution leaves every scheme body unchanged. -/
@[simp]
theorem applySchemeBody_id : ∀ b : SchemeBody, applySchemeBody idSubst b = b
  | .fVar _ => rfl
  | .bVar _ => rfl
  | .tBase _ => rfl
  | .tArr a b => by simp [applySchemeBody, applySchemeBody_id a, applySchemeBody_id b]
  | .tProd a b => by simp [applySchemeBody, applySchemeBody_id a, applySchemeBody_id b]

/-- Identity substitution leaves every type scheme unchanged. -/
@[simp]
theorem applyScheme_id (σ : TypeScheme) : applyScheme idSubst σ = σ := by
  cases σ; simp [applyScheme]

/-- Identity substitution leaves every typing environment unchanged. -/
@[simp]
theorem applyEnv_id (Γ : TypeEnv) : applyEnv idSubst Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons p rest _ => simp [applyEnv]

/-- Capture-free substitution on scheme bodies is strictly functorial. -/
theorem applySchemeBody_comp (S₂ S₁ : TSubst) :
    ∀ b : SchemeBody,
      applySchemeBody (compSubst S₂ S₁) b = applySchemeBody S₂ (applySchemeBody S₁ b)
  | .fVar v => by simp [applySchemeBody, compSubst, applySchemeBody_monoToBody]
  | .bVar _ => rfl
  | .tBase _ => rfl
  | .tArr a b => by
    simp [applySchemeBody, applySchemeBody_comp S₂ S₁ a, applySchemeBody_comp S₂ S₁ b]
  | .tProd a b => by
    simp [applySchemeBody, applySchemeBody_comp S₂ S₁ a, applySchemeBody_comp S₂ S₁ b]

/-- Capture-free substitution on type schemes is strictly functorial. -/
theorem applyScheme_comp (S₂ S₁ : TSubst) (σ : TypeScheme) :
    applyScheme (compSubst S₂ S₁) σ = applyScheme S₂ (applyScheme S₁ σ) := by
  cases σ; simp [applyScheme, applySchemeBody_comp]

/-- Substitution on typing environments is strictly functorial. -/
theorem applyEnv_comp (S₂ S₁ : TSubst) (Γ : TypeEnv) :
    applyEnv (compSubst S₂ S₁) Γ = applyEnv S₂ (applyEnv S₁ Γ) := by
  induction Γ with
  | nil => rfl
  | cons p rest _ => simp [applyEnv, applyScheme_comp]

/-- Substitution preserves `WFBound`. -/
theorem wfBound_applySchemeBody (S : TSubst) {k : ℕ} :
    ∀ {b : SchemeBody}, WFBound k b → WFBound k (applySchemeBody S b)
  | .fVar v, _ => wfBound_monoToBody k (S v)
  | .bVar _, h => h
  | .tBase _, _ => trivial
  | .tArr _ _, ⟨ha, hb⟩ => ⟨wfBound_applySchemeBody S ha, wfBound_applySchemeBody S hb⟩
  | .tProd _ _, ⟨ha, hb⟩ => ⟨wfBound_applySchemeBody S ha, wfBound_applySchemeBody S hb⟩

/-- Substitution preserves `WFScheme`. -/
theorem wfScheme_applyScheme (S : TSubst) {σ : TypeScheme} (h : WFScheme σ) :
    WFScheme (applyScheme S σ) :=
  wfBound_applySchemeBody S h

/-- Substitution preserves `WFEnv`. -/
theorem wfEnv_applyEnv (S : TSubst) {Γ : TypeEnv} (h : WFEnv Γ) : WFEnv (applyEnv S Γ) := by
  intro p hp
  simp only [applyEnv, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact wfScheme_applyScheme S (h q hq)

/-- `lookupEnv` commutes with `applyEnv`. -/
theorem lookupEnv_applyEnv (S : TSubst) (Γ : TypeEnv) (x : VarName) :
    lookupEnv (applyEnv S Γ) x = (lookupEnv Γ x).map (applyScheme S) := by
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, σ⟩
    simp only [applyEnv, List.map_cons, lookupEnv]
    by_cases hyx : (y == x) = true
    · simp [hyx]
    · simp only [Bool.not_eq_true] at hyx
      simp only [hyx, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Two substitutions agreeing on `ftvMono τ` produce the same result on `τ`. -/
theorem applySubst_eq_of_eq_on_ftv {S₁ S₂ : TSubst} :
    ∀ {τ : MonoType}, (∀ v ∈ ftvMono τ, S₁ v = S₂ v) → applySubst S₁ τ = applySubst S₂ τ
  | .tVar v, h => h v (by simp [ftvMono])
  | .tBase _, _ => rfl
  | .tArr a b, h => by
    simp only [applySubst]
    congr 1
    · exact applySubst_eq_of_eq_on_ftv (fun v hv => h v (by simp [ftvMono, hv]))
    · exact applySubst_eq_of_eq_on_ftv (fun v hv => h v (by simp [ftvMono, hv]))
  | .tProd a b, h => by
    simp only [applySubst]
    congr 1
    · exact applySubst_eq_of_eq_on_ftv (fun v hv => h v (by simp [ftvMono, hv]))
    · exact applySubst_eq_of_eq_on_ftv (fun v hv => h v (by simp [ftvMono, hv]))

/-- Two substitutions agreeing on `ftvBody b` produce the same result on `b`. -/
theorem applySchemeBody_eq_of_eq_on_ftv {S₁ S₂ : TSubst} :
    ∀ {b : SchemeBody}, (∀ v ∈ ftvBody b, S₁ v = S₂ v) →
      applySchemeBody S₁ b = applySchemeBody S₂ b
  | .fVar v, h => by simp [applySchemeBody, h v (by simp [ftvBody])]
  | .bVar _, _ => rfl
  | .tBase _, _ => rfl
  | .tArr a b, h => by
    simp only [applySchemeBody]
    congr 1
    · exact applySchemeBody_eq_of_eq_on_ftv (fun v hv => h v (by simp [ftvBody, hv]))
    · exact applySchemeBody_eq_of_eq_on_ftv (fun v hv => h v (by simp [ftvBody, hv]))
  | .tProd a b, h => by
    simp only [applySchemeBody]
    congr 1
    · exact applySchemeBody_eq_of_eq_on_ftv (fun v hv => h v (by simp [ftvBody, hv]))
    · exact applySchemeBody_eq_of_eq_on_ftv (fun v hv => h v (by simp [ftvBody, hv]))

/-- Two substitutions agreeing on `ftvEnv Γ` produce the same result on `Γ`. -/
theorem applyEnv_eq_of_eq_on_ftv {S₁ S₂ : TSubst} :
    ∀ {Γ : TypeEnv}, (∀ v ∈ ftvEnv Γ, S₁ v = S₂ v) → applyEnv S₁ Γ = applyEnv S₂ Γ
  | [], _ => rfl
  | (x, σ) :: rest, h => by
    simp only [applyEnv, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
    constructor
    · cases σ with
      | mk k body =>
        simp only [applyScheme, TypeScheme.mk.injEq, true_and]
        exact applySchemeBody_eq_of_eq_on_ftv
          (fun v hv => h v (by simp [ftvEnv, ftvScheme, hv]))
    · exact applyEnv_eq_of_eq_on_ftv (fun v hv => h v (by
        simp only [ftvEnv, List.flatMap_cons, List.mem_append]; exact Or.inr hv))

/-- Free variables of `applySubst S τ` are the free variables of `S v` for `v ∈ ftvMono τ`. -/
theorem mem_ftvMono_applySubst {S : TSubst} {w : ℕ} :
    ∀ {τ : MonoType}, w ∈ ftvMono (applySubst S τ) ↔ ∃ v ∈ ftvMono τ, w ∈ ftvMono (S v)
  | .tVar v => by simp [applySubst, ftvMono]
  | .tBase _ => by simp [applySubst, ftvMono]
  | .tArr a b => by
    simp only [applySubst, ftvMono, List.mem_append, mem_ftvMono_applySubst]
    constructor
    · rintro (⟨v, hv, hw⟩ | ⟨v, hv, hw⟩)
      · exact ⟨v, Or.inl hv, hw⟩
      · exact ⟨v, Or.inr hv, hw⟩
    · rintro ⟨v, hv | hv, hw⟩
      · exact Or.inl ⟨v, hv, hw⟩
      · exact Or.inr ⟨v, hv, hw⟩
  | .tProd a b => by
    simp only [applySubst, ftvMono, List.mem_append, mem_ftvMono_applySubst]
    constructor
    · rintro (⟨v, hv, hw⟩ | ⟨v, hv, hw⟩)
      · exact ⟨v, Or.inl hv, hw⟩
      · exact ⟨v, Or.inr hv, hw⟩
    · rintro ⟨v, hv | hv, hw⟩
      · exact Or.inl ⟨v, hv, hw⟩
      · exact Or.inr ⟨v, hv, hw⟩

/-- Free variables of `applySchemeBody S b` are the free variables of `S v` for `v ∈ ftvBody b`. -/
theorem mem_ftvBody_applySchemeBody {S : TSubst} {w : ℕ} :
    ∀ {b : SchemeBody}, w ∈ ftvBody (applySchemeBody S b) ↔ ∃ v ∈ ftvBody b, w ∈ ftvMono (S v)
  | .fVar v => by simp [applySchemeBody, ftvBody]
  | .bVar _ => by simp [applySchemeBody, ftvBody]
  | .tBase _ => by simp [applySchemeBody, ftvBody]
  | .tArr a b => by
    simp only [applySchemeBody, ftvBody, List.mem_append, mem_ftvBody_applySchemeBody]
    constructor
    · rintro (⟨v, hv, hw⟩ | ⟨v, hv, hw⟩)
      · exact ⟨v, Or.inl hv, hw⟩
      · exact ⟨v, Or.inr hv, hw⟩
    · rintro ⟨v, hv | hv, hw⟩
      · exact Or.inl ⟨v, hv, hw⟩
      · exact Or.inr ⟨v, hv, hw⟩
  | .tProd a b => by
    simp only [applySchemeBody, ftvBody, List.mem_append, mem_ftvBody_applySchemeBody]
    constructor
    · rintro (⟨v, hv, hw⟩ | ⟨v, hv, hw⟩)
      · exact ⟨v, Or.inl hv, hw⟩
      · exact ⟨v, Or.inr hv, hw⟩
    · rintro ⟨v, hv | hv, hw⟩
      · exact Or.inl ⟨v, hv, hw⟩
      · exact Or.inr ⟨v, hv, hw⟩

/-- Free variables of `applyEnv S Γ` are the free variables of `S v` for `v ∈ ftvEnv Γ`. -/
theorem mem_ftvEnv_applyEnv {S : TSubst} {w : ℕ} {Γ : TypeEnv} :
    w ∈ ftvEnv (applyEnv S Γ) ↔ ∃ v ∈ ftvEnv Γ, w ∈ ftvMono (S v) := by
  induction Γ with
  | nil => simp [applyEnv, ftvEnv]
  | cons p rest ih =>
    rcases p with ⟨x, σ⟩
    change w ∈ ftvScheme (applyScheme S σ) ++ ftvEnv (applyEnv S rest) ↔
      ∃ v, v ∈ ftvScheme σ ++ ftvEnv rest ∧ w ∈ ftvMono (S v)
    simp only [List.mem_append, ftvScheme, applyScheme, mem_ftvBody_applySchemeBody, ih]
    constructor
    · rintro (⟨v, hv, hw⟩ | ⟨v, hv, hw⟩)
      · exact ⟨v, Or.inl hv, hw⟩
      · exact ⟨v, Or.inr hv, hw⟩
    · rintro ⟨v, hv | hv, hw⟩
      · exact Or.inl ⟨v, hv, hw⟩
      · exact Or.inr ⟨v, hv, hw⟩

/-! ## Section 4: Generic Instantiation, Generalization, and Scheme Ordering -/

/-- Instantiates every bound variable `bVar i` in a scheme body using `ts i`, leaving `fVar v`
unchanged as `tVar v`. -/
def instBody (ts : ℕ → MonoType) : SchemeBody → MonoType
  | .fVar v => .tVar v
  | .bVar i => ts i
  | .tBase b => .tBase b
  | .tArr a b => .tArr (instBody ts a) (instBody ts b)
  | .tProd a b => .tProd (instBody ts a) (instBody ts b)

/-- Instantiating an embedded monotype recovers the monotype unchanged. -/
@[simp]
theorem instBody_monoToBody (ts : ℕ → MonoType) :
    ∀ τ : MonoType, instBody ts (monoToBody τ) = τ
  | .tVar _ => rfl
  | .tBase _ => rfl
  | .tArr a b => by simp [monoToBody, instBody, instBody_monoToBody ts a, instBody_monoToBody ts b]
  | .tProd a b => by simp [monoToBody, instBody, instBody_monoToBody ts a, instBody_monoToBody ts b]

/-- Substitution distributes cleanly over `instBody` without capture or side conditions. -/
theorem applySubst_instBody (S : TSubst) (ts : ℕ → MonoType) :
    ∀ b : SchemeBody,
      applySubst S (instBody ts b) =
        instBody (fun i => applySubst S (ts i)) (applySchemeBody S b)
  | .fVar v => by simp [instBody, applySubst, applySchemeBody]
  | .bVar _ => rfl
  | .tBase _ => rfl
  | .tArr a b => by
    simp [instBody, applySubst, applySchemeBody,
      applySubst_instBody S ts a, applySubst_instBody S ts b]
  | .tProd a b => by
    simp [instBody, applySubst, applySchemeBody,
      applySubst_instBody S ts a, applySubst_instBody S ts b]

/-- `τ` is a generic instance of type scheme `σ` (`σ ⊑ τ`). -/
def IsGenericInstance (σ : TypeScheme) (τ : MonoType) : Prop :=
  ∃ ts : ℕ → MonoType, instBody ts σ.body = τ

/-- Every monomorphic scheme `monoToScheme τ` has `τ` as its unique generic instance. -/
theorem isGenericInstance_monoToScheme_iff {τ₁ τ₂ : MonoType} :
    IsGenericInstance (monoToScheme τ₁) τ₂ ↔ τ₁ = τ₂ := by
  constructor
  · rintro ⟨ts, h⟩
    simp only [monoToScheme, instBody_monoToBody] at h
    exact h
  · rintro rfl
    exact ⟨idSubst, instBody_monoToBody idSubst τ₁⟩

/-- Substitution stability of generic instantiation: `σ ⊑ τ → applyScheme S σ ⊑ applySubst S τ`. -/
theorem isGenericInstance_applySubst (S : TSubst) {σ : TypeScheme} {τ : MonoType}
    (h : IsGenericInstance σ τ) : IsGenericInstance (applyScheme S σ) (applySubst S τ) := by
  rcases h with ⟨ts, rfl⟩
  exact ⟨fun i => applySubst S (ts i), (applySubst_instBody S ts σ.body).symm⟩

/-- Scheme `σ₁` is at least as general as `σ₂` (`σ₁ ≤_gen σ₂`) when every generic instance of
`σ₂` is also a generic instance of `σ₁`. -/
def SchemeMoreGeneral (σ₁ σ₂ : TypeScheme) : Prop :=
  ∀ τ : MonoType, IsGenericInstance σ₂ τ → IsGenericInstance σ₁ τ

/-- Reflexivity of `SchemeMoreGeneral`. -/
theorem schemeMoreGeneral_refl (σ : TypeScheme) : SchemeMoreGeneral σ σ :=
  fun _ h => h

/-- Transitivity of `SchemeMoreGeneral`. -/
theorem schemeMoreGeneral_trans {σ₁ σ₂ σ₃ : TypeScheme}
    (h₁₂ : SchemeMoreGeneral σ₁ σ₂) (h₂₃ : SchemeMoreGeneral σ₂ σ₃) :
    SchemeMoreGeneral σ₁ σ₃ :=
  fun τ h => h₁₂ τ (h₂₃ τ h)

/-- Abstracts every variable occurring in `vs` to its index `bVar i`, leaving other variables as
`fVar`. -/
def abstractVars (vs : List ℕ) : MonoType → SchemeBody
  | .tVar v =>
    match listIdxOf v vs with
    | some i => .bVar i
    | none => .fVar v
  | .tBase b => .tBase b
  | .tArr a b => .tArr (abstractVars vs a) (abstractVars vs b)
  | .tProd a b => .tProd (abstractVars vs a) (abstractVars vs b)

/-- `abstractVars vs τ` produces a body whose bound indices are all `< vs.length`. -/
theorem wfBound_abstractVars (vs : List ℕ) :
    ∀ τ : MonoType, WFBound vs.length (abstractVars vs τ)
  | .tVar v => by
    simp only [abstractVars]
    cases h : listIdxOf v vs with
    | none => trivial
    | some i => exact (listIdxOf_eq_some h).1
  | .tBase _ => trivial
  | .tArr a b => ⟨wfBound_abstractVars vs a, wfBound_abstractVars vs b⟩
  | .tProd a b => ⟨wfBound_abstractVars vs a, wfBound_abstractVars vs b⟩

/-- Free variables of `abstractVars vs τ` are the variables of `τ` not appearing in `vs`. -/
theorem mem_ftvBody_abstractVars {vs : List ℕ} {w : ℕ} :
    ∀ {τ : MonoType}, w ∈ ftvBody (abstractVars vs τ) ↔ w ∈ ftvMono τ ∧ w ∉ vs
  | .tVar v => by
    simp only [abstractVars, ftvMono, List.mem_singleton]
    cases h : listIdxOf v vs with
    | none =>
      have hv : v ∉ vs := listIdxOf_eq_none_iff.mp h
      simp only [ftvBody, List.mem_singleton]
      exact ⟨fun hEq => ⟨hEq, hEq ▸ hv⟩, fun ⟨hEq, _⟩ => hEq⟩
    | some i =>
      have hv : v ∈ vs := (listIdxOf_eq_some h).2.1
      simp only [ftvBody, List.not_mem_nil, false_iff, not_and, not_not]
      intro hEq; exact hEq ▸ hv
  | .tBase _ => by simp [abstractVars, ftvBody, ftvMono]
  | .tArr a b => by
    simp only [abstractVars, ftvBody, ftvMono, List.mem_append, mem_ftvBody_abstractVars]
    tauto
  | .tProd a b => by
    simp only [abstractVars, ftvBody, ftvMono, List.mem_append, mem_ftvBody_abstractVars]
    tauto

/-- Instantiating `abstractVars vs τ` with `ts` equals applying the substitution mapping
`vs[i] ↦ ts i` (and fixing variables outside `vs`) to `τ`. -/
theorem instBody_abstractVars_eq_applySubst (vs : List ℕ) (ts : ℕ → MonoType) :
    ∀ τ : MonoType,
      instBody ts (abstractVars vs τ) =
        applySubst (fun v => match listIdxOf v vs with | some i => ts i | none => .tVar v) τ
  | .tVar v => by
    simp only [abstractVars, applySubst]
    cases listIdxOf v vs <;> rfl
  | .tBase _ => rfl
  | .tArr a b => by
    simp [abstractVars, instBody, applySubst,
      instBody_abstractVars_eq_applySubst vs ts a,
      instBody_abstractVars_eq_applySubst vs ts b]
  | .tProd a b => by
    simp [abstractVars, instBody, applySubst,
      instBody_abstractVars_eq_applySubst vs ts a,
      instBody_abstractVars_eq_applySubst vs ts b]

/-- List of type variables generalized by `gen Γ τ`: deduplicated variables of `τ` absent from
`ftvEnv Γ`. -/
def genVars (Γ : TypeEnv) (τ : MonoType) : List ℕ :=
  dedupNat ((ftvMono τ).filter (fun v => !(ftvEnv Γ).contains v))

/-- Membership characterization for `genVars Γ τ`. -/
@[simp]
theorem mem_genVars {Γ : TypeEnv} {τ : MonoType} {v : ℕ} :
    v ∈ genVars Γ τ ↔ v ∈ ftvMono τ ∧ v ∉ ftvEnv Γ := by
  simp [genVars]

/-- Hindley–Milner generalization `gen Γ τ`: universally quantifies all type variables of `τ`
that do not occur free in `Γ`. -/
def gen (Γ : TypeEnv) (τ : MonoType) : TypeScheme :=
  let vs := genVars Γ τ
  ⟨vs.length, abstractVars vs τ⟩

/-- Every generalized type scheme `gen Γ τ` is well-formed. -/
theorem wfScheme_gen (Γ : TypeEnv) (τ : MonoType) : WFScheme (gen Γ τ) :=
  wfBound_abstractVars (genVars Γ τ) τ

/-- Every free variable of `gen Γ τ` already lies in `ftvEnv Γ`. -/
theorem ftvScheme_gen_subset (Γ : TypeEnv) (τ : MonoType) {v : ℕ}
    (hv : v ∈ ftvScheme (gen Γ τ)) : v ∈ ftvEnv Γ := by
  simp only [ftvScheme, gen, mem_ftvBody_abstractVars, mem_genVars] at hv
  by_contra hnot
  exact hv.2 ⟨hv.1, hnot⟩

/-- `τ` is always a generic instance of `gen Γ τ`. -/
theorem isGenericInstance_gen_self (Γ : TypeEnv) (τ : MonoType) :
    IsGenericInstance (gen Γ τ) τ := by
  let vs := genVars Γ τ
  refine ⟨fun i => match vs[i]? with | some v => .tVar v | none => .tVar 0, ?_⟩
  rw [gen, instBody_abstractVars_eq_applySubst]
  have heq : applySubst
      (fun v => match listIdxOf v vs with
        | some i => match vs[i]? with | some u => .tVar u | none => .tVar 0
        | none => .tVar v) τ = applySubst idSubst τ := by
    apply applySubst_eq_of_eq_on_ftv
    intro v _
    cases h : listIdxOf v vs with
    | none => rfl
    | some i =>
      have hget := (listIdxOf_eq_some h).2.2
      simp [hget, idSubst]
  rw [heq, applySubst_id]

/-- Shrinking the environment's free type variables makes `gen` more general. -/
theorem gen_moreGeneral_of_ftvEnv_subset {Γ₁ Γ₂ : TypeEnv} (τ : MonoType)
    (hsub : ∀ v ∈ ftvEnv Γ₂, v ∈ ftvEnv Γ₁) :
    SchemeMoreGeneral (gen Γ₂ τ) (gen Γ₁ τ) := by
  intro τ' ⟨ts₁, hinst⟩
  let vs₁ := genVars Γ₁ τ
  let vs₂ := genVars Γ₂ τ
  let ts₂ : ℕ → MonoType := fun j =>
    match vs₂[j]? with
    | some v =>
      match listIdxOf v vs₁ with
      | some i => ts₁ i
      | none => .tVar v
    | none => .tVar 0
  refine ⟨ts₂, ?_⟩
  rw [← hinst]
  simp only [gen, instBody_abstractVars_eq_applySubst]
  apply applySubst_eq_of_eq_on_ftv
  intro v hv
  cases h₂ : listIdxOf v vs₂ with
  | some j =>
    have hget := (listIdxOf_eq_some h₂).2.2
    simp only [ts₂, hget]
    rfl
  | none =>
    have hnot₂ : v ∉ vs₂ := listIdxOf_eq_none_iff.mp h₂
    have hv_in_Γ₂ : v ∈ ftvEnv Γ₂ := by
      by_contra hnot
      exact hnot₂ (mem_genVars.mpr ⟨hv, hnot⟩)
    have hv_in_Γ₁ : v ∈ ftvEnv Γ₁ := hsub v hv_in_Γ₂
    have hnot₁ : v ∉ vs₁ := fun hmem => (mem_genVars.mp hmem).2 hv_in_Γ₁
    rw [listIdxOf_eq_none_iff.mpr hnot₁]

/-- Key renaming-generalization lemma used in both `hmHasType_subst` and `algoW` soundness:
renaming the generalized variables `vs = genVars Γ τ` to fresh indices `≥ M > listMax (ftvEnv (applyEnv S Γ))`
yields a substitution `S'` that agrees with `S` on `ftvEnv Γ` and satisfies
`gen (applyEnv S Γ) (applySubst S' τ) ≤_gen applyScheme S (gen Γ τ)`. -/
theorem gen_subst_fresh_moreGeneral (S : TSubst) (Γ : TypeEnv) (τ : MonoType) :
    ∃ S' : TSubst,
      (∀ v ∈ ftvEnv Γ, S' v = S v) ∧
      SchemeMoreGeneral (gen (applyEnv S Γ) (applySubst S' τ)) (applyScheme S (gen Γ τ)) := by
  let vs := genVars Γ τ
  let M := listMax (ftvEnv (applyEnv S Γ)) + 1
  let S' : TSubst := fun v =>
    match listIdxOf v vs with
    | some i => .tVar (M + i)
    | none => S v
  have hagree : ∀ v ∈ ftvEnv Γ, S' v = S v := by
    intro v hv
    have hnot : v ∉ vs := fun hm => (mem_genVars.mp hm).2 hv
    simp [S', listIdxOf_eq_none_iff.mpr hnot]
  refine ⟨S', hagree, ?_⟩
  intro τ_inst ⟨ts, hinst⟩
  let vs' := genVars (applyEnv S Γ) (applySubst S' τ)
  let ts' : ℕ → MonoType := fun j =>
    match vs'[j]? with
    | some w => if M ≤ w then ts (w - M) else .tVar w
    | none => .tVar 0
  refine ⟨ts', ?_⟩
  rw [← hinst]
  -- Prove leaf-by-leaf on `τ` that both sides agree for all `τ_sub` whose free vars lie in `ftvMono τ`.
  suffices hsub : ∀ τ_sub : MonoType, (∀ v ∈ ftvMono τ_sub, v ∈ ftvMono τ) →
      instBody ts' (abstractVars vs' (applySubst S' τ_sub)) =
        instBody ts (applySchemeBody S (abstractVars vs τ_sub)) by
    exact hsub τ (fun _ h => h)
  intro τ_sub
  induction τ_sub with
  | tVar v =>
    intro hv_in
    have hv : v ∈ ftvMono τ := hv_in v (by simp [ftvMono])
    simp only [abstractVars, applySubst]
    cases hidx : listIdxOf v vs with
    | some i =>
      -- `v` was generalized in `gen Γ τ`; `S' v = tVar (M + i)` is fresh and generalized in `vs'`.
      have hS'v : S' v = .tVar (M + i) := by simp [S', hidx]
      have hMi_in_ftv : M + i ∈ ftvMono (applySubst S' τ) :=
        mem_ftvMono_applySubst.mpr ⟨v, hv, by simp [hS'v, ftvMono]⟩
      have hMi_not_env : M + i ∉ ftvEnv (applyEnv S Γ) := by
        intro hmem
        have hle := le_listMax_of_mem hmem
        omega
      have hMi_in_vs' : M + i ∈ vs' := mem_genVars.mpr ⟨hMi_in_ftv, hMi_not_env⟩
      rcases mem_iff_exists_listIdxOf.mp hMi_in_vs' with ⟨j, hj⟩
      have hget := (listIdxOf_eq_some hj).2.2
      simp only [hS'v, abstractVars, hj, instBody, ts', hget, applySchemeBody]
      have hleM : M ≤ M + i := Nat.le_add_right M i
      simp [hleM]
    | none =>
      -- `v ∉ vs`, so `v ∈ ftvEnv Γ` and `S' v = S v` has all its ftvs in `ftvEnv (applyEnv S Γ)`.
      have hnot_vs : v ∉ vs := listIdxOf_eq_none_iff.mp hidx
      have hv_env : v ∈ ftvEnv Γ := by
        by_contra hnot
        exact hnot_vs (mem_genVars.mpr ⟨hv, hnot⟩)
      have hS'v : S' v = S v := hagree v hv_env
      rw [hS'v]
      simp only [applySchemeBody, instBody_monoToBody]
      rw [instBody_abstractVars_eq_applySubst]
      have heq : applySubst
          (fun w => match listIdxOf w vs' with | some j => ts' j | none => .tVar w) (S v) =
          applySubst idSubst (S v) := by
        apply applySubst_eq_of_eq_on_ftv
        intro w hw
        have hw_env : w ∈ ftvEnv (applyEnv S Γ) := mem_ftvEnv_applyEnv.mpr ⟨v, hv_env, hw⟩
        have hw_not_vs' : w ∉ vs' := fun hm => (mem_genVars.mp hm).2 hw_env
        rw [listIdxOf_eq_none_iff.mpr hw_not_vs']
        rfl
      rw [heq, applySubst_id]
  | tBase _ => intro _; rfl
  | tArr a b iha ihb =>
    intro hsub
    simp only [applySubst, abstractVars, instBody, applySchemeBody]
    congr 1
    · exact iha (fun v hv => hsub v (by simp [ftvMono, hv]))
    · exact ihb (fun v hv => hsub v (by simp [ftvMono, hv]))
  | tProd a b iha ihb =>
    intro hsub
    simp only [applySubst, abstractVars, instBody, applySchemeBody]
    congr 1
    · exact iha (fun v hv => hsub v (by simp [ftvMono, hv]))
    · exact ihb (fun v hv => hsub v (by simp [ftvMono, hv]))

/-- Generalization commutation with substitution for completeness of Algorithm `W`:
`applyScheme R (gen Γ τ) ≤_gen gen (applyEnv R Γ) (applySubst R τ)`. -/
theorem applyScheme_gen_moreGeneral (R : TSubst) (Γ : TypeEnv) (τ : MonoType) :
    SchemeMoreGeneral (applyScheme R (gen Γ τ)) (gen (applyEnv R Γ) (applySubst R τ)) := by
  intro τ_inst ⟨ts_decl, hinst⟩
  let vs_decl := genVars (applyEnv R Γ) (applySubst R τ)
  let vs₁ := genVars Γ τ
  let U_inst : TSubst := fun w =>
    match listIdxOf w vs_decl with
    | some j => ts_decl j
    | none => .tVar w
  have hτ_inst : τ_inst = applySubst U_inst (applySubst R τ) := by
    rw [← hinst, gen, instBody_abstractVars_eq_applySubst]
  let ts_alg : ℕ → MonoType := fun i =>
    match vs₁[i]? with
    | some v => applySubst U_inst (R v)
    | none => .tVar 0
  refine ⟨ts_alg, ?_⟩
  rw [hτ_inst]
  suffices hsub : ∀ τ_sub : MonoType, (∀ v ∈ ftvMono τ_sub, v ∈ ftvMono τ) →
      instBody ts_alg (applySchemeBody R (abstractVars vs₁ τ_sub)) =
        applySubst U_inst (applySubst R τ_sub) by
    exact hsub τ (fun _ h => h)
  intro τ_sub
  induction τ_sub with
  | tVar v =>
    intro hv_in
    have hv : v ∈ ftvMono τ := hv_in v (by simp [ftvMono])
    simp only [abstractVars, applySubst]
    cases hidx : listIdxOf v vs₁ with
    | some i =>
      have hget := (listIdxOf_eq_some hidx).2.2
      simp [applySchemeBody, instBody, ts_alg, hget]
    | none =>
      have hnot₁ : v ∉ vs₁ := listIdxOf_eq_none_iff.mp hidx
      have hv_env : v ∈ ftvEnv Γ := by
        by_contra hnot
        exact hnot₁ (mem_genVars.mpr ⟨hv, hnot⟩)
      simp only [applySchemeBody, instBody_monoToBody]
      symm
      have heq : applySubst U_inst (R v) = applySubst idSubst (R v) := by
        apply applySubst_eq_of_eq_on_ftv
        intro w hw
        have hw_env : w ∈ ftvEnv (applyEnv R Γ) := mem_ftvEnv_applyEnv.mpr ⟨v, hv_env, hw⟩
        have hw_not : w ∉ vs_decl := fun hm => (mem_genVars.mp hm).2 hw_env
        simp [U_inst, listIdxOf_eq_none_iff.mpr hw_not, idSubst]
      rw [heq, applySubst_id]
  | tBase _ => intro _; rfl
  | tArr a b iha ihb =>
    intro hsub
    simp only [abstractVars, applySchemeBody, instBody, applySubst]
    congr 1
    · exact iha (fun v hv => hsub v (by simp [ftvMono, hv]))
    · exact ihb (fun v hv => hsub v (by simp [ftvMono, hv]))
  | tProd a b iha ihb =>
    intro hsub
    simp only [abstractVars, applySchemeBody, instBody, applySubst]
    congr 1
    · exact iha (fun v hv => hsub v (by simp [ftvMono, hv]))
    · exact ihb (fun v hv => hsub v (by simp [ftvMono, hv]))

/-! ## Section 5: Declarative Hindley–Milner Typing Relation & Structural Metatheory -/

/-- Declarative Hindley–Milner typing judgment `Γ ⊢ e : τ` (Milner 1978, Damas–Milner 1982).
Variables are instantiated via `IsGenericInstance`, λ-parameters are monomorphic, and `let`
generalizes the bound expression's type over free variables not occurring in `Γ`. -/
inductive HMHasType : TypeEnv → Expr → MonoType → Prop where
  | var {Γ : TypeEnv} {x : VarName} {σ : TypeScheme} {τ : MonoType}
      (hlook : lookupEnv Γ x = some σ)
      (hinst : IsGenericInstance σ τ) :
      HMHasType Γ (.var x) τ
  | litBool {Γ : TypeEnv} (b : Bool) :
      HMHasType Γ (.litBool b) (.tBase .bool)
  | litInt {Γ : TypeEnv} (n : Int) :
      HMHasType Γ (.litInt n) (.tBase .int)
  | lam {Γ : TypeEnv} {x : VarName} {body : Expr} {τ₁ τ₂ : MonoType}
      (hbody : HMHasType ((x, monoToScheme τ₁) :: Γ) body τ₂) :
      HMHasType Γ (.lam x body) (.tArr τ₁ τ₂)
  | app {Γ : TypeEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : MonoType}
      (hfun : HMHasType Γ e₁ (.tArr τ₁ τ₂))
      (harg : HMHasType Γ e₂ τ₁) :
      HMHasType Γ (.app e₁ e₂) τ₂
  | letIn {Γ : TypeEnv} {x : VarName} {e₁ e₂ : Expr} {τ₁ τ₂ : MonoType}
      (h₁ : HMHasType Γ e₁ τ₁)
      (h₂ : HMHasType ((x, gen Γ τ₁) :: Γ) e₂ τ₂) :
      HMHasType Γ (.letIn x e₁ e₂) τ₂
  | pair {Γ : TypeEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : MonoType}
      (h₁ : HMHasType Γ e₁ τ₁)
      (h₂ : HMHasType Γ e₂ τ₂) :
      HMHasType Γ (.pair e₁ e₂) (.tProd τ₁ τ₂)
  | fst {Γ : TypeEnv} {e : Expr} {τ₁ τ₂ : MonoType}
      (h : HMHasType Γ e (.tProd τ₁ τ₂)) :
      HMHasType Γ (.fst e) τ₁
  | snd {Γ : TypeEnv} {e : Expr} {τ₁ τ₂ : MonoType}
      (h : HMHasType Γ e (.tProd τ₁ τ₂)) :
      HMHasType Γ (.snd e) τ₂

/-- Environment `Γ₂` is at least as general as `Γ₁`: every variable bound in `Γ₁` is bound to
a more-general scheme in `Γ₂`, and `ftvEnv Γ₂ ⊆ ftvEnv Γ₁`. -/
def EnvMoreGeneral (Γ₂ Γ₁ : TypeEnv) : Prop :=
  (∀ x σ₁, lookupEnv Γ₁ x = some σ₁ →
    ∃ σ₂, lookupEnv Γ₂ x = some σ₂ ∧ SchemeMoreGeneral σ₂ σ₁) ∧
  (∀ v ∈ ftvEnv Γ₂, v ∈ ftvEnv Γ₁)

/-- Extending both environments with the same variable and more-general scheme preserves
`EnvMoreGeneral`, provided `ftvScheme σ₂ ⊆ ftvEnv Γ₂ ∪ ftvScheme σ₁`. -/
theorem envMoreGeneral_cons {Γ₂ Γ₁ : TypeEnv} {x : VarName} {σ₂ σ₁ : TypeScheme}
    (hΓ : EnvMoreGeneral Γ₂ Γ₁)
    (hσ : SchemeMoreGeneral σ₂ σ₁)
    (hftv : ∀ v ∈ ftvScheme σ₂, v ∈ ftvScheme σ₁ ∨ v ∈ ftvEnv Γ₁) :
    EnvMoreGeneral ((x, σ₂) :: Γ₂) ((x, σ₁) :: Γ₁) := by
  constructor
  · intro y σy hlook
    by_cases hxy : x = y
    · subst hxy
      simp only [lookupEnv_cons_self, Option.some.injEq] at hlook
      subst hlook
      exact ⟨σ₂, lookupEnv_cons_self x σ₂ Γ₂, hσ⟩
    · rw [lookupEnv_cons_ne hxy] at hlook
      rw [lookupEnv_cons_ne hxy]
      exact hΓ.1 y σy hlook
  · intro v hv
    simp only [ftvEnv, List.flatMap_cons, List.mem_append] at hv ⊢
    rcases hv with hvσ | hvΓ
    · exact hftv v hvσ
    · exact Or.inr (hΓ.2 v hvΓ)

/-- Generalization strengthening: if `Γ₁ ⊢ e : τ` and `EnvMoreGeneral Γ₂ Γ₁`, then `Γ₂ ⊢ e : τ`. -/
theorem hmHasType_env_more_general {e : Expr} :
    ∀ {Γ₁ Γ₂ : TypeEnv} {τ : MonoType},
      HMHasType Γ₁ e τ → EnvMoreGeneral Γ₂ Γ₁ → HMHasType Γ₂ e τ := by
  induction e with
  | var x =>
    intro Γ₁ Γ₂ τ h hΓ
    cases h with
    | var hlook hinst =>
      rcases hΓ.1 x _ hlook with ⟨σ₂, hlook₂, hmore⟩
      exact HMHasType.var hlook₂ (hmore τ hinst)
  | litBool b =>
    intro Γ₁ Γ₂ τ h _
    cases h; exact HMHasType.litBool b
  | litInt n =>
    intro Γ₁ Γ₂ τ h _
    cases h; exact HMHasType.litInt n
  | lam x body ih =>
    intro Γ₁ Γ₂ τ h hΓ
    cases h with
    | lam hbody =>
      apply HMHasType.lam
      exact ih hbody (envMoreGeneral_cons hΓ (schemeMoreGeneral_refl _) (fun _ hv => Or.inl hv))
  | app e₁ e₂ ih₁ ih₂ =>
    intro Γ₁ Γ₂ τ h hΓ
    cases h with
    | app hfun harg => exact HMHasType.app (ih₁ hfun hΓ) (ih₂ harg hΓ)
  | letIn x e₁ e₂ ih₁ ih₂ =>
    intro Γ₁ Γ₂ τ h hΓ
    cases h with
    | letIn h₁ h₂ =>
      apply HMHasType.letIn (ih₁ h₁ hΓ)
      refine ih₂ h₂ (envMoreGeneral_cons hΓ (gen_moreGeneral_of_ftvEnv_subset _ hΓ.2) ?_)
      intro v hv
      exact Or.inr (hΓ.2 v (ftvScheme_gen_subset Γ₂ _ hv))
  | pair e₁ e₂ ih₁ ih₂ =>
    intro Γ₁ Γ₂ τ h hΓ
    cases h with
    | pair h₁ h₂ => exact HMHasType.pair (ih₁ h₁ hΓ) (ih₂ h₂ hΓ)
  | fst e ih =>
    intro Γ₁ Γ₂ τ h hΓ
    cases h with
    | fst he => exact HMHasType.fst (ih he hΓ)
  | snd e ih =>
    intro Γ₁ Γ₂ τ h hΓ
    cases h with
    | snd he => exact HMHasType.snd (ih he hΓ)

/-- Substitution stability of Hindley–Milner typing:
if `Γ ⊢ e : τ`, then `applyEnv S Γ ⊢ e : applySubst S τ` for every type substitution `S`. -/
theorem hmHasType_subst {e : Expr} :
    ∀ {Γ : TypeEnv} {τ : MonoType} (S : TSubst),
      HMHasType Γ e τ → HMHasType (applyEnv S Γ) e (applySubst S τ) := by
  induction e with
  | var x =>
    intro Γ τ S h
    cases h with
    | @var _ _ σ _ hlook hinst =>
      have hlook' : lookupEnv (applyEnv S Γ) x = some (applyScheme S σ) := by
        rw [lookupEnv_applyEnv, hlook]; rfl
      exact HMHasType.var hlook' (isGenericInstance_applySubst S hinst)
  | litBool b =>
    intro Γ τ S h
    cases h; exact HMHasType.litBool b
  | litInt n =>
    intro Γ τ S h
    cases h; exact HMHasType.litInt n
  | lam x body ih =>
    intro Γ τ S h
    cases h with
    | lam hbody =>
      apply HMHasType.lam
      have h' := ih S hbody
      simp only [applyEnv, List.map_cons, applyScheme_monoToScheme] at h'
      exact h'
  | app e₁ e₂ ih₁ ih₂ =>
    intro Γ τ S h
    cases h with
    | app hfun harg =>
      have hf := ih₁ S hfun
      simp only [applySubst] at hf
      exact HMHasType.app hf (ih₂ S harg)
  | letIn x e₁ e₂ ih₁ ih₂ =>
    intro Γ τ S h
    cases h with
    | letIn h₁ h₂ =>
      rcases gen_subst_fresh_moreGeneral S Γ _ with ⟨S', hagree, hmore⟩
      have h₁' := ih₁ S' h₁
      rw [applyEnv_eq_of_eq_on_ftv hagree] at h₁'
      have h₂' := ih₂ S h₂
      simp only [applyEnv, List.map_cons] at h₂'
      apply HMHasType.letIn h₁'
      refine hmHasType_env_more_general h₂'
        (envMoreGeneral_cons ⟨fun _ _ hl => ⟨_, hl, schemeMoreGeneral_refl _⟩, fun _ hv => hv⟩
          hmore ?_)
      intro v hv
      exact Or.inr (ftvScheme_gen_subset (applyEnv S Γ) _ hv)
  | pair e₁ e₂ ih₁ ih₂ =>
    intro Γ τ S h
    cases h with
    | pair h₁ h₂ => exact HMHasType.pair (ih₁ S h₁) (ih₂ S h₂)
  | fst e ih =>
    intro Γ τ S h
    cases h with
    | fst he =>
      have he' := ih S he
      simp only [applySubst] at he'
      exact HMHasType.fst he'
  | snd e ih =>
    intro Γ τ S h
    cases h with
    | snd he =>
      have he' := ih S he
      simp only [applySubst] at he'
      exact HMHasType.snd he'

/-- Environment weakening: appending extra bindings `Γ` to the tail of `Δ` preserves typing. -/
theorem hmHasType_weaken {e : Expr} :
    ∀ {Δ Γ : TypeEnv} {τ : MonoType}, HMHasType Δ e τ → HMHasType (Δ ++ Γ) e τ := by
  induction e with
  | var x =>
    intro Δ Γ τ h
    cases h with
    | var hlook hinst => exact HMHasType.var (lookupEnv_append_of_some hlook) hinst
  | litBool b =>
    intro Δ Γ τ h
    cases h; exact HMHasType.litBool b
  | litInt n =>
    intro Δ Γ τ h
    cases h; exact HMHasType.litInt n
  | lam x body ih =>
    intro Δ Γ τ h
    cases h with
    | lam hbody => exact HMHasType.lam (ih hbody)
  | app e₁ e₂ ih₁ ih₂ =>
    intro Δ Γ τ h
    cases h with
    | app hfun harg => exact HMHasType.app (ih₁ hfun) (ih₂ harg)
  | letIn x e₁ e₂ ih₁ ih₂ =>
    intro Δ Γ τ h
    cases h with
    | letIn h₁ h₂ =>
      rename_i τ₁
      -- Shift the generalized variables of `τ₁` above `listMax (ftvEnv (Δ ++ Γ))` so they
      -- remain uncaptured after appending `Γ`.
      let vs := genVars Δ τ₁
      let M := listMax (ftvEnv (Δ ++ Γ)) + 1
      let S : TSubst := fun v =>
        match listIdxOf v vs with
        | some i => .tVar (M + i)
        | none => .tVar v
      have hS_Δ : applyEnv S Δ = Δ := by
        trans applyEnv idSubst Δ
        · apply applyEnv_eq_of_eq_on_ftv
          intro v hv
          have hnot : v ∉ vs := fun hm => (mem_genVars.mp hm).2 hv
          simp [S, listIdxOf_eq_none_iff.mpr hnot, idSubst]
        · exact applyEnv_id Δ
      have h₁_shifted : HMHasType Δ e₁ (applySubst S τ₁) := by
        have hs := hmHasType_subst S h₁
        rw [hS_Δ] at hs
        exact hs
      have h₁_weak : HMHasType (Δ ++ Γ) e₁ (applySubst S τ₁) := ih₁ h₁_shifted
      have h₂_weak : HMHasType ((x, gen Δ τ₁) :: (Δ ++ Γ)) e₂ τ := ih₂ h₂
      -- Show `gen (Δ ++ Γ) (applySubst S τ₁) ≤_gen gen Δ τ₁`.
      have hmore : SchemeMoreGeneral (gen (Δ ++ Γ) (applySubst S τ₁)) (gen Δ τ₁) := by
        intro τ_inst ⟨ts, hinst⟩
        let vs' := genVars (Δ ++ Γ) (applySubst S τ₁)
        let ts' : ℕ → MonoType := fun j =>
          match vs'[j]? with
          | some w => if M ≤ w then ts (w - M) else .tVar w
          | none => .tVar 0
        refine ⟨ts', ?_⟩
        rw [← hinst]
        suffices hsub : ∀ τ_sub : MonoType, (∀ v ∈ ftvMono τ_sub, v ∈ ftvMono τ₁) →
            instBody ts' (abstractVars vs' (applySubst S τ_sub)) =
              instBody ts (abstractVars vs τ_sub) by
          exact hsub τ₁ (fun _ h => h)
        intro τ_sub
        induction τ_sub with
        | tVar v =>
          intro hv_in
          have hv : v ∈ ftvMono τ₁ := hv_in v (by simp [ftvMono])
          simp only [abstractVars, applySubst]
          cases hidx : listIdxOf v vs with
          | some i =>
            have hSv : S v = .tVar (M + i) := by simp [S, hidx]
            have hMi_in : M + i ∈ ftvMono (applySubst S τ₁) :=
              mem_ftvMono_applySubst.mpr ⟨v, hv, by simp [hSv, ftvMono]⟩
            have hMi_not : M + i ∉ ftvEnv (Δ ++ Γ) := by
              intro hm; have hle := le_listMax_of_mem hm; omega
            have hMi_vs' : M + i ∈ vs' := mem_genVars.mpr ⟨hMi_in, hMi_not⟩
            rcases mem_iff_exists_listIdxOf.mp hMi_vs' with ⟨j, hj⟩
            have hget := (listIdxOf_eq_some hj).2.2
            have hleM : M ≤ M + i := Nat.le_add_right M i
            simp only [hSv, abstractVars, hj, instBody, ts', hget, hleM, ↓reduceIte,
              Nat.add_sub_cancel_left]
          | none =>
            have hnot : v ∉ vs := listIdxOf_eq_none_iff.mp hidx
            have hv_Δ : v ∈ ftvEnv Δ := by
              by_contra hn; exact hnot (mem_genVars.mpr ⟨hv, hn⟩)
            have hv_ΔΓ : v ∈ ftvEnv (Δ ++ Γ) := by
              simp [ftvEnv] at hv_Δ ⊢; exact Or.inl hv_Δ
            have hv_not' : v ∉ vs' := fun hm => (mem_genVars.mp hm).2 hv_ΔΓ
            have hSv : S v = .tVar v := by simp [S, hidx]
            simp [hSv, abstractVars, listIdxOf_eq_none_iff.mpr hv_not', instBody]
        | tBase _ => intro _; rfl
        | tArr a b iha' ihb' =>
          intro hsub
          simp only [applySubst, abstractVars, instBody]
          congr 1
          · exact iha' (fun v hv => hsub v (by simp [ftvMono, hv]))
          · exact ihb' (fun v hv => hsub v (by simp [ftvMono, hv]))
        | tProd a b iha' ihb' =>
          intro hsub
          simp only [applySubst, abstractVars, instBody]
          congr 1
          · exact iha' (fun v hv => hsub v (by simp [ftvMono, hv]))
          · exact ihb' (fun v hv => hsub v (by simp [ftvMono, hv]))
      apply HMHasType.letIn h₁_weak
      refine hmHasType_env_more_general h₂_weak
        (envMoreGeneral_cons ⟨fun _ _ hl => ⟨_, hl, schemeMoreGeneral_refl _⟩, fun _ hv => hv⟩
          hmore ?_)
      intro v hv
      exact Or.inr (ftvScheme_gen_subset (Δ ++ Γ) _ hv)
  | pair e₁ e₂ ih₁ ih₂ =>
    intro Δ Γ τ h
    cases h with
    | pair h₁ h₂ => exact HMHasType.pair (ih₁ h₁) (ih₂ h₂)
  | fst e ih =>
    intro Δ Γ τ h
    cases h with
    | fst he => exact HMHasType.fst (ih he)
  | snd e ih =>
    intro Δ Γ τ h
    cases h with
    | snd he => exact HMHasType.snd (ih he)

/-- Closed-term specialization of weakening: any expression typable in `[]` has the same type in
any typing environment `Γ`. -/
theorem hmHasType_weaken_nil {Γ : TypeEnv} {e : Expr} {τ : MonoType}
    (h : HMHasType [] e τ) : HMHasType Γ e τ :=
  hmHasType_weaken (Δ := []) (Γ := Γ) h

/-- Every generic instance of `gen [] τ` is a valid closed type of `e` whenever `[] ⊢ e : τ`. -/
theorem hmHasType_of_gen_nil_instance {e : Expr} {τ τ' : MonoType}
    (h : HMHasType [] e τ) (hinst : IsGenericInstance (gen [] τ) τ') :
    HMHasType [] e τ' := by
  rcases hinst with ⟨ts, rfl⟩
  rw [gen, instBody_abstractVars_eq_applySubst]
  exact hmHasType_subst _ h

/-! ## Section 6: Call-by-Value Operational Semantics & Milner's Type Soundness -/

/-- Term substitution `substExpr x v e`: substitutes a closed expression `v` for all free
occurrences of term variable `x` in `e`. -/
def substExpr (x : VarName) (v : Expr) : Expr → Expr
  | .var y => if y = x then v else .var y
  | .litBool b => .litBool b
  | .litInt n => .litInt n
  | .lam y body => if y = x then .lam y body else .lam y (substExpr x v body)
  | .app e₁ e₂ => .app (substExpr x v e₁) (substExpr x v e₂)
  | .letIn y e₁ e₂ =>
    .letIn y (substExpr x v e₁) (if y = x then e₂ else substExpr x v e₂)
  | .pair e₁ e₂ => .pair (substExpr x v e₁) (substExpr x v e₂)
  | .fst e => .fst (substExpr x v e)
  | .snd e => .snd (substExpr x v e)

/-- Helper: `lookupEnv` after dropping a non-shadowed binding `(x, σ)` from `Γ₁ ++ (x, σ) :: Γ₂`. -/
private theorem lookupEnv_remove_ne {Γ₁ Γ₂ : TypeEnv} {x y : VarName} {σ : TypeScheme}
    (hyx : y ≠ x) :
    lookupEnv (Γ₁ ++ (x, σ) :: Γ₂) y = lookupEnv (Γ₁ ++ Γ₂) y := by
  induction Γ₁ with
  | nil =>
    simp [lookupEnv, beq_false_of_ne (Ne.symm hyx)]
  | cons p rest ih =>
    rcases p with ⟨z, σ'⟩
    simp only [List.cons_append, lookupEnv]
    by_cases hzy : (z == y) = true
    · simp [hzy]
    · simp only [Bool.not_eq_true] at hzy
      simp [hzy, ih]

/-- Helper: `lookupEnv` finds `(x, σ)` when `x` is not bound in `Γ₁`. -/
private theorem lookupEnv_middle_of_not_bound {Γ₁ Γ₂ : TypeEnv} {x : VarName} {σ : TypeScheme}
    (hnot : lookupEnv Γ₁ x = none) :
    lookupEnv (Γ₁ ++ (x, σ) :: Γ₂) x = some σ := by
  induction Γ₁ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨z, σ'⟩
    simp only [lookupEnv] at hnot
    simp only [List.cons_append, lookupEnv]
    by_cases hzx : (z == x) = true
    · rw [hzx] at hnot; simp at hnot
    · simp only [Bool.not_eq_true] at hzx
      rw [hzx] at hnot ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hnot ⊢
      exact ih hnot

/-- Helper: removing a middle binding `(x, σ)` only shrinks `ftvEnv`. -/
private theorem ftvEnv_remove_subset (Γ₁ Γ₂ : TypeEnv) (x : VarName) (σ : TypeScheme)
    {w : ℕ} (hw : w ∈ ftvEnv (Γ₁ ++ Γ₂)) : w ∈ ftvEnv (Γ₁ ++ (x, σ) :: Γ₂) := by
  simp only [ftvEnv, List.flatMap_append, List.flatMap_cons, List.mem_append] at hw ⊢
  rcases hw with h₁ | h₂
  · exact Or.inl h₁
  · exact Or.inr (Or.inr h₂)

/-- Polymorphic term-substitution lemma: substituting a closed expression `v` satisfying every
generic instance of `σ` preserves Hindley–Milner typing. -/
theorem hmHasType_term_subst {e : Expr} :
    ∀ {Γ₁ Γ₂ : TypeEnv} {x : VarName} {σ : TypeScheme} {v : Expr} {τ : MonoType},
      HMHasType (Γ₁ ++ (x, σ) :: Γ₂) e τ →
      lookupEnv Γ₁ x = none →
      (∀ τ', IsGenericInstance σ τ' → HMHasType [] v τ') →
      HMHasType (Γ₁ ++ Γ₂) (substExpr x v e) τ := by
  induction e with
  | var y =>
    intro Γ₁ Γ₂ x σ v τ h hnot hv
    cases h with
    | var hlook hinst =>
      simp only [substExpr]
      by_cases hyx : y = x
      · subst hyx
        rw [lookupEnv_middle_of_not_bound hnot, Option.some.injEq] at hlook
        subst hlook
        simp only [↓reduceIte]
        exact hmHasType_weaken_nil (hv τ hinst)
      · rw [lookupEnv_remove_ne hyx] at hlook
        simp only [hyx, ↓reduceIte]
        exact HMHasType.var hlook hinst
  | litBool b =>
    intro _ _ _ _ _ _ h _ _
    cases h; exact HMHasType.litBool b
  | litInt n =>
    intro _ _ _ _ _ _ h _ _
    cases h; exact HMHasType.litInt n
  | lam y body ih =>
    intro Γ₁ Γ₂ x σ v τ h hnot hv
    cases h with
    | lam hbody =>
      rename_i τ₁ τ₂
      simp only [substExpr]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        apply HMHasType.lam
        refine hmHasType_env_more_general hbody ⟨?_, ?_⟩
        · intro z σz hlook
          by_cases hzx : z = y
          · subst hzx
            simp only [lookupEnv_cons_self, Option.some.injEq] at hlook
            subst hlook
            exact ⟨monoToScheme τ₁, lookupEnv_cons_self z _ _, schemeMoreGeneral_refl _⟩
          · rw [lookupEnv_cons_ne (Ne.symm hzx), lookupEnv_remove_ne hzx] at hlook
            rw [lookupEnv_cons_ne (Ne.symm hzx)]
            exact ⟨σz, hlook, schemeMoreGeneral_refl _⟩
        · intro w hw
          simp only [ftvEnv, List.flatMap_cons, List.mem_append] at hw ⊢
          rcases hw with hw₁ | hw₂
          · exact Or.inl hw₁
          · exact Or.inr (ftvEnv_remove_subset Γ₁ Γ₂ y σ hw₂)
      · simp only [hyx, ↓reduceIte]
        apply HMHasType.lam
        have hnot' : lookupEnv ((y, monoToScheme τ₁) :: Γ₁) x = none := by
          rw [lookupEnv_cons_ne hyx]; exact hnot
        exact ih (Γ₁ := (y, monoToScheme τ₁) :: Γ₁) hbody hnot' hv
  | app e₁ e₂ ih₁ ih₂ =>
    intro Γ₁ Γ₂ x σ v τ h hnot hv
    cases h with
    | app hfun harg =>
      exact HMHasType.app (ih₁ hfun hnot hv) (ih₂ harg hnot hv)
  | letIn y e₁ e₂ ih₁ ih₂ =>
    intro Γ₁ Γ₂ x σ v τ h hnot hv
    cases h with
    | letIn h₁ h₂ =>
      rename_i τ₁
      have h₁' := ih₁ h₁ hnot hv
      have hgen_more : SchemeMoreGeneral (gen (Γ₁ ++ Γ₂) τ₁) (gen (Γ₁ ++ (x, σ) :: Γ₂) τ₁) :=
        gen_moreGeneral_of_ftvEnv_subset τ₁ (fun _ hw => ftvEnv_remove_subset Γ₁ Γ₂ x σ hw)
      simp only [substExpr]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        apply HMHasType.letIn h₁'
        refine hmHasType_env_more_general h₂ ⟨?_, ?_⟩
        · intro z σz hlook
          by_cases hzx : z = y
          · subst hzx
            simp only [lookupEnv_cons_self, Option.some.injEq] at hlook
            subst hlook
            exact ⟨gen (Γ₁ ++ Γ₂) τ₁, lookupEnv_cons_self z _ _, hgen_more⟩
          · rw [lookupEnv_cons_ne (Ne.symm hzx), lookupEnv_remove_ne hzx] at hlook
            rw [lookupEnv_cons_ne (Ne.symm hzx)]
            exact ⟨σz, hlook, schemeMoreGeneral_refl _⟩
        · intro w hw
          simp only [ftvEnv, List.flatMap_cons, List.mem_append] at hw ⊢
          rcases hw with hw₁ | hw₂
          · exact Or.inr (ftvEnv_remove_subset Γ₁ Γ₂ y σ (ftvScheme_gen_subset (Γ₁ ++ Γ₂) τ₁ hw₁))
          · exact Or.inr (ftvEnv_remove_subset Γ₁ Γ₂ y σ hw₂)
      · simp only [hyx, ↓reduceIte]
        apply HMHasType.letIn h₁'
        have h₂_gen : HMHasType ((y, gen (Γ₁ ++ Γ₂) τ₁) :: (Γ₁ ++ (x, σ) :: Γ₂)) e₂ τ := by
          refine hmHasType_env_more_general h₂
            (envMoreGeneral_cons ⟨fun _ _ hl => ⟨_, hl, schemeMoreGeneral_refl _⟩, fun _ hw => hw⟩
              hgen_more ?_)
          intro w hw
          exact Or.inr (ftvEnv_remove_subset Γ₁ Γ₂ x σ (ftvScheme_gen_subset (Γ₁ ++ Γ₂) τ₁ hw))
        have hnot' : lookupEnv ((y, gen (Γ₁ ++ Γ₂) τ₁) :: Γ₁) x = none := by
          rw [lookupEnv_cons_ne hyx]; exact hnot
        exact ih₂ (Γ₁ := (y, gen (Γ₁ ++ Γ₂) τ₁) :: Γ₁) h₂_gen hnot' hv
  | pair e₁ e₂ ih₁ ih₂ =>
    intro Γ₁ Γ₂ x σ v τ h hnot hv
    cases h with
    | pair h₁ h₂ => exact HMHasType.pair (ih₁ h₁ hnot hv) (ih₂ h₂ hnot hv)
  | fst e ih =>
    intro Γ₁ Γ₂ x σ v τ h hnot hv
    cases h with
    | fst he => exact HMHasType.fst (ih he hnot hv)
  | snd e ih =>
    intro Γ₁ Γ₂ x σ v τ h hnot hv
    cases h with
    | snd he => exact HMHasType.snd (ih he hnot hv)

/-- Call-by-value values: base literals, λ-abstractions, and pairs of values. -/
inductive IsValue : Expr → Prop where
  | litBool (b : Bool) : IsValue (.litBool b)
  | litInt (n : Int) : IsValue (.litInt n)
  | lam (x : VarName) (body : Expr) : IsValue (.lam x body)
  | pair {v₁ v₂ : Expr} (h₁ : IsValue v₁) (h₂ : IsValue v₂) : IsValue (.pair v₁ v₂)

/-- Small-step call-by-value operational semantics of Core ML. -/
inductive Step : Expr → Expr → Prop where
  | appL {e₁ e₁' e₂ : Expr} (h : Step e₁ e₁') : Step (.app e₁ e₂) (.app e₁' e₂)
  | appR {v₁ e₂ e₂' : Expr} (hv : IsValue v₁) (h : Step e₂ e₂') :
      Step (.app v₁ e₂) (.app v₁ e₂')
  | appBeta {x : VarName} {body v₂ : Expr} (hv : IsValue v₂) :
      Step (.app (.lam x body) v₂) (substExpr x v₂ body)
  | letStep {x : VarName} {e₁ e₁' e₂ : Expr} (h : Step e₁ e₁') :
      Step (.letIn x e₁ e₂) (.letIn x e₁' e₂)
  | letBeta {x : VarName} {v₁ e₂ : Expr} (hv : IsValue v₁) :
      Step (.letIn x v₁ e₂) (substExpr x v₁ e₂)
  | pairL {e₁ e₁' e₂ : Expr} (h : Step e₁ e₁') : Step (.pair e₁ e₂) (.pair e₁' e₂)
  | pairR {v₁ e₂ e₂' : Expr} (hv : IsValue v₁) (h : Step e₂ e₂') :
      Step (.pair v₁ e₂) (.pair v₁ e₂')
  | fstStep {e e' : Expr} (h : Step e e') : Step (.fst e) (.fst e')
  | fstBeta {v₁ v₂ : Expr} (h₁ : IsValue v₁) (h₂ : IsValue v₂) :
      Step (.fst (.pair v₁ v₂)) v₁
  | sndStep {e e' : Expr} (h : Step e e') : Step (.snd e) (.snd e')
  | sndBeta {v₁ v₂ : Expr} (h₁ : IsValue v₁) (h₂ : IsValue v₂) :
      Step (.snd (.pair v₁ v₂)) v₂

/-- Reflexive-transitive closure of `Step`. -/
inductive StepStar : Expr → Expr → Prop where
  | refl (e : Expr) : StepStar e e
  | tail {e₁ e₂ e₃ : Expr} (h₁ : Step e₁ e₂) (h₂ : StepStar e₂ e₃) : StepStar e₁ e₃

/-- An expression is stuck ("goes wrong" in Milner's terminology) if it is neither a value nor
able to take a small-step reduction. -/
def IsStuck (e : Expr) : Prop :=
  ¬ IsValue e ∧ ¬ ∃ e', Step e e'

/-- Canonical forms for arrow-typed closed values. -/
theorem canonical_arr {v : Expr} {τ₁ τ₂ : MonoType}
    (hv : IsValue v) (ht : HMHasType [] v (.tArr τ₁ τ₂)) :
    ∃ x body, v = .lam x body := by
  cases hv with
  | litBool _ => cases ht
  | litInt _ => cases ht
  | lam x body => exact ⟨x, body, rfl⟩
  | pair _ _ => cases ht

/-- Canonical forms for product-typed closed values. -/
theorem canonical_prod {v : Expr} {τ₁ τ₂ : MonoType}
    (hv : IsValue v) (ht : HMHasType [] v (.tProd τ₁ τ₂)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ ∧ IsValue v₁ ∧ IsValue v₂ := by
  cases hv with
  | litBool _ => cases ht
  | litInt _ => cases ht
  | lam _ _ => cases ht
  | pair h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

/-- Progress: every closed well-typed Core ML expression is either a value or can take a step. -/
theorem hm_progress {e : Expr} {τ : MonoType} (ht : HMHasType [] e τ) :
    IsValue e ∨ ∃ e', Step e e' := by
  generalize hΓ : ([] : TypeEnv) = Γ at ht
  induction ht with
  | var hlook _ =>
    subst hΓ; simp [lookupEnv] at hlook
  | litBool b => exact Or.inl (IsValue.litBool b)
  | litInt n => exact Or.inl (IsValue.litInt n)
  | lam _ _ => exact Or.inl (IsValue.lam _ _)
  | app hfun harg ih₁ ih₂ =>
    subst hΓ
    rcases ih₁ rfl with hv₁ | ⟨e₁', hs₁⟩
    · rcases ih₂ rfl with hv₂ | ⟨e₂', hs₂⟩
      · rcases canonical_arr hv₁ hfun with ⟨x, body, rfl⟩
        exact Or.inr ⟨substExpr x _ body, Step.appBeta hv₂⟩
      · exact Or.inr ⟨_, Step.appR hv₁ hs₂⟩
    · exact Or.inr ⟨_, Step.appL hs₁⟩
  | letIn _ _ ih₁ _ =>
    subst hΓ
    rcases ih₁ rfl with hv₁ | ⟨e₁', hs₁⟩
    · exact Or.inr ⟨_, Step.letBeta hv₁⟩
    · exact Or.inr ⟨_, Step.letStep hs₁⟩
  | pair _ _ ih₁ ih₂ =>
    subst hΓ
    rcases ih₁ rfl with hv₁ | ⟨e₁', hs₁⟩
    · rcases ih₂ rfl with hv₂ | ⟨e₂', hs₂⟩
      · exact Or.inl (IsValue.pair hv₁ hv₂)
      · exact Or.inr ⟨_, Step.pairR hv₁ hs₂⟩
    · exact Or.inr ⟨_, Step.pairL hs₁⟩
  | fst hpair ih =>
    subst hΓ
    rcases ih rfl with hv | ⟨e', hs⟩
    · rcases canonical_prod hv hpair with ⟨v₁, v₂, rfl, hv₁, hv₂⟩
      exact Or.inr ⟨v₁, Step.fstBeta hv₁ hv₂⟩
    · exact Or.inr ⟨_, Step.fstStep hs⟩
  | snd hpair ih =>
    subst hΓ
    rcases ih rfl with hv | ⟨e', hs⟩
    · rcases canonical_prod hv hpair with ⟨v₁, v₂, rfl, hv₁, hv₂⟩
      exact Or.inr ⟨v₂, Step.sndBeta hv₁ hv₂⟩
    · exact Or.inr ⟨_, Step.sndStep hs⟩

/-- Preservation (Subject Reduction): small-step evaluation preserves closed Hindley–Milner
types. -/
theorem hm_preservation {e e' : Expr} {τ : MonoType}
    (ht : HMHasType [] e τ) (hs : Step e e') : HMHasType [] e' τ := by
  induction hs generalizing τ with
  | appL _ ih =>
    cases ht with
    | app hfun harg => exact HMHasType.app (ih hfun) harg
  | appR _ _ ih =>
    cases ht with
    | app hfun harg => exact HMHasType.app hfun (ih harg)
  | appBeta _ =>
    cases ht with
    | app hfun harg =>
      cases hfun with
      | lam hbody =>
        refine hmHasType_term_subst (Γ₁ := []) (Γ₂ := []) hbody rfl ?_
        intro τ' hinst
        rw [isGenericInstance_monoToScheme_iff.mp hinst] at harg
        exact harg
  | letStep _ ih =>
    cases ht with
    | letIn h₁ h₂ => exact HMHasType.letIn (ih h₁) h₂
  | letBeta _ =>
    cases ht with
    | letIn h₁ h₂ =>
      refine hmHasType_term_subst (Γ₁ := []) (Γ₂ := []) h₂ rfl ?_
      intro τ' hinst
      exact hmHasType_of_gen_nil_instance h₁ hinst
  | pairL _ ih =>
    cases ht with
    | pair h₁ h₂ => exact HMHasType.pair (ih h₁) h₂
  | pairR _ _ ih =>
    cases ht with
    | pair h₁ h₂ => exact HMHasType.pair h₁ (ih h₂)
  | fstStep _ ih =>
    cases ht with
    | fst he => exact HMHasType.fst (ih he)
  | fstBeta _ _ =>
    cases ht with
    | fst he =>
      cases he with
      | pair h₁ _ => exact h₁
  | sndStep _ ih =>
    cases ht with
    | snd he => exact HMHasType.snd (ih he)
  | sndBeta _ _ =>
    cases ht with
    | snd he =>
      cases he with
      | pair _ h₂ => exact h₂

/-- Multi-step preservation: `StepStar` preserves closed Hindley–Milner typing. -/
theorem hm_preservation_star {e e' : Expr} {τ : MonoType}
    (ht : HMHasType [] e τ) (hs : StepStar e e') : HMHasType [] e' τ := by
  induction hs with
  | refl _ => exact ht
  | tail h₁ _ ih => exact ih (hm_preservation ht h₁)

/-- **Milner's Semantic Type Soundness ("Well-Typed Programs Cannot Go Wrong", Milner 1978):**
no multi-step reduct `e'` of a well-typed closed Core ML program `e` is ever stuck. -/
theorem milner78_type_soundness {e e' : Expr} {τ : MonoType}
    (ht : HMHasType [] e τ) (hs : StepStar e e') : ¬ IsStuck e' := by
  have ht' := hm_preservation_star ht hs
  rintro ⟨hnotval, hnotstep⟩
  rcases hm_progress ht' with hval | hstep
  · exact hnotval hval
  · exact hnotstep hstep

/-- Concrete contrast: applying `true` to `0` is stuck ("goes wrong") and untypable in
Hindley–Milner. -/
theorem stuck_app_bool_not_typable :
    IsStuck (.app (.litBool true) (.litInt 0)) ∧
      ¬ ∃ τ, HMHasType [] (.app (.litBool true) (.litInt 0)) τ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hv; cases hv
  · rintro ⟨e', hs⟩
    cases hs with
    | appL h => cases h
    | appR _ h => cases h
  · rintro ⟨τ, ht⟩
    cases ht with
    | app hfun _ => cases hfun

end PNP.Milner78TypeSystemAndSubstCore
