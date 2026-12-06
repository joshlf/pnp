/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# ML with Mutable References: Syntax, Store Typings, and Evaluation-Context Semantics

This module establishes the syntactic and operational foundations for Andrew K. Wright and
Matthias Felleisen's syntactic type-soundness framework, *"A Syntactic Approach to Type
Soundness"*, *Information and Computation* **115**(1):38–94 (November 1994),
`doi:10.1006/inco.1994.1093`.

## Contents

1. **Types, Polymorphic Type Schemes, Contexts, and Store Typings (`Ty`, `TyScheme`, `Ctx`,
   `StoreTy`):**
   - Monomorphic ML types (`tvar`, `unit`, `bool`, `nat`, `arr`, `ref`) and prenex polymorphic
     type schemes `TyScheme` representing `∀ α₀ … α_{k-1}. τ` via de Bruijn type indices.
   - Complete parallel type-shifting and type-substitution algebra (`shiftTy`, `substTy`,
     `liftTySubst`, `instScheme`, `shiftCtx`, `substCtx`, `shiftStoreTy`, `substStoreTy`),
     together with all composition, commutation, and cancellation laws required by the
     Value-Restricted typing metatheory.
   - Store-typing extension (`StoreTyExt Σ Σ'`) and parametric well-typed store invariant
     (`StoreWellTypedBy`).
2. **ML+References Expressions, Values, and Substitution (`Expr`, `IsVal`, `IsSyntacticVal`):**
   - Call-by-value ML expressions with de Bruijn term variables, unit/Boolean/natural literals,
     successor, `λ`-abstraction, application, conditionals, mutable cell allocation (`ref e`),
     dereference (`!e`), destructive update (`e₁ := e₂`), runtime store locations (`loc ℓ`),
     and polymorphic `let`-bindings (`letE e₁ e₂`), plus derived sequencing (`seqE`).
   - Distinction between runtime values `IsVal` (excluding free variables; including `loc ℓ` and
     excluding `ref v`) and Value-Restriction syntactic values `IsSyntacticVal` (including
     variables `var x` so syntactic values are closed under value substitution).
   - Capture-avoiding term renaming (`renExpr`) and parallel/single substitution (`substExpr`,
     `subst0`).
3. **Evaluation Contexts, Small-Step Operational Semantics, and Faulty States (`EvalCtx`,
   `HeadStep`, `StepCtx`, `Step`, `IsFaultRedex`, `IsStuck`):**
   - Felleisen-style call-by-value evaluation contexts `EvalCtx` with validity predicate
     `EvalCtx.Valid`, plugging `EvalCtx.plug`, and context composition `EvalCtx.comp`.
   - Both evaluation-context semantics (`StepCtx`) and direct structural small-step rules
     (`Step`), proved **exactly equivalent** (`step_iff_stepCtx`).
   - **Unique Evaluation-Context Decomposition** (`unique_evalCtx_decomp`), **Determinism**
     (`step_deterministic`), and **Wright–Felleisen Configuration Trichotomy**
     (`wf94_config_trichotomy`, `isStuck_iff_isFaulty`) partitioning every runtime state into
     values, uniquely decomposable redexes, and faulty/stuck states.
   - Computable deterministic stepper (`stepDet?`, `evalFuel`, `evalSteps?`) proved sound and
     complete against `Step` (`stepDet?_eq_some_iff`, `stepDet?_eq_none_iff`, `evalFuel_sound`,
     `evalSteps?_sound`) for kernel-checked `rfl` execution traces.

## Prior Art Credit

Syntactic small-step operational semantics via evaluation contexts was introduced by Felleisen
and Friedman (1986) and applied to polymorphic ML with mutable references by Wright and
Felleisen (1994, `doi:10.1006/inco.1994.1093`), building on Milner (1978) and Tofte (1990)
and refined by Wright (1995). Standard textbook accounts appear in Pierce (*Types and
Programming Languages*), and mechanized formalizations of STLC and ML with references exist
across Coq (*Software Foundations*), Isabelle/HOL, and Lean.
-/

namespace PNP.WF94RefStoreAndSyntaxCore

/-! ## Section 1: Types, Polymorphic Schemes, and Type-Substitution Algebra -/

/-- Monomorphic types for call-by-value ML with mutable reference cells:
type variables (`tvar`), `unit`, `bool`, `nat`, function arrows (`arr`), and mutable
reference cells (`ref`). -/
inductive Ty where
  -- De Bruijn type variable index.
  | tvar : Nat → Ty
  -- Unit type `Unit`.
  | unit : Ty
  -- Boolean type `Bool`.
  | bool : Ty
  -- Natural-number type `Nat`.
  | nat : Ty
  -- Function arrow `τ₁ → τ₂`.
  | arr : Ty → Ty → Ty
  -- Mutable reference cell type `Ref τ`.
  | ref : Ty → Ty
  deriving DecidableEq, Repr

/-- Prenex polymorphic type scheme `∀ α₀ … α_{quant-1}. body` using de Bruijn type indices:
indices `0 .. quant - 1` are bound by the scheme, while indices `≥ quant` refer to ambient
free type variables shifted up by `quant`. -/
structure TyScheme where
  -- Number of universally quantified type variables bound by this scheme.
  quant : Nat
  -- Underlying monotype body in which indices `< quant` are bound.
  body : Ty
  deriving DecidableEq, Repr

/-- Monomorphic type scheme binding zero type variables. -/
abbrev TyScheme.mono (τ : Ty) : TyScheme := ⟨0, τ⟩

/-- Typing context mapping de Bruijn term variables to polymorphic type schemes. -/
abbrev Ctx := List TyScheme

/-- Store typing `Σ` mapping each allocated heap location `ℓ < Σ.length` to its cell type. -/
abbrev StoreTy := List Ty

/-- Shift free type variables at depth `≥ d` in `τ` upward by `k`. -/
def shiftTy (k d : Nat) : Ty → Ty
  | .tvar n => if n < d then .tvar n else .tvar (n + k)
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .arr τ₁ τ₂ => .arr (shiftTy k d τ₁) (shiftTy k d τ₂)
  | .ref τ => .ref (shiftTy k d τ)

/-- Parallel type-variable substitution `σ` applied to a monotype `τ`. -/
def substTy (σ : Nat → Ty) : Ty → Ty
  | .tvar n => σ n
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .arr τ₁ τ₂ => .arr (substTy σ τ₁) (substTy σ τ₂)
  | .ref τ => .ref (substTy σ τ)

/-- Shift substitution corresponding to `shiftTy k d`. -/
def shiftTySubst (k d : Nat) : Nat → Ty :=
  fun i => if i < d then .tvar i else .tvar (i + k)

/-- Lift a parallel type substitution `σ` underneath `k` universally quantified type binders. -/
def liftTySubst (k : Nat) (σ : Nat → Ty) : Nat → Ty :=
  fun i => if i < k then .tvar i else shiftTy k 0 (σ (i - k))

/-- Type substitution instantiating bound type variables `0 .. ts.length - 1` with `ts` and
shifting ambient free type variables down by `ts.length`. -/
def instSubst (ts : List Ty) : Nat → Ty :=
  fun i => if h : i < ts.length then ts[i] else .tvar (i - ts.length)

/-- Instantiate a polymorphic type scheme `sc` with the list of type arguments `ts`. -/
def instScheme (sc : TyScheme) (ts : List Ty) : Ty :=
  substTy (instSubst ts) sc.body

/-- Shift ambient free type variables in a type scheme `sc` upward by `k`. -/
def shiftScheme (k : Nat) (sc : TyScheme) : TyScheme :=
  ⟨sc.quant, shiftTy k sc.quant sc.body⟩

/-- Apply parallel type substitution `σ` to the ambient free type variables of `sc`. -/
def substScheme (σ : Nat → Ty) (sc : TyScheme) : TyScheme :=
  ⟨sc.quant, substTy (liftTySubst sc.quant σ) sc.body⟩

/-- Shift ambient free type variables in every scheme of a typing context `Γ` by `k`. -/
def shiftCtx (k : Nat) (Γ : Ctx) : Ctx :=
  Γ.map (shiftScheme k)

/-- Apply parallel type substitution `σ` to every scheme of a typing context `Γ`. -/
def substCtx (σ : Nat → Ty) (Γ : Ctx) : Ctx :=
  Γ.map (substScheme σ)

/-- Shift free type variables in every cell type of a store typing `Σ` upward by `k`. -/
def shiftStoreTy (k : Nat) (st : StoreTy) : StoreTy :=
  st.map (shiftTy k 0)

/-- Apply parallel type substitution `σ` to every cell type of a store typing `Σ`. -/
def substStoreTy (σ : Nat → Ty) (st : StoreTy) : StoreTy :=
  st.map (substTy σ)

/-- Canonical identity type arguments `[tvar 0, ..., tvar (k - 1)]` for re-instantiating a
`k`-quantified type scheme inside its own polymorphic body. -/
def idTyArgs (k : Nat) : List Ty :=
  (List.range k).map Ty.tvar

/-- `shiftTy` by `0` is the identity on all monotypes. -/
@[simp] theorem shiftTy_zero (d : Nat) (τ : Ty) : shiftTy 0 d τ = τ := by
  induction τ with
  | tvar n => simp [shiftTy]
  | unit | bool | nat => rfl
  | arr τ₁ τ₂ ih₁ ih₂ => simp [shiftTy, ih₁, ih₂]
  | ref τ ih => simp [shiftTy, ih]

/-- `shiftTy k d` coincides with parallel substitution by `shiftTySubst k d`. -/
theorem shiftTy_eq_substTy (k d : Nat) (τ : Ty) :
    shiftTy k d τ = substTy (shiftTySubst k d) τ := by
  induction τ with
  | tvar n => rfl
  | unit | bool | nat => rfl
  | arr τ₁ τ₂ ih₁ ih₂ => simp [shiftTy, substTy, ih₁, ih₂]
  | ref τ ih => simp [shiftTy, substTy, ih]

/-- Substituting the identity mapping `Ty.tvar` leaves any monotype unchanged. -/
@[simp] theorem substTy_id (τ : Ty) : substTy Ty.tvar τ = τ := by
  induction τ with
  | tvar _ => rfl
  | unit | bool | nat => rfl
  | arr τ₁ τ₂ ih₁ ih₂ => simp [substTy, ih₁, ih₂]
  | ref τ ih => simp [substTy, ih]

/-- Pointwise extensionality for parallel type substitution `substTy`. -/
theorem substTy_ext {σ₁ σ₂ : Nat → Ty} (h : ∀ n, σ₁ n = σ₂ n) (τ : Ty) :
    substTy σ₁ τ = substTy σ₂ τ := by
  induction τ with
  | tvar n => exact h n
  | unit | bool | nat => rfl
  | arr τ₁ τ₂ ih₁ ih₂ => simp [substTy, ih₁, ih₂]
  | ref τ ih => simp [substTy, ih]

/-- Composition law for parallel type substitutions. -/
theorem substTy_comp (σ₁ σ₂ : Nat → Ty) (τ : Ty) :
    substTy σ₁ (substTy σ₂ τ) = substTy (fun n => substTy σ₁ (σ₂ n)) τ := by
  induction τ with
  | tvar _ => rfl
  | unit | bool | nat => rfl
  | arr τ₁ τ₂ ih₁ ih₂ => simp [substTy, ih₁, ih₂]
  | ref τ ih => simp [substTy, ih]

/-- Shifting by `k` at depth `m` after shifting by `m` at depth `0` equals shifting by `m`
at depth `0` after shifting by `k` at depth `0`. -/
theorem shiftTy_shiftTy_comm (k m : Nat) (τ : Ty) :
    shiftTy k m (shiftTy m 0 τ) = shiftTy m 0 (shiftTy k 0 τ) := by
  rw [shiftTy_eq_substTy, shiftTy_eq_substTy, shiftTy_eq_substTy, shiftTy_eq_substTy,
    substTy_comp, substTy_comp]
  apply substTy_ext
  intro n
  simp only [shiftTySubst, Nat.not_lt_zero, ↓reduceIte, substTy]
  have h1 : ¬ n + m < m := by omega
  simp only [h1, ↓reduceIte]
  congr 1
  omega

/-- Shifting a monotype twice at the same depth adds the shift amounts. -/
theorem shiftTy_shiftTy_add (k₁ k₂ d : Nat) (τ : Ty) :
    shiftTy k₁ d (shiftTy k₂ d τ) = shiftTy (k₁ + k₂) d τ := by
  rw [shiftTy_eq_substTy, shiftTy_eq_substTy, shiftTy_eq_substTy, substTy_comp]
  apply substTy_ext
  intro n
  simp only [shiftTySubst]
  split
  · rename_i h
    simp [substTy, shiftTySubst, h]
  · rename_i h
    have h2 : ¬ n + k₂ < d := by omega
    simp only [substTy, shiftTySubst, h2, ↓reduceIte]
    congr 1
    omega

/-- Applying a lifted type substitution `liftTySubst k σ` after `shiftTy k 0` commutes with
shifting by `k`. -/
theorem substTy_lift_shiftTy (k : Nat) (σ : Nat → Ty) (τ : Ty) :
    substTy (liftTySubst k σ) (shiftTy k 0 τ) = shiftTy k 0 (substTy σ τ) := by
  rw [shiftTy_eq_substTy k 0 τ, shiftTy_eq_substTy k 0 (substTy σ τ), substTy_comp, substTy_comp]
  apply substTy_ext
  intro n
  simp only [shiftTySubst, Nat.not_lt_zero, ↓reduceIte, substTy, liftTySubst]
  have hnk : ¬ n + k < k := by omega
  simp only [hnk, ↓reduceIte, Nat.add_sub_cancel, ← shiftTy_eq_substTy]

/-- Pointwise lifting/shifting commutation on a type scheme `sc`. -/
theorem substScheme_lift_shiftScheme (k : Nat) (σ : Nat → Ty) (sc : TyScheme) :
    substScheme (liftTySubst k σ) (shiftScheme k sc) = shiftScheme k (substScheme σ sc) := by
  cases sc with
  | mk m body =>
    simp only [substScheme, shiftScheme, TyScheme.mk.injEq, true_and]
    rw [shiftTy_eq_substTy k m body, shiftTy_eq_substTy k m (substTy (liftTySubst m σ) body),
      substTy_comp, substTy_comp]
    apply substTy_ext
    intro n
    by_cases hnm : n < m
    · simp [shiftTySubst, hnm, substTy, liftTySubst]
    · have hnkm : ¬ n + k < m := by omega
      have hsub : n + k - m = (n - m) + k := by omega
      have hnk' : ¬ (n - m) + k < k := by omega
      simp only [shiftTySubst, hnm, ↓reduceIte, substTy, liftTySubst, hnkm, hsub, hnk',
        Nat.add_sub_cancel]
      rw [← shiftTy_eq_substTy k m, shiftTy_shiftTy_comm]

/-- Applying `liftTySubst k σ` to a shifted context commutes with `shiftCtx k`. -/
theorem substCtx_lift_shiftCtx (k : Nat) (σ : Nat → Ty) (Γ : Ctx) :
    substCtx (liftTySubst k σ) (shiftCtx k Γ) = shiftCtx k (substCtx σ Γ) := by
  simp only [substCtx, shiftCtx, List.map_map]
  apply List.map_congr_left
  intro sc _
  exact substScheme_lift_shiftScheme k σ sc

/-- Applying `liftTySubst k σ` to a shifted store typing commutes with `shiftStoreTy k`. -/
theorem substStoreTy_lift_shiftStoreTy (k : Nat) (σ : Nat → Ty) (st : StoreTy) :
    substStoreTy (liftTySubst k σ) (shiftStoreTy k st) = shiftStoreTy k (substStoreTy σ st) := by
  simp only [substStoreTy, shiftStoreTy, List.map_map]
  apply List.map_congr_left
  intro τ _
  exact substTy_lift_shiftTy k σ τ

/-- Instantiating with `ts` cancels `shiftTy ts.length 0`. -/
theorem substTy_instSubst_shiftTy (ts : List Ty) (τ : Ty) :
    substTy (instSubst ts) (shiftTy ts.length 0 τ) = τ := by
  rw [shiftTy_eq_substTy, substTy_comp]
  have h : substTy (fun n => substTy (instSubst ts) (shiftTySubst ts.length 0 n)) τ =
      substTy Ty.tvar τ := by
    apply substTy_ext
    intro n
    simp only [shiftTySubst, Nat.not_lt_zero, ↓reduceIte, substTy, instSubst]
    have hnot : ¬ n + ts.length < ts.length := by omega
    simp [hnot]
  rw [h, substTy_id]

/-- Parallel type substitution `σ` commutes with polymorphic scheme instantiation. -/
theorem substTy_instScheme (σ : Nat → Ty) (sc : TyScheme) (ts : List Ty)
    (hlen : ts.length = sc.quant) :
    substTy σ (instScheme sc ts) = instScheme (substScheme σ sc) (ts.map (substTy σ)) := by
  cases sc with
  | mk m body =>
    simp only [instScheme, substScheme] at hlen ⊢
    rw [substTy_comp, substTy_comp]
    apply substTy_ext
    intro n
    by_cases hnm : n < m
    · have hnt : n < ts.length := by omega
      simp [instSubst, liftTySubst, hnm, hnt, substTy]
    · have hnt : ¬ n < ts.length := by omega
      simp only [instSubst, liftTySubst, hnm, hnt, ↓reduceIte, ↓reduceDIte, substTy]
      have hlenMap : (ts.map (substTy σ)).length = m := by simp [hlen]
      have hcancel := substTy_instSubst_shiftTy (ts.map (substTy σ)) (σ (n - m))
      rw [hlenMap] at hcancel
      rw [hlen]
      exact hcancel.symm

/-- Instantiating ambient variables with `instSubst ts` cancels `shiftScheme ts.length`. -/
theorem substScheme_instSubst_shiftScheme (ts : List Ty) (sc : TyScheme) :
    substScheme (instSubst ts) (shiftScheme ts.length sc) = sc := by
  cases sc with
  | mk m body =>
    simp only [substScheme, shiftScheme, TyScheme.mk.injEq, true_and]
    rw [shiftTy_eq_substTy, substTy_comp]
    have h : substTy (fun n => substTy (liftTySubst m (instSubst ts)) (shiftTySubst ts.length m n))
        body = substTy Ty.tvar body := by
      apply substTy_ext
      intro n
      by_cases hnm : n < m
      · simp [shiftTySubst, hnm, substTy, liftTySubst]
      · have hnkm : ¬ n + ts.length < m := by omega
        have hsub : n + ts.length - m = (n - m) + ts.length := by omega
        have hnot : ¬ (n - m) + ts.length < ts.length := by omega
        simp only [shiftTySubst, hnm, ↓reduceIte, substTy, liftTySubst, hnkm, hsub, instSubst, hnot,
          ↓reduceDIte, Nat.add_sub_cancel, shiftTy, Nat.not_lt_zero]
        congr 1
        omega
    rw [h, substTy_id]

/-- Instantiating with `instSubst ts` cancels `shiftCtx ts.length`. -/
theorem substCtx_instSubst_shiftCtx (ts : List Ty) (Γ : Ctx) :
    substCtx (instSubst ts) (shiftCtx ts.length Γ) = Γ := by
  simp only [substCtx, shiftCtx, List.map_map]
  have h : List.map (substScheme (instSubst ts) ∘ shiftScheme ts.length) Γ = List.map id Γ := by
    apply List.map_congr_left
    intro sc _
    exact substScheme_instSubst_shiftScheme ts sc
  rw [h, List.map_id]

/-- Instantiating with `instSubst ts` cancels `shiftStoreTy ts.length`. -/
theorem substStoreTy_instSubst_shiftStoreTy (ts : List Ty) (st : StoreTy) :
    substStoreTy (instSubst ts) (shiftStoreTy ts.length st) = st := by
  simp only [substStoreTy, shiftStoreTy, List.map_map]
  have h : List.map (substTy (instSubst ts) ∘ shiftTy ts.length 0) st = List.map id st := by
    apply List.map_congr_left
    intro τ _
    exact substTy_instSubst_shiftTy ts τ
  rw [h, List.map_id]

/-- Applying `shiftTySubst k m` to a `m`-shifted scheme produces a double-shifted scheme. -/
theorem substScheme_shiftTySubst_shiftScheme (k m : Nat) (sc : TyScheme) :
    substScheme (shiftTySubst k m) (shiftScheme m sc) = shiftScheme m (shiftScheme k sc) := by
  cases sc with
  | mk p body =>
    simp only [substScheme, shiftScheme, TyScheme.mk.injEq, true_and]
    rw [shiftTy_eq_substTy m p body, shiftTy_eq_substTy k p body,
      shiftTy_eq_substTy m p (substTy (shiftTySubst k p) body), substTy_comp, substTy_comp]
    apply substTy_ext
    intro n
    by_cases hnp : n < p
    · simp [shiftTySubst, hnp, substTy, liftTySubst]
    · have hnmp : ¬ n + m < p := by omega
      have hsub : n + m - p = (n - p) + m := by omega
      have hnotm : ¬ (n - p) + m < m := by omega
      have hnkp : ¬ n + k < p := by omega
      simp only [shiftTySubst, hnp, ↓reduceIte, substTy, liftTySubst, hnmp, hsub, hnotm, hnkp,
        shiftTy, Nat.not_lt_zero]
      congr 1
      omega

/-- Applying `shiftTySubst k m` to `shiftCtx m Γ` yields `shiftCtx m (shiftCtx k Γ)`. -/
theorem substCtx_shiftTySubst_shiftCtx (k m : Nat) (Γ : Ctx) :
    substCtx (shiftTySubst k m) (shiftCtx m Γ) = shiftCtx m (shiftCtx k Γ) := by
  simp only [substCtx, shiftCtx, List.map_map]
  apply List.map_congr_left
  intro sc _
  exact substScheme_shiftTySubst_shiftScheme k m sc

/-- Applying `shiftTySubst k m` to `shiftStoreTy m Σ` yields `shiftStoreTy m (shiftStoreTy k Σ)`. -/
theorem substStoreTy_shiftTySubst_shiftStoreTy (k m : Nat) (st : StoreTy) :
    substStoreTy (shiftTySubst k m) (shiftStoreTy m st) = shiftStoreTy m (shiftStoreTy k st) := by
  simp only [substStoreTy, shiftStoreTy, List.map_map]
  apply List.map_congr_left
  intro τ _
  simp only [Function.comp_apply]
  rw [← shiftTy_eq_substTy]
  exact shiftTy_shiftTy_comm k m τ

/-- `idTyArgs k` has length `k`. -/
@[simp] theorem idTyArgs_length (k : Nat) : (idTyArgs k).length = k := by
  simp [idTyArgs]

/-- Re-instantiating `⟨k, shiftTy k k τ⟩` with `idTyArgs k` recovers `τ` identically. -/
theorem instScheme_shiftScheme_idTyArgs (k : Nat) (τ : Ty) :
    instScheme ⟨k, shiftTy k k τ⟩ (idTyArgs k) = τ := by
  simp only [instScheme]
  rw [shiftTy_eq_substTy, substTy_comp]
  have h : substTy (fun n => substTy (instSubst (idTyArgs k)) (shiftTySubst k k n)) τ =
      substTy Ty.tvar τ := by
    apply substTy_ext
    intro n
    by_cases hnk : n < k
    · simp [shiftTySubst, hnk, substTy, instSubst, idTyArgs]
    · have hnot : ¬ n + k < k := by omega
      simp [shiftTySubst, hnk, substTy, instSubst, idTyArgs, hnot]
  rw [h, substTy_id]

/-- Shifting a type scheme by `0` is the identity. -/
@[simp] theorem shiftScheme_zero (sc : TyScheme) : shiftScheme 0 sc = sc := by
  cases sc
  simp [shiftScheme]

/-- Shifting a typing context by `0` is the identity. -/
@[simp] theorem shiftCtx_zero (Γ : Ctx) : shiftCtx 0 Γ = Γ := by
  unfold shiftCtx
  have h : Γ.map (shiftScheme 0) = Γ.map id := by
    apply List.map_congr_left
    intro sc _
    exact shiftScheme_zero sc
  rw [h, List.map_id]

/-- Shifting a store typing by `0` is the identity. -/
@[simp] theorem shiftStoreTy_zero (st : StoreTy) : shiftStoreTy 0 st = st := by
  unfold shiftStoreTy
  have h : st.map (shiftTy 0 0) = st.map id := by
    apply List.map_congr_left
    intro τ _
    exact shiftTy_zero 0 τ
  rw [h, List.map_id]

/-- Instantiating a monomorphic scheme `TyScheme.mono τ` with `[]` returns `τ`. -/
@[simp] theorem instScheme_mono (τ : Ty) : instScheme (TyScheme.mono τ) [] = τ := by
  simp only [instScheme]
  have h : substTy (instSubst []) τ = substTy Ty.tvar τ := by
    apply substTy_ext
    intro n
    simp [instSubst]
  rw [h, substTy_id]

/-! ## Section 2: Store-Typing Extension and Parametric Well-Typed Stores -/

/-- Monotonic store-typing extension `Σ ⊆ Σ'`: every location typed in `Σ` retains the exact
same cell type in `Σ'`, and `Σ'` may allocate additional locations at the tail. -/
def StoreTyExt (st st' : StoreTy) : Prop :=
  st.length ≤ st'.length ∧ ∀ (ℓ : Nat) (τ : Ty), st[ℓ]? = some τ → st'[ℓ]? = some τ

/-- Store-typing extension is reflexive. -/
theorem storeTyExt_refl (st : StoreTy) : StoreTyExt st st :=
  ⟨Nat.le_refl _, fun _ _ h => h⟩

/-- Store-typing extension is transitive. -/
theorem storeTyExt_trans {st₁ st₂ st₃ : StoreTy}
    (h₁₂ : StoreTyExt st₁ st₂) (h₂₃ : StoreTyExt st₂ st₃) : StoreTyExt st₁ st₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, fun ℓ τ h => h₂₃.2 ℓ τ (h₁₂.2 ℓ τ h)⟩

/-- Appending any suffix `ext` extends a store typing `Σ`. -/
theorem storeTyExt_append (st ext : StoreTy) : StoreTyExt st (st ++ ext) := by
  refine ⟨by simp, fun ℓ τ h => ?_⟩
  have hlt : ℓ < st.length := by
    cases Nat.lt_or_ge ℓ st.length with
    | inl hlt => exact hlt
    | inr hge =>
      rw [List.getElem?_eq_none hge] at h
      cases h
  rw [List.getElem?_append_left hlt]
  exact h

/-- Allocating a single fresh cell of type `τ` extends `Σ` to `Σ ++ [τ]`. -/
theorem storeTyExt_snoc (st : StoreTy) (τ : Ty) : StoreTyExt st (st ++ [τ]) :=
  storeTyExt_append st [τ]

/-- Shifting preserves store-typing extension. -/
theorem storeTyExt_shiftStoreTy (k : Nat) {st st' : StoreTy} (h : StoreTyExt st st') :
    StoreTyExt (shiftStoreTy k st) (shiftStoreTy k st') := by
  refine ⟨by simpa [shiftStoreTy] using h.1, fun ℓ τ hget => ?_⟩
  simp only [shiftStoreTy, List.getElem?_map] at hget ⊢
  cases hst : st[ℓ]? with
  | none => simp [hst] at hget
  | some τ₀ =>
    simp only [hst, Option.map_some, Option.some.injEq] at hget
    rw [h.2 ℓ τ₀ hst]
    simp [hget]

/-- Parallel type substitution preserves store-typing extension. -/
theorem storeTyExt_substStoreTy (σ : Nat → Ty) {st st' : StoreTy} (h : StoreTyExt st st') :
    StoreTyExt (substStoreTy σ st) (substStoreTy σ st') := by
  refine ⟨by simpa [substStoreTy] using h.1, fun ℓ τ hget => ?_⟩
  simp only [substStoreTy, List.getElem?_map] at hget ⊢
  cases hst : st[ℓ]? with
  | none => simp [hst] at hget
  | some τ₀ =>
    simp only [hst, Option.map_some, Option.some.injEq] at hget
    rw [h.2 ℓ τ₀ hst]
    simp [hget]

/-- Characterization of `StoreTyExt Σ Σ'` via prefix append `Σ' = Σ ++ ext`. -/
theorem storeTyExt_iff_exists_append (st st' : StoreTy) :
    StoreTyExt st st' ↔ ∃ ext : StoreTy, st' = st ++ ext := by
  constructor
  · intro h
    refine ⟨st'.drop st.length, ?_⟩
    apply List.ext_getElem?
    intro ℓ
    by_cases hlt : ℓ < st.length
    · rw [List.getElem?_append_left hlt]
      have hget : st[ℓ]? = some st[ℓ] := List.getElem?_eq_getElem hlt
      rw [hget]
      exact h.2 ℓ st[ℓ] hget
    · have hge : st.length ≤ ℓ := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge, List.getElem?_drop]
      congr 1
      omega
  · rintro ⟨ext, rfl⟩
    exact storeTyExt_append st ext

/-! ## Section 3: ML+References Expressions, Values, Stores, and Substitution -/

/-- Expressions of call-by-value polymorphic ML with mutable reference cells.
Variables use de Bruijn indices (`var 0` is the innermost `lam` or `letE` binder). -/
inductive Expr where
  -- De Bruijn term variable.
  | var : Nat → Expr
  -- Unit constant `()`.
  | unitLit : Expr
  -- Boolean literal `true` or `false`.
  | boolLit : Bool → Expr
  -- Natural-number literal `n`.
  | natLit : Nat → Expr
  -- Successor primitive `succ e`.
  | succ : Expr → Expr
  -- Unannotated `λ`-abstraction `λ x. body` binding variable `0`.
  | lam : Expr → Expr
  -- Function application `e₁ e₂`.
  | app : Expr → Expr → Expr
  -- Conditional branch `if c then t else f`.
  | ifE : Expr → Expr → Expr → Expr
  -- Mutable cell allocation `ref e` (NOT a value!).
  | ref : Expr → Expr
  -- Mutable cell dereference `!e`.
  | deref : Expr → Expr
  -- Mutable cell destructive assignment `e₁ := e₂`.
  | assign : Expr → Expr → Expr
  -- Runtime store location `loc ℓ` (IS a value!).
  | loc : Nat → Expr
  -- Polymorphic or monomorphic `let`-binding `let x = e₁ in e₂` binding variable `0` in `e₂`.
  | letE : Expr → Expr → Expr
  deriving DecidableEq, Repr

/-- Decidable Boolean test for closed runtime values: literals, `λ`-abstractions, and store
locations `loc ℓ` are values; `ref v`, applications, conditionals, dereferences, assignments,
`let`-bindings, `succ`, and free variables are NOT runtime values. -/
def isVal : Expr → Bool
  | .unitLit => true
  | .boolLit _ => true
  | .natLit _ => true
  | .lam _ => true
  | .loc _ => true
  | _ => false

/-- Predicate asserting that `e` is a call-by-value runtime value. -/
abbrev IsVal (e : Expr) : Prop := isVal e = true

/-- Decidable Boolean test for Wright–Felleisen Value-Restriction syntactic values:
runtime values plus term variables `var x` (so syntactic values are closed under substituting
values for variables). Crucially, `ref v` is NOT a syntactic value. -/
def isSyntacticVal : Expr → Bool
  | .var _ => true
  | .unitLit => true
  | .boolLit _ => true
  | .natLit _ => true
  | .lam _ => true
  | .loc _ => true
  | _ => false

/-- Predicate asserting that `e` is a syntactic value eligible for `let`-generalization under
the Wright–Felleisen Value Restriction. -/
abbrev IsSyntacticVal (e : Expr) : Prop := isSyntacticVal e = true

/-- Every runtime value is a syntactic value. -/
theorem isVal_implies_isSyntacticVal {e : Expr} (hv : IsVal e) : IsSyntacticVal e := by
  cases e <;> simp [IsVal, IsSyntacticVal, isVal, isSyntacticVal] at hv ⊢

/-- Mutable runtime store (heap) mapping location index `ℓ` to the value stored in cell `ℓ`. -/
abbrev Store := List Expr

/-- Runtime machine configuration `(e, μ)` pairing an expression with the current heap. -/
abbrev Config := Expr × Store

/-- Lift a term-variable renaming `ξ` underneath one term binder (`lam` or `letE`). -/
def upRen (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

/-- Capture-avoiding parallel renaming of de Bruijn term variables in `Expr`. -/
def renExpr (ξ : Nat → Nat) : Expr → Expr
  | .var x => .var (ξ x)
  | .unitLit => .unitLit
  | .boolLit b => .boolLit b
  | .natLit n => .natLit n
  | .succ e => .succ (renExpr ξ e)
  | .lam body => .lam (renExpr (upRen ξ) body)
  | .app e₁ e₂ => .app (renExpr ξ e₁) (renExpr ξ e₂)
  | .ifE c t f => .ifE (renExpr ξ c) (renExpr ξ t) (renExpr ξ f)
  | .ref e => .ref (renExpr ξ e)
  | .deref e => .deref (renExpr ξ e)
  | .assign e₁ e₂ => .assign (renExpr ξ e₁) (renExpr ξ e₂)
  | .loc ℓ => .loc ℓ
  | .letE e₁ e₂ => .letE (renExpr ξ e₁) (renExpr (upRen ξ) e₂)

/-- Lift a parallel term substitution `ρ` underneath one term binder (`lam` or `letE`). -/
def upSubst (ρ : Nat → Expr) : Nat → Expr
  | 0 => .var 0
  | n + 1 => renExpr Nat.succ (ρ n)

/-- Capture-avoiding parallel substitution of de Bruijn term variables in `Expr`. -/
def substExpr (ρ : Nat → Expr) : Expr → Expr
  | .var x => ρ x
  | .unitLit => .unitLit
  | .boolLit b => .boolLit b
  | .natLit n => .natLit n
  | .succ e => .succ (substExpr ρ e)
  | .lam body => .lam (substExpr (upSubst ρ) body)
  | .app e₁ e₂ => .app (substExpr ρ e₁) (substExpr ρ e₂)
  | .ifE c t f => .ifE (substExpr ρ c) (substExpr ρ t) (substExpr ρ f)
  | .ref e => .ref (substExpr ρ e)
  | .deref e => .deref (substExpr ρ e)
  | .assign e₁ e₂ => .assign (substExpr ρ e₁) (substExpr ρ e₂)
  | .loc ℓ => .loc ℓ
  | .letE e₁ e₂ => .letE (substExpr ρ e₁) (substExpr (upSubst ρ) e₂)

/-- Substitution map replacing variable `0` with `v` and shifting variables `n + 1` to `n`. -/
def subst0Subst (v : Expr) : Nat → Expr
  | 0 => v
  | n + 1 => .var n

/-- Substitute `v` for de Bruijn variable `0` in `e`. -/
def subst0 (v : Expr) (e : Expr) : Expr :=
  substExpr (subst0Subst v) e

/-- Derived sequencing combinator `e₁; e₂`, defined as `let _ = e₁ in e₂` with `e₂` weakened. -/
def seqE (e₁ e₂ : Expr) : Expr :=
  .letE e₁ (renExpr Nat.succ e₂)

/-- Pointwise extensionality for `upRen`. -/
theorem upRen_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ n, ξ₁ n = ξ₂ n) :
    ∀ n, upRen ξ₁ n = upRen ξ₂ n
  | 0 => rfl
  | n + 1 => by simp [upRen, h n]

/-- `upRen id` is pointwise equal to `id`. -/
theorem upRen_id : ∀ n, upRen id n = n
  | 0 => rfl
  | _ + 1 => rfl

/-- Pointwise extensionality for `renExpr`. -/
theorem renExpr_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ n, ξ₁ n = ξ₂ n) (e : Expr) :
    renExpr ξ₁ e = renExpr ξ₂ e := by
  induction e generalizing ξ₁ ξ₂ with
  | var x => exact congrArg Expr.var (h x)
  | unitLit | boolLit _ | natLit _ | loc _ => rfl
  | succ e ih => exact congrArg Expr.succ (ih h)
  | lam body ih => exact congrArg Expr.lam (ih (upRen_ext h))
  | app e₁ e₂ ih₁ ih₂ => simp [renExpr, ih₁ h, ih₂ h]
  | ifE c t f ihc iht ihf => simp [renExpr, ihc h, iht h, ihf h]
  | ref e ih => exact congrArg Expr.ref (ih h)
  | deref e ih => exact congrArg Expr.deref (ih h)
  | assign e₁ e₂ ih₁ ih₂ => simp [renExpr, ih₁ h, ih₂ h]
  | letE e₁ e₂ ih₁ ih₂ => simp [renExpr, ih₁ h, ih₂ (upRen_ext h)]

/-- Identity renaming leaves every expression unchanged. -/
@[simp] theorem renExpr_id (e : Expr) : renExpr id e = e := by
  induction e with
  | var _ | unitLit | boolLit _ | natLit _ | loc _ => rfl
  | succ e ih => simp [renExpr, ih]
  | lam body ih =>
    simp only [renExpr, Expr.lam.injEq]
    rw [renExpr_ext (ξ₂ := id) upRen_id, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [renExpr, ih₁, ih₂]
  | ifE c t f ihc iht ihf => simp [renExpr, ihc, iht, ihf]
  | ref e ih => simp [renExpr, ih]
  | deref e ih => simp [renExpr, ih]
  | assign e₁ e₂ ih₁ ih₂ => simp [renExpr, ih₁, ih₂]
  | letE e₁ e₂ ih₁ ih₂ =>
    simp only [renExpr, Expr.letE.injEq]
    exact ⟨ih₁, by rw [renExpr_ext (ξ₂ := id) upRen_id, ih₂]⟩

/-- Pointwise extensionality for `upSubst`. -/
theorem upSubst_ext {ρ₁ ρ₂ : Nat → Expr} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ n, upSubst ρ₁ n = upSubst ρ₂ n
  | 0 => rfl
  | n + 1 => by simp [upSubst, h n]

/-- `upSubst Expr.var` is pointwise equal to `Expr.var`. -/
theorem upSubst_var : ∀ n, upSubst Expr.var n = .var n
  | 0 => rfl
  | _ + 1 => rfl

/-- Pointwise extensionality for `substExpr`. -/
theorem substExpr_ext {ρ₁ ρ₂ : Nat → Expr} (h : ∀ n, ρ₁ n = ρ₂ n) (e : Expr) :
    substExpr ρ₁ e = substExpr ρ₂ e := by
  induction e generalizing ρ₁ ρ₂ with
  | var x => exact h x
  | unitLit | boolLit _ | natLit _ | loc _ => rfl
  | succ e ih => exact congrArg Expr.succ (ih h)
  | lam body ih => exact congrArg Expr.lam (ih (upSubst_ext h))
  | app e₁ e₂ ih₁ ih₂ => simp [substExpr, ih₁ h, ih₂ h]
  | ifE c t f ihc iht ihf => simp [substExpr, ihc h, iht h, ihf h]
  | ref e ih => exact congrArg Expr.ref (ih h)
  | deref e ih => exact congrArg Expr.deref (ih h)
  | assign e₁ e₂ ih₁ ih₂ => simp [substExpr, ih₁ h, ih₂ h]
  | letE e₁ e₂ ih₁ ih₂ => simp [substExpr, ih₁ h, ih₂ (upSubst_ext h)]

/-- Substituting `Expr.var` leaves every expression unchanged. -/
@[simp] theorem substExpr_id (e : Expr) : substExpr Expr.var e = e := by
  induction e with
  | var _ | unitLit | boolLit _ | natLit _ | loc _ => rfl
  | succ e ih => simp [substExpr, ih]
  | lam body ih =>
    simp only [substExpr, Expr.lam.injEq]
    rw [substExpr_ext upSubst_var, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [substExpr, ih₁, ih₂]
  | ifE c t f ihc iht ihf => simp [substExpr, ihc, iht, ihf]
  | ref e ih => simp [substExpr, ih]
  | deref e ih => simp [substExpr, ih]
  | assign e₁ e₂ ih₁ ih₂ => simp [substExpr, ih₁, ih₂]
  | letE e₁ e₂ ih₁ ih₂ =>
    simp only [substExpr, Expr.letE.injEq]
    exact ⟨ih₁, by rw [substExpr_ext upSubst_var, ih₂]⟩

/-- Composing a substitution `ρ` with a renaming `ξ`. -/
theorem substExpr_renExpr (ρ : Nat → Expr) (ξ : Nat → Nat) (e : Expr) :
    substExpr ρ (renExpr ξ e) = substExpr (fun n => ρ (ξ n)) e := by
  induction e generalizing ρ ξ with
  | var _ | unitLit | boolLit _ | natLit _ | loc _ => rfl
  | succ e ih => simp [renExpr, substExpr, ih]
  | lam body ih =>
    simp only [renExpr, substExpr, Expr.lam.injEq]
    rw [ih]
    apply substExpr_ext
    intro n
    cases n <;> rfl
  | app e₁ e₂ ih₁ ih₂ => simp [renExpr, substExpr, ih₁, ih₂]
  | ifE c t f ihc iht ihf => simp [renExpr, substExpr, ihc, iht, ihf]
  | ref e ih => simp [renExpr, substExpr, ih]
  | deref e ih => simp [renExpr, substExpr, ih]
  | assign e₁ e₂ ih₁ ih₂ => simp [renExpr, substExpr, ih₁, ih₂]
  | letE e₁ e₂ ih₁ ih₂ =>
    simp only [renExpr, substExpr, Expr.letE.injEq]
    refine ⟨ih₁ ρ ξ, ?_⟩
    rw [ih₂]
    apply substExpr_ext
    intro n
    cases n <;> rfl

/-- Substituting `v` into a weakened expression `renExpr Nat.succ e` cancels the weakening
(used for evaluating sequencing `seqE v e`). -/
@[simp] theorem subst0_ren_succ (v e : Expr) : subst0 v (renExpr Nat.succ e) = e := by
  unfold subst0
  rw [substExpr_renExpr]
  exact substExpr_id e

/-- Renaming preserves runtime values. -/
theorem isVal_renExpr (ξ : Nat → Nat) {e : Expr} (hv : IsVal e) : IsVal (renExpr ξ e) := by
  cases e <;> simp [IsVal, isVal, renExpr] at hv ⊢

/-- Renaming preserves Value-Restriction syntactic values. -/
theorem isSyntacticVal_renExpr (ξ : Nat → Nat) {e : Expr} (hv : IsSyntacticVal e) :
    IsSyntacticVal (renExpr ξ e) := by
  cases e <;> simp [IsSyntacticVal, isSyntacticVal, renExpr] at hv ⊢

/-- Substituting syntactic values for all variables preserves syntactic values. -/
theorem isSyntacticVal_substExpr {ρ : Nat → Expr} (hρ : ∀ x, IsSyntacticVal (ρ x))
    {e : Expr} (hv : IsSyntacticVal e) : IsSyntacticVal (substExpr ρ e) := by
  cases e with
  | var x => exact hρ x
  | unitLit | boolLit _ | natLit _ | lam _ | loc _ => rfl
  | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ =>
    simp [IsSyntacticVal, isSyntacticVal] at hv

/-- Parametric well-typed store invariant `StoreWellTypedBy T Σ μ`:
the store `μ` and store typing `Σ` have equal length, and every cell `ℓ` holds a runtime value
`v` satisfying the closed typing relation `T Σ v τ`. -/
def StoreWellTypedBy (T : StoreTy → Expr → Ty → Prop) (st : StoreTy) (μ : Store) : Prop :=
  μ.length = st.length ∧
  ∀ (ℓ : Nat) (v : Expr) (τ : Ty),
    μ[ℓ]? = some v → st[ℓ]? = some τ → IsVal v ∧ T st v τ

/-- The empty store `[]` is well-typed under the empty store typing `[]`. -/
theorem storeWellTypedBy_nil (T : StoreTy → Expr → Ty → Prop) :
    StoreWellTypedBy T [] [] :=
  ⟨rfl, fun _ _ _ hv => by simp at hv⟩

/-- If `T` is monotone under `StoreTyExt`, allocating a well-typed value `v : τ` preserves
`StoreWellTypedBy T`. -/
theorem storeWellTypedBy_alloc {T : StoreTy → Expr → Ty → Prop}
    (hmono : ∀ {st st' e τ}, StoreTyExt st st' → T st e τ → T st' e τ)
    {st : StoreTy} {μ : Store} {v : Expr} {τ : Ty}
    (hwt : StoreWellTypedBy T st μ) (hv : IsVal v) (htv : T st v τ) :
    StoreWellTypedBy T (st ++ [τ]) (μ ++ [v]) := by
  have hext : StoreTyExt st (st ++ [τ]) := storeTyExt_snoc st τ
  have hlenEq : μ.length = st.length := hwt.1
  refine ⟨by simp [hlenEq], fun ℓ w σ hw hσ => ?_⟩
  by_cases hlt : ℓ < μ.length
  · have hltst : ℓ < st.length := by omega
    rw [List.getElem?_append_left hlt] at hw
    rw [List.getElem?_append_left hltst] at hσ
    have ⟨hwv, hwt'⟩ := hwt.2 ℓ w σ hw hσ
    exact ⟨hwv, hmono hext hwt'⟩
  · have hge : μ.length ≤ ℓ := Nat.le_of_not_lt hlt
    have hgest : st.length ≤ ℓ := by omega
    rw [List.getElem?_append_right hge] at hw
    rw [List.getElem?_append_right hgest] at hσ
    cases hdiff : ℓ - μ.length with
    | zero =>
      have hdiffst : ℓ - st.length = 0 := by omega
      simp [hdiff] at hw
      simp [hdiffst] at hσ
      subst hw; subst hσ
      exact ⟨hv, hmono hext htv⟩
    | succ k =>
      simp [hdiff] at hw

/-- Updating an existing location `ℓ < μ.length` with a runtime value `v` of matching cell
type `Σ[ℓ]? = some τ` preserves `StoreWellTypedBy T`. -/
theorem storeWellTypedBy_update {T : StoreTy → Expr → Ty → Prop}
    {st : StoreTy} {μ : Store} {ℓ : Nat} {v : Expr} {τ : Ty}
    (hwt : StoreWellTypedBy T st μ)
    (hℓ : st[ℓ]? = some τ) (hv : IsVal v) (htv : T st v τ) :
    StoreWellTypedBy T st (μ.set ℓ v) := by
  have hlenEq : μ.length = st.length := hwt.1
  refine ⟨by simp [hlenEq], fun ℓ' w σ hw hσ => ?_⟩
  by_cases heq : ℓ' = ℓ
  · subst heq
    have hltst : ℓ' < st.length := by
      cases Nat.lt_or_ge ℓ' st.length with
      | inl hlt => exact hlt
      | inr hge =>
        rw [List.getElem?_eq_none hge] at hℓ
        cases hℓ
    have hltμ : ℓ' < μ.length := by omega
    rw [List.getElem?_set_self hltμ] at hw
    cases hw
    rw [hℓ] at hσ
    cases hσ
    exact ⟨hv, htv⟩
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hw
    exact hwt.2 ℓ' w σ hw hσ

/-! ## Section 4: Evaluation Contexts and Small-Step Operational Semantics -/

/-- Felleisen-style call-by-value left-to-right evaluation contexts (`EvalCtx`).
Valid contexts (`EvalCtx.Valid`) enforce that already-evaluated left operands of `appR` and
`assignR` are runtime values. -/
inductive EvalCtx where
  -- Empty evaluation context `□`.
  | hole : EvalCtx
  -- Successor argument context `succ E`.
  | succCtx : EvalCtx → EvalCtx
  -- Function position of application `E e₂`.
  | appL : EvalCtx → Expr → EvalCtx
  -- Argument position of application `v E` (with `v` a value when valid).
  | appR : Expr → EvalCtx → EvalCtx
  -- Condition position of branch `if E then e₂ else e₃`.
  | ifCtx : EvalCtx → Expr → Expr → EvalCtx
  -- Allocation operand context `ref E`.
  | refCtx : EvalCtx → EvalCtx
  -- Dereference operand context `!E`.
  | derefCtx : EvalCtx → EvalCtx
  -- Left-hand cell position of assignment `E := e₂`.
  | assignL : EvalCtx → Expr → EvalCtx
  -- Right-hand value position of assignment `v := E` (with `v` a value when valid).
  | assignR : Expr → EvalCtx → EvalCtx
  -- Bound-expression position of `let`-binding `let x = E in e₂`.
  | letCtx : EvalCtx → Expr → EvalCtx
  deriving DecidableEq, Repr

/-- Decidable Boolean validity check ensuring left operands in `appR` and `assignR` are
runtime values (`isVal v = true`). -/
def EvalCtx.isValid : EvalCtx → Bool
  | .hole => true
  | .succCtx E => E.isValid
  | .appL E _ => E.isValid
  | .appR v E => isVal v && E.isValid
  | .ifCtx E _ _ => E.isValid
  | .refCtx E => E.isValid
  | .derefCtx E => E.isValid
  | .assignL E _ => E.isValid
  | .assignR v E => isVal v && E.isValid
  | .letCtx E _ => E.isValid

/-- Validity predicate for call-by-value evaluation contexts. -/
abbrev EvalCtx.Valid (E : EvalCtx) : Prop := E.isValid = true

/-- Plug expression `e` into the unique hole of evaluation context `E` (`E[e]`). -/
def EvalCtx.plug : EvalCtx → Expr → Expr
  | .hole, e => e
  | .succCtx E, e => .succ (E.plug e)
  | .appL E e₂, e => .app (E.plug e) e₂
  | .appR v E, e => .app v (E.plug e)
  | .ifCtx E e₂ e₃, e => .ifE (E.plug e) e₂ e₃
  | .refCtx E, e => .ref (E.plug e)
  | .derefCtx E, e => .deref (E.plug e)
  | .assignL E e₂, e => .assign (E.plug e) e₂
  | .assignR v E, e => .assign v (E.plug e)
  | .letCtx E e₂, e => .letE (E.plug e) e₂

/-- Compose two evaluation contexts so that `(E₁.comp E₂).plug e = E₁.plug (E₂.plug e)`. -/
def EvalCtx.comp : EvalCtx → EvalCtx → EvalCtx
  | .hole, E₂ => E₂
  | .succCtx E₁, E₂ => .succCtx (E₁.comp E₂)
  | .appL E₁ e, E₂ => .appL (E₁.comp E₂) e
  | .appR v E₁, E₂ => .appR v (E₁.comp E₂)
  | .ifCtx E₁ t f, E₂ => .ifCtx (E₁.comp E₂) t f
  | .refCtx E₁, E₂ => .refCtx (E₁.comp E₂)
  | .derefCtx E₁, E₂ => .derefCtx (E₁.comp E₂)
  | .assignL E₁ e, E₂ => .assignL (E₁.comp E₂) e
  | .assignR v E₁, E₂ => .assignR v (E₁.comp E₂)
  | .letCtx E₁ e, E₂ => .letCtx (E₁.comp E₂) e

/-- Context composition corresponds to plugging composition. -/
theorem EvalCtx.plug_comp (E₁ E₂ : EvalCtx) (e : Expr) :
    (E₁.comp E₂).plug e = E₁.plug (E₂.plug e) := by
  induction E₁ with
  | hole => rfl
  | succCtx E ih | refCtx E ih | derefCtx E ih => simp [EvalCtx.comp, EvalCtx.plug, ih]
  | appL E _ ih | appR _ E ih | assignL E _ ih | assignR _ E ih | letCtx E _ ih =>
    simp [EvalCtx.comp, EvalCtx.plug, ih]
  | ifCtx E _ _ ih => simp [EvalCtx.comp, EvalCtx.plug, ih]

/-- Composition of valid evaluation contexts is valid. -/
theorem EvalCtx.valid_comp {E₁ E₂ : EvalCtx} (h₁ : E₁.Valid) (h₂ : E₂.Valid) :
    (E₁.comp E₂).Valid := by
  induction E₁ with
  | hole => exact h₂
  | succCtx E ih | appL E _ ih | ifCtx E _ _ ih | refCtx E ih | derefCtx E ih
  | assignL E _ ih | letCtx E _ ih =>
    exact ih h₁
  | appR v E ih | assignR v E ih =>
    simp only [EvalCtx.Valid, EvalCtx.comp, EvalCtx.isValid, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2⟩

/-- Plugging any non-value into any evaluation context yields a non-value. -/
theorem EvalCtx.plug_not_val (E : EvalCtx) {e : Expr} (hnv : ¬ IsVal e) :
    ¬ IsVal (E.plug e) := by
  cases E with
  | hole => exact hnv
  | succCtx _ | appL _ _ | appR _ _ | ifCtx _ _ _ | refCtx _ | derefCtx _
  | assignL _ _ | assignR _ _ | letCtx _ _ =>
    simp [EvalCtx.plug, IsVal, isVal]

/-- Plugging any non-syntactic-value into any evaluation context yields a non-syntactic-value. -/
theorem EvalCtx.plug_not_syntacticVal (E : EvalCtx) {e : Expr} (hnv : ¬ IsSyntacticVal e) :
    ¬ IsSyntacticVal (E.plug e) := by
  cases E with
  | hole => exact hnv
  | succCtx _ | appL _ _ | appR _ _ | ifCtx _ _ _ | refCtx _ | derefCtx _
  | assignL _ _ | assignR _ _ | letCtx _ _ =>
    simp [EvalCtx.plug, IsSyntacticVal, isSyntacticVal]

/-- Head redex contraction `(r, μ) ↦_h (e', μ')` for call-by-value ML with mutable references. -/
inductive HeadStep : Config → Config → Prop where
  -- Successor on a natural literal: `succ n ↦ n + 1`.
  | succNat {n : Nat} {μ : Store} :
      HeadStep (.succ (.natLit n), μ) (.natLit (n + 1), μ)
  -- Call-by-value `β`-reduction: `(λ x. body) v ↦ body[v/x]`.
  | beta {body v : Expr} {μ : Store} :
      IsVal v →
      HeadStep (.app (.lam body) v, μ) (subst0 v body, μ)
  -- Conditional true branch: `if true then e₂ else e₃ ↦ e₂`.
  | ifTrue {e₂ e₃ : Expr} {μ : Store} :
      HeadStep (.ifE (.boolLit true) e₂ e₃, μ) (e₂, μ)
  -- Conditional false branch: `if false then e₂ else e₃ ↦ e₃`.
  | ifFalse {e₂ e₃ : Expr} {μ : Store} :
      HeadStep (.ifE (.boolLit false) e₂ e₃, μ) (e₃, μ)
  -- Fresh cell allocation: `(ref v, μ) ↦ (loc |μ|, μ ++ [v])`.
  | refAlloc {v : Expr} {μ : Store} :
      IsVal v →
      HeadStep (.ref v, μ) (.loc μ.length, μ ++ [v])
  -- Cell dereference: `(!(loc ℓ), μ) ↦ (μ[ℓ], μ)`.
  | derefLoc {ℓ : Nat} {v : Expr} {μ : Store} :
      μ[ℓ]? = some v →
      HeadStep (.deref (.loc ℓ), μ) (v, μ)
  -- Destructive cell assignment: `(loc ℓ := v, μ) ↦ ((), μ[ℓ := v])`.
  | assignLoc {ℓ : Nat} {v : Expr} {μ : Store} :
      IsVal v →
      ℓ < μ.length →
      HeadStep (.assign (.loc ℓ) v, μ) (.unitLit, μ.set ℓ v)
  -- Call-by-value `let`-reduction: `let x = v in e₂ ↦ e₂[v/x]`.
  | letBeta {v e₂ : Expr} {μ : Store} :
      IsVal v →
      HeadStep (.letE v e₂, μ) (subst0 v e₂, μ)

/-- Evaluation-context small-step operational semantics (Wright–Felleisen 1994):
`(E[r], μ) ↦ (E[e'], μ')` whenever `E` is valid and `(r, μ) ↦_h (e', μ')`. -/
inductive StepCtx : Config → Config → Prop where
  -- Lift a head reduction into an arbitrary valid evaluation context `E`.
  | mk {E : EvalCtx} {r e' : Expr} {μ μ' : Store} :
      E.Valid →
      HeadStep (r, μ) (e', μ') →
      StepCtx (E.plug r, μ) (E.plug e', μ')

/-- Direct structural small-step operational semantics `(e, μ) ↦ (e', μ')`. -/
inductive Step : Config → Config → Prop where
  -- Any head redex contracts directly.
  | head {e e' : Expr} {μ μ' : Store} :
      HeadStep (e, μ) (e', μ') →
      Step (e, μ) (e', μ')
  -- Step inside `succ e`.
  | succCong {e e' : Expr} {μ μ' : Store} :
      Step (e, μ) (e', μ') →
      Step (.succ e, μ) (.succ e', μ')
  -- Step left operand of application `e₁ e₂`.
  | appLCong {e₁ e₁' e₂ : Expr} {μ μ' : Store} :
      Step (e₁, μ) (e₁', μ') →
      Step (.app e₁ e₂, μ) (.app e₁' e₂, μ')
  -- Step right operand of application `v₁ e₂` once `v₁` is a value.
  | appRCong {v₁ e₂ e₂' : Expr} {μ μ' : Store} :
      IsVal v₁ →
      Step (e₂, μ) (e₂', μ') →
      Step (.app v₁ e₂, μ) (.app v₁ e₂', μ')
  -- Step condition of `if c then t else f`.
  | ifCong {c c' t f : Expr} {μ μ' : Store} :
      Step (c, μ) (c', μ') →
      Step (.ifE c t f, μ) (.ifE c' t f, μ')
  -- Step operand of allocation `ref e`.
  | refCong {e e' : Expr} {μ μ' : Store} :
      Step (e, μ) (e', μ') →
      Step (.ref e, μ) (.ref e', μ')
  -- Step operand of dereference `!e`.
  | derefCong {e e' : Expr} {μ μ' : Store} :
      Step (e, μ) (e', μ') →
      Step (.deref e, μ) (.deref e', μ')
  -- Step left operand of assignment `e₁ := e₂`.
  | assignLCong {e₁ e₁' e₂ : Expr} {μ μ' : Store} :
      Step (e₁, μ) (e₁', μ') →
      Step (.assign e₁ e₂, μ) (.assign e₁' e₂, μ')
  -- Step right operand of assignment `v₁ := e₂` once `v₁` is a value.
  | assignRCong {v₁ e₂ e₂' : Expr} {μ μ' : Store} :
      IsVal v₁ →
      Step (e₂, μ) (e₂', μ') →
      Step (.assign v₁ e₂, μ) (.assign v₁ e₂', μ')
  -- Step bound expression of `let x = e₁ in e₂`.
  | letCong {e₁ e₁' e₂ : Expr} {μ μ' : Store} :
      Step (e₁, μ) (e₁', μ') →
      Step (.letE e₁ e₂, μ) (.letE e₁' e₂, μ')

/-- Exact `n`-step small-step reduction `StepN n c c'`. -/
inductive StepN : Nat → Config → Config → Prop where
  -- Zero steps: reflexivity.
  | zero (c : Config) : StepN 0 c c
  -- One step followed by `n` further steps.
  | succ {n : Nat} {c₁ c₂ c₃ : Config} :
      Step c₁ c₂ → StepN n c₂ c₃ → StepN (n + 1) c₁ c₃

/-- Reflexive-transitive closure `(e, μ) ↦* (e', μ')` of small-step reduction `Step`. -/
inductive StepStar : Config → Config → Prop where
  -- Zero steps.
  | refl (c : Config) : StepStar c c
  -- Prepend one small step.
  | step {c₁ c₂ c₃ : Config} : Step c₁ c₂ → StepStar c₂ c₃ → StepStar c₁ c₃

/-- Transitivity of multi-step reduction `StepStar`. -/
theorem stepStar_trans {c₁ c₂ c₃ : Config}
    (h₁₂ : StepStar c₁ c₂) (h₂₃ : StepStar c₂ c₃) : StepStar c₁ c₃ := by
  induction h₁₂ with
  | refl _ => exact h₂₃
  | step hs _ ih => exact .step hs (ih h₂₃)

/-- A single `Step` embeds into `StepStar`. -/
theorem step_implies_stepStar {c₁ c₂ : Config} (h : Step c₁ c₂) : StepStar c₁ c₂ :=
  .step h (.refl c₂)

/-- Every `n`-step reduction `StepN n c₁ c₂` embeds into `StepStar c₁ c₂`. -/
theorem stepN_implies_stepStar {n : Nat} {c₁ c₂ : Config} (h : StepN n c₁ c₂) :
    StepStar c₁ c₂ := by
  induction h with
  | zero c => exact .refl c
  | succ hs _ ih => exact .step hs ih

/-- Lift a single `Step` into any valid evaluation context `E`. -/
theorem step_in_evalCtx {E : EvalCtx} (hE : E.Valid) {e e' : Expr} {μ μ' : Store}
    (hs : Step (e, μ) (e', μ')) : Step (E.plug e, μ) (E.plug e', μ') := by
  induction E with
  | hole => exact hs
  | succCtx E ih => exact .succCong (ih hE)
  | appL E _ ih => exact .appLCong (ih hE)
  | appR v E ih =>
    simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE
    exact .appRCong hE.1 (ih hE.2)
  | ifCtx E _ _ ih => exact .ifCong (ih hE)
  | refCtx E ih => exact .refCong (ih hE)
  | derefCtx E ih => exact .derefCong (ih hE)
  | assignL E _ ih => exact .assignLCong (ih hE)
  | assignR v E ih =>
    simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE
    exact .assignRCong hE.1 (ih hE.2)
  | letCtx E _ ih => exact .letCong (ih hE)

/-- **Equivalence of Operational Semantics (`step_iff_stepCtx`):**
The structural small-step relation `Step` and the Wright–Felleisen evaluation-context
relation `StepCtx` coincide on every configuration pair. -/
theorem step_iff_stepCtx (c c' : Config) : Step c c' ↔ StepCtx c c' := by
  constructor
  · intro hs
    induction hs with
    | head hh => exact StepCtx.mk (E := .hole) rfl hh
    | succCong _ ih =>
      cases ih with
      | @mk E _ _ _ _ hE hh => exact StepCtx.mk (E := .succCtx E) hE hh
    | appLCong _ ih =>
      cases ih with
      | @mk E _ _ _ _ hE hh => exact StepCtx.mk (E := .appL E _) hE hh
    | @appRCong v₁ _ _ _ _ hv _ ih =>
      cases ih with
      | @mk E _ _ _ _ hE hh =>
        have hvalid : (EvalCtx.appR v₁ E).Valid := by
          simp [EvalCtx.Valid, EvalCtx.isValid, hv, hE]
        exact StepCtx.mk (E := .appR v₁ E) hvalid hh
    | ifCong _ ih =>
      cases ih with
      | @mk E _ _ _ _ hE hh => exact StepCtx.mk (E := .ifCtx E _ _) hE hh
    | refCong _ ih =>
      cases ih with
      | @mk E _ _ _ _ hE hh => exact StepCtx.mk (E := .refCtx E) hE hh
    | derefCong _ ih =>
      cases ih with
      | @mk E _ _ _ _ hE hh => exact StepCtx.mk (E := .derefCtx E) hE hh
    | assignLCong _ ih =>
      cases ih with
      | @mk E _ _ _ _ hE hh => exact StepCtx.mk (E := .assignL E _) hE hh
    | @assignRCong v₁ _ _ _ _ hv _ ih =>
      cases ih with
      | @mk E _ _ _ _ hE hh =>
        have hvalid : (EvalCtx.assignR v₁ E).Valid := by
          simp [EvalCtx.Valid, EvalCtx.isValid, hv, hE]
        exact StepCtx.mk (E := .assignR v₁ E) hvalid hh
    | letCong _ ih =>
      cases ih with
      | @mk E _ _ _ _ hE hh => exact StepCtx.mk (E := .letCtx E _) hE hh
  · intro hctx
    rcases hctx with ⟨hE, hh⟩
    exact step_in_evalCtx hE (.head hh)

/-! ## Section 5: Value Irreducibility, Unique Decomposition, and Determinism -/

/-- No head redex is a runtime value. -/
theorem headStep_not_val {r e' : Expr} {μ μ' : Store} (h : HeadStep (r, μ) (e', μ')) :
    ¬ IsVal r := by
  cases h <;> simp [isVal]

/-- No head redex is a syntactic value. -/
theorem headStep_not_syntacticVal {r e' : Expr} {μ μ' : Store} (h : HeadStep (r, μ) (e', μ')) :
    ¬ IsSyntacticVal r := by
  cases h <;> simp [isSyntacticVal]

/-- No runtime value can take a small step. -/
theorem value_no_step {v e' : Expr} {μ μ' : Store} (hv : IsVal v) (hs : Step (v, μ) (e', μ')) :
    False := by
  rw [step_iff_stepCtx] at hs
  rcases hs with ⟨_, hh⟩
  exact EvalCtx.plug_not_val _ (headStep_not_val hh) hv

/-- Head redex contraction is deterministic. -/
theorem headStep_deterministic {r : Expr} {μ : Store} {c₁ c₂ : Config}
    (h₁ : HeadStep (r, μ) c₁) (h₂ : HeadStep (r, μ) c₂) : c₁ = c₂ := by
  cases h₁ with
  | succNat => cases h₂; rfl
  | beta _ => cases h₂; rfl
  | ifTrue => cases h₂; rfl
  | ifFalse => cases h₂; rfl
  | refAlloc _ => cases h₂; rfl
  | derefLoc hget₁ =>
    cases h₂ with
    | derefLoc hget₂ =>
      rw [hget₁] at hget₂
      cases hget₂
      rfl
  | assignLoc _ _ => cases h₂; rfl
  | letBeta _ => cases h₂; rfl

/-- Helper: a head redex cannot equal `E.plug r` for any non-hole context `E` and head redex `r`. -/
private theorem headStep_ne_nonHole_plug {r₁ r₂ : Expr} {E₂ : EvalCtx} {μ : Store}
    {c₁ c₂ : Config} (hr₁ : HeadStep (r₁, μ) c₁) (hr₂ : HeadStep (r₂, μ) c₂)
    (hE₂ne : E₂ ≠ .hole) (heq : r₁ = E₂.plug r₂) : False := by
  have hnv₂ : ¬ IsVal (E₂.plug r₂) := EvalCtx.plug_not_val E₂ (headStep_not_val hr₂)
  cases hr₁ with
  | succNat =>
    cases E₂ with
    | hole => exact hE₂ne rfl
    | succCtx E =>
      simp only [EvalCtx.plug, Expr.succ.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq]; rfl)
    | _ => simp [EvalCtx.plug] at heq
  | beta hv =>
    cases E₂ with
    | hole => exact hE₂ne rfl
    | appL E _ =>
      simp only [EvalCtx.plug, Expr.app.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq.1]; rfl)
    | appR _ E =>
      simp only [EvalCtx.plug, Expr.app.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq.2]; exact hv)
    | _ => simp [EvalCtx.plug] at heq
  | ifTrue =>
    cases E₂ with
    | hole => exact hE₂ne rfl
    | ifCtx E _ _ =>
      simp only [EvalCtx.plug, Expr.ifE.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq.1]; rfl)
    | _ => simp [EvalCtx.plug] at heq
  | ifFalse =>
    cases E₂ with
    | hole => exact hE₂ne rfl
    | ifCtx E _ _ =>
      simp only [EvalCtx.plug, Expr.ifE.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq.1]; rfl)
    | _ => simp [EvalCtx.plug] at heq
  | refAlloc hv =>
    cases E₂ with
    | hole => exact hE₂ne rfl
    | refCtx E =>
      simp only [EvalCtx.plug, Expr.ref.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq]; exact hv)
    | _ => simp [EvalCtx.plug] at heq
  | derefLoc _ =>
    cases E₂ with
    | hole => exact hE₂ne rfl
    | derefCtx E =>
      simp only [EvalCtx.plug, Expr.deref.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq]; rfl)
    | _ => simp [EvalCtx.plug] at heq
  | assignLoc hv _ =>
    cases E₂ with
    | hole => exact hE₂ne rfl
    | assignL E _ =>
      simp only [EvalCtx.plug, Expr.assign.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq.1]; rfl)
    | assignR _ E =>
      simp only [EvalCtx.plug, Expr.assign.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq.2]; exact hv)
    | _ => simp [EvalCtx.plug] at heq
  | letBeta hv =>
    cases E₂ with
    | hole => exact hE₂ne rfl
    | letCtx E _ =>
      simp only [EvalCtx.plug, Expr.letE.injEq] at heq
      exact EvalCtx.plug_not_val E (headStep_not_val hr₂) (by rw [← heq.1]; exact hv)
    | _ => simp [EvalCtx.plug] at heq

/-- **Unique Evaluation-Context Decomposition (`unique_evalCtx_decomp`):**
If `E₁[r₁] = E₂[r₂]` for valid evaluation contexts `E₁, E₂` and head redexes `r₁, r₂` under the
same store `μ`, then `E₁ = E₂` and `r₁ = r₂`. -/
theorem unique_evalCtx_decomp {E₁ E₂ : EvalCtx} {r₁ r₂ : Expr} {μ : Store} {c₁ c₂ : Config}
    (hE₁ : E₁.Valid) (hE₂ : E₂.Valid)
    (hr₁ : HeadStep (r₁, μ) c₁) (hr₂ : HeadStep (r₂, μ) c₂)
    (heq : E₁.plug r₁ = E₂.plug r₂) : E₁ = E₂ ∧ r₁ = r₂ := by
  induction E₁ generalizing E₂ with
  | hole =>
    cases E₂ with
    | hole => exact ⟨rfl, heq⟩
    | _ => exact absurd (headStep_ne_nonHole_plug hr₁ hr₂ (by intro h; cases h) heq) False.elim
  | succCtx E₁ ih =>
    cases E₂ with
    | hole => exact False.elim (headStep_ne_nonHole_plug hr₂ hr₁ (by intro h; cases h) heq.symm)
    | succCtx E₂' =>
      simp only [EvalCtx.plug, Expr.succ.injEq] at heq
      obtain ⟨rfl, rfl⟩ := ih (E₂ := E₂') hE₁ hE₂ heq
      exact ⟨rfl, rfl⟩
    | _ => simp [EvalCtx.plug] at heq
  | appL E₁ e₂ ih =>
    cases E₂ with
    | hole => exact False.elim (headStep_ne_nonHole_plug hr₂ hr₁ (by intro h; cases h) heq.symm)
    | appL E₂' e₂' =>
      simp only [EvalCtx.plug, Expr.app.injEq] at heq
      obtain ⟨rfl, rfl⟩ := ih (E₂ := E₂') hE₁ hE₂ heq.1
      rw [heq.2]
      exact ⟨rfl, rfl⟩
    | appR v₂ E₂' =>
      simp only [EvalCtx.plug, Expr.app.injEq] at heq
      simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE₂
      rw [← heq.1] at hE₂
      exact absurd hE₂.1 (EvalCtx.plug_not_val E₁ (headStep_not_val hr₁))
    | _ => simp [EvalCtx.plug] at heq
  | appR v₁ E₁ ih =>
    simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE₁
    cases E₂ with
    | hole => exact False.elim (headStep_ne_nonHole_plug hr₂ hr₁ (by intro h; cases h) heq.symm)
    | appL E₂' _ =>
      simp only [EvalCtx.plug, Expr.app.injEq] at heq
      rw [heq.1] at hE₁
      exact absurd hE₁.1 (EvalCtx.plug_not_val E₂' (headStep_not_val hr₂))
    | appR v₂ E₂' =>
      simp only [EvalCtx.plug, Expr.app.injEq] at heq
      simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE₂
      obtain ⟨rfl, rfl⟩ := ih (E₂ := E₂') hE₁.2 hE₂.2 heq.2
      rw [heq.1]
      exact ⟨rfl, rfl⟩
    | _ => simp [EvalCtx.plug] at heq
  | ifCtx E₁ t₁ f₁ ih =>
    cases E₂ with
    | hole => exact False.elim (headStep_ne_nonHole_plug hr₂ hr₁ (by intro h; cases h) heq.symm)
    | ifCtx E₂' t₂ f₂ =>
      simp only [EvalCtx.plug, Expr.ifE.injEq] at heq
      obtain ⟨rfl, rfl⟩ := ih (E₂ := E₂') hE₁ hE₂ heq.1
      rw [heq.2.1, heq.2.2]
      exact ⟨rfl, rfl⟩
    | _ => simp [EvalCtx.plug] at heq
  | refCtx E₁ ih =>
    cases E₂ with
    | hole => exact False.elim (headStep_ne_nonHole_plug hr₂ hr₁ (by intro h; cases h) heq.symm)
    | refCtx E₂' =>
      simp only [EvalCtx.plug, Expr.ref.injEq] at heq
      obtain ⟨rfl, rfl⟩ := ih (E₂ := E₂') hE₁ hE₂ heq
      exact ⟨rfl, rfl⟩
    | _ => simp [EvalCtx.plug] at heq
  | derefCtx E₁ ih =>
    cases E₂ with
    | hole => exact False.elim (headStep_ne_nonHole_plug hr₂ hr₁ (by intro h; cases h) heq.symm)
    | derefCtx E₂' =>
      simp only [EvalCtx.plug, Expr.deref.injEq] at heq
      obtain ⟨rfl, rfl⟩ := ih (E₂ := E₂') hE₁ hE₂ heq
      exact ⟨rfl, rfl⟩
    | _ => simp [EvalCtx.plug] at heq
  | assignL E₁ e₂ ih =>
    cases E₂ with
    | hole => exact False.elim (headStep_ne_nonHole_plug hr₂ hr₁ (by intro h; cases h) heq.symm)
    | assignL E₂' e₂' =>
      simp only [EvalCtx.plug, Expr.assign.injEq] at heq
      obtain ⟨rfl, rfl⟩ := ih (E₂ := E₂') hE₁ hE₂ heq.1
      rw [heq.2]
      exact ⟨rfl, rfl⟩
    | assignR v₂ E₂' =>
      simp only [EvalCtx.plug, Expr.assign.injEq] at heq
      simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE₂
      rw [← heq.1] at hE₂
      exact absurd hE₂.1 (EvalCtx.plug_not_val E₁ (headStep_not_val hr₁))
    | _ => simp [EvalCtx.plug] at heq
  | assignR v₁ E₁ ih =>
    simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE₁
    cases E₂ with
    | hole => exact False.elim (headStep_ne_nonHole_plug hr₂ hr₁ (by intro h; cases h) heq.symm)
    | assignL E₂' _ =>
      simp only [EvalCtx.plug, Expr.assign.injEq] at heq
      rw [heq.1] at hE₁
      exact absurd hE₁.1 (EvalCtx.plug_not_val E₂' (headStep_not_val hr₂))
    | assignR v₂ E₂' =>
      simp only [EvalCtx.plug, Expr.assign.injEq] at heq
      simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE₂
      obtain ⟨rfl, rfl⟩ := ih (E₂ := E₂') hE₁.2 hE₂.2 heq.2
      rw [heq.1]
      exact ⟨rfl, rfl⟩
    | _ => simp [EvalCtx.plug] at heq
  | letCtx E₁ e₂ ih =>
    cases E₂ with
    | hole => exact False.elim (headStep_ne_nonHole_plug hr₂ hr₁ (by intro h; cases h) heq.symm)
    | letCtx E₂' e₂' =>
      simp only [EvalCtx.plug, Expr.letE.injEq] at heq
      obtain ⟨rfl, rfl⟩ := ih (E₂ := E₂') hE₁ hE₂ heq.1
      rw [heq.2]
      exact ⟨rfl, rfl⟩
    | _ => simp [EvalCtx.plug] at heq

/-- Small-step reduction `Step` is deterministic. -/
theorem step_deterministic {c c₁ c₂ : Config} (h₁ : Step c c₁) (h₂ : Step c c₂) : c₁ = c₂ := by
  rw [step_iff_stepCtx] at h₁ h₂
  cases h₁ with
  | @mk E₁ r₁ e₁' μ μ₁' hE₁ hr₁ =>
    generalize hcfg : (E₁.plug r₁, μ) = cfg at h₂
    cases h₂ with
    | @mk E₂ r₂ e₂' μ₂ μ₂' hE₂ hr₂ =>
      rcases Prod.mk.inj hcfg with ⟨heq, hμ⟩
      subst hμ
      obtain ⟨rfl, rfl⟩ := unique_evalCtx_decomp hE₁ hE₂ hr₁ hr₂ heq
      have hdet := headStep_deterministic hr₁ hr₂
      cases hdet
      rfl

/-! ## Section 6: Faulty Expressions, Stuck States, and Wright–Felleisen Trichotomy -/

/-- A configuration `c` can take at least one small step. -/
def CanStep (c : Config) : Prop := ∃ c', Step c c'

/-- A configuration `(e, μ)` is **stuck** if `e` is not a runtime value and cannot take a step. -/
def IsStuck (e : Expr) (μ : Store) : Prop := ¬ IsVal e ∧ ¬ CanStep (e, μ)

/-- Immediate runtime type error or dangling-location fault redex (Wright–Felleisen 1994). -/
inductive IsFaultRedex : Expr → Store → Prop where
  -- Unbound variable encountered at runtime.
  | freeVar (x : Nat) (μ : Store) : IsFaultRedex (.var x) μ
  -- `succ` applied to a non-natural value.
  | badSucc {v : Expr} {μ : Store} :
      IsVal v → (∀ n, v ≠ .natLit n) → IsFaultRedex (.succ v) μ
  -- Application of a non-function value to a value.
  | badApp {v₁ v₂ : Expr} {μ : Store} :
      IsVal v₁ → IsVal v₂ → (∀ body, v₁ ≠ .lam body) → IsFaultRedex (.app v₁ v₂) μ
  -- Branching on a non-Boolean value.
  | badIf {v e₂ e₃ : Expr} {μ : Store} :
      IsVal v → (∀ b, v ≠ .boolLit b) → IsFaultRedex (.ifE v e₂ e₃) μ
  -- Dereferencing a non-location value or an out-of-bounds location.
  | badDeref {v : Expr} {μ : Store} :
      IsVal v → (∀ ℓ, v = .loc ℓ → μ.length ≤ ℓ) → IsFaultRedex (.deref v) μ
  -- Assigning to a non-location value or an out-of-bounds location.
  | badAssign {v₁ v₂ : Expr} {μ : Store} :
      IsVal v₁ → IsVal v₂ → (∀ ℓ, v₁ = .loc ℓ → μ.length ≤ ℓ) → IsFaultRedex (.assign v₁ v₂) μ

/-- Wright–Felleisen faulty expression: a fault redex inside a valid evaluation context. -/
def IsFaulty (e : Expr) (μ : Store) : Prop :=
  ∃ (E : EvalCtx) (f : Expr), E.Valid ∧ e = E.plug f ∧ IsFaultRedex f μ

/-- No fault redex is a runtime value. -/
theorem faultRedex_not_val {f : Expr} {μ : Store} (hf : IsFaultRedex f μ) : ¬ IsVal f := by
  cases hf <;> simp [isVal]

/-- No fault redex can take a small step. -/
theorem faultRedex_no_step {f : Expr} {μ : Store} (hf : IsFaultRedex f μ) : ¬ CanStep (f, μ) := by
  rintro ⟨⟨e', μ'⟩, hs⟩
  cases hf with
  | freeVar x μ =>
    cases hs with
    | head hh => cases hh
  | badSucc hv hne =>
    cases hs with
    | head hh => cases hh; exact hne _ rfl
    | succCong hs' => exact value_no_step hv hs'
  | badApp hv₁ hv₂ hne =>
    cases hs with
    | head hh => cases hh; exact hne _ rfl
    | appLCong hs' => exact value_no_step hv₁ hs'
    | appRCong _ hs' => exact value_no_step hv₂ hs'
  | badIf hv hne =>
    cases hs with
    | head hh =>
      cases hh
      · exact hne true rfl
      · exact hne false rfl
    | ifCong hs' => exact value_no_step hv hs'
  | badDeref hv hbad =>
    cases hs with
    | head hh =>
      cases hh with
      | @derefLoc ℓ _ _ hget =>
        have hlt : ℓ < μ.length := by
          cases Nat.lt_or_ge ℓ μ.length with
          | inl hlt => exact hlt
          | inr hge =>
            rw [List.getElem?_eq_none hge] at hget
            cases hget
        exact Nat.not_le_of_gt hlt (hbad ℓ rfl)
    | derefCong hs' => exact value_no_step hv hs'
  | badAssign hv₁ hv₂ hbad =>
    cases hs with
    | head hh =>
      cases hh with
      | assignLoc _ hlt => exact Nat.not_le_of_gt hlt (hbad _ rfl)
    | assignLCong hs' => exact value_no_step hv₁ hs'
    | assignRCong _ hs' => exact value_no_step hv₂ hs'

/-- Helper: a non-hole evaluation context plugging a fault redex cannot be a head redex. -/
private theorem headStep_ne_fault_plug {E : EvalCtx} {f : Expr} {μ : Store} {c' : Config}
    (hfr : IsFaultRedex f μ) (hEne : E ≠ .hole) (hh : HeadStep (E.plug f, μ) c') : False := by
  generalize heq : E.plug f = r at hh
  cases hh with
  | succNat =>
    cases E with
    | hole => exact hEne rfl
    | succCtx E' =>
      simp only [EvalCtx.plug, Expr.succ.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq]; rfl)
    | _ => simp [EvalCtx.plug] at heq
  | beta hv =>
    cases E with
    | hole => exact hEne rfl
    | appL E' _ =>
      simp only [EvalCtx.plug, Expr.app.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq.1]; rfl)
    | appR _ E' =>
      simp only [EvalCtx.plug, Expr.app.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq.2]; exact hv)
    | _ => simp [EvalCtx.plug] at heq
  | ifTrue =>
    cases E with
    | hole => exact hEne rfl
    | ifCtx E' _ _ =>
      simp only [EvalCtx.plug, Expr.ifE.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq.1]; rfl)
    | _ => simp [EvalCtx.plug] at heq
  | ifFalse =>
    cases E with
    | hole => exact hEne rfl
    | ifCtx E' _ _ =>
      simp only [EvalCtx.plug, Expr.ifE.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq.1]; rfl)
    | _ => simp [EvalCtx.plug] at heq
  | refAlloc hv =>
    cases E with
    | hole => exact hEne rfl
    | refCtx E' =>
      simp only [EvalCtx.plug, Expr.ref.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq]; exact hv)
    | _ => simp [EvalCtx.plug] at heq
  | derefLoc _ =>
    cases E with
    | hole => exact hEne rfl
    | derefCtx E' =>
      simp only [EvalCtx.plug, Expr.deref.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq]; rfl)
    | _ => simp [EvalCtx.plug] at heq
  | assignLoc hv _ =>
    cases E with
    | hole => exact hEne rfl
    | assignL E' _ =>
      simp only [EvalCtx.plug, Expr.assign.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq.1]; rfl)
    | assignR _ E' =>
      simp only [EvalCtx.plug, Expr.assign.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq.2]; exact hv)
    | _ => simp [EvalCtx.plug] at heq
  | letBeta hv =>
    cases E with
    | hole => exact hEne rfl
    | letCtx E' _ =>
      simp only [EvalCtx.plug, Expr.letE.injEq] at heq
      exact EvalCtx.plug_not_val E' (faultRedex_not_val hfr) (by rw [heq.1]; exact hv)
    | _ => simp [EvalCtx.plug] at heq

/-- No faulty expression can take a small step. -/
theorem isFaulty_no_step {e : Expr} {μ : Store} (hf : IsFaulty e μ) : ¬ CanStep (e, μ) := by
  rcases hf with ⟨E, f, hE, rfl, hfr⟩
  rintro ⟨⟨e', μ'⟩, hs⟩
  induction E generalizing e' μ' with
  | hole => exact faultRedex_no_step hfr ⟨(e', μ'), hs⟩
  | succCtx E ih =>
    cases hs with
    | head hh => exact headStep_ne_fault_plug hfr (by intro h; cases h) hh
    | succCong hs' => exact ih hE _ _ hs'
  | appL E e₂ ih =>
    cases hs with
    | head hh => exact headStep_ne_fault_plug hfr (by intro h; cases h) hh
    | appLCong hs' => exact ih hE _ _ hs'
    | appRCong hv _ => exact EvalCtx.plug_not_val E (faultRedex_not_val hfr) hv
  | appR v E ih =>
    simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE
    cases hs with
    | head hh => exact headStep_ne_fault_plug hfr (by intro h; cases h) hh
    | appLCong hs' => exact value_no_step hE.1 hs'
    | appRCong _ hs' => exact ih hE.2 _ _ hs'
  | ifCtx E t f' ih =>
    cases hs with
    | head hh => exact headStep_ne_fault_plug hfr (by intro h; cases h) hh
    | ifCong hs' => exact ih hE _ _ hs'
  | refCtx E ih =>
    cases hs with
    | head hh => exact headStep_ne_fault_plug hfr (by intro h; cases h) hh
    | refCong hs' => exact ih hE _ _ hs'
  | derefCtx E ih =>
    cases hs with
    | head hh => exact headStep_ne_fault_plug hfr (by intro h; cases h) hh
    | derefCong hs' => exact ih hE _ _ hs'
  | assignL E e₂ ih =>
    cases hs with
    | head hh => exact headStep_ne_fault_plug hfr (by intro h; cases h) hh
    | assignLCong hs' => exact ih hE _ _ hs'
    | assignRCong hv _ => exact EvalCtx.plug_not_val E (faultRedex_not_val hfr) hv
  | assignR v E ih =>
    simp only [EvalCtx.Valid, EvalCtx.isValid, Bool.and_eq_true] at hE
    cases hs with
    | head hh => exact headStep_ne_fault_plug hfr (by intro h; cases h) hh
    | assignLCong hs' => exact value_no_step hE.1 hs'
    | assignRCong _ hs' => exact ih hE.2 _ _ hs'
  | letCtx E e₂ ih =>
    cases hs with
    | head hh => exact headStep_ne_fault_plug hfr (by intro h; cases h) hh
    | letCong hs' => exact ih hE _ _ hs'

/-- **Wright–Felleisen Configuration Trichotomy (`wf94_config_trichotomy`):**
Every runtime configuration `(e, μ)` (typed or untyped) is either a runtime value, can take a
small step, or is a faulty expression `E[f]` with a fault redex `f`. -/
theorem wf94_config_trichotomy (e : Expr) (μ : Store) :
    IsVal e ∨ CanStep (e, μ) ∨ IsFaulty e μ := by
  induction e with
  | var x =>
    exact Or.inr (Or.inr ⟨.hole, .var x, rfl, rfl, .freeVar x μ⟩)
  | unitLit | boolLit _ | natLit _ | lam _ | loc _ =>
    exact Or.inl rfl
  | succ e ih =>
    rcases ih with hv | ⟨⟨e', μ'⟩, hs⟩ | ⟨E, f, hE, rfl, hfr⟩
    · cases e with
      | natLit n => exact Or.inr (Or.inl ⟨(.natLit (n + 1), μ), .head .succNat⟩)
      | unitLit | boolLit _ | lam _ | loc _ =>
        exact Or.inr (Or.inr ⟨.hole, _, rfl, rfl, .badSucc hv (fun _ h => by cases h)⟩)
      | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ =>
        cases hv
    · exact Or.inr (Or.inl ⟨(.succ e', μ'), .succCong hs⟩)
    · exact Or.inr (Or.inr ⟨.succCtx E, f, hE, rfl, hfr⟩)
  | app e₁ e₂ ih₁ ih₂ =>
    rcases ih₁ with hv₁ | ⟨⟨e₁', μ'⟩, hs₁⟩ | ⟨E, f, hE, rfl, hfr⟩
    · rcases ih₂ with hv₂ | ⟨⟨e₂', μ'⟩, hs₂⟩ | ⟨E, f, hE, rfl, hfr⟩
      · cases e₁ with
        | lam body => exact Or.inr (Or.inl ⟨(subst0 e₂ body, μ), .head (.beta hv₂)⟩)
        | unitLit | boolLit _ | natLit _ | loc _ =>
          exact Or.inr (Or.inr ⟨.hole, _, rfl, rfl, .badApp hv₁ hv₂ (fun _ h => by cases h)⟩)
        | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ =>
          cases hv₁
      · exact Or.inr (Or.inl ⟨(.app e₁ e₂', μ'), .appRCong hv₁ hs₂⟩)
      · exact Or.inr (Or.inr ⟨.appR e₁ E, f, by simp [EvalCtx.Valid, EvalCtx.isValid, hv₁, hE], rfl, hfr⟩)
    · exact Or.inr (Or.inl ⟨(.app e₁' e₂, μ'), .appLCong hs₁⟩)
    · exact Or.inr (Or.inr ⟨.appL E e₂, f, hE, rfl, hfr⟩)
  | ifE c t f ihc _ _ =>
    rcases ihc with hvc | ⟨⟨c', μ'⟩, hsc⟩ | ⟨E, fr, hE, rfl, hfr⟩
    · cases c with
      | boolLit b =>
        cases b
        · exact Or.inr (Or.inl ⟨(f, μ), .head .ifFalse⟩)
        · exact Or.inr (Or.inl ⟨(t, μ), .head .ifTrue⟩)
      | unitLit | natLit _ | lam _ | loc _ =>
        exact Or.inr (Or.inr ⟨.hole, _, rfl, rfl, .badIf hvc (fun _ h => by cases h)⟩)
      | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ =>
        cases hvc
    · exact Or.inr (Or.inl ⟨(.ifE c' t f, μ'), .ifCong hsc⟩)
    · exact Or.inr (Or.inr ⟨.ifCtx E t f, fr, hE, rfl, hfr⟩)
  | ref e ih =>
    rcases ih with hv | ⟨⟨e', μ'⟩, hs⟩ | ⟨E, f, hE, rfl, hfr⟩
    · exact Or.inr (Or.inl ⟨(.loc μ.length, μ ++ [e]), .head (.refAlloc hv)⟩)
    · exact Or.inr (Or.inl ⟨(.ref e', μ'), .refCong hs⟩)
    · exact Or.inr (Or.inr ⟨.refCtx E, f, hE, rfl, hfr⟩)
  | deref e ih =>
    rcases ih with hv | ⟨⟨e', μ'⟩, hs⟩ | ⟨E, f, hE, rfl, hfr⟩
    · cases e with
      | loc ℓ =>
        cases hget : μ[ℓ]? with
        | some v => exact Or.inr (Or.inl ⟨(v, μ), .head (.derefLoc hget)⟩)
        | none =>
          have hge : μ.length ≤ ℓ := by
            cases Nat.lt_or_ge ℓ μ.length with
            | inl hlt =>
              rw [List.getElem?_eq_getElem hlt] at hget
              cases hget
            | inr hge => exact hge
          exact Or.inr (Or.inr ⟨.hole, _, rfl, rfl,
            .badDeref hv (fun ℓ' h => by cases h; exact hge)⟩)
      | unitLit | boolLit _ | natLit _ | lam _ =>
        exact Or.inr (Or.inr ⟨.hole, _, rfl, rfl, .badDeref hv (fun _ h => by cases h)⟩)
      | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ =>
        cases hv
    · exact Or.inr (Or.inl ⟨(.deref e', μ'), .derefCong hs⟩)
    · exact Or.inr (Or.inr ⟨.derefCtx E, f, hE, rfl, hfr⟩)
  | assign e₁ e₂ ih₁ ih₂ =>
    rcases ih₁ with hv₁ | ⟨⟨e₁', μ'⟩, hs₁⟩ | ⟨E, f, hE, rfl, hfr⟩
    · rcases ih₂ with hv₂ | ⟨⟨e₂', μ'⟩, hs₂⟩ | ⟨E, f, hE, rfl, hfr⟩
      · cases e₁ with
        | loc ℓ =>
          by_cases hlt : ℓ < μ.length
          · exact Or.inr (Or.inl ⟨(.unitLit, μ.set ℓ e₂), .head (.assignLoc hv₂ hlt)⟩)
          · have hge : μ.length ≤ ℓ := Nat.le_of_not_lt hlt
            exact Or.inr (Or.inr ⟨.hole, _, rfl, rfl,
              .badAssign hv₁ hv₂ (fun ℓ' h => by cases h; exact hge)⟩)
        | unitLit | boolLit _ | natLit _ | lam _ =>
          exact Or.inr (Or.inr ⟨.hole, _, rfl, rfl, .badAssign hv₁ hv₂ (fun _ h => by cases h)⟩)
        | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ =>
          cases hv₁
      · exact Or.inr (Or.inl ⟨(.assign e₁ e₂', μ'), .assignRCong hv₁ hs₂⟩)
      · exact Or.inr (Or.inr ⟨.assignR e₁ E, f, by simp [EvalCtx.Valid, EvalCtx.isValid, hv₁, hE], rfl, hfr⟩)
    · exact Or.inr (Or.inl ⟨(.assign e₁' e₂, μ'), .assignLCong hs₁⟩)
    · exact Or.inr (Or.inr ⟨.assignL E e₂, f, hE, rfl, hfr⟩)
  | letE e₁ e₂ ih₁ _ =>
    rcases ih₁ with hv₁ | ⟨⟨e₁', μ'⟩, hs₁⟩ | ⟨E, f, hE, rfl, hfr⟩
    · exact Or.inr (Or.inl ⟨(subst0 e₁ e₂, μ), .head (.letBeta hv₁)⟩)
    · exact Or.inr (Or.inl ⟨(.letE e₁' e₂, μ'), .letCong hs₁⟩)
    · exact Or.inr (Or.inr ⟨.letCtx E e₂, f, hE, rfl, hfr⟩)

/-- A configuration is stuck if and only if it is a Wright–Felleisen faulty expression `E[f]`. -/
theorem isStuck_iff_isFaulty (e : Expr) (μ : Store) : IsStuck e μ ↔ IsFaulty e μ := by
  constructor
  · rintro ⟨hnv, hns⟩
    rcases wf94_config_trichotomy e μ with hv | hstep | hfault
    · exact absurd hv hnv
    · exact absurd hstep hns
    · exact hfault
  · intro hf
    rcases hf with ⟨E, f, hE, rfl, hfr⟩
    exact ⟨EvalCtx.plug_not_val E (faultRedex_not_val hfr), isFaulty_no_step ⟨E, f, hE, rfl, hfr⟩⟩

/-! ## Section 7: Computable Deterministic Stepper and Trace Soundness -/

/-- Structurally recursive call-by-value single-step evaluator `stepDetExpr e μ` on `Expr`,
supporting direct kernel definitional reduction (`rfl` / `decide`) of concrete traces. -/
def stepDetExpr : Expr → Store → Option Config
  | .var _, _ => none
  | .unitLit, _ => none
  | .boolLit _, _ => none
  | .natLit _, _ => none
  | .lam _, _ => none
  | .loc _, _ => none
  | .succ e, μ =>
    if isVal e then
      match e with
      | .natLit n => some (.natLit (n + 1), μ)
      | _ => none
    else
      match stepDetExpr e μ with
      | some (e', μ') => some (.succ e', μ')
      | none => none
  | .app e₁ e₂, μ =>
    if isVal e₁ then
      if isVal e₂ then
        match e₁ with
        | .lam body => some (subst0 e₂ body, μ)
        | _ => none
      else
        match stepDetExpr e₂ μ with
        | some (e₂', μ') => some (.app e₁ e₂', μ')
        | none => none
    else
      match stepDetExpr e₁ μ with
      | some (e₁', μ') => some (.app e₁' e₂, μ')
      | none => none
  | .ifE c t f, μ =>
    if isVal c then
      match c with
      | .boolLit true => some (t, μ)
      | .boolLit false => some (f, μ)
      | _ => none
    else
      match stepDetExpr c μ with
      | some (c', μ') => some (.ifE c' t f, μ')
      | none => none
  | .ref e, μ =>
    if isVal e then
      some (.loc μ.length, μ ++ [e])
    else
      match stepDetExpr e μ with
      | some (e', μ') => some (.ref e', μ')
      | none => none
  | .deref e, μ =>
    if isVal e then
      match e with
      | .loc ℓ =>
        match μ[ℓ]? with
        | some v => some (v, μ)
        | none => none
      | _ => none
    else
      match stepDetExpr e μ with
      | some (e', μ') => some (.deref e', μ')
      | none => none
  | .assign e₁ e₂, μ =>
    if isVal e₁ then
      if isVal e₂ then
        match e₁ with
        | .loc ℓ =>
          if ℓ < μ.length then some (.unitLit, μ.set ℓ e₂) else none
        | _ => none
      else
        match stepDetExpr e₂ μ with
        | some (e₂', μ') => some (.assign e₁ e₂', μ')
        | none => none
    else
      match stepDetExpr e₁ μ with
      | some (e₁', μ') => some (.assign e₁' e₂, μ')
      | none => none
  | .letE e₁ e₂, μ =>
    if isVal e₁ then
      some (subst0 e₁ e₂, μ)
    else
      match stepDetExpr e₁ μ with
      | some (e₁', μ') => some (.letE e₁' e₂, μ')
      | none => none

/-- Computable call-by-value single-step evaluator `stepDet? (e, μ)` returning `some c'` on the
unique next state or `none` if `(e, μ)` is a value or stuck. -/
def stepDet? (c : Config) : Option Config :=
  stepDetExpr c.1 c.2

/-- Fuel-bounded execution of `stepDet?`, halting early upon reaching a value or stuck state. -/
def evalFuel : Nat → Config → Config
  | 0, c => c
  | n + 1, c =>
    match stepDet? c with
    | some c' => evalFuel n c'
    | none => c

/-- Exact `n`-step execution of `stepDet?`, returning `none` if stepping halts before `n` steps. -/
def evalSteps? : Nat → Config → Option Config
  | 0, c => some c
  | n + 1, c =>
    match stepDet? c with
    | some c' => evalSteps? n c'
    | none => none

/-- Soundness of `stepDet?`: whenever `stepDet? c = some c'`, `Step c c'` holds. -/
theorem stepDet?_sound {e e' : Expr} {μ μ' : Store}
    (h : stepDet? (e, μ) = some (e', μ')) : Step (e, μ) (e', μ') := by
  change stepDetExpr e μ = some (e', μ') at h
  induction e generalizing e' μ μ' with
  | var _ | unitLit | boolLit _ | natLit _ | lam _ | loc _ =>
    simp [stepDetExpr] at h
  | succ e ih =>
    unfold stepDetExpr at h
    split at h
    · cases e <;> simp at h
      rcases h with ⟨rfl, rfl⟩
      exact .head .succNat
    · cases hstep : stepDetExpr e μ with
      | none => simp [hstep] at h
      | some p =>
        cases p with
        | mk e₁ μ₁ =>
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .succCong (ih hstep)
  | app e₁ e₂ ih₁ ih₂ =>
    unfold stepDetExpr at h
    split at h
    · rename_i hv₁
      split at h
      · rename_i hv₂
        cases e₁ <;> simp at h
        rcases h with ⟨rfl, rfl⟩
        exact .head (.beta hv₂)
      · cases hstep : stepDetExpr e₂ μ with
        | none => simp [hstep] at h
        | some p =>
          cases p with
          | mk e₂' μ₁ =>
            simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact .appRCong hv₁ (ih₂ hstep)
    · cases hstep : stepDetExpr e₁ μ with
      | none => simp [hstep] at h
      | some p =>
        cases p with
        | mk e₁' μ₁ =>
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .appLCong (ih₁ hstep)
  | ifE c t f ihc _ _ =>
    unfold stepDetExpr at h
    split at h
    · cases c with
      | boolLit b =>
        cases b with
        | false =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .head .ifFalse
        | true =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .head .ifTrue
      | var _ | unitLit | natLit _ | succ _ | lam _ | app _ _ | ifE _ _ _ | ref _ | deref _
      | assign _ _ | loc _ | letE _ _ => cases h
    · cases hstep : stepDetExpr c μ with
      | none => simp [hstep] at h
      | some p =>
        cases p with
        | mk c' μ₁ =>
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .ifCong (ihc hstep)
  | ref e ih =>
    unfold stepDetExpr at h
    split at h
    · rename_i hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact .head (.refAlloc hv)
    · cases hstep : stepDetExpr e μ with
      | none => simp [hstep] at h
      | some p =>
        cases p with
        | mk e₁ μ₁ =>
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .refCong (ih hstep)
  | deref e ih =>
    unfold stepDetExpr at h
    split at h
    · cases e with
      | loc ℓ =>
        simp only at h
        cases hget : μ[ℓ]? with
        | none => simp [hget] at h
        | some v =>
          simp only [hget, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .head (.derefLoc hget)
      | var _ | unitLit | boolLit _ | natLit _ | succ _ | lam _ | app _ _ | ifE _ _ _ | ref _
      | deref _ | assign _ _ | letE _ _ => cases h
    · cases hstep : stepDetExpr e μ with
      | none => simp [hstep] at h
      | some p =>
        cases p with
        | mk e₁ μ₁ =>
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .derefCong (ih hstep)
  | assign e₁ e₂ ih₁ ih₂ =>
    unfold stepDetExpr at h
    split at h
    · rename_i hv₁
      split at h
      · rename_i hv₂
        cases e₁ with
        | loc ℓ =>
          simp only at h
          split at h
          · rename_i hlt
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact .head (.assignLoc hv₂ hlt)
          · cases h
        | var _ | unitLit | boolLit _ | natLit _ | succ _ | lam _ | app _ _ | ifE _ _ _
        | ref _ | deref _ | assign _ _ | letE _ _ =>
          cases h
      · cases hstep : stepDetExpr e₂ μ with
        | none => simp [hstep] at h
        | some p =>
          cases p with
          | mk e₂' μ₁ =>
            simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact .assignRCong hv₁ (ih₂ hstep)
    · cases hstep : stepDetExpr e₁ μ with
      | none => simp [hstep] at h
      | some p =>
        cases p with
        | mk e₁' μ₁ =>
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .assignLCong (ih₁ hstep)
  | letE e₁ e₂ ih₁ _ =>
    unfold stepDetExpr at h
    split at h
    · rename_i hv₁
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact .head (.letBeta hv₁)
    · cases hstep : stepDetExpr e₁ μ with
      | none => simp [hstep] at h
      | some p =>
        cases p with
        | mk e₁' μ₁ =>
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact .letCong (ih₁ hstep)

/-- Completeness of `stepDet?`: every small step `Step c c'` is computed by `stepDet? c = some c'`. -/
theorem stepDet?_complete {c c' : Config} (h : Step c c') : stepDet? c = some c' := by
  induction h with
  | head hh =>
    cases hh with
    | succNat => simp [stepDet?, stepDetExpr, isVal]
    | beta hv =>
      have hv' : isVal _ = true := hv
      unfold stepDet? stepDetExpr
      rw [hv']
      rfl
    | ifTrue => simp [stepDet?, stepDetExpr, isVal]
    | ifFalse => simp [stepDet?, stepDetExpr, isVal]
    | refAlloc hv =>
      have hv' : isVal _ = true := hv
      simp [stepDet?, stepDetExpr, hv']
    | derefLoc hget => simp [stepDet?, stepDetExpr, isVal, hget]
    | assignLoc hv hlt =>
      have hv' : isVal _ = true := hv
      unfold stepDet? stepDetExpr
      rw [hv']
      simp [isVal, hlt]
    | letBeta hv =>
      have hv' : isVal _ = true := hv
      simp [stepDet?, stepDetExpr, hv']
  | @succCong e _ _ _ hs ih =>
    have hnv : isVal e = false := by
      cases hval : isVal e with
      | false => rfl
      | true => exact absurd hval (fun hv => value_no_step hv hs)
    change stepDetExpr e _ = some _ at ih
    simp [stepDet?, stepDetExpr, hnv, ih]
  | @appLCong e₁ _ _ _ _ hs ih =>
    have hnv : isVal e₁ = false := by
      cases hval : isVal e₁ with
      | false => rfl
      | true => exact absurd hval (fun hv => value_no_step hv hs)
    change stepDetExpr e₁ _ = some _ at ih
    simp [stepDet?, stepDetExpr, hnv, ih]
  | @appRCong _ e₂ _ _ _ hv₁ hs ih =>
    have hnv : isVal e₂ = false := by
      cases hval : isVal e₂ with
      | false => rfl
      | true => exact absurd hval (fun hv => value_no_step hv hs)
    have hv₁' : isVal _ = true := hv₁
    change stepDetExpr e₂ _ = some _ at ih
    simp [stepDet?, stepDetExpr, hv₁', hnv, ih]
  | @ifCong c _ _ _ _ _ hs ih =>
    have hnv : isVal c = false := by
      cases hval : isVal c with
      | false => rfl
      | true => exact absurd hval (fun hv => value_no_step hv hs)
    change stepDetExpr c _ = some _ at ih
    simp [stepDet?, stepDetExpr, hnv, ih]
  | @refCong e _ _ _ hs ih =>
    have hnv : isVal e = false := by
      cases hval : isVal e with
      | false => rfl
      | true => exact absurd hval (fun hv => value_no_step hv hs)
    change stepDetExpr e _ = some _ at ih
    simp [stepDet?, stepDetExpr, hnv, ih]
  | @derefCong e _ _ _ hs ih =>
    have hnv : isVal e = false := by
      cases hval : isVal e with
      | false => rfl
      | true => exact absurd hval (fun hv => value_no_step hv hs)
    change stepDetExpr e _ = some _ at ih
    simp [stepDet?, stepDetExpr, hnv, ih]
  | @assignLCong e₁ _ _ _ _ hs ih =>
    have hnv : isVal e₁ = false := by
      cases hval : isVal e₁ with
      | false => rfl
      | true => exact absurd hval (fun hv => value_no_step hv hs)
    change stepDetExpr e₁ _ = some _ at ih
    simp [stepDet?, stepDetExpr, hnv, ih]
  | @assignRCong _ e₂ _ _ _ hv₁ hs ih =>
    have hnv : isVal e₂ = false := by
      cases hval : isVal e₂ with
      | false => rfl
      | true => exact absurd hval (fun hv => value_no_step hv hs)
    have hv₁' : isVal _ = true := hv₁
    change stepDetExpr e₂ _ = some _ at ih
    simp [stepDet?, stepDetExpr, hv₁', hnv, ih]
  | @letCong e₁ _ _ _ _ hs ih =>
    have hnv : isVal e₁ = false := by
      cases hval : isVal e₁ with
      | false => rfl
      | true => exact absurd hval (fun hv => value_no_step hv hs)
    change stepDetExpr e₁ _ = some _ at ih
    simp [stepDet?, stepDetExpr, hnv, ih]

/-- Exact characterization of `stepDet? c = some c'`. -/
theorem stepDet?_eq_some_iff (c c' : Config) : stepDet? c = some c' ↔ Step c c' :=
  ⟨fun h => by cases c; cases c'; exact stepDet?_sound h, stepDet?_complete⟩

/-- Exact characterization of `stepDet? c = none`: no small step is available. -/
theorem stepDet?_eq_none_iff (c : Config) : stepDet? c = none ↔ ¬ CanStep c := by
  constructor
  · rintro hnone ⟨c', hs⟩
    rw [stepDet?_complete hs] at hnone
    cases hnone
  · intro hnc
    cases h : stepDet? c with
    | none => rfl
    | some c' => exact absurd ⟨c', (stepDet?_eq_some_iff c c').mp h⟩ hnc

/-- `evalFuel` always produces a state reachable by `StepStar`. -/
theorem evalFuel_sound (n : Nat) (c : Config) : StepStar c (evalFuel n c) := by
  induction n generalizing c with
  | zero => exact .refl c
  | succ k ih =>
    simp only [evalFuel]
    cases h : stepDet? c with
    | none => exact .refl c
    | some c' => exact .step ((stepDet?_eq_some_iff c c').mp h) (ih c')

/-- `evalSteps?` soundness: `evalSteps? n c = some c'` certifies an exact `n`-step trace. -/
theorem evalSteps?_sound {n : Nat} {c c' : Config} (h : evalSteps? n c = some c') :
    StepN n c c' := by
  induction n generalizing c with
  | zero =>
    simp only [evalSteps?, Option.some.injEq] at h
    subst h
    exact .zero c
  | succ k ih =>
    simp only [evalSteps?] at h
    cases hstep : stepDet? c with
    | none => simp [hstep] at h
    | some c₁ =>
      simp only [hstep] at h
      exact .succ ((stepDet?_eq_some_iff c c₁).mp hstep) (ih h)

end PNP.WF94RefStoreAndSyntaxCore
