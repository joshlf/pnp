/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.WF94RefStoreAndSyntaxCore

/-!
# Value-Restricted Typing, Replacement, Progress, and Subject Reduction (Wright & Felleisen 1994)

This module formalizes the Value-Restricted polymorphic type system and syntactic metatheory
of Andrew K. Wright and Matthias Felleisen, *"A Syntactic Approach to Type Soundness"*,
*Information and Computation* **115**(1):38–94 (November 1994),
`doi:10.1006/inco.1994.1093`.

## Contents

1. **Value-Restricted Typing Relation (`HasType Γ st e τ`) and Store Well-Typing
   (`StoreWellTyped st μ`):**
   - Prenex `let`-polymorphism where `let x = e₁ in e₂` may generalize `k` type variables
     (`HasType.letVal`) **only** when `e₁` is a syntactic value (`IsSyntacticVal e₁`, the
     Wright–Felleisen Value Restriction); non-value / effectful bindings (`ref e`, applications,
     dereferences, etc.) are restricted to monomorphic `HasType.letMono`.
   - Runtime heap well-typing invariant `StoreWellTyped st μ := StoreWellTypedBy (HasType []) st μ`.
2. **Structural and Polymorphic Substitution Metatheory:**
   - **Store-Typing Weakening (`hasType_store_ext`):** typing is monotone under store-typing
     extensions `StoreTyExt st st'`.
   - **Context Renaming & Weakening (`hasType_ren`, `hasType_weaken`, `hasType_seqE`).**
   - **Parallel Type Substitution & Instantiation (`hasType_tySubst`, `hasType_tyShift`,
     `hasType_inst`).**
   - **Polymorphic Value Substitution (`SubstWellTyped`, `hasType_subst`, `hasType_subst0`).**
3. **Canonical Forms & Wright–Felleisen Replacement Lemma:**
   - `closed_syntacticVal_iff_val`, `canonical_unit`, `canonical_bool`, `canonical_nat`,
     `canonical_arr`, `canonical_ref`.
   - **Evaluation-Context Typing Decomposition / Replacement (`evalCtx_typing_decomp`)**
     generalized to monotonic store-typing extensions `StoreTyExt st st'`.
   - **Head-Step Subject Reduction (`headStep_preservation`)** covering all eight call-by-value
     redexes including store allocation (`refAlloc`) and destructive update (`assignLoc`).
4. **Flagship Theorem 1 (Wright–Felleisen Progress and Subject Reduction / Preservation):**
   - **Progress (`wf94_progress`):** every closed well-typed configuration `(e, μ)` with
     `StoreWellTyped st μ` is either a runtime value or can take a small step (never stuck on a
     type error or dangling store location).
   - **Preservation (`wf94_preservation_ctx`, `wf94_preservation`):** every small step
     preserves closed typing and `StoreWellTyped` under a monotonic store-typing extension
     `StoreTyExt st st'`.

## Prior Art Credit

The syntactic Progress + Preservation proof method for polymorphic ML with mutable reference
cells, store typings, and the Value Restriction is due to Wright and Felleisen (1994,
`doi:10.1006/inco.1994.1093`), refined by Wright (1995) and building on Milner (1978) and
Tofte (1990). Textbook accounts appear in Pierce (*Types and Programming Languages*), and
mechanizations exist in Coq (*Software Foundations*), Isabelle/HOL, and Lean.
-/

namespace PNP.WF94ProgressPreservationCore

open PNP.WF94RefStoreAndSyntaxCore

/-! ## Section 1: Value-Restricted Typing Judgment and Store Well-Typing -/

/-- Value-Restricted typing judgment `HasType Γ st e τ` for call-by-value polymorphic ML with
mutable reference cells. Generalization in `letVal` requires `IsSyntacticVal e₁`; arbitrary
non-value `let`-bindings use monomorphic `letMono`. -/
inductive HasType : Ctx → StoreTy → Expr → Ty → Prop where
  -- Polymorphic variable lookup with scheme instantiation.
  | var {Γ : Ctx} {st : StoreTy} {x : Nat} {sc : TyScheme} {ts : List Ty} :
      Γ[x]? = some sc →
      ts.length = sc.quant →
      HasType Γ st (.var x) (instScheme sc ts)
  -- Unit literal `() : Unit`.
  | unitLit {Γ : Ctx} {st : StoreTy} :
      HasType Γ st .unitLit .unit
  -- Boolean literal `b : Bool`.
  | boolLit {Γ : Ctx} {st : StoreTy} (b : Bool) :
      HasType Γ st (.boolLit b) .bool
  -- Natural-number literal `n : Nat`.
  | natLit {Γ : Ctx} {st : StoreTy} (n : Nat) :
      HasType Γ st (.natLit n) .nat
  -- Successor `succ e : Nat`.
  | succ {Γ : Ctx} {st : StoreTy} {e : Expr} :
      HasType Γ st e .nat →
      HasType Γ st (.succ e) .nat
  -- Function abstraction `λ x. body : τ₁ → τ₂`.
  | lam {Γ : Ctx} {st : StoreTy} {body : Expr} {τ₁ τ₂ : Ty} :
      HasType (TyScheme.mono τ₁ :: Γ) st body τ₂ →
      HasType Γ st (.lam body) (.arr τ₁ τ₂)
  -- Function application `e₁ e₂ : τ₂`.
  | app {Γ : Ctx} {st : StoreTy} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasType Γ st e₁ (.arr τ₁ τ₂) →
      HasType Γ st e₂ τ₁ →
      HasType Γ st (.app e₁ e₂) τ₂
  -- Conditional `if c then t else f : τ`.
  | ifE {Γ : Ctx} {st : StoreTy} {c t f : Expr} {τ : Ty} :
      HasType Γ st c .bool →
      HasType Γ st t τ →
      HasType Γ st f τ →
      HasType Γ st (.ifE c t f) τ
  -- Mutable cell allocation `ref e : Ref τ`.
  | ref {Γ : Ctx} {st : StoreTy} {e : Expr} {τ : Ty} :
      HasType Γ st e τ →
      HasType Γ st (.ref e) (.ref τ)
  -- Mutable cell dereference `!e : τ`.
  | deref {Γ : Ctx} {st : StoreTy} {e : Expr} {τ : Ty} :
      HasType Γ st e (.ref τ) →
      HasType Γ st (.deref e) τ
  -- Destructive cell assignment `(e₁ := e₂) : Unit`.
  | assign {Γ : Ctx} {st : StoreTy} {e₁ e₂ : Expr} {τ : Ty} :
      HasType Γ st e₁ (.ref τ) →
      HasType Γ st e₂ τ →
      HasType Γ st (.assign e₁ e₂) .unit
  -- Runtime store location `loc ℓ : Ref τ` typed via store typing `st`.
  | loc {Γ : Ctx} {st : StoreTy} {ℓ : Nat} {τ : Ty} :
      st[ℓ]? = some τ →
      HasType Γ st (.loc ℓ) (.ref τ)
  -- Value-Restricted polymorphic `let`: generalizes `k` type variables ONLY when `IsSyntacticVal e₁`.
  | letVal {Γ : Ctx} {st : StoreTy} {e₁ e₂ : Expr} {k : Nat} {τ₁ τ₂ : Ty} :
      IsSyntacticVal e₁ →
      HasType (shiftCtx k Γ) (shiftStoreTy k st) e₁ τ₁ →
      HasType (⟨k, τ₁⟩ :: Γ) st e₂ τ₂ →
      HasType Γ st (.letE e₁ e₂) τ₂
  -- Monomorphic `let` for arbitrary (possibly effectful / non-value) `e₁`.
  | letMono {Γ : Ctx} {st : StoreTy} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasType Γ st e₁ τ₁ →
      HasType (TyScheme.mono τ₁ :: Γ) st e₂ τ₂ →
      HasType Γ st (.letE e₁ e₂) τ₂

/-- Well-typed runtime store invariant `StoreWellTyped st μ`:
`μ.length = st.length` and every cell `ℓ` holds a closed runtime value `v` with
`HasType [] st v τ` whenever `st[ℓ]? = some τ`. -/
abbrev StoreWellTyped (st : StoreTy) (μ : Store) : Prop :=
  StoreWellTypedBy (HasType []) st μ

/-- The empty store `[]` is well-typed under the empty store typing `[]`. -/
theorem storeWellTyped_nil : StoreWellTyped [] [] :=
  storeWellTypedBy_nil (HasType [])

/-! ## Section 2: Store-Typing Weakening, Context Weakening, and Type Substitution -/

/-- **Store-Typing Weakening (`hasType_store_ext`):**
Any typing derivation remains valid under any monotonic store-typing extension `StoreTyExt st st'`. -/
theorem hasType_store_ext {Γ : Ctx} {st st' : StoreTy} {e : Expr} {τ : Ty}
    (ht : HasType Γ st e τ) (hext : StoreTyExt st st') : HasType Γ st' e τ := by
  induction ht generalizing st' with
  | var hx hlen => exact .var hx hlen
  | unitLit => exact .unitLit
  | boolLit b => exact .boolLit b
  | natLit n => exact .natLit n
  | succ _ ih => exact .succ (ih hext)
  | lam _ ih => exact .lam (ih hext)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hext) (ih₂ hext)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hext) (iht hext) (ihf hext)
  | ref _ ih => exact .ref (ih hext)
  | deref _ ih => exact .deref (ih hext)
  | assign _ _ ih₁ ih₂ => exact .assign (ih₁ hext) (ih₂ hext)
  | loc hℓ => exact .loc (hext.2 _ _ hℓ)
  | @letVal _ _ _ _ k _ _ hv _ _ ih₁ ih₂ =>
    exact .letVal hv (ih₁ (storeTyExt_shiftStoreTy k hext)) (ih₂ hext)
  | letMono _ _ ih₁ ih₂ => exact .letMono (ih₁ hext) (ih₂ hext)

/-- A term-variable renaming `ξ : Nat → Nat` is well-typed from `Γ` to `Γ'` when every scheme
at index `x` in `Γ` appears at index `ξ x` in `Γ'`. -/
def RenWellTyped (ξ : Nat → Nat) (Γ Γ' : Ctx) : Prop :=
  ∀ (x : Nat) (sc : TyScheme), Γ[x]? = some sc → Γ'[ξ x]? = some sc

/-- Lifting a well-typed renaming under one binder preserves `RenWellTyped`. -/
theorem renWellTyped_up {ξ : Nat → Nat} {Γ Γ' : Ctx} {sc : TyScheme}
    (hξ : RenWellTyped ξ Γ Γ') : RenWellTyped (upRen ξ) (sc :: Γ) (sc :: Γ') := by
  intro x sc' hx
  cases x with
  | zero => exact hx
  | succ n => exact hξ n sc' hx

/-- Shifting both contexts by `k` preserves `RenWellTyped`. -/
theorem renWellTyped_shiftCtx (k : Nat) {ξ : Nat → Nat} {Γ Γ' : Ctx}
    (hξ : RenWellTyped ξ Γ Γ') : RenWellTyped ξ (shiftCtx k Γ) (shiftCtx k Γ') := by
  intro x sc' hx
  simp only [shiftCtx, List.getElem?_map] at hx ⊢
  cases hΓ : Γ[x]? with
  | none => simp [hΓ] at hx
  | some sc =>
    simp only [hΓ, Option.map_some, Option.some.injEq] at hx
    rw [hξ x sc hΓ]
    simp [hx]

/-- **Context Renaming (`hasType_ren`):**
Typing is preserved under any well-typed term-variable renaming `ξ`. -/
theorem hasType_ren {Γ Γ' : Ctx} {st : StoreTy} {ξ : Nat → Nat} {e : Expr} {τ : Ty}
    (ht : HasType Γ st e τ) (hξ : RenWellTyped ξ Γ Γ') : HasType Γ' st (renExpr ξ e) τ := by
  induction ht generalizing Γ' ξ with
  | var hx hlen => exact .var (hξ _ _ hx) hlen
  | unitLit => exact .unitLit
  | boolLit b => exact .boolLit b
  | natLit n => exact .natLit n
  | succ _ ih => exact .succ (ih hξ)
  | lam _ ih => exact .lam (ih (renWellTyped_up hξ))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hξ) (ih₂ hξ)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hξ) (iht hξ) (ihf hξ)
  | ref _ ih => exact .ref (ih hξ)
  | deref _ ih => exact .deref (ih hξ)
  | assign _ _ ih₁ ih₂ => exact .assign (ih₁ hξ) (ih₂ hξ)
  | loc hℓ => exact .loc hℓ
  | @letVal _ _ _ _ k _ _ hv _ _ ih₁ ih₂ =>
    exact .letVal (isSyntacticVal_renExpr ξ hv)
      (ih₁ (renWellTyped_shiftCtx k hξ)) (ih₂ (renWellTyped_up hξ))
  | letMono _ _ ih₁ ih₂ => exact .letMono (ih₁ hξ) (ih₂ (renWellTyped_up hξ))

/-- **Single-Variable Context Weakening (`hasType_weaken`):**
Prepending any type scheme `sc` to `Γ` preserves typing under `renExpr Nat.succ`. -/
theorem hasType_weaken {Γ : Ctx} {st : StoreTy} {sc : TyScheme} {e : Expr} {τ : Ty}
    (ht : HasType Γ st e τ) : HasType (sc :: Γ) st (renExpr Nat.succ e) τ :=
  hasType_ren ht (fun _ _ hx => hx)

/-- Derived typing rule for sequencing `seqE e₁ e₂`. -/
theorem hasType_seqE {Γ : Ctx} {st : StoreTy} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty}
    (h₁ : HasType Γ st e₁ τ₁) (h₂ : HasType Γ st e₂ τ₂) :
    HasType Γ st (seqE e₁ e₂) τ₂ :=
  .letMono h₁ (hasType_weaken h₂)

/-- Parallel type substitution on a monomorphic scheme reduces to `substTy σ`. -/
@[simp] theorem substScheme_mono (σ : Nat → Ty) (τ : Ty) :
    substScheme σ (TyScheme.mono τ) = TyScheme.mono (substTy σ τ) := by
  simp only [substScheme, TyScheme.mono, TyScheme.mk.injEq, true_and]
  apply substTy_ext
  intro n
  simp [liftTySubst]

/-- **Parallel Type-Variable Substitution (`hasType_tySubst`):**
Applying any type substitution `σ : Nat → Ty` simultaneously to `Γ`, `st`, and `τ` preserves
typing of the unannotated expression `e`. -/
theorem hasType_tySubst {Γ : Ctx} {st : StoreTy} {e : Expr} {τ : Ty}
    (σ : Nat → Ty) (ht : HasType Γ st e τ) :
    HasType (substCtx σ Γ) (substStoreTy σ st) e (substTy σ τ) := by
  induction ht generalizing σ with
  | @var Γ st x sc ts hx hlen =>
    rw [substTy_instScheme σ sc ts hlen]
    have hx' : (substCtx σ Γ)[x]? = some (substScheme σ sc) := by
      simp [substCtx, hx]
    have hlen' : (ts.map (substTy σ)).length = (substScheme σ sc).quant := by
      simp [substScheme, hlen]
    exact .var hx' hlen'
  | unitLit => exact .unitLit
  | boolLit b => exact .boolLit b
  | natLit n => exact .natLit n
  | succ _ ih => exact .succ (ih σ)
  | lam _ ih =>
    have h := ih σ
    simp only [substCtx, List.map_cons, substScheme_mono] at h
    exact .lam h
  | app _ _ ih₁ ih₂ => exact .app (ih₁ σ) (ih₂ σ)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc σ) (iht σ) (ihf σ)
  | ref _ ih => exact .ref (ih σ)
  | deref _ ih => exact .deref (ih σ)
  | assign _ _ ih₁ ih₂ => exact .assign (ih₁ σ) (ih₂ σ)
  | @loc _ st' ℓ τ₀ hℓ =>
    have hℓ' : (substStoreTy σ st')[ℓ]? = some (substTy σ τ₀) := by
      simp [substStoreTy, hℓ]
    exact .loc hℓ'
  | @letVal Γ st e₁ e₂ k τ₁ τ₂ hv _ _ ih₁ ih₂ =>
    have h₁' := ih₁ (liftTySubst k σ)
    rw [substCtx_lift_shiftCtx, substStoreTy_lift_shiftStoreTy] at h₁'
    have h₂' := ih₂ σ
    simp only [substCtx, List.map_cons, substScheme] at h₂'
    exact .letVal hv h₁' h₂'
  | letMono _ _ ih₁ ih₂ =>
    have h₂' := ih₂ σ
    simp only [substCtx, List.map_cons, substScheme_mono] at h₂'
    exact .letMono (ih₁ σ) h₂'

/-- Shifting free type variables at depth `m` upward by `k` preserves typing across
`shiftCtx m` and `shiftStoreTy m`. -/
theorem hasType_tyShift (k m : Nat) {Γ : Ctx} {st : StoreTy} {e : Expr} {τ : Ty}
    (ht : HasType (shiftCtx m Γ) (shiftStoreTy m st) e τ) :
    HasType (shiftCtx m (shiftCtx k Γ)) (shiftStoreTy m (shiftStoreTy k st)) e (shiftTy k m τ) := by
  have h := hasType_tySubst (shiftTySubst k m) ht
  rw [substCtx_shiftTySubst_shiftCtx, substStoreTy_shiftTySubst_shiftStoreTy,
    ← shiftTy_eq_substTy] at h
  exact h

/-- **Polymorphic Scheme Instantiation (`hasType_inst`):**
A generalized derivation under `(shiftCtx ts.length Γ, shiftStoreTy ts.length st)` instantiates
to `(Γ, st)` at type `substTy (instSubst ts) τ`. -/
theorem hasType_inst (ts : List Ty) {Γ : Ctx} {st : StoreTy} {e : Expr} {τ : Ty}
    (ht : HasType (shiftCtx ts.length Γ) (shiftStoreTy ts.length st) e τ) :
    HasType Γ st e (substTy (instSubst ts) τ) := by
  have h := hasType_tySubst (instSubst ts) ht
  rw [substCtx_instSubst_shiftCtx, substStoreTy_instSubst_shiftStoreTy] at h
  exact h

/-! ## Section 3: Polymorphic Value Substitution (`hasType_subst` & `hasType_subst0`) -/

/-- A parallel term substitution `ρ : Nat → Expr` is well-typed from `Γ` to `Γ'` under store
typing `st` when every `ρ x` is a syntactic value satisfying the generalized typing of `Γ[x]?`. -/
def SubstWellTyped (Γ Γ' : Ctx) (st : StoreTy) (ρ : Nat → Expr) : Prop :=
  (∀ x, IsSyntacticVal (ρ x)) ∧
  ∀ (x : Nat) (sc : TyScheme),
    Γ[x]? = some sc →
    HasType (shiftCtx sc.quant Γ') (shiftStoreTy sc.quant st) (ρ x) sc.body

/-- Lifting a well-typed value substitution under one binder (`lam` or `letE`) preserves
`SubstWellTyped`. -/
theorem substWellTyped_up {Γ Γ' : Ctx} {st : StoreTy} {ρ : Nat → Expr} {sc : TyScheme}
    (hρ : SubstWellTyped Γ Γ' st ρ) :
    SubstWellTyped (sc :: Γ) (sc :: Γ') st (upSubst ρ) := by
  refine ⟨fun x => ?_, fun x sc' hx => ?_⟩
  · cases x with
    | zero => rfl
    | succ n => exact isSyntacticVal_renExpr Nat.succ (hρ.1 n)
  · cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      have hget : (shiftCtx sc.quant (sc :: Γ'))[0]? =
          some ⟨sc.quant, shiftTy sc.quant sc.quant sc.body⟩ := by
        cases sc
        simp [shiftCtx, shiftScheme]
      have hvar := HasType.var (st := shiftStoreTy sc.quant st) hget (idTyArgs_length sc.quant)
      rw [instScheme_shiftScheme_idTyArgs] at hvar
      exact hvar
    | succ n =>
      simp only [List.getElem?_cons_succ] at hx
      have hty := hρ.2 n sc' hx
      have hwk := hasType_weaken (sc := shiftScheme sc'.quant sc) hty
      simpa [upSubst, shiftCtx] using hwk

/-- Shifting both contexts and the store typing by `k` preserves `SubstWellTyped`. -/
theorem substWellTyped_shiftCtx (k : Nat) {Γ Γ' : Ctx} {st : StoreTy} {ρ : Nat → Expr}
    (hρ : SubstWellTyped Γ Γ' st ρ) :
    SubstWellTyped (shiftCtx k Γ) (shiftCtx k Γ') (shiftStoreTy k st) ρ := by
  refine ⟨hρ.1, fun x sc' hx => ?_⟩
  simp only [shiftCtx, List.getElem?_map] at hx
  cases hΓ : Γ[x]? with
  | none => simp [hΓ] at hx
  | some sc =>
    simp only [hΓ, Option.map_some, Option.some.injEq] at hx
    subst hx
    exact hasType_tyShift k sc.quant (hρ.2 x sc hΓ)

/-- **Polymorphic Term Substitution (`hasType_subst`):**
Substituting syntactic values matching every polymorphic scheme in `Γ` preserves typing. -/
theorem hasType_subst {Γ Γ' : Ctx} {st : StoreTy} {ρ : Nat → Expr} {e : Expr} {τ : Ty}
    (ht : HasType Γ st e τ) (hρ : SubstWellTyped Γ Γ' st ρ) :
    HasType Γ' st (substExpr ρ e) τ := by
  induction ht generalizing Γ' ρ with
  | @var Γ st x sc ts hx hlen =>
    have hty := hρ.2 x sc hx
    rw [← hlen] at hty
    exact hasType_inst ts hty
  | unitLit => exact .unitLit
  | boolLit b => exact .boolLit b
  | natLit n => exact .natLit n
  | succ _ ih => exact .succ (ih hρ)
  | lam _ ih => exact .lam (ih (substWellTyped_up hρ))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hρ) (ih₂ hρ)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hρ) (iht hρ) (ihf hρ)
  | ref _ ih => exact .ref (ih hρ)
  | deref _ ih => exact .deref (ih hρ)
  | assign _ _ ih₁ ih₂ => exact .assign (ih₁ hρ) (ih₂ hρ)
  | loc hℓ => exact .loc hℓ
  | @letVal Γ st e₁ e₂ k τ₁ τ₂ hv _ _ ih₁ ih₂ =>
    exact .letVal (isSyntacticVal_substExpr hρ.1 hv)
      (ih₁ (substWellTyped_shiftCtx k hρ)) (ih₂ (substWellTyped_up hρ))
  | letMono _ _ ih₁ ih₂ => exact .letMono (ih₁ hρ) (ih₂ (substWellTyped_up hρ))

/-- **Single-Variable Polymorphic Value Substitution (`hasType_subst0`):**
Substituting a generalized syntactic value `v` for variable `0` in `e₂` preserves typing. -/
theorem hasType_subst0 {Γ : Ctx} {st : StoreTy} {v e₂ : Expr} {k : Nat} {τ₁ τ₂ : Ty}
    (hv : IsSyntacticVal v)
    (h₁ : HasType (shiftCtx k Γ) (shiftStoreTy k st) v τ₁)
    (h₂ : HasType (⟨k, τ₁⟩ :: Γ) st e₂ τ₂) :
    HasType Γ st (subst0 v e₂) τ₂ := by
  apply hasType_subst h₂
  refine ⟨fun x => ?_, fun x sc hx => ?_⟩
  · cases x with
    | zero => exact hv
    | succ _ => rfl
  · cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact h₁
    | succ n =>
      simp only [List.getElem?_cons_succ] at hx
      have hget : (shiftCtx sc.quant Γ)[n]? =
          some ⟨sc.quant, shiftTy sc.quant sc.quant sc.body⟩ := by
        cases sc
        simp [shiftCtx, shiftScheme, hx]
      have hvar := HasType.var (st := shiftStoreTy sc.quant st) hget (idTyArgs_length sc.quant)
      rw [instScheme_shiftScheme_idTyArgs] at hvar
      exact hvar

/-! ## Section 4: Canonical Forms and Evaluation-Context Typing Decomposition -/

/-- For any closed well-typed expression (`Γ = []`), syntactic values and runtime values
coincide because free term variables are untypable in the empty context. -/
theorem closed_syntacticVal_iff_val {st : StoreTy} {e : Expr} {τ : Ty}
    (ht : HasType [] st e τ) : IsSyntacticVal e ↔ IsVal e := by
  constructor
  · intro hsv
    cases e with
    | var x =>
      cases ht with
      | var hx _ => simp at hx
    | unitLit | boolLit _ | natLit _ | lam _ | loc _ => rfl
    | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ =>
      cases hsv
  · exact isVal_implies_isSyntacticVal

/-- Canonical form for closed values of type `Unit`. -/
theorem canonical_unit {st : StoreTy} {v : Expr}
    (hv : IsVal v) (ht : HasType [] st v .unit) : v = .unitLit := by
  cases v with
  | unitLit => rfl
  | boolLit _ | natLit _ | lam _ | loc _ => cases ht
  | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ => cases hv

/-- Canonical form for closed values of type `Bool`. -/
theorem canonical_bool {st : StoreTy} {v : Expr}
    (hv : IsVal v) (ht : HasType [] st v .bool) : ∃ b : Bool, v = .boolLit b := by
  cases v with
  | boolLit b => exact ⟨b, rfl⟩
  | unitLit | natLit _ | lam _ | loc _ => cases ht
  | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ => cases hv

/-- Canonical form for closed values of type `Nat`. -/
theorem canonical_nat {st : StoreTy} {v : Expr}
    (hv : IsVal v) (ht : HasType [] st v .nat) : ∃ n : Nat, v = .natLit n := by
  cases v with
  | natLit n => exact ⟨n, rfl⟩
  | unitLit | boolLit _ | lam _ | loc _ => cases ht
  | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ => cases hv

/-- Canonical form for closed values of function type `τ₁ → τ₂`. -/
theorem canonical_arr {st : StoreTy} {v : Expr} {τ₁ τ₂ : Ty}
    (hv : IsVal v) (ht : HasType [] st v (.arr τ₁ τ₂)) : ∃ body : Expr, v = .lam body := by
  cases v with
  | lam body => exact ⟨body, rfl⟩
  | unitLit | boolLit _ | natLit _ | loc _ => cases ht
  | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ => cases hv

/-- Canonical form for closed values of reference type `Ref τ`:
the value must be a runtime location `loc ℓ` bound to `τ` in `st`. -/
theorem canonical_ref {st : StoreTy} {v : Expr} {τ : Ty}
    (hv : IsVal v) (ht : HasType [] st v (.ref τ)) :
    ∃ ℓ : Nat, v = .loc ℓ ∧ st[ℓ]? = some τ := by
  cases v with
  | loc ℓ =>
    cases ht with
    | loc hℓ => exact ⟨ℓ, rfl, hℓ⟩
  | unitLit | boolLit _ | natLit _ | lam _ => cases ht
  | var _ | succ _ | app _ _ | ifE _ _ _ | ref _ | deref _ | assign _ _ | letE _ _ => cases hv

/-- **Wright–Felleisen Evaluation-Context Typing Decomposition / Replacement Lemma
(`evalCtx_typing_decomp`):**
If `E[e]` is well-typed at `τ` and `e` is not a syntactic value (e.g., any head redex), then
`e` has some hole type `τ_h`, and replacing `e` with any expression `e'` of type `τ_h` under
any store-typing extension `st' ⊇ st` preserves typing `HasType Γ st' (E[e']) τ`. -/
theorem evalCtx_typing_decomp {Γ : Ctx} {st : StoreTy} {E : EvalCtx} {e : Expr} {τ : Ty}
    (hnv : ¬ IsSyntacticVal e) (ht : HasType Γ st (E.plug e) τ) :
    ∃ τ_h : Ty,
      HasType Γ st e τ_h ∧
      ∀ (st' : StoreTy) (e' : Expr),
        StoreTyExt st st' →
        HasType Γ st' e' τ_h →
        HasType Γ st' (E.plug e') τ := by
  induction E generalizing τ with
  | hole =>
    exact ⟨τ, ht, fun _ _ _ he' => he'⟩
  | succCtx E ih =>
    cases ht with
    | succ h =>
      obtain ⟨τ_h, he, hrepl⟩ := ih h
      exact ⟨τ_h, he, fun st' e' hext he' => .succ (hrepl st' e' hext he')⟩
  | appL E e₂ ih =>
    cases ht with
    | app h₁ h₂ =>
      obtain ⟨τ_h, he, hrepl⟩ := ih h₁
      exact ⟨τ_h, he, fun st' e' hext he' =>
        .app (hrepl st' e' hext he') (hasType_store_ext h₂ hext)⟩
  | appR v E ih =>
    cases ht with
    | app h₁ h₂ =>
      obtain ⟨τ_h, he, hrepl⟩ := ih h₂
      exact ⟨τ_h, he, fun st' e' hext he' =>
        .app (hasType_store_ext h₁ hext) (hrepl st' e' hext he')⟩
  | ifCtx E t f ih =>
    cases ht with
    | ifE hc ht' hf =>
      obtain ⟨τ_h, he, hrepl⟩ := ih hc
      exact ⟨τ_h, he, fun st' e' hext he' =>
        .ifE (hrepl st' e' hext he') (hasType_store_ext ht' hext) (hasType_store_ext hf hext)⟩
  | refCtx E ih =>
    cases ht with
    | ref h =>
      obtain ⟨τ_h, he, hrepl⟩ := ih h
      exact ⟨τ_h, he, fun st' e' hext he' => .ref (hrepl st' e' hext he')⟩
  | derefCtx E ih =>
    cases ht with
    | deref h =>
      obtain ⟨τ_h, he, hrepl⟩ := ih h
      exact ⟨τ_h, he, fun st' e' hext he' => .deref (hrepl st' e' hext he')⟩
  | assignL E e₂ ih =>
    cases ht with
    | assign h₁ h₂ =>
      obtain ⟨τ_h, he, hrepl⟩ := ih h₁
      exact ⟨τ_h, he, fun st' e' hext he' =>
        .assign (hrepl st' e' hext he') (hasType_store_ext h₂ hext)⟩
  | assignR v E ih =>
    cases ht with
    | assign h₁ h₂ =>
      obtain ⟨τ_h, he, hrepl⟩ := ih h₂
      exact ⟨τ_h, he, fun st' e' hext he' =>
        .assign (hasType_store_ext h₁ hext) (hrepl st' e' hext he')⟩
  | letCtx E e₂ ih =>
    cases ht with
    | letVal hv _ _ =>
      exact absurd hv (EvalCtx.plug_not_syntacticVal E hnv)
    | letMono h₁ h₂ =>
      obtain ⟨τ_h, he, hrepl⟩ := ih h₁
      exact ⟨τ_h, he, fun st' e' hext he' =>
        .letMono (hrepl st' e' hext he') (hasType_store_ext h₂ hext)⟩

/-! ## Section 5: Flagship Theorem 1 — Progress and Subject Reduction (Preservation) -/

/-- **Head-Step Subject Reduction (`headStep_preservation`):**
Every call-by-value head redex contraction `(r, μ) ↦_h (e', μ')` preserves closed typing and
`StoreWellTyped` under a monotonic store-typing extension `st' ⊇ st`. -/
theorem headStep_preservation {st : StoreTy} {r e' : Expr} {μ μ' : Store} {τ : Ty}
    (ht : HasType [] st r τ) (hwt : StoreWellTyped st μ)
    (hh : HeadStep (r, μ) (e', μ')) :
    ∃ st' : StoreTy, StoreTyExt st st' ∧ HasType [] st' e' τ ∧ StoreWellTyped st' μ' := by
  cases hh with
  | succNat =>
    cases ht
    exact ⟨st, storeTyExt_refl st, .natLit _, hwt⟩
  | @beta body v _ hv =>
    cases ht with
    | @app _ _ _ _ τ₁ _ hlam harg =>
      cases hlam with
      | lam hbody =>
        have harg' : HasType (shiftCtx 0 []) (shiftStoreTy 0 st) v τ₁ := by
          simpa using harg
        exact ⟨st, storeTyExt_refl st,
          hasType_subst0 (isVal_implies_isSyntacticVal hv) harg' hbody, hwt⟩
  | ifTrue =>
    cases ht with
    | ifE _ ht' _ => exact ⟨st, storeTyExt_refl st, ht', hwt⟩
  | ifFalse =>
    cases ht with
    | ifE _ _ hf => exact ⟨st, storeTyExt_refl st, hf, hwt⟩
  | @refAlloc v _ hv =>
    cases ht with
    | @ref _ _ _ τ₀ htv =>
      refine ⟨st ++ [τ₀], storeTyExt_snoc st τ₀, ?_, ?_⟩
      · have hlen : μ.length = st.length := hwt.1
        have hget : (st ++ [τ₀])[μ.length]? = some τ₀ := by
          rw [hlen]
          simp
        exact .loc hget
      · exact storeWellTypedBy_alloc (T := HasType [])
          (fun hext h => hasType_store_ext h hext) hwt hv htv
  | @derefLoc ℓ _ _ hget =>
    cases ht with
    | deref hloc =>
      cases hloc with
      | loc hℓ =>
        have ⟨_, htv⟩ := hwt.2 ℓ e' τ hget hℓ
        exact ⟨st, storeTyExt_refl st, htv, hwt⟩
  | @assignLoc ℓ v _ hv _ =>
    cases ht with
    | assign hloc htv =>
      cases hloc with
      | loc hℓ =>
        exact ⟨st, storeTyExt_refl st, .unitLit,
          storeWellTypedBy_update (T := HasType []) hwt hℓ hv htv⟩
  | @letBeta v e₂ _ hv =>
    cases ht with
    | letVal _ h₁ h₂ =>
      exact ⟨st, storeTyExt_refl st,
        hasType_subst0 (isVal_implies_isSyntacticVal hv) h₁ h₂, hwt⟩
    | @letMono _ _ _ _ τ₁ _ h₁ h₂ =>
      have h₁' : HasType (shiftCtx 0 []) (shiftStoreTy 0 st) v τ₁ := by
        simpa using h₁
      exact ⟨st, storeTyExt_refl st,
        hasType_subst0 (isVal_implies_isSyntacticVal hv) h₁' h₂, hwt⟩

/-- **Wright–Felleisen Subject Reduction via Evaluation Contexts (`wf94_preservation_ctx`):**
Direct 5-line synthesis of `evalCtx_typing_decomp` and `headStep_preservation`. -/
theorem wf94_preservation_ctx {st : StoreTy} {e e' : Expr} {μ μ' : Store} {τ : Ty}
    (ht : HasType [] st e τ) (hwt : StoreWellTyped st μ)
    (hstep : StepCtx (e, μ) (e', μ')) :
    ∃ st' : StoreTy, StoreTyExt st st' ∧ HasType [] st' e' τ ∧ StoreWellTyped st' μ' := by
  cases hstep with
  | @mk E r r' _ _ _ hh =>
    obtain ⟨τ_h, hr, hrepl⟩ := evalCtx_typing_decomp (headStep_not_syntacticVal hh) ht
    obtain ⟨st', hext, hr', hwt'⟩ := headStep_preservation hr hwt hh
    exact ⟨st', hext, hrepl st' r' hext hr', hwt'⟩

/-- **Flagship Theorem 1a — Subject Reduction / Preservation (`wf94_preservation`):**
If `HasType [] st e τ`, `StoreWellTyped st μ`, and `Step (e, μ) (e', μ')`, then there exists
a monotonic store-typing extension `st'` (`StoreTyExt st st'`) such that `HasType [] st' e' τ`
and `StoreWellTyped st' μ'`. -/
theorem wf94_preservation {st : StoreTy} {e e' : Expr} {μ μ' : Store} {τ : Ty}
    (ht : HasType [] st e τ) (hwt : StoreWellTyped st μ)
    (hstep : Step (e, μ) (e', μ')) :
    ∃ st' : StoreTy, StoreTyExt st st' ∧ HasType [] st' e' τ ∧ StoreWellTyped st' μ' :=
  wf94_preservation_ctx ht hwt ((step_iff_stepCtx _ _).mp hstep)

/-- **Flagship Theorem 1b — Progress (`wf94_progress`):**
If `HasType [] st e τ` and `StoreWellTyped st μ`, then either `IsVal e` or there exist
`e', μ'` with `Step (e, μ) (e', μ')`. Closed well-typed ML+References programs never get stuck
on runtime type errors or dangling store locations. -/
theorem wf94_progress {st : StoreTy} {e : Expr} {μ : Store} {τ : Ty}
    (ht : HasType [] st e τ) (hwt : StoreWellTyped st μ) :
    IsVal e ∨ ∃ (e' : Expr) (μ' : Store), Step (e, μ) (e', μ') := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | var hx _ =>
    subst hΓ
    simp at hx
  | unitLit | boolLit _ | natLit _ | lam _ | loc _ =>
    exact Or.inl rfl
  | succ h ih =>
    subst hΓ
    rcases ih hwt rfl with hv | ⟨e', μ', hs⟩
    · obtain ⟨n, rfl⟩ := canonical_nat hv h
      exact Or.inr ⟨.natLit (n + 1), μ, .head .succNat⟩
    · exact Or.inr ⟨.succ e', μ', .succCong hs⟩
  | app h₁ h₂ ih₁ ih₂ =>
    subst hΓ
    rcases ih₁ hwt rfl with hv₁ | ⟨e₁', μ', hs₁⟩
    · rcases ih₂ hwt rfl with hv₂ | ⟨e₂', μ', hs₂⟩
      · obtain ⟨body, rfl⟩ := canonical_arr hv₁ h₁
        exact Or.inr ⟨subst0 _ body, μ, .head (.beta hv₂)⟩
      · exact Or.inr ⟨.app _ e₂', μ', .appRCong hv₁ hs₂⟩
    · exact Or.inr ⟨.app e₁' _, μ', .appLCong hs₁⟩
  | ifE hc _ _ ihc _ _ =>
    subst hΓ
    rcases ihc hwt rfl with hv | ⟨c', μ', hs⟩
    · obtain ⟨b, rfl⟩ := canonical_bool hv hc
      cases b with
      | true => exact Or.inr ⟨_, μ, .head .ifTrue⟩
      | false => exact Or.inr ⟨_, μ, .head .ifFalse⟩
    · exact Or.inr ⟨.ifE c' _ _, μ', .ifCong hs⟩
  | ref h ih =>
    subst hΓ
    rcases ih hwt rfl with hv | ⟨e', μ', hs⟩
    · exact Or.inr ⟨.loc μ.length, μ ++ [_], .head (.refAlloc hv)⟩
    · exact Or.inr ⟨.ref e', μ', .refCong hs⟩
  | @deref _ st' _ _ h ih =>
    subst hΓ
    rcases ih hwt rfl with hv | ⟨e', μ', hs⟩
    · obtain ⟨ℓ, rfl, hℓ⟩ := canonical_ref hv h
      have hltst : ℓ < st'.length := by
        cases Nat.lt_or_ge ℓ st'.length with
        | inl hlt => exact hlt
        | inr hge =>
          rw [List.getElem?_eq_none hge] at hℓ
          cases hℓ
      have hltμ : ℓ < μ.length := by
        have hlen := hwt.1
        omega
      exact Or.inr ⟨μ[ℓ], μ, .head (.derefLoc (List.getElem?_eq_getElem hltμ))⟩
    · exact Or.inr ⟨.deref e', μ', .derefCong hs⟩
  | @assign _ st' _ _ _ h₁ h₂ ih₁ ih₂ =>
    subst hΓ
    rcases ih₁ hwt rfl with hv₁ | ⟨e₁', μ', hs₁⟩
    · rcases ih₂ hwt rfl with hv₂ | ⟨e₂', μ', hs₂⟩
      · obtain ⟨ℓ, rfl, hℓ⟩ := canonical_ref hv₁ h₁
        have hltst : ℓ < st'.length := by
          cases Nat.lt_or_ge ℓ st'.length with
          | inl hlt => exact hlt
          | inr hge =>
            rw [List.getElem?_eq_none hge] at hℓ
            cases hℓ
        have hltμ : ℓ < μ.length := by
          have hlen := hwt.1
          omega
        exact Or.inr ⟨.unitLit, μ.set ℓ _, .head (.assignLoc hv₂ hltμ)⟩
      · exact Or.inr ⟨.assign _ e₂', μ', .assignRCong hv₁ hs₂⟩
    · exact Or.inr ⟨.assign e₁' _, μ', .assignLCong hs₁⟩
  | @letVal _ st' e₁ e₂ k τ₁ _ hv h₁ _ _ _ =>
    subst hΓ
    have h₁' : HasType [] (shiftStoreTy k st') e₁ τ₁ := by
      simpa [shiftCtx] using h₁
    have hv' : IsVal e₁ := (closed_syntacticVal_iff_val h₁').mp hv
    exact Or.inr ⟨subst0 e₁ e₂, μ, .head (.letBeta hv')⟩
  | letMono _ _ ih₁ _ =>
    subst hΓ
    rcases ih₁ hwt rfl with hv₁ | ⟨e₁', μ', hs₁⟩
    · exact Or.inr ⟨subst0 _ _, μ, .head (.letBeta hv₁)⟩
    · exact Or.inr ⟨.letE e₁' _, μ', .letCong hs₁⟩

/-- Closed well-typed states under a well-typed store are never stuck. -/
theorem wf94_not_stuck {st : StoreTy} {e : Expr} {μ : Store} {τ : Ty}
    (ht : HasType [] st e τ) (hwt : StoreWellTyped st μ) : ¬ IsStuck e μ := by
  rintro ⟨hnv, hns⟩
  rcases wf94_progress ht hwt with hv | ⟨e', μ', hs⟩
  · exact hnv hv
  · exact hns ⟨(e', μ'), hs⟩

end PNP.WF94ProgressPreservationCore
