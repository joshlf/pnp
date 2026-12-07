/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet75SimplyTypedRigidFlexCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Huet's Pre-Unification Search Rules: `SIMPL`, `MATCH`, Soundness, and Lifting (Huet 1975)

This module formalizes the pre-unification search calculus of Gérard P. Huet, *"A unification
algorithm for typed λ-calculus"*, *Theoretical Computer Science* **1**(1):27–57 (June 1975),
`doi:10.1016/0304-3975(75)90011-0`, built directly over the intrinsically typed `η`-long
`β`-normal calculus of `PNP.Huet75SimplyTypedRigidFlexCore`.

## Mathematical Architecture

1. **Substitution Algebra & Rigid-Head Inversion:** Proves `applySubst_etaHead_mvar`,
   `Subst.comp_id_left`, `Subst.comp_id_right`, `Subst.comp_assoc`, and rigid-head
   decomposition/clash inversion (`rigidClash_unsolvable`, `decompSpine`).
2. **Huet's General Bindings (`generalBinding`, `imitationBinding`, `projectionBinding`):**
   - For a flexible meta-variable `F : α₁ → … → α_p → b` and a rigid head `h` (either a constant
     `c` with `retBase (constTy c) = b` for **Imitation**, or a parameter `y_i` of `F` with
     `retBase τ_i = b` for **Projection**), constructs the exact `η`-long `β`-normal binding
     `λy₁…y_p. r (H₁ ȳ) … (H_q ȳ)` using fresh meta-variable IDs `[nextId, nextId + arity γ)`.
   - Exposes the finite executable generator `generalBindings` enumerating all Imitation and
     Projection bindings for a flexible–rigid pair.
3. **Huet's Pre-Unification Transition System (`HuetStep`, `HuetReach`):**
   - `HuetStep.simpl`: Rigid–Rigid decomposition `λx̄. h(s₁…s_m) =?= λx̄. h(t₁…t_m)` into
     `{(λx̄. s_i, λx̄. t_i)}` with strictly decreasing equation size `eqsSize`.
   - `HuetStep.matchImitLeft` / `matchProjLeft` / `matchImitRight` / `matchProjRight`:
     Flexible–Rigid Imitation and Projection branching steps applying `Subst.single F bTerm`.
4. **Soundness & Huet's Lifting / Residual-Size Decrease Lemma:**
   - `huetStep_sound` and `huetReach_sound`: every child unifier composes with the accumulated
     binding substitution to unify the parent disagreement set.
   - `huet_flexRigid_lifting`: for ANY unifier `θ` of a flexible–rigid pair `F(ū) =?= h(v̄)`,
     `θ` factors through EITHER the Imitation binding OR one of the Projection bindings via an
     explicit residual unifier `θ' := assignFreshSpine nextId θ argSp` whose total application
     measure `substMeasure V' θ'` satisfies the exact drop `substMeasure V' θ' + 1 = substMeasure V θ`!

## Prior Art and Scope

* **Prior art:** Huet (1975, TCS, `doi:10.1016/0304-3975(75)90011-0`), Snyder & Gallier (1989),
  Miller (1991), Dowek (2001), and prior mechanizations in Isabelle/HOL (Vukmirović–Blanchette–
  Heule) and Coq (Spies–Forster).
* **Scope:** This module develops `SIMPL`, `MATCH`, single/multi-step soundness, rigid-clash
  unsatisfiability, finite binding enumeration, and Huet's lifting/measure-decrease lemma. Global
  pre-unification completeness, MGU failure, infinite minimal-unifier witnesses, and executable
  traces are proved in `PNP.Huet75SoundnessCompletenessUndecTheorem`.
-/

namespace PNP.Huet75PreUnificationSearchCore

open PNP.Huet75SimplyTypedRigidFlexCore

section SubstAlgebraAndInversion

variable {B C : Type} {constTy : C → STy B}

/-- Applying `θ` to the `η`-expansion of a meta-variable `m` yields `weakenEmpty (θ m)`. -/
theorem applySubst_etaHead_mvar (θ : Subst constTy) {Γ : List (STy B)} (m : MVar B) :
    applySubst θ (etaHead (constTy := constTy) (Γ := Γ) (.mvar m)) = weakenEmpty (θ m) := by
  unfold etaHead
  rw [applySubst_etaBuild θ _ (fun ρ sp => appTerm (rename ρ (weakenEmpty (θ m))) sp)
    (fun ρ sp => by
      simp only [Head.rename, applySubst, rename_weakenEmpty])]
  exact etaBuild_appTerm_rename (weakenEmpty (θ m))

/-- At the empty context, `applySubst θ (etaHead (.mvar m)) = θ m`. -/
theorem applySubst_etaHead_mvar_nil (θ : Subst constTy) (m : MVar B) :
    applySubst θ (etaHead (constTy := constTy) (Γ := []) (.mvar m)) = θ m := by
  rw [applySubst_etaHead_mvar, weakenEmpty_nil]

/-- Left identity law for substitution composition. -/
theorem Subst.comp_id_left (σ : Subst constTy) : Subst.comp (Subst.id constTy) σ = σ := by
  funext m
  exact applySubst_id (σ m)

/-- Right identity law for substitution composition. -/
theorem Subst.comp_id_right (σ : Subst constTy) : Subst.comp σ (Subst.id constTy) = σ := by
  funext m
  exact applySubst_etaHead_mvar_nil σ m

/-- Associativity of higher-order substitution composition. -/
theorem Subst.comp_assoc (θ σ τ : Subst constTy) :
    Subst.comp θ (Subst.comp σ τ) = Subst.comp (Subst.comp θ σ) τ := by
  funext m
  exact applySubst_comp θ σ (τ m)

/-- Non-indexed head rigid key of a base-type atomic term. -/
def Term.headRigidKey {Γ : List (STy B)} {b : B} :
    Term constTy Γ (.base b) → Option (Sum C Nat)
  | .app h _ => h.toRigidKey

/-- Applying a substitution to a rigid-headed term preserves its rigid head and maps `applySubstSpine`. -/
theorem applySubst_app_rigid (σ : Subst constTy) {Γ : List (STy B)} {s : STy B} {b : B}
    (h : Head constTy Γ s) (hr : h.isRigid = true) (sp : Spine constTy Γ s b) :
    applySubst σ (.app h sp) = .app h (applySubstSpine σ sp) := by
  cases h with
  | const _ => rfl
  | bvar _ => rfl
  | mvar _ => simp [Head.isRigid] at hr

/-- Equality of two base-type atomic terms with rigid heads forces `SameRigidHead`. -/
theorem sameRigidHead_of_app_eq {Γ : List (STy B)} {σ₁ σ₂ : STy B} {b : B}
    {h₁ : Head constTy Γ σ₁} {h₂ : Head constTy Γ σ₂}
    (hr₁ : h₁.isRigid = true) (hr₂ : h₂.isRigid = true)
    {sp₁ : Spine constTy Γ σ₁ b} {sp₂ : Spine constTy Γ σ₂ b}
    (heq : Term.app h₁ sp₁ = Term.app h₂ sp₂) :
    SameRigidHead h₁ h₂ := by
  have hk : h₁.toRigidKey = h₂.toRigidKey := congrArg Term.headRigidKey heq
  cases h₁ with
  | mvar _ => simp [Head.isRigid] at hr₁
  | const c₁ =>
      cases h₂ with
      | mvar _ => simp [Head.isRigid] at hr₂
      | bvar _ => simp [Head.toRigidKey] at hk
      | const c₂ =>
          simp only [Head.toRigidKey, Option.some.injEq, Sum.inl.injEq] at hk
          subst hk
          exact .const c₁
  | bvar v₁ =>
      cases h₂ with
      | mvar _ => simp [Head.isRigid] at hr₂
      | const _ => simp [Head.toRigidKey] at hk
      | bvar v₂ =>
          simp only [Head.toRigidKey, Option.some.injEq, Sum.inr.injEq] at hk
          have hsig := BVar.eq_sigma_of_toNat_eq v₁ v₂ hk
          cases hsig
          exact .bvar _

/-- Equality of two atomic terms with identical heads forces equality of their spines. -/
theorem spine_eq_of_app_eq {Γ : List (STy B)} {σ : STy B} {b : B}
    (h : Head constTy Γ σ) {sp₁ sp₂ : Spine constTy Γ σ b}
    (heq : Term.app h sp₁ = Term.app h sp₂) : sp₁ = sp₂ := by
  cases heq
  rfl

/-- **Rigid–Rigid Clash Unsatisfiability:** If a disagreement set contains an equation between two
    rigid-headed terms whose heads differ, no higher-order unifier exists. -/
theorem rigidClash_unsolvable (E : DisagreementSet constTy)
    (eq : BaseEq constTy) (hmem : eq ∈ E)
    {σ₁ σ₂ : STy B} {h₁ : Head constTy eq.ctx σ₁} {h₂ : Head constTy eq.ctx σ₂}
    {sp₁ : Spine constTy eq.ctx σ₁ eq.base} {sp₂ : Spine constTy eq.ctx σ₂ eq.base}
    (hl : eq.lhs = .app h₁ sp₁) (hr : eq.rhs = .app h₂ sp₂)
    (hr₁ : h₁.isRigid = true) (hr₂ : h₂.isRigid = true)
    (hne : ¬ SameRigidHead h₁ h₂) :
    ¬ ∃ θ : Subst constTy, IsUnifier θ E := by
  rintro ⟨θ, hunif⟩
  have h1 := hunif eq hmem
  rw [hl, hr, applySubst_app_rigid θ h₁ hr₁ sp₁, applySubst_app_rigid θ h₂ hr₂ sp₂] at h1
  exact hne (sameRigidHead_of_app_eq hr₁ hr₂ h1)

/-- Decompose two equally-typed spines into their list of binder-peeled base-type disagreement pairs. -/
def decompSpine {Γ : List (STy B)} {σ : STy B} {b : B} :
    Spine constTy Γ σ b → Spine constTy Γ σ b → DisagreementSet constTy
  | .nil, .nil => []
  | .cons (α := α) a₁ r₁, .cons a₂ r₂ =>
      ⟨STy.pushArgs α Γ, STy.retBase α, peelLams a₁, peelLams a₂⟩ :: decompSpine r₁ r₂

/-- Extract the first argument of a cons-spine. -/
def Spine.headArg {Γ : List (STy B)} {α β : STy B} {b : B} :
    Spine constTy Γ (.arr α β) b → Term constTy Γ α
  | .cons arg _ => arg

/-- Extract the tail of a cons-spine. -/
def Spine.tailSpine {Γ : List (STy B)} {α β : STy B} {b : B} :
    Spine constTy Γ (.arr α β) b → Spine constTy Γ β b
  | .cons _ rest => rest

/-- Unifying `decompSpine sp₁ sp₂` is equivalent to equating `applySubstSpine θ sp₁` and
    `applySubstSpine θ sp₂`. -/
theorem isUnifier_decompSpine_iff (θ : Subst constTy) {Γ : List (STy B)} {σ : STy B} {b : B} :
    (sp₁ sp₂ : Spine constTy Γ σ b) →
    (IsUnifier θ (decompSpine sp₁ sp₂) ↔ applySubstSpine θ sp₁ = applySubstSpine θ sp₂)
  | .nil, .nil => by
      constructor
      · intro _; rfl
      · intro _ eq hmem; cases hmem
  | .cons a₁ r₁, .cons a₂ r₂ => by
      have ih := isUnifier_decompSpine_iff θ r₁ r₂
      constructor
      · intro h
        have ha_peel : applySubst θ (peelLams a₁) = applySubst θ (peelLams a₂) :=
          h _ (List.Mem.head _)
        rw [applySubst_peelLams, applySubst_peelLams] at ha_peel
        have ha : applySubst θ a₁ = applySubst θ a₂ := by
          have hw := congrArg wrapLams ha_peel
          simpa [wrapLams_peelLams] using hw
        have hr : applySubstSpine θ r₁ = applySubstSpine θ r₂ :=
          ih.mp (fun eq heq => h eq (List.Mem.tail _ heq))
        exact congrArg₂ Spine.cons ha hr
      · intro h eq heq
        have ha : applySubst θ a₁ = applySubst θ a₂ := congrArg Spine.headArg h
        have hr : applySubstSpine θ r₁ = applySubstSpine θ r₂ := congrArg Spine.tailSpine h
        cases heq with
        | head =>
            simp only [applySubst_peelLams]
            exact congrArg peelLams ha
        | tail _ hmem =>
            exact ih.mpr hr eq hmem

/-- Every meta-variable occurring in `decompSpine sp₁ sp₂` already occurs in `sp₁` or `sp₂`. -/
theorem fvarsEqs_decompSpine_subset [DecidableEq B] {Γ : List (STy B)} {σ : STy B} {b : B} :
    (sp₁ sp₂ : Spine constTy Γ σ b) → fvarsEqs (decompSpine sp₁ sp₂) ⊆ sp₁.fvars ∪ sp₂.fvars
  | .nil, .nil => by simp [decompSpine, fvarsEqs]
  | .cons a₁ r₁, .cons a₂ r₂ => by
      intro m hm
      simp only [decompSpine, fvarsEqs, BaseEq.fvars, fvars_peelLams, Finset.mem_union] at hm
      simp only [Spine.fvars, Finset.mem_union]
      rcases hm with (ha₁ | ha₂) | hr
      · exact Or.inl (Or.inl ha₁)
      · exact Or.inr (Or.inl ha₂)
      · have hsub := fvarsEqs_decompSpine_subset r₁ r₂ hr
        rcases Finset.mem_union.mp hsub with hr₁ | hr₂
        · exact Or.inl (Or.inr hr₁)
        · exact Or.inr (Or.inr hr₂)

/-- The syntactic size of `decompSpine sp₁ sp₂` is bounded by `sp₁.spineSize + sp₂.spineSize`. -/
theorem eqsSize_decompSpine_le {Γ : List (STy B)} {σ : STy B} {b : B} :
    (sp₁ sp₂ : Spine constTy Γ σ b) → eqsSize (decompSpine sp₁ sp₂) ≤ sp₁.spineSize + sp₂.spineSize
  | .nil, .nil => Nat.le_refl 0
  | .cons a₁ r₁, .cons a₂ r₂ => by
      have h1 := termSize_peelLams_le a₁
      have h2 := termSize_peelLams_le a₂
      have ih := eqsSize_decompSpine_le r₁ r₂
      simp only [decompSpine, eqsSize, Spine.spineSize]
      omega

/-- Strictly smaller `eqsSize` after a single `SIMPL` rigid–rigid decomposition step. -/
theorem simpl_eqsSize_lt (E₁ E₂ : DisagreementSet constTy)
    {Γ : List (STy B)} {σ : STy B} {b : B}
    (h : Head constTy Γ σ) (sp₁ sp₂ : Spine constTy Γ σ b) :
    eqsSize (E₁ ++ decompSpine sp₁ sp₂ ++ E₂) <
      eqsSize (E₁ ++ ⟨Γ, b, .app h sp₁, .app h sp₂⟩ :: E₂) := by
  rw [eqsSize_append, eqsSize_append, eqsSize_append]
  simp only [eqsSize, Term.termSize]
  have hle := eqsSize_decompSpine_le sp₁ sp₂
  omega

end SubstAlgebraAndInversion

/-! ## Section 2: Fresh Meta-Variable Spines and Huet's General Bindings -/

section GeneralBindings

variable {B C : Type} {constTy : C → STy B}

/-- Predicate asserting that every meta-variable in `V` has numeric ID strictly below `nextId`. -/
def FreshBound (nextId : Nat) (V : Finset (MVar B)) : Prop :=
  ∀ m ∈ V, m.id < nextId

/-- Build a spine of fresh meta-variable applications `H_{nextId}(ȳ), …, H_{nextId+q-1}(ȳ)`
    matching head type `γ` in bound-variable context `Γ`. -/
def freshSpine (Γ : List (STy B)) (nextId : Nat) :
    {γ : STy B} → Spine constTy Γ γ (STy.retBase γ)
  | .base _ => .nil
  | .arr α β => .cons (mvarCtxTerm nextId Γ α) (freshSpine Γ (nextId + 1) (γ := β))

/-- Exact finite set of fresh meta-variables generated by `freshSpine Γ nextId (γ := γ)`. -/
def freshMVars [DecidableEq B] (Γ : List (STy B)) (nextId : Nat) : STy B → Finset (MVar B)
  | .base _ => ∅
  | .arr α β => insert ⟨nextId, STy.ctxArr Γ α⟩ (freshMVars Γ (nextId + 1) β)

/-- The free meta-variables of `freshSpine Γ nextId` equal `freshMVars Γ nextId γ`. -/
theorem fvars_freshSpine [DecidableEq B] (Γ : List (STy B)) (nextId : Nat) (γ : STy B) :
    (freshSpine (constTy := constTy) Γ nextId (γ := γ)).fvars = freshMVars Γ nextId γ := by
  induction γ generalizing nextId with
  | base _ => rfl
  | arr α β _ ihβ =>
      change (mvarCtxTerm (constTy := constTy) nextId Γ α).fvars ∪
        (freshSpine (constTy := constTy) Γ (nextId + 1) (γ := β)).fvars =
        insert ⟨nextId, STy.ctxArr Γ α⟩ (freshMVars Γ (nextId + 1) β)
      rw [fvars_mvarCtxTerm, ihβ (nextId + 1)]
      exact Finset.singleton_union _ _

/-- Every meta-variable in `freshMVars Γ nextId γ` has ID in `[nextId, nextId + γ.arity)`. -/
theorem mem_freshMVars_bounds [DecidableEq B] {Γ : List (STy B)} {nextId : Nat} {γ : STy B}
    {m : MVar B} (hm : m ∈ freshMVars Γ nextId γ) :
    nextId ≤ m.id ∧ m.id < nextId + γ.arity := by
  induction γ generalizing nextId with
  | base _ => simp [freshMVars] at hm
  | arr α β _ ihβ =>
      simp only [freshMVars, Finset.mem_insert, STy.arity] at hm ⊢
      rcases hm with rfl | htail
      · simp
      · have ⟨hlo, hhi⟩ := ihβ htail
        omega

/-- Any fresh ID strictly below `nextId` cannot appear in `freshMVars Γ nextId γ`. -/
theorem not_mem_freshMVars_of_lt [DecidableEq B] {Γ : List (STy B)} {nextId : Nat} {γ : STy B}
    {m : MVar B} (hlt : m.id < nextId) : m ∉ freshMVars Γ nextId γ := by
  intro hm
  have ⟨hlo, _⟩ := mem_freshMVars_bounds hm
  omega

/-- If `FreshBound nextId V`, then `V` is disjoint from `freshMVars Γ nextId γ`. -/
theorem disjoint_freshMVars_of_bound [DecidableEq B] {Γ : List (STy B)} {nextId : Nat} {γ : STy B}
    {V : Finset (MVar B)} (hfb : FreshBound nextId V) :
    Disjoint V (freshMVars Γ nextId γ) := by
  rw [Finset.disjoint_left]
  intro m hm
  exact not_mem_freshMVars_of_lt (hfb m hm)

/-- `FreshBound` propagates cleanly when replacing `F` with `freshMVars Γ nextId γ`. -/
theorem freshBound_erase_union [DecidableEq B] {Γ : List (STy B)} {nextId : Nat} {γ : STy B}
    {V : Finset (MVar B)} (F : MVar B) (hfb : FreshBound nextId V) :
    FreshBound (nextId + γ.arity) (V.erase F ∪ freshMVars Γ nextId γ) := by
  intro m hm
  rcases Finset.mem_union.mp hm with hV | hF
  · have hlt := hfb m (Finset.mem_of_mem_erase hV)
    omega
  · exact (mem_freshMVars_bounds hF).2

/-- Huet's **General Binding** for meta-variable `F` with rigid head `r` (either a constant for
    Imitation or a bound parameter for Projection) whose return base type matches `STy.retBase F.ty`:
    `λy₁…y_p. r (H_{nextId} ȳ) … (H_{nextId + arity γ - 1} ȳ)`. -/
def generalBinding (F : MVar B) {γ : STy B}
    (r : Head constTy (STy.pushArgs F.ty []) γ)
    (hb : STy.retBase γ = STy.retBase F.ty) (nextId : Nat) :
    Term constTy [] F.ty :=
  wrapLams (hb ▸ Term.app r (freshSpine (STy.pushArgs F.ty []) nextId (γ := γ)))

/-- Huet's **Imitation Binding** `I(F, c)` for `F` and signature constant `c`. -/
def imitationBinding (F : MVar B) (c : C)
    (hb : STy.retBase (constTy c) = STy.retBase F.ty) (nextId : Nat) :
    Term constTy [] F.ty :=
  generalBinding F (.const c) hb nextId

/-- Huet's **Projection Binding** `P(F, y)` for `F` and bound parameter `y` of `F`. -/
def projectionBinding (F : MVar B) {τ : STy B}
    (y : BVar (STy.pushArgs F.ty []) τ)
    (hb : STy.retBase τ = STy.retBase F.ty) (nextId : Nat) :
    Term constTy [] F.ty :=
  generalBinding F (.bvar y) hb nextId

/-- A concrete tagged general binding candidate together with its arity (number of fresh IDs used). -/
structure BindingChoice {B C : Type} (constTy : C → STy B) (F : MVar B) : Type where
  -- Number of fresh meta-variables consumed by this binding.
  freshUsed : Nat
  -- Closed `η`-long `β`-normal binding term for `F`.
  term : Term constTy [] F.ty
  -- Whether this choice is an Imitation (`true`) or a Projection (`false`).
  isImitation : Bool

/-- Executable finite enumeration of ALL Huet Projection Bindings for meta-variable `F`. -/
def projectionBindings [DecidableEq B] (F : MVar B) (nextId : Nat) :
    List (BindingChoice constTy F) :=
  (BVar.allVars (STy.pushArgs F.ty [])).filterMap fun ⟨τ, y⟩ =>
    if hb : STy.retBase τ = STy.retBase F.ty then
      some ⟨τ.arity, projectionBinding F y hb nextId, false⟩
    else
      none

/-- Executable finite enumeration of ALL Huet General Bindings (Imitation + all Projections)
    for flexible meta-variable `F` against a rigid head `hRigid`. -/
def generalBindings [DecidableEq B] {Γ : List (STy B)} {σ : STy B}
    (F : MVar B) (hRigid : Head constTy Γ σ) (nextId : Nat) :
    List (BindingChoice constTy F) :=
  let projs := projectionBindings (constTy := constTy) F nextId
  match hRigid with
  | .const c =>
      if hb : STy.retBase (constTy c) = STy.retBase F.ty then
        ⟨(constTy c).arity, imitationBinding F c hb nextId, true⟩ :: projs
      else
        projs
  | .bvar _ => projs
  | .mvar _ => projs

/-- Every Projection Binding `projectionBinding F y hb nextId` belongs to `projectionBindings F nextId`. -/
theorem mem_projectionBindings [DecidableEq B] (F : MVar B) {τ : STy B}
    (y : BVar (STy.pushArgs F.ty []) τ) (hb : STy.retBase τ = STy.retBase F.ty) (nextId : Nat) :
    ⟨τ.arity, projectionBinding (constTy := constTy) F y hb nextId, false⟩ ∈
      projectionBindings (constTy := constTy) F nextId := by
  unfold projectionBindings
  rw [List.mem_filterMap]
  refine ⟨⟨τ, y⟩, BVar.mem_allVars y, ?_⟩
  simp [hb]

/-- Every Projection Binding belongs to `generalBindings F hRigid nextId`. -/
theorem mem_generalBindings_proj [DecidableEq B] {Γ : List (STy B)} {σ : STy B}
    (F : MVar B) (hRigid : Head constTy Γ σ) {τ : STy B}
    (y : BVar (STy.pushArgs F.ty []) τ) (hb : STy.retBase τ = STy.retBase F.ty) (nextId : Nat) :
    ⟨τ.arity, projectionBinding (constTy := constTy) F y hb nextId, false⟩ ∈
      generalBindings (constTy := constTy) F hRigid nextId := by
  have hp := mem_projectionBindings (constTy := constTy) F y hb nextId
  cases hRigid with
  | const c =>
      unfold generalBindings
      by_cases hbc : STy.retBase (constTy c) = STy.retBase F.ty
      · simp only [hbc, dite_true]
        exact List.Mem.tail _ hp
      · simp only [hbc, dite_false]
        exact hp
  | bvar _ => exact hp
  | mvar _ => exact hp

/-- Every Imitation Binding for a constant head `c` belongs to `generalBindings F (.const c) nextId`. -/
theorem mem_generalBindings_imit [DecidableEq B] {Γ : List (STy B)}
    (F : MVar B) (c : C) (hb : STy.retBase (constTy c) = STy.retBase F.ty) (nextId : Nat) :
    ⟨(constTy c).arity, imitationBinding (constTy := constTy) F c hb nextId, true⟩ ∈
      generalBindings (constTy := constTy) F (Head.const (Γ := Γ) c) nextId := by
  unfold generalBindings
  simp [hb]

/-- Free meta-variables of any rigid-headed general binding equal `freshMVars`. -/
theorem fvars_generalBinding [DecidableEq B] (F : MVar B) {γ : STy B}
    (r : Head constTy (STy.pushArgs F.ty []) γ) (hr : r.isRigid = true)
    (hb : STy.retBase γ = STy.retBase F.ty) (nextId : Nat) :
    (generalBinding F r hb nextId).fvars = freshMVars (STy.pushArgs F.ty []) nextId γ := by
  unfold generalBinding
  rw [fvars_wrapLams]
  have hcast : ∀ {b₁ b₂ : B} (h : b₁ = b₂) (t : Term constTy (STy.pushArgs F.ty []) (.base b₁)),
      (h ▸ t : Term constTy (STy.pushArgs F.ty []) (.base b₂)).fvars = t.fvars := by
    intro b₁ b₂ h t; cases h; rfl
  rw [hcast hb]
  have hrf : r.fvars = ∅ := by
    cases r with
    | const _ => rfl
    | bvar _ => rfl
    | mvar _ => simp [Head.isRigid] at hr
  change r.fvars ∪ (freshSpine (STy.pushArgs F.ty []) nextId (γ := γ)).fvars = _
  rw [hrf, Finset.empty_union, fvars_freshSpine]

end GeneralBindings

/-! ## Section 3: Huet's Pre-Unification Search Rules (`HuetStep` & `HuetReach`) -/

section PreUnifSearchRules

variable {B C : Type} {constTy : C → STy B}

/-- One step of Huet's Pre-Unification search calculus (`SIMPL` or `MATCH`), carrying the
    disagreement set, fresh meta-variable ID counter, and single-step binding substitution. -/
inductive HuetStep [DecidableEq B] (constTy : C → STy B) :
    DisagreementSet constTy → Nat → DisagreementSet constTy → Subst constTy → Nat → Prop where
  -- **`SIMPL` (Rigid–Rigid Decomposition):** Select a rigid–rigid equation with matching heads
  -- and decompose its spines into binder-peeled sub-equations.
  | simpl {E₁ E₂ : DisagreementSet constTy} {Γ : List (STy B)} {σ : STy B} {b : B}
      (h : Head constTy Γ σ) (hr : h.isRigid = true)
      (sp₁ sp₂ : Spine constTy Γ σ b) (nextId : Nat) :
      HuetStep constTy
        (E₁ ++ ⟨Γ, b, .app h sp₁, .app h sp₂⟩ :: E₂) nextId
        (E₁ ++ decompSpine sp₁ sp₂ ++ E₂) (Subst.id constTy) nextId
  -- **`MATCH` Imitation (Flexible–Rigid, left flexible):** Instantiate `F` with
  -- `imitationBinding F c hb nextId` and normalize the entire disagreement set.
  | matchImitLeft {E₁ E₂ : DisagreementSet constTy} {Γ : List (STy B)} {b : B}
      (F : MVar B) (uSp : Spine constTy Γ F.ty b)
      (c : C) (vSp : Spine constTy Γ (constTy c) b)
      (hb : STy.retBase (constTy c) = STy.retBase F.ty) (nextId : Nat) :
      HuetStep constTy
        (E₁ ++ ⟨Γ, b, .app (.mvar F) uSp, .app (.const c) vSp⟩ :: E₂) nextId
        (applySubstEqs (Subst.single F (imitationBinding F c hb nextId))
          (E₁ ++ ⟨Γ, b, .app (.mvar F) uSp, .app (.const c) vSp⟩ :: E₂))
        (Subst.single F (imitationBinding F c hb nextId)) (nextId + (constTy c).arity)
  -- **`MATCH` Projection (Flexible–Rigid, left flexible):** Instantiate `F` with
  -- `projectionBinding F y hb nextId` and normalize the entire disagreement set.
  | matchProjLeft {E₁ E₂ : DisagreementSet constTy} {Γ : List (STy B)} {σ : STy B} {b : B}
      (F : MVar B) (uSp : Spine constTy Γ F.ty b)
      (hRigid : Head constTy Γ σ) (hr : hRigid.isRigid = true)
      (vSp : Spine constTy Γ σ b)
      {τ : STy B} (y : BVar (STy.pushArgs F.ty []) τ)
      (hb : STy.retBase τ = STy.retBase F.ty) (nextId : Nat) :
      HuetStep constTy
        (E₁ ++ ⟨Γ, b, .app (.mvar F) uSp, .app hRigid vSp⟩ :: E₂) nextId
        (applySubstEqs (Subst.single F (projectionBinding F y hb nextId))
          (E₁ ++ ⟨Γ, b, .app (.mvar F) uSp, .app hRigid vSp⟩ :: E₂))
        (Subst.single F (projectionBinding F y hb nextId)) (nextId + τ.arity)
  -- **`MATCH` Imitation (Rigid–Flexible, right flexible):** Symmetric imitation step when the
  -- flexible head sits on the right-hand side.
  | matchImitRight {E₁ E₂ : DisagreementSet constTy} {Γ : List (STy B)} {b : B}
      (c : C) (vSp : Spine constTy Γ (constTy c) b)
      (F : MVar B) (uSp : Spine constTy Γ F.ty b)
      (hb : STy.retBase (constTy c) = STy.retBase F.ty) (nextId : Nat) :
      HuetStep constTy
        (E₁ ++ ⟨Γ, b, .app (.const c) vSp, .app (.mvar F) uSp⟩ :: E₂) nextId
        (applySubstEqs (Subst.single F (imitationBinding F c hb nextId))
          (E₁ ++ ⟨Γ, b, .app (.const c) vSp, .app (.mvar F) uSp⟩ :: E₂))
        (Subst.single F (imitationBinding F c hb nextId)) (nextId + (constTy c).arity)
  -- **`MATCH` Projection (Rigid–Flexible, right flexible):** Symmetric projection step when the
  -- flexible head sits on the right-hand side.
  | matchProjRight {E₁ E₂ : DisagreementSet constTy} {Γ : List (STy B)} {σ : STy B} {b : B}
      (hRigid : Head constTy Γ σ) (hr : hRigid.isRigid = true)
      (vSp : Spine constTy Γ σ b)
      (F : MVar B) (uSp : Spine constTy Γ F.ty b)
      {τ : STy B} (y : BVar (STy.pushArgs F.ty []) τ)
      (hb : STy.retBase τ = STy.retBase F.ty) (nextId : Nat) :
      HuetStep constTy
        (E₁ ++ ⟨Γ, b, .app hRigid vSp, .app (.mvar F) uSp⟩ :: E₂) nextId
        (applySubstEqs (Subst.single F (projectionBinding F y hb nextId))
          (E₁ ++ ⟨Γ, b, .app hRigid vSp, .app (.mvar F) uSp⟩ :: E₂))
        (Subst.single F (projectionBinding F y hb nextId)) (nextId + τ.arity)

/-- Multi-step derivation in Huet's Pre-Unification search tree, accumulating the composed binding
    substitution `σ` from root to target node. -/
inductive HuetReach [DecidableEq B] (constTy : C → STy B) :
    DisagreementSet constTy → Nat → DisagreementSet constTy → Subst constTy → Nat → Prop where
  -- Zero-step path with the identity substitution.
  | refl (E : DisagreementSet constTy) (nextId : Nat) :
      HuetReach constTy E nextId E (Subst.id constTy) nextId
  -- Single `HuetStep` followed by a multi-step derivation, composing substitutions `σ_tail ∘ β`.
  | step {E E' E'' : DisagreementSet constTy} {β σ : Subst constTy} {n n' n'' : Nat}
      (hstep : HuetStep constTy E n E' β n')
      (hrest : HuetReach constTy E' n' E'' σ n'') :
      HuetReach constTy E n E'' (Subst.comp σ β) n''

/-- Transitivity of `HuetReach`. -/
theorem HuetReach.trans [DecidableEq B]
    {E₁ E₂ E₃ : DisagreementSet constTy} {σ₁ σ₂ : Subst constTy} {n₁ n₂ n₃ : Nat}
    (h₁ : HuetReach constTy E₁ n₁ E₂ σ₁ n₂) (h₂ : HuetReach constTy E₂ n₂ E₃ σ₂ n₃) :
    HuetReach constTy E₁ n₁ E₃ (Subst.comp σ₂ σ₁) n₃ := by
  induction h₁ with
  | refl _ _ =>
      rw [Subst.comp_id_right]
      exact h₂
  | step hstep _ ih =>
      rw [Subst.comp_assoc]
      exact HuetReach.step hstep (ih h₂)

/-- **Single-Step Soundness of Huet's Rules (`SIMPL` and `MATCH`):**
    Any unifier `τ` of the child disagreement set `E'` composes with the step substitution `β`
    to unify the parent disagreement set `E`. -/
theorem huetStep_sound [DecidableEq B]
    {E E' : DisagreementSet constTy} {β : Subst constTy} {n n' : Nat}
    (hstep : HuetStep constTy E n E' β n') {τ : Subst constTy} (hunif : IsUnifier τ E') :
    IsUnifier (Subst.comp τ β) E := by
  cases hstep with
  | simpl h hr sp₁ sp₂ _ =>
      rw [Subst.comp_id_right]
      intro eq heq
      rw [List.mem_append, List.mem_cons] at heq
      rcases heq with h1 | rfl | h2
      · exact hunif eq (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1))))
      · have hdecomp : IsUnifier τ (decompSpine sp₁ sp₂) := fun e he =>
          hunif e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))
        have hsp : applySubstSpine τ sp₁ = applySubstSpine τ sp₂ :=
          (isUnifier_decompSpine_iff τ sp₁ sp₂).mp hdecomp
        simp only [applySubst_app_rigid τ h hr]
        exact congrArg (Term.app h) hsp
      · exact hunif eq (List.mem_append.mpr (Or.inr h2))
  | matchImitLeft =>
      exact (isUnifier_applySubstEqs_iff τ _ _).mp hunif
  | matchProjLeft =>
      exact (isUnifier_applySubstEqs_iff τ _ _).mp hunif
  | matchImitRight =>
      exact (isUnifier_applySubstEqs_iff τ _ _).mp hunif
  | matchProjRight =>
      exact (isUnifier_applySubstEqs_iff τ _ _).mp hunif

/-- **Multi-Step Soundness of Huet's Pre-Unification Tree:**
    If `(E_f, σ)` is reachable from `E` and `τ` unifies `E_f`, then `Subst.comp τ σ` unifies `E`. -/
theorem huetReach_sound [DecidableEq B]
    {E E_f : DisagreementSet constTy} {σ : Subst constTy} {n n_f : Nat}
    (hreach : HuetReach constTy E n E_f σ n_f) {τ : Subst constTy} (hunif : IsUnifier τ E_f) :
    IsUnifier (Subst.comp τ σ) E := by
  induction hreach with
  | refl _ _ =>
      rw [Subst.comp_id_right]
      exact hunif
  | step hstep _ ih =>
      rw [Subst.comp_assoc]
      exact huetStep_sound hstep (ih hunif)

end PreUnifSearchRules

/-! ## Section 4: Huet's Lifting Lemma and Exact Residual Measure Decrease -/

section LiftingAndMeasure

variable {B C : Type} {constTy : C → STy B}

/-- Total head-application count of substitution `θ` across an active meta-variable set `V`. -/
def substMeasure (V : Finset (MVar B)) (θ : Subst constTy) : Nat :=
  ∑ m ∈ V, (θ m).appCount

/-- Construct the residual substitution `θ'` by binding each fresh meta-variable `H_{nextId+k}`
    introduced by `freshSpine` to `wrapCtx arg_k` for the corresponding argument in `argSp`. -/
def assignFreshSpine [DecidableEq B] {Γ : List (STy B)} (nextId : Nat) (θ : Subst constTy) :
    {γ : STy B} → {b : B} → Spine constTy Γ γ b → Subst constTy
  | _, _, .nil => θ
  | .arr α _, _, .cons arg rest =>
      Subst.update (assignFreshSpine (nextId + 1) θ rest) ⟨nextId, STy.ctxArr Γ α⟩ (wrapCtx arg)

/-- `assignFreshSpine` leaves every meta-variable with `m.id < nextId` unchanged. -/
theorem assignFreshSpine_eq_of_lt [DecidableEq B] {Γ : List (STy B)} (nextId : Nat)
    (θ : Subst constTy) {γ : STy B} {b : B} :
    (argSp : Spine constTy Γ γ b) → ∀ (m : MVar B), m.id < nextId →
    assignFreshSpine nextId θ argSp m = θ m
  | .nil, _, _ => rfl
  | .cons (α := α) _ rest, m, hlt => by
      simp only [assignFreshSpine, Subst.update]
      have hne : m ≠ ⟨nextId, STy.ctxArr Γ α⟩ := by
        intro heq
        have hid := congrArg MVar.id heq
        simp at hid
        omega
      simp only [hne, dite_false]
      exact assignFreshSpine_eq_of_lt (nextId + 1) θ rest m (by omega)

/-- Applying `assignFreshSpine nextId θ argSp` to `freshSpine Γ nextId` recovers `argSp` verbatim. -/
theorem applySubstSpine_freshSpine_assign [DecidableEq B] {Γ : List (STy B)} (nextId : Nat)
    (θ : Subst constTy) : {γ : STy B} → (argSp : Spine constTy Γ γ (STy.retBase γ)) →
    applySubstSpine (assignFreshSpine nextId θ argSp) (freshSpine Γ nextId (γ := γ)) = argSp
  | .base _, .nil => rfl
  | .arr α β, .cons arg rest => by
      simp only [freshSpine, applySubstSpine, assignFreshSpine]
      let θ' := Subst.update (assignFreshSpine (nextId + 1) θ rest)
        ⟨nextId, STy.ctxArr Γ α⟩ (wrapCtx arg)
      have hhead : applySubst θ' (mvarCtxTerm nextId Γ α) = arg := by
        apply applySubst_mvarCtxTerm
        simp [θ', Subst.update]
      have htail : applySubstSpine θ' (freshSpine Γ (nextId + 1) (γ := β)) = rest := by
        have hcongr :
            applySubstSpine θ' (freshSpine Γ (nextId + 1) (γ := β)) =
            applySubstSpine (assignFreshSpine (nextId + 1) θ rest)
              (freshSpine Γ (nextId + 1) (γ := β)) := by
          apply applySubstSpine_congr
          intro m hm
          rw [fvars_freshSpine] at hm
          have ⟨hlo, _⟩ := mem_freshMVars_bounds hm
          have hne : m ≠ ⟨nextId, STy.ctxArr Γ α⟩ := by
            intro heq
            have hid := congrArg MVar.id heq
            simp at hid
            omega
          simp [θ', Subst.update, hne]
        rw [hcongr]
        exact applySubstSpine_freshSpine_assign (nextId + 1) θ rest
      exact congrArg₂ Spine.cons hhead htail

/-- The sum of `appCount` of `assignFreshSpine nextId θ argSp` over the fresh meta-variables
    `freshMVars Γ nextId γ` equals `argSp.appCount` exactly. -/
theorem sum_appCount_freshMVars_assign [DecidableEq B] {Γ : List (STy B)} (nextId : Nat)
    (θ : Subst constTy) {γ : STy B} {b : B} :
    (argSp : Spine constTy Γ γ b) →
    ∑ m ∈ freshMVars Γ nextId γ, (assignFreshSpine nextId θ argSp m).appCount = argSp.appCount
  | .nil => by simp [freshMVars, Spine.appCount]
  | .cons (α := α) (β := β) arg rest => by
      simp only [freshMVars, assignFreshSpine, Spine.appCount]
      have hnotmem : (⟨nextId, STy.ctxArr Γ α⟩ : MVar B) ∉ freshMVars Γ (nextId + 1) β :=
        not_mem_freshMVars_of_lt (by simp)
      rw [Finset.sum_insert hnotmem]
      have hhead : (Subst.update (assignFreshSpine (nextId + 1) θ rest)
          ⟨nextId, STy.ctxArr Γ α⟩ (wrapCtx arg) ⟨nextId, STy.ctxArr Γ α⟩).appCount =
          arg.appCount := by
        simp [Subst.update, appCount_wrapCtx]
      have htail :
          ∑ m ∈ freshMVars Γ (nextId + 1) β,
            (Subst.update (assignFreshSpine (nextId + 1) θ rest)
              ⟨nextId, STy.ctxArr Γ α⟩ (wrapCtx arg) m).appCount =
          ∑ m ∈ freshMVars Γ (nextId + 1) β,
            (assignFreshSpine (nextId + 1) θ rest m).appCount := by
        apply Finset.sum_congr rfl
        intro m hm
        have ⟨hlo, _⟩ := mem_freshMVars_bounds hm
        have hne : m ≠ ⟨nextId, STy.ctxArr Γ α⟩ := by
          intro heq
          have hid := congrArg MVar.id heq
          simp at hid
          omega
        simp [Subst.update, hne]
      rw [hhead, htail, sum_appCount_freshMVars_assign (nextId + 1) θ rest]

/-- General factorization lemma: whenever `peelLams (θ F) = .app r argSp` with `r` rigid, the
    residual substitution `θ' := assignFreshSpine nextId θ argSp` factors `θ` through
    `β := Subst.single F (generalBinding F r hb nextId)` on every `m` with `m.id < nextId`,
    preserves `fvars` closure in `V' := V.erase F ∪ freshMVars ...`, and decreases
    `substMeasure` by EXACTLY `1`! -/
theorem generalBinding_factor_and_measure [DecidableEq B]
    (V : Finset (MVar B)) (nextId : Nat) (θ : Subst constTy)
    (F : MVar B) (hF : F ∈ V) (hfb : FreshBound nextId V)
    {γ : STy B} (r : Head constTy (STy.pushArgs F.ty []) γ) (hr : r.isRigid = true)
    (argSp : Spine constTy (STy.pushArgs F.ty []) γ (STy.retBase F.ty))
    (hpeel : peelLams (θ F) = .app r argSp) :
    let hb : STy.retBase γ = STy.retBase F.ty := argSp.retBase_eq
    let bTerm := generalBinding F r hb nextId
    let β := Subst.single F bTerm
    let θ' := assignFreshSpine nextId θ argSp
    let V' := V.erase F ∪ freshMVars (STy.pushArgs F.ty []) nextId γ
    (∀ m, m.id < nextId → Subst.comp θ' β m = θ m) ∧
    (∀ m ∈ V, (β m).fvars ⊆ V') ∧
    FreshBound (nextId + γ.arity) V' ∧
    substMeasure V' θ' + 1 = substMeasure V θ := by
  intro hb bTerm β θ' V'
  have hcompF : applySubst θ' bTerm = θ F := by
    have hcore : ∀ {b₀ : B} (hb₀ : STy.retBase γ = b₀)
        (sp : Spine constTy (STy.pushArgs F.ty []) γ b₀),
        applySubst (assignFreshSpine nextId θ sp)
          (hb₀ ▸ Term.app r (freshSpine (STy.pushArgs F.ty []) nextId (γ := γ))) =
        Term.app r sp := by
      intro b₀ hb₀ sp
      cases hb₀
      rw [applySubst_app_rigid _ r hr]
      exact congrArg (Term.app r) (applySubstSpine_freshSpine_assign nextId θ sp)
    have hbody := hcore hb argSp
    calc
      applySubst θ' bTerm
          = wrapLams (applySubst θ'
              (hb ▸ Term.app r (freshSpine (STy.pushArgs F.ty []) nextId (γ := γ)))) :=
        applySubst_wrapLams θ' _
      _ = wrapLams (.app r argSp) := congrArg wrapLams hbody
      _ = wrapLams (peelLams (θ F)) := congrArg wrapLams hpeel.symm
      _ = θ F := wrapLams_peelLams (θ F)
  refine ⟨?_, ?_, freshBound_erase_union F hfb, ?_⟩
  · intro m hmlt
    unfold Subst.comp β Subst.single
    by_cases hmF : m = F
    · subst hmF
      simpa using hcompF
    · simp only [hmF, dite_false]
      rw [applySubst_etaHead_mvar_nil]
      exact assignFreshSpine_eq_of_lt nextId θ argSp m hmlt
  · intro m hmV
    unfold β Subst.single
    by_cases hmF : m = F
    · subst hmF
      simp only [dite_true]
      rw [fvars_generalBinding m r hr hb nextId]
      exact Finset.subset_union_right
    · simp only [hmF, dite_false]
      rw [fvars_etaHead, Head.fvars]
      intro x hx
      have hxm : x = m := Finset.mem_singleton.mp hx
      subst hxm
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hmF, hmV⟩)
  · unfold substMeasure
    have hdisj : Disjoint (V.erase F) (freshMVars (STy.pushArgs F.ty []) nextId γ) :=
      disjoint_freshMVars_of_bound (fun m hm => hfb m (Finset.mem_of_mem_erase hm))
    rw [Finset.sum_union hdisj]
    have herase :
        ∑ m ∈ V.erase F, (θ' m).appCount = ∑ m ∈ V.erase F, (θ m).appCount := by
      apply Finset.sum_congr rfl
      intro m hm
      change (assignFreshSpine nextId θ argSp m).appCount = (θ m).appCount
      rw [assignFreshSpine_eq_of_lt nextId θ argSp m (hfb m (Finset.mem_of_mem_erase hm))]
    rw [herase, sum_appCount_freshMVars_assign nextId θ argSp]
    have hFsum : ∑ m ∈ V, (θ m).appCount = (θ F).appCount + ∑ m ∈ V.erase F, (θ m).appCount :=
      (Finset.add_sum_erase V (fun m => (θ m).appCount) hF).symm
    have hFcnt : (θ F).appCount = 1 + argSp.appCount := by
      rw [← appCount_peelLams (θ F), hpeel]
      rfl
    omega

/-- **Head Characterization of Flexible–Rigid Unifiers:**
    If `θ` unifies `F(ū) =?= hRigid(v̄)` (with `hRigid` rigid), then `peelLams (θ F)` MUST have
    a rigid head `r`, and specifically EITHER:
    1. `hRigid = .const c` and `r = .const c` (**Imitation**), OR
    2. `r = .bvar y` for some bound parameter `y` of `F` (**Projection**). -/
theorem flexRigid_head_imitation_or_projection
    {Γ : List (STy B)} {σ : STy B} {b : B}
    (F : MVar B) (uSp : Spine constTy Γ F.ty b)
    (hRigid : Head constTy Γ σ) (hr : hRigid.isRigid = true)
    (vSp : Spine constTy Γ σ b)
    (θ : Subst constTy)
    (heq : applySubst θ (.app (.mvar F) uSp) = applySubst θ (.app hRigid vSp)) :
    (∃ (c : C), hRigid.toRigidKey = some (.inl c) ∧
       ∃ (argSp : Spine constTy (STy.pushArgs F.ty []) (constTy c) (STy.retBase F.ty)),
         peelLams (θ F) = .app (.const c) argSp) ∨
    (∃ (τ : STy B) (y : BVar (STy.pushArgs F.ty []) τ)
       (argSp : Spine constTy (STy.pushArgs F.ty []) τ (STy.retBase F.ty)),
       peelLams (θ F) = .app (.bvar y) argSp) := by
  rw [applySubst_app_rigid θ hRigid hr vSp] at heq
  cases hp : peelLams (θ F) with
  | app hθ argSp =>
      cases hθ with
      | const c =>
          rcases peelLams_weakenEmpty_head_const (Γ := Γ) (θ F) c argSp hp with ⟨sp₁, hsp₁⟩
          rcases appTerm_head_const (weakenEmpty (θ F)) (applySubstSpine θ uSp) c sp₁ hsp₁ with
            ⟨sp₂, hsp₂⟩
          simp only [applySubst] at heq
          rw [hsp₂] at heq
          have hk : (Head.const (constTy := constTy) (Γ := Γ) c).toRigidKey =
              hRigid.toRigidKey := congrArg Term.headRigidKey heq
          exact Or.inl ⟨c, hk.symm, argSp, rfl⟩
      | bvar y =>
          exact Or.inr ⟨_, y, argSp, rfl⟩
      | mvar G =>
          rcases peelLams_weakenEmpty_head_mvar (Γ := Γ) (θ F) G argSp hp with ⟨sp₁, hsp₁⟩
          rcases appTerm_head_mvar (weakenEmpty (θ F)) (applySubstSpine θ uSp) G sp₁ hsp₁ with
            ⟨sp₂, hsp₂⟩
          simp only [applySubst] at heq
          rw [hsp₂] at heq
          have hk : (Head.mvar (constTy := constTy) (Γ := Γ) G).toRigidKey =
              hRigid.toRigidKey := congrArg Term.headRigidKey heq
          cases hRigid with
          | const _ => simp [Head.toRigidKey] at hk
          | bvar _ => simp [Head.toRigidKey] at hk
          | mvar _ => simp [Head.isRigid] at hr

/-- **Finite Binding-Set Completeness:** For any unifier `θ` of `F(ū) =?= hRigid(v̄)`, there exists
    a binding choice in the finite executable list `generalBindings F hRigid nextId` through which
    `θ` factors! -/
theorem mem_generalBindings_of_unifier [DecidableEq B]
    {Γ : List (STy B)} {σ : STy B} {b : B}
    (F : MVar B) (uSp : Spine constTy Γ F.ty b)
    (hRigid : Head constTy Γ σ) (hr : hRigid.isRigid = true)
    (vSp : Spine constTy Γ σ b) (nextId : Nat)
    (θ : Subst constTy)
    (heq : applySubst θ (.app (.mvar F) uSp) = applySubst θ (.app hRigid vSp)) :
    ∃ choice ∈ generalBindings (constTy := constTy) F hRigid nextId,
      ∃ θ' : Subst constTy,
        (∀ m, m.id < nextId → Subst.comp θ' (Subst.single F choice.term) m = θ m) := by
  rcases flexRigid_head_imitation_or_projection F uSp hRigid hr vSp θ heq with
    ⟨c, hc, argSp, hp⟩ | ⟨τ, y, argSp, hp⟩
  · cases hRigid with
    | bvar _ => simp [Head.toRigidKey] at hc
    | mvar _ => simp [Head.isRigid] at hr
    | const c₀ =>
        simp only [Head.toRigidKey, Option.some.injEq, Sum.inl.injEq] at hc
        cases hc
        have hb : STy.retBase (constTy c) = STy.retBase F.ty := argSp.retBase_eq
        refine ⟨⟨(constTy c).arity, imitationBinding F c hb nextId, true⟩,
          mem_generalBindings_imit F c hb nextId, assignFreshSpine nextId θ argSp, ?_⟩
        intro m hmlt
        unfold Subst.comp Subst.single
        by_cases hmF : m = F
        · subst hmF
          simp only [dite_true]
          have hcore : ∀ {b₀ : B} (hb₀ : STy.retBase (constTy c) = b₀)
              (sp : Spine constTy (STy.pushArgs m.ty []) (constTy c) b₀),
              applySubst (assignFreshSpine nextId θ sp)
                (hb₀ ▸ Term.app (.const c)
                  (freshSpine (STy.pushArgs m.ty []) nextId (γ := constTy c))) =
              Term.app (.const c) sp := by
            intro b₀ hb₀ sp; cases hb₀
            rw [applySubst_app_rigid _ (.const c) rfl]
            exact congrArg (Term.app (.const c)) (applySubstSpine_freshSpine_assign nextId θ sp)
          calc
            applySubst (assignFreshSpine nextId θ argSp) (imitationBinding m c hb nextId)
                = wrapLams (applySubst (assignFreshSpine nextId θ argSp)
                    (hb ▸ Term.app (.const c)
                      (freshSpine (STy.pushArgs m.ty []) nextId (γ := constTy c)))) :=
              applySubst_wrapLams _ _
            _ = wrapLams (.app (.const c) argSp) := congrArg wrapLams (hcore hb argSp)
            _ = wrapLams (peelLams (θ m)) := congrArg wrapLams hp.symm
            _ = θ m := wrapLams_peelLams (θ m)
        · simp only [hmF, dite_false]
          rw [applySubst_etaHead_mvar_nil]
          exact assignFreshSpine_eq_of_lt nextId θ argSp m hmlt
  · have hb : STy.retBase τ = STy.retBase F.ty := argSp.retBase_eq
    refine ⟨⟨τ.arity, projectionBinding F y hb nextId, false⟩,
      mem_generalBindings_proj F hRigid y hb nextId, assignFreshSpine nextId θ argSp, ?_⟩
    intro m hmlt
    unfold Subst.comp Subst.single
    by_cases hmF : m = F
    · subst hmF
      simp only [dite_true]
      have hcore : ∀ {b₀ : B} (hb₀ : STy.retBase τ = b₀)
          (sp : Spine constTy (STy.pushArgs m.ty []) τ b₀),
          applySubst (assignFreshSpine nextId θ sp)
            (hb₀ ▸ Term.app (.bvar y)
              (freshSpine (STy.pushArgs m.ty []) nextId (γ := τ))) =
          Term.app (.bvar y) sp := by
        intro b₀ hb₀ sp; cases hb₀
        rw [applySubst_app_rigid _ (.bvar y) rfl]
        exact congrArg (Term.app (.bvar y)) (applySubstSpine_freshSpine_assign nextId θ sp)
      calc
        applySubst (assignFreshSpine nextId θ argSp) (projectionBinding m y hb nextId)
            = wrapLams (applySubst (assignFreshSpine nextId θ argSp)
                (hb ▸ Term.app (.bvar y)
                  (freshSpine (STy.pushArgs m.ty []) nextId (γ := τ)))) :=
          applySubst_wrapLams _ _
        _ = wrapLams (.app (.bvar y) argSp) := congrArg wrapLams (hcore hb argSp)
        _ = wrapLams (peelLams (θ m)) := congrArg wrapLams hp.symm
        _ = θ m := wrapLams_peelLams (θ m)
    · simp only [hmF, dite_false]
      rw [applySubst_etaHead_mvar_nil]
      exact assignFreshSpine_eq_of_lt nextId θ argSp m hmlt

/-- Free meta-variables of `applySubstEqs (Subst.single F bTerm) E` lie in
    `V.erase F ∪ bTerm.fvars` whenever `fvarsEqs E ⊆ V`. -/
theorem fvarsEqs_applySubstEqs_single_subset [DecidableEq B]
    (E : DisagreementSet constTy) (V : Finset (MVar B)) (hfv : fvarsEqs E ⊆ V)
    (F : MVar B) (bTerm : Term constTy [] F.ty) :
    fvarsEqs (applySubstEqs (Subst.single F bTerm) E) ⊆ V.erase F ∪ bTerm.fvars := by
  intro m hm
  rw [mem_fvarsEqs] at hm
  rcases hm with ⟨eq', heq', hm'⟩
  rcases List.mem_map.mp heq' with ⟨eq, heq, rfl⟩
  have hsubEq : eq.fvars ⊆ V := fun x hx =>
    hfv (mem_fvarsEqs.mpr ⟨eq, heq, hx⟩)
  rcases Finset.mem_union.mp hm' with hl | hr
  · have h1 := fvars_applySubst_single_subset F bTerm eq.lhs hl
    rcases Finset.mem_union.mp h1 with he | hb
    · rcases Finset.mem_erase.mp he with ⟨hne, hmem⟩
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hne, hsubEq (Finset.mem_union_left _ hmem)⟩)
    · exact Finset.mem_union_right _ hb
  · have h1 := fvars_applySubst_single_subset F bTerm eq.rhs hr
    rcases Finset.mem_union.mp h1 with he | hb
    · rcases Finset.mem_erase.mp he with ⟨hne, hmem⟩
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hne, hsubEq (Finset.mem_union_right _ hmem)⟩)
    · exact Finset.mem_union_right _ hb

/-- **Huet's Lifting / Progress Lemma (Left Flexible–Rigid):**
    Given any disagreement set `E = E₁ ++ (F(ū) =?= hRigid(v̄)) :: E₂` with `fvarsEqs E ⊆ V`,
    `FreshBound nextId V`, and any unifier `θ` of `E`, there exists a valid `HuetStep` (either
    Imitation or Projection) to `(E', β, nextId')` together with a new active variable set `V'`
    and residual unifier `θ'` satisfying:
    1. `IsUnifier θ' E'`,
    2. `fvarsEqs E' ⊆ V'` and `FreshBound nextId' V'`,
    3. `∀ m ∈ V, (β m).fvars ⊆ V' ∧ Subst.comp θ' β m = θ m`,
    4. Exact strict measure drop `substMeasure V' θ' + 1 = substMeasure V θ`. -/
theorem huet_lifting_flexRigid_left [DecidableEq B]
    (E₁ E₂ : DisagreementSet constTy) {Γ : List (STy B)} {σ : STy B} {b : B}
    (F : MVar B) (uSp : Spine constTy Γ F.ty b)
    (hRigid : Head constTy Γ σ) (hr : hRigid.isRigid = true)
    (vSp : Spine constTy Γ σ b)
    (V : Finset (MVar B)) (nextId : Nat)
    (hfv : fvarsEqs (E₁ ++ ⟨Γ, b, .app (.mvar F) uSp, .app hRigid vSp⟩ :: E₂) ⊆ V)
    (hfb : FreshBound nextId V)
    (θ : Subst constTy)
    (hunif : IsUnifier θ (E₁ ++ ⟨Γ, b, .app (.mvar F) uSp, .app hRigid vSp⟩ :: E₂)) :
    let E := E₁ ++ ⟨Γ, b, .app (.mvar F) uSp, .app hRigid vSp⟩ :: E₂
    ∃ (E' : DisagreementSet constTy) (β : Subst constTy) (nextId' : Nat)
      (V' : Finset (MVar B)) (θ' : Subst constTy),
      HuetStep constTy E nextId E' β nextId' ∧
      IsUnifier θ' E' ∧
      fvarsEqs E' ⊆ V' ∧
      FreshBound nextId' V' ∧
      (∀ m ∈ V, (β m).fvars ⊆ V' ∧ Subst.comp θ' β m = θ m) ∧
      substMeasure V' θ' + 1 = substMeasure V θ := by
  intro E
  have hmemEq : (⟨Γ, b, .app (.mvar F) uSp, .app hRigid vSp⟩ : BaseEq constTy) ∈ E :=
    List.mem_append.mpr (Or.inr (List.Mem.head _))
  have hFV : F ∈ V := by
    apply hfv
    rw [mem_fvarsEqs]
    refine ⟨⟨Γ, b, .app (.mvar F) uSp, .app hRigid vSp⟩, hmemEq, ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self F))
  have heq : applySubst θ (.app (.mvar F) uSp) = applySubst θ (.app hRigid vSp) :=
    hunif _ hmemEq
  rcases flexRigid_head_imitation_or_projection F uSp hRigid hr vSp θ heq with
    ⟨c, hc, argSp, hpeel⟩ | ⟨τ, y, argSp, hpeel⟩
  · cases hRigid with
    | bvar _ => simp [Head.toRigidKey] at hc
    | mvar _ => simp [Head.isRigid] at hr
    | const c₀ =>
        simp only [Head.toRigidKey, Option.some.injEq, Sum.inl.injEq] at hc
        cases hc
        have hb : STy.retBase (constTy c) = STy.retBase F.ty := argSp.retBase_eq
        have ⟨hcomp, hsubV, hfb', hmeas⟩ :=
          generalBinding_factor_and_measure V nextId θ F hFV hfb (.const c) rfl argSp hpeel
        let bTerm := imitationBinding (constTy := constTy) F c hb nextId
        let β := Subst.single F bTerm
        let θ' := assignFreshSpine nextId θ argSp
        let V' := V.erase F ∪ freshMVars (STy.pushArgs F.ty []) nextId (constTy c)
        refine ⟨applySubstEqs β E, β, nextId + (constTy c).arity, V', θ',
          HuetStep.matchImitLeft F uSp c vSp hb nextId, ?_, ?_, hfb', ?_, hmeas⟩
        · rw [isUnifier_applySubstEqs_iff]
          intro eq hmem
          have hsub : eq.fvars ⊆ V := fun x hx => hfv (mem_fvarsEqs.mpr ⟨eq, hmem, hx⟩)
          have hL := applySubst_congr (σ₁ := Subst.comp θ' β) (σ₂ := θ) eq.lhs
            (fun m hm => hcomp m (hfb m (hsub (Finset.mem_union_left _ hm))))
          have hR := applySubst_congr (σ₁ := Subst.comp θ' β) (σ₂ := θ) eq.rhs
            (fun m hm => hcomp m (hfb m (hsub (Finset.mem_union_right _ hm))))
          rw [hL, hR]
          exact hunif eq hmem
        · have hfvb : bTerm.fvars = freshMVars (STy.pushArgs F.ty []) nextId (constTy c) :=
            fvars_generalBinding (constTy := constTy) F (.const c) rfl hb nextId
          have hsub := fvarsEqs_applySubstEqs_single_subset E V hfv F bTerm
          rw [hfvb] at hsub
          exact hsub
        · intro m hm
          exact ⟨hsubV m hm, hcomp m (hfb m hm)⟩
  · have hb : STy.retBase τ = STy.retBase F.ty := argSp.retBase_eq
    have ⟨hcomp, hsubV, hfb', hmeas⟩ :=
      generalBinding_factor_and_measure V nextId θ F hFV hfb (.bvar y) rfl argSp hpeel
    let bTerm := projectionBinding (constTy := constTy) F y hb nextId
    let β := Subst.single F bTerm
    let θ' := assignFreshSpine nextId θ argSp
    let V' := V.erase F ∪ freshMVars (STy.pushArgs F.ty []) nextId τ
    refine ⟨applySubstEqs β E, β, nextId + τ.arity, V', θ',
      HuetStep.matchProjLeft F uSp hRigid hr vSp y hb nextId, ?_, ?_, hfb', ?_, hmeas⟩
    · rw [isUnifier_applySubstEqs_iff]
      intro eq hmem
      have hsub : eq.fvars ⊆ V := fun x hx => hfv (mem_fvarsEqs.mpr ⟨eq, hmem, hx⟩)
      have hL := applySubst_congr (σ₁ := Subst.comp θ' β) (σ₂ := θ) eq.lhs
        (fun m hm => hcomp m (hfb m (hsub (Finset.mem_union_left _ hm))))
      have hR := applySubst_congr (σ₁ := Subst.comp θ' β) (σ₂ := θ) eq.rhs
        (fun m hm => hcomp m (hfb m (hsub (Finset.mem_union_right _ hm))))
      rw [hL, hR]
      exact hunif eq hmem
    · have hfvb : bTerm.fvars = freshMVars (STy.pushArgs F.ty []) nextId τ :=
        fvars_generalBinding (constTy := constTy) F (.bvar y) rfl hb nextId
      have hsub := fvarsEqs_applySubstEqs_single_subset E V hfv F bTerm
      rw [hfvb] at hsub
      exact hsub
    · intro m hm
      exact ⟨hsubV m hm, hcomp m (hfb m hm)⟩

/-- **Huet's Lifting / Progress Lemma (Right Rigid–Flexible):**
    Symmetric counterpart of `huet_lifting_flexRigid_left` when the rigid head is on the left
    and the flexible meta-variable `F` is on the right. -/
theorem huet_lifting_rigidFlex_right [DecidableEq B]
    (E₁ E₂ : DisagreementSet constTy) {Γ : List (STy B)} {σ : STy B} {b : B}
    (hRigid : Head constTy Γ σ) (hr : hRigid.isRigid = true)
    (vSp : Spine constTy Γ σ b)
    (F : MVar B) (uSp : Spine constTy Γ F.ty b)
    (V : Finset (MVar B)) (nextId : Nat)
    (hfv : fvarsEqs (E₁ ++ ⟨Γ, b, .app hRigid vSp, .app (.mvar F) uSp⟩ :: E₂) ⊆ V)
    (hfb : FreshBound nextId V)
    (θ : Subst constTy)
    (hunif : IsUnifier θ (E₁ ++ ⟨Γ, b, .app hRigid vSp, .app (.mvar F) uSp⟩ :: E₂)) :
    let E := E₁ ++ ⟨Γ, b, .app hRigid vSp, .app (.mvar F) uSp⟩ :: E₂
    ∃ (E' : DisagreementSet constTy) (β : Subst constTy) (nextId' : Nat)
      (V' : Finset (MVar B)) (θ' : Subst constTy),
      HuetStep constTy E nextId E' β nextId' ∧
      IsUnifier θ' E' ∧
      fvarsEqs E' ⊆ V' ∧
      FreshBound nextId' V' ∧
      (∀ m ∈ V, (β m).fvars ⊆ V' ∧ Subst.comp θ' β m = θ m) ∧
      substMeasure V' θ' + 1 = substMeasure V θ := by
  intro E
  have hmemEq : (⟨Γ, b, .app hRigid vSp, .app (.mvar F) uSp⟩ : BaseEq constTy) ∈ E :=
    List.mem_append.mpr (Or.inr (List.Mem.head _))
  have hFV : F ∈ V := by
    apply hfv
    rw [mem_fvarsEqs]
    refine ⟨⟨Γ, b, .app hRigid vSp, .app (.mvar F) uSp⟩, hmemEq, ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self F))
  have heq : applySubst θ (.app (.mvar F) uSp) = applySubst θ (.app hRigid vSp) :=
    (hunif _ hmemEq).symm
  rcases flexRigid_head_imitation_or_projection F uSp hRigid hr vSp θ heq with
    ⟨c, hc, argSp, hpeel⟩ | ⟨τ, y, argSp, hpeel⟩
  · cases hRigid with
    | bvar _ => simp [Head.toRigidKey] at hc
    | mvar _ => simp [Head.isRigid] at hr
    | const c₀ =>
        simp only [Head.toRigidKey, Option.some.injEq, Sum.inl.injEq] at hc
        cases hc
        have hb : STy.retBase (constTy c) = STy.retBase F.ty := argSp.retBase_eq
        have ⟨hcomp, hsubV, hfb', hmeas⟩ :=
          generalBinding_factor_and_measure V nextId θ F hFV hfb (.const c) rfl argSp hpeel
        let bTerm := imitationBinding (constTy := constTy) F c hb nextId
        let β := Subst.single F bTerm
        let θ' := assignFreshSpine nextId θ argSp
        let V' := V.erase F ∪ freshMVars (STy.pushArgs F.ty []) nextId (constTy c)
        refine ⟨applySubstEqs β E, β, nextId + (constTy c).arity, V', θ',
          HuetStep.matchImitRight c vSp F uSp hb nextId, ?_, ?_, hfb', ?_, hmeas⟩
        · rw [isUnifier_applySubstEqs_iff]
          intro eq hmem
          have hsub : eq.fvars ⊆ V := fun x hx => hfv (mem_fvarsEqs.mpr ⟨eq, hmem, hx⟩)
          have hL := applySubst_congr (σ₁ := Subst.comp θ' β) (σ₂ := θ) eq.lhs
            (fun m hm => hcomp m (hfb m (hsub (Finset.mem_union_left _ hm))))
          have hR := applySubst_congr (σ₁ := Subst.comp θ' β) (σ₂ := θ) eq.rhs
            (fun m hm => hcomp m (hfb m (hsub (Finset.mem_union_right _ hm))))
          rw [hL, hR]
          exact hunif eq hmem
        · have hfvb : bTerm.fvars = freshMVars (STy.pushArgs F.ty []) nextId (constTy c) :=
            fvars_generalBinding (constTy := constTy) F (.const c) rfl hb nextId
          have hsub := fvarsEqs_applySubstEqs_single_subset E V hfv F bTerm
          rw [hfvb] at hsub
          exact hsub
        · intro m hm
          exact ⟨hsubV m hm, hcomp m (hfb m hm)⟩
  · have hb : STy.retBase τ = STy.retBase F.ty := argSp.retBase_eq
    have ⟨hcomp, hsubV, hfb', hmeas⟩ :=
      generalBinding_factor_and_measure V nextId θ F hFV hfb (.bvar y) rfl argSp hpeel
    let bTerm := projectionBinding (constTy := constTy) F y hb nextId
    let β := Subst.single F bTerm
    let θ' := assignFreshSpine nextId θ argSp
    let V' := V.erase F ∪ freshMVars (STy.pushArgs F.ty []) nextId τ
    refine ⟨applySubstEqs β E, β, nextId + τ.arity, V', θ',
      HuetStep.matchProjRight hRigid hr vSp F uSp y hb nextId, ?_, ?_, hfb', ?_, hmeas⟩
    · rw [isUnifier_applySubstEqs_iff]
      intro eq hmem
      have hsub : eq.fvars ⊆ V := fun x hx => hfv (mem_fvarsEqs.mpr ⟨eq, hmem, hx⟩)
      have hL := applySubst_congr (σ₁ := Subst.comp θ' β) (σ₂ := θ) eq.lhs
        (fun m hm => hcomp m (hfb m (hsub (Finset.mem_union_left _ hm))))
      have hR := applySubst_congr (σ₁ := Subst.comp θ' β) (σ₂ := θ) eq.rhs
        (fun m hm => hcomp m (hfb m (hsub (Finset.mem_union_right _ hm))))
      rw [hL, hR]
      exact hunif eq hmem
    · have hfvb : bTerm.fvars = freshMVars (STy.pushArgs F.ty []) nextId τ :=
        fvars_generalBinding (constTy := constTy) F (.bvar y) rfl hb nextId
      have hsub := fvarsEqs_applySubstEqs_single_subset E V hfv F bTerm
      rw [hfvb] at hsub
      exact hsub
    · intro m hm
      exact ⟨hsubV m hm, hcomp m (hfb m hm)⟩

end LiftingAndMeasure

end PNP.Huet75PreUnificationSearchCore
